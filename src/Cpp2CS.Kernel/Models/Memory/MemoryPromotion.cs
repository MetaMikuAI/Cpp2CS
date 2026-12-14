using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Memory;

/// <summary>局部内存的一个单元：重叠访问的并集。Escape 不为 null 时地址流向了无法确定访问范围的用途，单元不提升。</summary>
public sealed record Cell(int Id, LocalSpace Space, long Start, int Size, string? Escape)
{
    public bool Promoted => Escape is null;
    public long End => Start + Size;
    public Storage Storage => Storage.Local(Id, Size * 8);
    public override string ToString() => $"cell{Id} {Space}[{Start:x},{End:x}){(Escape is null ? "" : " 逃逸：" + Escape)}";
}

/// <summary>局部内存的划分。</summary>
public sealed class MemoryLayout(IReadOnlyList<Cell> cells)
{
    public IReadOnlyList<Cell> Cells { get; } = cells;
    public Cell? Of(Storage storage) => storage.Bank == Bank.Local ? Cells[storage.Index] : null;
    public Cell? Find(LocalSpace space, long offset, int size) =>
        Cells.FirstOrDefault(c => c.Space == space && c.Start <= offset && offset + Math.Max(size, 1) <= c.End);
}

/// <summary>
/// 局部内存的提升：收集栈帧、结果缓冲区和实参副本上的全部访问——直接读写、按机器签名经指针实参的调用效果、
/// 栈传递的实参——把重叠的访问区间合并为单元。地址流向其他用途（存入内存、进入 φ、未知调用、动态下标）的单元保留为内存；
/// 其余单元的读写改为单元的部分读写，调用按效果读取或写出单元，然后对单元构建 SSA。
/// 栈槽复用时完整写入开始新的版本；溢出读回经 SSA 得到原值。
/// </summary>
internal sealed class MemoryPromotion
{
    private sealed record Access(LocalSpace Space, long Offset, int Size, string? Escape);

    /// <summary>调用经指针的一次效果：Argument 为指针在 Arguments 中的位置（栈实参为 -1）。</summary>
    private sealed record Effect(int Argument, int Value, int ValueWidth, int ValueBit, LocalSpace Space, long Offset, int Size,
        MemoryAccess Access, bool ByReference = false, Storage? StackInput = null);

    private readonly MachineFunction function;
    private readonly MachineSignature signature;
    private readonly Func<Call, CallShape> shapes;
    private readonly IManagedAbi abi;
    private readonly CallMemoryEffects callMemory;
    private readonly Dictionary<Variable, Expr> definitions = [];
    private readonly Dictionary<Storage, LocalSpace> pointers = [];
    private readonly Dictionary<long, LocalSpace> stackCopies = [];
    private readonly Dictionary<Load, LocalSpace?> incomingPointers = new(ReferenceEqualityComparer.Instance);
    private readonly List<Access> accesses = [];
    private readonly List<(Block Block, int Index, long Offset, int Size)> frameReads = [];
    private readonly List<(Block Block, int Index, long Offset, int Size)> unboundStackWrites = [];
    private Block? currentBlock;
    private int currentIndex;
    private Dictionary<(CallSite Call, int ValueBit), ulong>? methodInfoWrites;

    private MemoryPromotion(MachineFunction function, MachineSignature signature, Func<Call, CallShape> shapes, IManagedAbi abi)
    {
        this.function = function;
        this.signature = signature;
        this.shapes = shapes;
        this.abi = abi;
        callMemory = new(shapes, abi);
        var incomingBias = abi.Convention.IncomingStackArgumentOffset(abi.DataLayout);
        foreach (var value in signature.Indirections)
        {
            if (value.Transfer is not (Transfer.Copy or Transfer.ResultBuffer) || value.PointerStorage(abi.DataLayout) is not { } register) continue;
            var space = value.Transfer == Transfer.Copy ? LocalSpace.Copy(value.Index) : LocalSpace.Result;
            if (register.Bank == Bank.Gpr) pointers[register] = space;
            else if (register.Bank == Bank.Stack && value.Transfer == Transfer.Copy) stackCopies.Add(register.Index + incomingBias, space);
        }
    }

    /// <summary>栈传副本指针以实际读取点为准。同一读取节点在各个使用处都须保有完整的入口指针。</summary>
    private void IndexIncomingPointers()
    {
        if (stackCopies.Count == 0) return;
        var frame = new FrameModel(function, callMemory);
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                foreach (var load in ExprMap.Operands(block.Statements[i]).SelectMany(ExprMap.Walk).OfType<Load>())
                    if (load.Width == abi.DataLayout.PointerBits && load.Address.Width == abi.DataLayout.PointerBits
                        && frame.Slot(load.Address) is { } offset && stackCopies.TryGetValue(offset, out var space))
                    {
                        if (frame.FromEntry(block, i, offset, abi.DataLayout.PointerSize)) incomingPointers.TryAdd(load, space);
                        else incomingPointers[load] = null;
                    }
    }

    public static RecoveryResult<MemoryLayout> Run(MachineFunction function, MachineSignature signature, Func<Call, CallShape> shapes,
        IManagedAbi abi, ICallModel calls, Storage stackPointer)
    {
        var promotion = new MemoryPromotion(function, signature, shapes, abi);
        var unboundIndirectReads = promotion.UnboundIndirectStackReads();
        if (Machine.Storage.FrameForwarding.Run(function, new CallMemoryEffects(shapes, abi, settled: true, unboundIndirectStackReads: unboundIndirectReads))) Propagate.Run(function, Dominators.Compute(function));
        promotion.TrimUnusedCallStacks();
        var layout = promotion.Partition();
        if (layout.Cells.Count == 0) return layout;
        if (signature.Return is { Transfer: Transfer.ResultBuffer, Size: > 0 } && layout.Cells.Any(c => c.Space == LocalSpace.Result && !c.Promoted))
            return RecoveryDiagnostics.Fail(function.Entry, "内存 结果缓冲区的地址逃逸：" + string.Join("；", layout.Cells
                .Where(c => c.Space == LocalSpace.Result && !c.Promoted).Select(c => $"+{c.Start:x} {c.Escape}")), rule: "Memory");
        layout = promotion.KeepThrowObservedCells(layout, calls, stackPointer);
        // 重写会把物理 Store 变成局部 SSA 定义，先按未改写的图保存调用边界的证明。
        promotion.methodInfoWrites = promotion.callMemory.ExclusiveStackWrites(function, MachineSignature.MethodInfoIndex);
        promotion.Rewrite(layout);
        var dominators = Dominators.Compute(function);
        SsaBuilder.Build(function, dominators, s => s.Bank == Bank.Local, calls, stackPointer);
        if (SsaCheck.Verify(function, dominators) is [var error, ..])
            return RecoveryDiagnostics.Fail(function.Entry, $"内存 单元 SSA：{error}", rule: "Memory");
        Propagate.Run(function, dominators);
        return layout;
    }

    /// <summary>
    /// 为尚未绑定签名的间接调用估算紧邻同块内的传出栈实参上界（最多到该调用前最近一段无调用区间里的栈写入），
    /// 供 FrameForwarding 保留栈传参（如隐藏 MethodInfo），同时不把函数顶部的结果缓冲区溢出槽误判为活跃。
    /// </summary>
    private Dictionary<CallSite, int> UnboundIndirectStackReads()
    {
        var defs = new Dictionary<Variable, Expr>();
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
                if (stmt is Define def) defs[def.Target] = def.Value;

        long? FrameOffset(Expr expr, int depth = 0)
        {
            if (depth > 16) return null;
            return expr switch
            {
                FrameAddress f => f.Offset,
                Binary { Op: BinOp.Add, Left: var l, Right: Const r } when FrameOffset(l, depth + 1) is { } lo => unchecked(lo + r.Signed),
                Binary { Op: BinOp.Sub, Left: var l, Right: Const r } when FrameOffset(l, depth + 1) is { } lo => unchecked(lo - r.Signed),
                Use u when defs.TryGetValue(u.Variable, out var rhs) => FrameOffset(rhs, depth + 1),
                _ => null,
            };
        }

        var result = new Dictionary<CallSite, int>();
        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op: null, Kind: CallKind.Indirect or CallKind.TailIndirect, StackPointer: { } sp } call
                    || shapes(call).Signature is not null
                    || FrameOffset(sp) is not { } spOff)
                    continue;
                var maxBytes = 0;
                for (var j = i - 1; j >= 0; j--)
                {
                    var prev = block.Statements[j];
                    if (prev is Call or OrderedAccess) break;
                    if (prev is Store store && store.Value.Width > 0 && store.Value.Width % 8 == 0
                        && FrameOffset(store.Target) is { } off && off >= spOff)
                    {
                        var end = off - spOff + store.Value.Width / 8;
                        if (end > maxBytes && end <= 4096) maxBytes = (int)end;
                    }
                }
                result[call.Site] = maxBytes;
            }
        }
        return result;
    }

    /// <summary>完整签名只读取寄存器时，调用不依赖保存的 SP；移除记录后清理失去用途的地址计算。</summary>
    private void TrimUnusedCallStacks()
    {
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call { StackPointer: not null } call && shapes(call).Signature is { } callee
                    && !callee.StackInputs().Any())
                {
                    block.Statements[i] = call with { StackPointer = null };
                    changed = true;
                }
        if (changed) Propagate.RemoveDead(function);
    }

    // ---- 地址 ----

    /// <summary>局部地址：帧地址、副本或结果缓冲区指针的入口值，加常量。</summary>
    private (LocalSpace Space, long Offset)? Resolve(Expr expression, int depth = 0)
    {
        if (expression.Width != abi.DataLayout.PointerBits || depth > 16) return null;
        return expression switch
        {
            FrameAddress f => (LocalSpace.Frame, f.Offset),
            StackAllocation a => (LocalSpace.Dynamic(a.Site, a.Element), 0),
            Entry { Storage: var s } when pointers.TryGetValue(s, out var space) => (space, 0),
            Load load when incomingPointers.TryGetValue(load, out var found) && found is { } space => (space, 0),
            Use { Variable: { Version: 0 } v } when v.Width >= expression.Width && pointers.TryGetValue(v.Storage, out var space) => (space, 0),
            Use { Variable: var v } when v.Width >= expression.Width && definitions.TryGetValue(v, out var value) => Resolve(value, depth + 1),
            Binary when AddressForm.Displacement(expression) is { } step && Resolve(step.Basis, depth + 1) is var (space, offset)
                => (space, Expr.C(unchecked((ulong)offset + step.Offset), expression.Width).Signed),
            _ => null,
        };
    }

    /// <summary>大结构返回缓冲区同时由首个整数结果寄存器返回时，返回该结果变量与缓冲区地址实参的对应关系。</summary>
    private (Variable Variable, Expr BufferExpr)? ResultBufferReturn(Call call)
    {
        if (!abi.Convention.ResultBufferReturnedInIntegerResult
            || call.Kind is CallKind.Tail or CallKind.TailIndirect
            || call.Op?.Kind is OpKind.InvokeGeneric or OpKind.InvokeVirtualGeneric or OpKind.InvokeConstrainedGeneric
            || abi.Convention.IntegerResults.Length == 0)
            return null;
        var shape = shapes(call);
        if (shape.IsRuntime || shape.Signature?.Return is not { Transfer: Transfer.ResultBuffer, Size: > 0 } ret)
            return null;
        var bufIdx = ret.PointerArgumentIndex(call, abi.DataLayout);
        if (bufIdx < 0 || bufIdx >= call.Arguments.Length) return null;
        var resIdx = Array.IndexOf(call.Results, abi.Convention.IntegerResults[0]);
        if (resIdx < 0 || resIdx >= call.Defines.Length || call.Defines[resIdx] is not { } variable) return null;
        return (variable, call.Arguments[bufIdx]);
    }

    // ---- 收集 ----

    private MemoryLayout Partition()
    {
        accesses.Clear();
        frameReads.Clear();
        unboundStackWrites.Clear();
        definitions.Clear();
        incomingPointers.Clear();
        IndexIncomingPointers();
        foreach (var block in function.Blocks)
            foreach (var statement in block.Statements)
            {
                if (statement is Define define) definitions[define.Target] = define.Value;
                else if (statement is Call call && ResultBufferReturn(call) is { } retBuf)
                    definitions[retBuf.Variable] = retBuf.BufferExpr;
            }
        foreach (var block in function.Blocks)
        {
            currentBlock = block;
            long? blockUnboundSp = null;
            int lastUnboundCall = -1;
            for (var i = 0; i < block.Statements.Count; i++)
            {
                currentIndex = i;
                var statement = block.Statements[i];
                Collect(statement);
                if (statement is Call { Op: null, StackPointer: { } sp } unbound
                    && shapes(unbound).Signature is null
                    && Resolve(sp) is (LocalSpace { Kind: LocalKind.Frame }, var spOff))
                {
                    blockUnboundSp = blockUnboundSp is { } prev ? Math.Min(prev, spOff) : spOff;
                    lastUnboundCall = i;
                }
            }
            if (blockUnboundSp is { } spMin)
            {
                for (var i = 0; i < lastUnboundCall; i++)
                {
                    if (block.Statements[i] is Store store
                        && Resolve(store.Target) is (LocalSpace { Kind: LocalKind.Frame }, var off)
                        && off >= spMin)
                    {
                        unboundStackWrites.Add((block, i, off, store.Value.Width / 8));
                    }
                }
            }
        }
        if (unboundStackWrites.Count > 0)
        {
            foreach (var (block, index, off, size) in unboundStackWrites)
            {
                if (!frameReads.Any(r => r.Offset < off + size && off < r.Offset + r.Size
                    && (r.Block != block || r.Index > index)))
                    Escape(LocalSpace.Frame, off, "未绑定调用的栈传参");
            }
        }
        var cells = new List<Cell>();
        foreach (var group in accesses.GroupBy(a => a.Space))
        {
            // 范围已知的对象（实参副本、结果缓冲区）的地址逃逸时，接收方可以访问整个对象：它是一个单元，不按已见访问切开。
            if (group.FirstOrDefault(a => a.Escape is not null) is { } escaped && ObjectSize(group.Key) is > 0 and var objectSize
                && group.All(a => a.Offset >= 0 && a.Offset + Math.Max(1, a.Size) <= objectSize))
            {
                cells.Add(Make(cells.Count, group.Key, 0, objectSize, escaped.Escape));
                continue;
            }
            var ordered = group.OrderBy(a => a.Offset).ToList();
            var start = ordered[0].Offset;
            var end = start + Math.Max(1, ordered[0].Size);
            string? escape = ordered[0].Escape;
            foreach (var access in ordered.Skip(1))
            {
                if (access.Offset < end)
                {
                    end = Math.Max(end, access.Offset + Math.Max(1, access.Size));
                    escape ??= access.Escape;
                    continue;
                }
                cells.Add(Make(cells.Count, group.Key, start, end, escape));
                (start, end, escape) = (access.Offset, access.Offset + Math.Max(1, access.Size), access.Escape);
            }
            cells.Add(Make(cells.Count, group.Key, start, end, escape));
        }
        return new MemoryLayout(cells);
    }

    /// <summary>空间所代表对象的字节数；范围不由访问决定的空间（实参副本、结果缓冲区）才有。</summary>
    private int ObjectSize(LocalSpace space) => space.Kind == LocalKind.Argument
        ? signature.Arguments.FirstOrDefault(a => a.Index == space.Argument && a.Transfer == Transfer.Copy)?.Size ?? 0
        : space == LocalSpace.Result ? signature.Return?.Size ?? 0 : 0;

    private static Cell Make(int id, LocalSpace space, long start, long end, string? escape) =>
        new(id, space, start, checked((int)(end - start)), escape ?? (end - start > 4096 ? "单元超过 4096 字节" : null));

    private void Add(LocalSpace space, long offset, int size) => accesses.Add(new(space, offset, size, null));
    private void Escape(LocalSpace space, long offset, string reason) => accesses.Add(new(space, offset, 1, reason));

    private void Collect(Stmt statement)
    {
        switch (statement)
        {
            case Define define:
                if (Resolve(define.Value) is null) Walk(define.Value, "参与运算");
                break;
            case Phi phi:
                foreach (var source in phi.Sources)
                    if (source is not null && Resolve(new Use(source, abi.DataLayout.PointerBits)) is var (space, offset)) Escape(space, offset, "进入 φ");
                break;
            case Store store:
                if (Resolve(store.Target) is var (targetSpace, targetOffset)) Add(targetSpace, targetOffset, store.Value.Width / 8);
                else Walk(store.Target, "地址运算");
                Walk(store.Value, "存入内存");
                break;
            case Call { Op.Kind: OpKind.WriteBarrier or OpKind.MemoryBarrier }:
                // 写屏障只通知 GC，对应的写入是紧邻其前的 Store。
                break;
            case Return when signature.Return is { Transfer: Transfer.ResultBuffer }:
                // 间接返回只观察结果缓冲区；尾内存函数附带的目标指针返回值不属于托管返回签名。
                break;
            case Call call:
                {
                    Walk(call.Target, "调用目标");
                    var shape = shapes(call);
                    var effects = Effects(call, shape);
                    // 同一次调用可观察 ref 实参之间的别名；重叠区间必须保留共同存储。
                    var references = effects.Where(e => e.ByReference).ToArray();
                    foreach (var effect in references)
                        if (references.Any(other => other.Argument != effect.Argument && other.Space == effect.Space
                            && other.Offset < effect.Offset + effect.Size && effect.Offset < other.Offset + other.Size))
                            Escape(effect.Space, effect.Offset, "调用的 ref 实参重叠");
                    foreach (var effect in effects)
                    {
                        if (effect.Size > 0)
                        {
                            Add(effect.Space, effect.Offset, effect.Size);
                            if (effect.Space == LocalSpace.Frame && (effect.Access & MemoryAccess.Read) != 0 && effect.Argument >= 0)
                                frameReads.Add((currentBlock!, currentIndex, effect.Offset, effect.Size));
                        }
                        else Escape(effect.Space, effect.Offset, "调用访问范围未知");
                    }
                    var covered = effects.Select(e => e.Argument).ToHashSet();
                    // 隐藏 MethodInfo 的寄存器只传方法指针，里面残留的旧值不是实参。
                    if (shape.Signature?.MethodInfo is { } hidden && call.ArgumentIndex(hidden.Register) is >= 0 and var slot) covered.Add(slot);
                    // 签名已知时，输入只有签名占用的寄存器；其余寄存器里是调用前残留的值，被调方不读取，不是实参。
                    var live = shape.Signature?.InputPieces().Select(p => p.Piece.Register).ToHashSet();
                    var reason = shape is { Signature: null, IsRuntime: false } ? "未知调用的实参" : "调用实参";
                    for (var i = 0; i < call.Arguments.Length; i++)
                        if (!covered.Contains(i) && call.ObservesArgument(i, (register, _) => live is not null && !live.Contains(register)))
                            Walk(call.Arguments[i], reason);
                    if (call.DelegateReceiver is { } receiver) Walk(receiver, "委托接收者");
                    break;
                }
            default:
                foreach (var operand in ExprMap.Operands(statement)) Walk(operand, "语句操作数");
                break;
        }
    }

    /// <summary>表达式中的读取是访问；其余位置出现的局部地址是逃逸。</summary>
    private void Walk(Expr expression, string reason)
    {
        if (expression is Load load)
        {
            if (Resolve(load.Address) is var (space, offset))
            {
                var size = load.Width / 8;
                Add(space, offset, size);
                if (space == LocalSpace.Frame) frameReads.Add((currentBlock!, currentIndex, offset, size));
            }
            else Walk(load.Address, "地址运算");
            return;
        }
        if (expression is not Const && Resolve(expression) is var (local, at))
        {
            Escape(local, at, reason);
            return;
        }
        foreach (var child in ExprMap.Children(expression)) Walk(child, reason);
    }

    /// <summary>调用经指针实参与栈实参访问的局部内存。</summary>
    private List<Effect> Effects(Call call, CallShape? shape = null)
    {
        var effects = new List<Effect>();
        shape ??= shapes(call);
        foreach (var effect in callMemory.PointerArguments(call, shape))
            if (Resolve(call.Arguments[effect.Argument]) is var (space, offset))
                effects.Add(new(effect.Argument, effect.Value, effect.Size * 8, 0, space, offset, effect.Size, effect.Access, effect.ByReference));
        if (call.Op is not null && shape.IsRuntime || shape.Signature is not { } callee) return effects;
        if (call.StackPointer is { } sp && Resolve(sp) is (LocalSpace { Kind: LocalKind.Frame }, var spOffset))
        {
            foreach (var (argument, piece) in callee.StackInputs())
            {
                var (width, bit) = argument is { Transfer: Transfer.Value } value
                    ? (MethodEnvironment.ValueWidth(value), piece.Offset * 8) : (piece.Width, 0);
                effects.Add(new(-1, argument?.Index ?? MachineSignature.MethodInfoIndex, width, bit, LocalSpace.Frame,
                    spOffset + piece.Register.Index, piece.Width / 8, MemoryAccess.Read, StackInput: piece.Register));
            }
        }
        return effects;
    }

    /// <summary>
    /// 调用经 ref 改写单元时抛出，处理块读到的是被调方留下的内容。SSA 的版本只有调用前后两个完整状态，表达不了这个中间状态；
    /// 这样的单元在机器和 IL 里都是同一块存储，留在内存里由可寻址局部承接。
    /// 试构建的剪枝 SSA 给出哪些落地块 φ 有表达不了的来源；部分写入在 SSA 里读取整个单元，它的活跃性偏宽，处理块是否读到旧内容按字节判断。
    /// </summary>
    private MemoryLayout KeepThrowObservedCells(MemoryLayout layout, ICallModel calls, Storage stackPointer)
    {
        var writers = new HashSet<(ulong Block, Storage Cell)>();
        foreach (var block in function.Blocks.Where(b => b.Handler is not null))
            foreach (var call in block.Statements.OfType<Call>())
                foreach (var effect in Effects(call).Where(e => e.Size > 0 && (e.Access & MemoryAccess.Write) != 0
                    && e.ByReference))
                    foreach (var cell in layout.Cells.Where(c => c.Promoted && c.Space == effect.Space && c.Start < effect.Offset + effect.Size && effect.Offset < c.End))
                        writers.Add((block.Start, cell.Storage));
        if (writers.Count == 0) return layout;
        var live = LiveBytes(writers.Select(w => layout.Cells[w.Cell.Index]).Distinct().ToArray());
        var probe = function.Copy();
        var trial = new MemoryPromotion(probe, signature, shapes, abi);
        trial.Partition();
        trial.Rewrite(layout);
        SsaBuilder.Build(probe, Dominators.Compute(probe), s => s.Bank == Bank.Local, calls, stackPointer);
        var observed = new HashSet<int>();
        foreach (var landing in probe.Blocks.Where(b => b.IsLandingPad))
            foreach (var phi in landing.Statements.OfType<Phi>().Where(p => p.Target.Storage.Bank == Bank.Local))
                for (var i = 0; i < phi.Sources.Length; i++)
                    if (phi.Sources[i].Version < 0 && writers.Contains((landing.Predecessors[i].Start, phi.Target.Storage))
                        && live[landing.Start].Any(b => b.Cell == phi.Target.Storage.Index))
                        observed.Add(phi.Target.Storage.Index);
        return observed.Count == 0 ? layout
            : new MemoryLayout(layout.Cells.Select(c => observed.Contains(c.Id) ? c with { Escape = "异常路径观察 ref 调用写入的内容" } : c).ToList());
    }

    /// <summary>
    /// 各块入口按字节活跃的单元内容（后向数据流）：读取和调用的读效果产生活跃，写入只杀死写到的字节。
    /// 调用可能抛出，处理块的活跃集在每个调用处并入，调用之前的写入不会遮住调用抛出时的处理块。
    /// </summary>
    private Dictionary<ulong, HashSet<(int Cell, long Byte)>> LiveBytes(IReadOnlyList<Cell> tracked)
    {
        var entry = function.Blocks.ToDictionary(b => b.Start, _ => new HashSet<(int Cell, long Byte)>());
        void Mark(HashSet<(int Cell, long Byte)> live, LocalSpace space, long offset, int size, bool read)
        {
            foreach (var cell in tracked.Where(c => c.Space == space && c.Start < offset + size && offset < c.End))
                for (var at = Math.Max(cell.Start, offset); at < Math.Min(cell.End, offset + size); at++)
                    if (read) live.Add((cell.Id, at)); else live.Remove((cell.Id, at));
        }
        void Reads(HashSet<(int Cell, long Byte)> live, IEnumerable<Expr> operands)
        {
            foreach (var load in operands.SelectMany(ExprMap.Walk).OfType<Load>())
                if (Resolve(load.Address) is var (space, offset)) Mark(live, space, offset, load.Width / 8, true);
        }
        void Returned(HashSet<(int Cell, long Byte)> live)
        {
            foreach (var cell in tracked.Where(c => c.Space == LocalSpace.Result)) Mark(live, cell.Space, cell.Start, cell.Size, true);
        }
        var resultBuffer = signature.Return is { Transfer: Transfer.ResultBuffer };
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var block in Enumerable.Reverse(function.Blocks))
            {
                var live = new HashSet<(int Cell, long Byte)>();
                foreach (var successor in block.Successors) live.UnionWith(entry[successor.Start]);
                foreach (var statement in Enumerable.Reverse(block.Statements))
                    switch (statement)
                    {
                        case Store store:
                            if (Resolve(store.Target) is var (space, offset)) Mark(live, space, offset, store.Value.Width / 8, false);
                            Reads(live, ExprMap.Operands(store));
                            break;
                        case Return when resultBuffer:
                            Returned(live);
                            break;
                        case Call call:
                            if (resultBuffer && call.Kind is CallKind.Tail or CallKind.TailIndirect) Returned(live);
                            var effects = Effects(call).Where(e => e.Size > 0).ToArray();
                            foreach (var effect in effects.Where(e => (e.Access & MemoryAccess.Write) != 0)) Mark(live, effect.Space, effect.Offset, effect.Size, false);
                            if (block.Handler is { } handler) live.UnionWith(entry[handler.Start]);
                            foreach (var effect in effects.Where(e => (e.Access & MemoryAccess.Read) != 0)) Mark(live, effect.Space, effect.Offset, effect.Size, true);
                            Reads(live, ExprMap.Operands(call));
                            break;
                        default:
                            Reads(live, ExprMap.Operands(statement));
                            break;
                    }
                // 活跃集只增不减，大小不变即不动点。
                if (live.Count != entry[block.Start].Count)
                {
                    entry[block.Start] = live;
                    changed = true;
                }
            }
        }
        return entry;
    }

    // ---- 改写 ----

    private void Rewrite(MemoryLayout layout)
    {
        Cell? Promoted(LocalSpace space, long offset, int size) => layout.Find(space, offset, size) is { Promoted: true } cell ? cell : null;
        Expr Loads(Expr expression) => ExprMap.Map(expression, e =>
        {
            if (e is not Load load || Resolve(load.Address) is not var (space, offset) || Promoted(space, offset, load.Width / 8) is not { } cell) return null;
            var whole = new Read(cell.Storage, cell.Size * 8);
            return offset == cell.Start && load.Width == cell.Size * 8 ? whole : new Extract(whole, (int)(offset - cell.Start) * 8, load.Width);
        });
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                if (statement is Store store && Resolve(store.Target) is var (space, offset) && Promoted(space, offset, store.Value.Width / 8) is { } cell)
                {
                    var value = Loads(store.Value);
                    var whole = new Read(cell.Storage, cell.Size * 8);
                    Expr content = offset == cell.Start && value.Width == cell.Size * 8 ? value : new Insert(whole, value, (int)(offset - cell.Start) * 8);
                    block.Statements[i] = new Assign(store.Address, cell.Storage, content);
                    continue;
                }
                var mapped = ExprMap.MapOperands(statement, Loads);
                if (statement is Call original && mapped is Call call)
                {
                    mapped = WithEffects(call, Effects(original), layout);
                    // 间接返回取自调用方的结果缓冲区，尾调用本身的返回类型可以是 void。
                    // 先保留调用对单元的写入，再显式读取这些单元作为本方法的返回值。
                    if (call.Kind is CallKind.Tail or CallKind.TailIndirect && signature.Return is { Transfer: Transfer.ResultBuffer })
                    {
                        mapped = ((Call)mapped) with { Kind = call.Kind == CallKind.Tail ? CallKind.Direct : CallKind.Indirect };
                        block.Statements.Insert(i + 1, new Return(call.Address));
                    }
                }
                if (mapped is Return ret && signature.Return is { Transfer: Transfer.ResultBuffer, Size: > 0 })
                    mapped = ret with
                    {
                        Pieces = layout.Cells.Where(c => c.Space == LocalSpace.Result).OrderBy(c => c.Start)
                            .Select(c => new ReturnPiece((int)c.Start, new Read(c.Storage, c.Size * 8))).ToArray(),
                    };
                block.Statements[i] = mapped;
            }
    }

    private Call WithEffects(Call call, List<Effect> effects, MemoryLayout layout)
    {
        var arguments = call.Arguments.ToList();
        var sources = call.Sources.ToList();
        var results = call.Results.ToList();
        var defines = call.Defines.Length == call.Results.Length ? call.Defines.ToList() : Enumerable.Repeat<Variable>(null!, call.Results.Length).ToList();
        var memory = new List<CellAccess>();
        foreach (var effect in effects)
        {
            if (effect.Size <= 0) continue;
            foreach (var cell in layout.Cells.Where(c => c.Promoted && c.Space == effect.Space && c.Start < effect.Offset + effect.Size && effect.Offset < c.End))
            {
                var from = Math.Max(cell.Start, effect.Offset);
                var to = Math.Min(cell.End, effect.Offset + effect.Size);
                var access = new CellAccess(cell.Storage, effect.Value, effect.ValueWidth, effect.ValueBit + (int)(from - effect.Offset) * 8,
                    (int)(from - cell.Start) * 8, (int)(to - from) * 8, false) { StackInput = effect.StackInput };
                if (effect.StackInput is not null && effect.Value == MachineSignature.MethodInfoIndex
                    && methodInfoWrites?.TryGetValue((call.Site, effect.ValueBit), out var store) == true)
                    access = access with { SourceStore = store };
                var whole = from == cell.Start && to == cell.End;
                if ((effect.Access & MemoryAccess.Read) != 0 || !whole)
                {
                    if (!sources.Contains(cell.Storage)) { sources.Add(cell.Storage); arguments.Add(new Read(cell.Storage, cell.Size * 8)); }
                    if ((effect.Access & MemoryAccess.Read) != 0) memory.Add(access);
                }
                if ((effect.Access & MemoryAccess.Write) != 0)
                {
                    if (!results.Contains(cell.Storage)) { results.Add(cell.Storage); defines.Add(null!); }
                    memory.Add(access with { Write = true });
                }
            }
        }
        if (memory.Count == 0) return call;
        return call with { Arguments = arguments.ToArray(), Sources = sources.ToArray(), Results = results.ToArray(), Defines = defines.ToArray(), Memory = memory.ToArray() };
    }
}

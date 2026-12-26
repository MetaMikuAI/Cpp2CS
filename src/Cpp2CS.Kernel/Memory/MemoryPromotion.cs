using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;

namespace Cpp2CS.Recovery.Memory;

/// <summary>局部内存的一个单元：重叠访问的并集。Escape 不为 null 时地址流向了无法确定访问范围的用途，单元不提升。</summary>
public sealed record Cell(int Id, LocalSpace Space, long Start, int Size, string? Escape)
{
    public bool Promoted => Escape is null;
    /// <summary>只写过一次，写的是不传实参的寄存器的入口值：寄存器保存区的一格（或补齐栈的一次压栈），不是局部变量，也不会是缓冲区的一部分。</summary>
    public bool Saves { get; init; }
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
/// 局部内存的提升：收集栈帧、结果缓冲区和实参副本上的全部访问——直接读写、按机器签名经指针实参的调用效果——
/// 把重叠的访问区间合并为单元。经栈传递的实参已是调用的操作数，按普通读取处理。地址流向其他用途（存入内存、进入 φ、未知调用、动态下标）的单元保留为内存；
/// 其余单元的读写改为单元的部分读写，调用按效果读取或写出单元，然后对单元构建 SSA。
/// 栈槽复用时完整写入开始新的版本；溢出读回经 SSA 得到原值。
/// </summary>
internal sealed class MemoryPromotion
{
    private sealed record Access(LocalSpace Space, long Offset, int Size, string? Escape);

    /// <summary>地址可能指向的一处局部内存。Above、Below 表示还加了变量下标或在回路里移动：从 Offset 起向上、向下到所在空间的尽头都可能被访问。</summary>
    private readonly record struct Place(LocalSpace Space, long Offset, bool Above, bool Below)
    {
        public bool Open => Above || Below;
    }

    /// <summary>调用经指针的一次效果：Argument 为指针在 Arguments 中的位置。</summary>
    private sealed record Effect(int Argument, int Value, int ValueWidth, int ValueBit, LocalSpace Space, long Offset, int Size, MemoryAccess Access);

    private readonly MachineFunction function;
    private readonly MachineSignature signature;
    private readonly Func<Call, CallShape> shapes;
    private readonly IManagedAbi abi;
    private readonly Dictionary<Variable, Expr> definitions = [];
    private readonly Dictionary<Variable, Expr> callResults = [];
    private readonly Dictionary<Storage, LocalSpace> pointers = [];
    /// <summary>实参副本的指针经栈传入的槽，与读到指针入口值的那些读取。</summary>
    private readonly Dictionary<long, LocalSpace> stackPointers = [];
    private readonly Dictionary<Load, LocalSpace> incoming = new(ReferenceEqualityComparer.Instance);
    private readonly List<Access> accesses = [];
    private readonly List<(Place Place, long? End, int Size, string Reason)> openAccesses = [];
    private Machine.Storage.FrameModel? frame;
    private readonly Dictionary<Variable, Phi> phis = [];
    private Machine.Storage.IndexSign signs = null!;
    /// <summary>可能持有局部地址的变量；展开地址时只沿着它们走。</summary>
    private readonly HashSet<Variable> pointing = [];

    private MemoryPromotion(MachineFunction function, MachineSignature signature, Func<Call, CallShape> shapes, IManagedAbi abi)
    {
        this.function = function;
        this.signature = signature;
        this.shapes = shapes;
        this.abi = abi;
        foreach (var value in signature.Arguments.Where(a => a.Transfer == Transfer.Copy && a.Pieces[0].Register.Bank is Bank.Gpr or Bank.Stack))
            pointers[value.Pieces[0].Register] = LocalSpace.Copy(value.Index);
        if (signature.Return is { Transfer: Transfer.ResultBuffer } result && result.Pieces[0].Register.Bank == Bank.Gpr)
            pointers[result.Pieces[0].Register] = LocalSpace.Result;
        // 实参副本的指针经栈槽传入：槽里的 64 位值就是副本地址，直到函数改写这个槽（编译器会拿用完的实参槽存别的局部）。
        var incomingBase = abi.Convention.IncomingStackArgumentOffset(abi.DataLayout);
        foreach (var value in signature.Arguments.Where(a => a.Transfer == Transfer.Copy && a.Pieces[0].Register.Bank == Bank.Stack))
            stackPointers[incomingBase + (long)value.Pieces[0].Register.Index] = LocalSpace.Copy(value.Index);
    }

    public static RecoveryResult<MemoryLayout> Run(MachineFunction function, MachineSignature signature, Func<Call, CallShape> shapes,
        IManagedAbi abi, ICallModel calls, Storage stackPointer)
    {
        var promotion = new MemoryPromotion(function, signature, shapes, abi);
        CallInputs.Complete(function, shapes, abi);
        if (promotion.DropResidualAddresses()) Propagate.Run(function, Dominators.Compute(function));
        if (promotion.ForwardPassedAddresses(calls, stackPointer) is { } unforwarded) return RecoveryDiagnostics.Fail(function.Entry, $"内存 单元 SSA：{unforwarded}", rule: "Memory");
        var effects = new CallMemoryEffects(shapes, abi, settled: true);
        if (Machine.Storage.FrameForwarding.Run(function, effects, abi.Convention.PrivateHomeRange(abi.DataLayout), lifetimes: true)) Propagate.Run(function, Dominators.Compute(function));
        // 转发之后栈深成为 SSA 值，活动异常栈的栈顶就求得出；留着带下标的读取，它够得着的局部都提升不了。
        for (var round = 0; round < 3 && Idioms.ExceptionStackValues.TopValues(function, effects, MethodDecompiler.FreshTemporaries(function)); round++) Propagate.Run(function, Dominators.Compute(function));
        if (Idioms.PathConstantElements.Run(function, effects, MethodDecompiler.FreshTemporaries(function))) Propagate.Run(function, Dominators.Compute(function));
        promotion.SeparateClears();
        var layout = promotion.Partition();
        if (layout.Cells.Count == 0) return layout;
        if (signature.Return is { Transfer: Transfer.ResultBuffer, Size: > 0 } && layout.Cells.Any(c => c.Space == LocalSpace.Result && !c.Promoted))
            return RecoveryDiagnostics.Fail(function.Entry, "内存 结果缓冲区的地址逃逸：" + string.Join("；", layout.Cells
                .Where(c => c.Space == LocalSpace.Result && !c.Promoted).Select(c => $"+{c.Start:x} {c.Escape}")), rule: "Memory");
        layout = promotion.KeepThrowObservedCells(layout, calls, stackPointer);
        promotion.Rewrite(layout);
        var dominators = Dominators.Compute(function);
        SsaBuilder.Build(function, dominators, s => s.Bank == Bank.Local, calls, stackPointer);
        if (SsaCheck.Verify(function, dominators) is [var error, ..])
            return RecoveryDiagnostics.Fail(function.Entry, $"内存 单元 SSA：{error}", rule: "Memory");
        Propagate.Run(function, dominators);
        return layout;
    }

    /// <summary>
    /// 签名已知的调用只读签名占用的位，其余寄存器和高位里是先前留下的值。留在那里的局部地址没有交给谁：换成未定义值，只留读到的低位。
    /// 地址往往经合流到达调用，途中的 φ 与保存随后没有人用，也就不算流出。几个方法共用的入口是同一段机器码：已经选定其中一个时，它的签名以外的位机器码不会读，选得对不对都一样；
    /// 还没有选定时，任何一个候选读的都算读，有候选的签名不明就不动。
    /// </summary>
    private bool DropResidualAddresses()
    {
        CollectDefinitions();
        var holding = new HashSet<Variable>();
        bool Holds(Expr value) => Points(value) || value is Use use && holding.Contains(use.Variable) || value is not Load && ExprMap.Children(value).Any(Holds);
        while (definitions.Count(d => !holding.Contains(d.Key) && Holds(d.Value) && holding.Add(d.Key))
            + phis.Count(p => !holding.Contains(p.Key) && p.Value.Sources.Any(holding.Contains) && holding.Add(p.Key)) > 0) { }
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Sources.Length: > 0 } call) continue;
                var shape = shapes(call);
                MachineSignature?[] signatures = shape is { Signature: null, IsFolded: true } ? [.. shape.CandidateForms.Select(f => f.Signature)] : [shape.Signature];
                if (signatures.Length == 0 || signatures.Any(s => s is null)) continue;
                var inputs = signatures.SelectMany(s => s!.Inputs).Select(p => p.Piece).ToLookup(p => p.Register, p => p.Width);
                var arguments = call.Arguments.ToArray();
                var first = arguments.Length - call.Sources.Length;
                for (var k = first; k < arguments.Length; k++)
                {
                    if (!Holds(arguments[k])) continue;
                    var (source, width) = (call.Sources[k - first], arguments[k].Width);
                    var read = inputs[source].DefaultIfEmpty(0).Max();
                    if (read < width) arguments[k] = read == 0 ? new Unknown($"{source} 不是实参", width, UnknownKind.Clobbered)
                        : Fold.Convert(ConvKind.ZeroExtend, Fold.Extract(arguments[k], 0, read), width);
                }
                if (arguments.SequenceEqual(call.Arguments, ReferenceEqualityComparer.Instance)) continue;
                block.Statements[i] = call with { Arguments = arguments };
                changed = true;
            }
        frame = null;
        return changed;
    }

    /// <summary>
    /// 动态分配之后 SP 落在新分到的那一段里，栈上的实参也就写在那里。局部的地址经这样的槽传给调用时并没有存进别处：槽是私有的，
    /// 先把它变成 SSA 值，调用的操作数里就是那个地址，之后按这次调用的访问范围算，不当作逃逸。帧模型只看固定帧，这一步在它之前。
    /// </summary>
    /// <returns>SSA 不成立时的说明。</returns>
    private string? ForwardPassedAddresses(ICallModel calls, Storage stackPointer)
    {
        if (!function.Blocks.SelectMany(b => b.Statements).Any(s => s is Define { Value: StackAllocation })) return null;
        // 槽里的地址又可能存在另一个槽里，一层层来。
        for (var round = 0; round < 4; round++)
        {
            var layout = Partition();
            var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
            var touched = statements.OfType<Call>().SelectMany(Effects).ToArray();
            Cell? Slot(Expr address) => Resolve(address) is var (space, offset) && space.Kind == LocalKind.Dynamic ? layout.Find(space, offset, 1) : null;
            var stores = statements.OfType<Store>().Where(s => Slot(s.Target) is not null).ToLookup(s => Slot(s.Target)!);
            var loads = statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>().Where(l => Slot(l.Address) is not null).ToLookup(l => Slot(l.Address)!);
            var slots = layout.Cells.Where(c => c is { Promoted: true, Size: 8 } && stores[c].Any(s => Resolve(s.Value) is not null)
                && stores[c].All(s => s.Value.Width == 64) && loads[c].All(l => l.Width == 64)
                && !touched.Any(e => e.Space == c.Space && e.Offset < c.End && c.Start < e.Offset + e.Size)).ToArray();
            if (slots.Length == 0) return null;
            var fresh = MethodDecompiler.FreshTemporaries(function);
            var values = slots.ToDictionary(c => c, _ => fresh().Storage);
            Storage? Value(Expr address) => Slot(address) is { } cell && values.TryGetValue(cell, out var storage) ? storage : null;
            foreach (var block in function.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                {
                    var statement = ExprMap.MapOperands(block.Statements[i], operand => ExprMap.Map(operand, e => e is Load load && Value(load.Address) is { } held ? new Read(held, 64) : null));
                    block.Statements[i] = statement is Store store && Value(store.Target) is { } slot ? new Assign(store.Address, slot, store.Value) : statement;
                }
            var dominators = Dominators.Compute(function);
            var kept = values.Values.ToHashSet();
            SsaBuilder.Build(function, dominators, kept.Contains, calls, stackPointer);
            if (SsaCheck.Verify(function, dominators) is [var error, ..]) return error;
            Propagate.Run(function, dominators);
        }
        return null;
    }

    /// <summary>
    /// 编译器把相邻几个局部的初值合成一次较宽的常量写入。其余的访问各自只落在一个局部里、其中有局部的地址交了出去时，按局部的边界拆回几次写入：
    /// 不拆的话它们成了一个单元，交出去的几个地址指着它的不同位置，没有一个类型说得通。
    /// </summary>
    private void SeparateClears()
    {
        accesses.Clear();
        openAccesses.Clear();
        frame = null;
        CollectDefinitions();
        var clears = new List<(Block Block, Store Store, LocalSpace Space, long Offset)>();
        foreach (var block in function.Blocks)
            foreach (var store in block.Statements.OfType<Store>())
                if (store.Value is Const { Width: > 8 } && Resolve(store.Target) is var (space, offset)) clears.Add((block, store, space, offset));
        if (clears.Count == 0) return;
        var stores = clears.Select(c => (Stmt)c.Store).ToHashSet<Stmt>(ReferenceEqualityComparer.Instance);
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements))
            if (!stores.Contains(statement)) Collect(statement);
        foreach (var (block, store, space, offset) in clears)
        {
            var size = store.Value.Width / 8;
            if (openAccesses.Any(o => o.Place.Space == space)) continue;
            var others = accesses.Where(a => a.Space == space && a.Offset < offset + size && offset < a.Offset + Math.Max(1, a.Size)).ToArray();
            if (!others.Any(a => a.Escape is not null)) continue;
            // 局部的边界：别的访问从这里开始，又没有哪个访问跨过它。
            var cuts = others.Select(a => a.Offset).Where(at => at > offset && !others.Any(a => a.Offset < at && at < a.Offset + Math.Max(1, a.Size))).Distinct().Order().ToArray();
            if (cuts.Length == 0) continue;
            var pieces = new List<Stmt>();
            for (var (at, next) = (offset, 0); at < offset + size;)
            {
                while (next < cuts.Length && cuts[next] <= at) next++;
                var width = 16;
                while (at + width > (next < cuts.Length ? cuts[next] : offset + size) || (at & (width - 1)) != 0) width /= 2;
                var bit = (int)(at - offset) * 8;
                pieces.Add(new Store(store.Address, at == offset ? store.Target : new Binary(BinOp.Add, store.Target, Expr.C((ulong)(at - offset), 64), 64),
                    new Const(bit < 64 ? ((Const)store.Value).Value >> bit & Expr.Mask(Math.Min(64, width * 8)) : 0, width * 8)));
                at += width;
            }
            var place = block.Statements.FindIndex(s => ReferenceEquals(s, store));
            block.Statements.RemoveAt(place);
            block.Statements.InsertRange(place, pieces);
        }
    }

    // ---- 地址 ----

    /// <summary>局部地址：帧地址、副本或结果缓冲区指针的入口值，加常量；私有栈传递的值参数映射到对应的参数副本空间。</summary>
    private (LocalSpace Space, long Offset)? Resolve(Expr expression, int depth = 0)
    {
        if (ResolveRaw(expression, depth) is not var (space, offset)) return null;
        return space == LocalSpace.Frame ? MethodEnvironment.ResolveFrame(signature, abi, offset) : (space, offset);
    }

    private (LocalSpace Space, long Offset)? ResolveRaw(Expr expression, int depth = 0)
    {
        if (depth > 16) return null;
        return expression switch
        {
            FrameAddress f => (LocalSpace.Frame, f.Offset),
            StackAllocation a => (LocalSpace.Dynamic(a.Site, a.Element), 0),
            Entry { Storage: var s } when pointers.TryGetValue(s, out var space) => (space, 0),
            Load load when incoming.TryGetValue(load, out var space) => (space, 0),
            Use { Variable: { Version: 0 } v } when pointers.TryGetValue(v.Storage, out var space) => (space, 0),
            Use { Variable: var v, Width: 64 } when definitions.TryGetValue(v, out var value) => ResolveRaw(value, depth + 1),
            Use { Variable: var v, Width: 64 } when callResults.TryGetValue(v, out var value) => ResolveRaw(value, depth + 1),
            Binary { Op: BinOp.Add, Right: Const c } b when ResolveRaw(b.Left, depth + 1) is var (space, offset) => (space, offset + unchecked((long)c.Value)),
            Binary { Op: BinOp.Sub, Right: Const c } b when ResolveRaw(b.Left, depth + 1) is var (space, offset) => (space, offset - unchecked((long)c.Value)),
            _ => null,
        };
    }

    // ---- 收集 ----

    private void CollectDefinitions()
    {
        definitions.Clear();
        callResults.Clear();
        phis.Clear();
        incoming.Clear();
        foreach (var block in function.Blocks)
            foreach (var statement in block.Statements)
            {
                if (statement is Define define) definitions[define.Target] = define.Value;
                else if (statement is Call call && abi.Convention.ResultBufferReturnedInIntegerResult
                    && abi.Convention.IntegerResults.Length > 0
                    && shapes(call).Signature?.Return is { Transfer: Transfer.ResultBuffer } retBuffer
                    && retBuffer.Pieces.Length > 0
                    && Array.IndexOf(call.Results, abi.Convention.IntegerResults[0]) is >= 0 and var resIdx
                    && resIdx < call.Defines.Length
                    && call.ArgumentIndex(retBuffer.Pieces[0].Register) is >= 0 and var argIdx)
                    callResults[call.Defines[resIdx]] = call.Arguments[argIdx];
                if (statement is Phi phi) phis[phi.Target] = phi;
            }
        signs = new(definitions, phis);
        if (stackPointers.Count > 0)
            foreach (var block in function.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                    foreach (var load in ExprMap.Operands(block.Statements[i]).SelectMany(ExprMap.Walk).OfType<Load>())
                        if (load.Width == 64 && ResolveRaw(load.Address) is var (space, slot) && space == LocalSpace.Frame && stackPointers.TryGetValue(slot, out var copy)
                            && (frame ??= new(function, new CallMemoryEffects(shapes, abi, settled: true))).Reach(block, i, slot, 8) is { Stores.Count: 0, FromEntry: true, Clobber: null, Exhausted: false })
                            incoming[load] = copy;

        pointing.Clear();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (variable, value) in definitions)
                if (!pointing.Contains(variable) && Points(value)) changed |= pointing.Add(variable);
            foreach (var (variable, value) in callResults)
                if (!pointing.Contains(variable) && Points(value)) changed |= pointing.Add(variable);
            foreach (var phi in phis.Values)
                if (!pointing.Contains(phi.Target) && phi.Sources.Any(v => v is not null && Points(new Use(v, v.Width)))) changed |= pointing.Add(phi.Target);
        }
    }

    private MemoryLayout Partition()
    {
        accesses.Clear();
        openAccesses.Clear();
        frame = null;
        CollectDefinitions();
        foreach (var block in function.Blocks)
            foreach (var statement in block.Statements)
                Collect(statement);
        foreach (var (place, end, size, reason) in openAccesses.ToArray())
        {
            var (from, to) = (place.Below ? Lowest(place) : place.Offset, place.Above ? end ?? Highest(place) : place.Offset + size);
            accesses.Add(new(place.Space, from, checked((int)(Math.Max(to, place.Offset + size) - from)), reason));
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
        return new MemoryLayout([.. cells.Select(c => c with { Saves = c.Promoted && Saves(c) })]);
    }

    private bool Saves(Cell cell)
    {
        var stores = function.Blocks.SelectMany(b => b.Statements).OfType<Store>()
            .Where(s => Resolve(s.Target) is var (space, offset) && space == cell.Space && offset < cell.End && cell.Start < offset + s.Value.Width / 8).ToArray();
        return stores is [{ Value: var saved }] && saved is Use { Variable: { Version: 0 } entry }
            && entry.Storage.Bank is Bank.Gpr or Bank.Vec && entry.Storage != signature.MethodInfo?.Register
            && !signature.Arguments.Append(signature.Return).OfType<MachineValue>().Any(v => v.Pieces.Any(p => p.Register == entry.Storage));
    }

    /// <summary>空间所代表对象的字节数；范围不由访问决定的空间（实参副本、私有栈传值参数、结果缓冲区）才有。</summary>
    private int ObjectSize(LocalSpace space) => space.Kind == LocalKind.Argument
        ? signature.Arguments.FirstOrDefault(a => a.Index == space.Argument
            && (a.Transfer == Transfer.Copy || abi.Convention.IncomingStackParametersPrivate && MethodEnvironment.IsPrivateStackValueParameter(a, abi)))?.Size ?? 0
        : space == LocalSpace.Result ? signature.Return?.Size ?? 0 : 0;

    /// <summary>从 place 向上最远能访问到哪里：对象的末尾；帧上不知道对象有多大，到入口 SP 为止，入口 SP 以上到传入的实参区为止。</summary>
    private long Highest(Place place)
    {
        if (ObjectSize(place.Space) is > 0 and var size) return size;
        if (place.Space == LocalSpace.Frame)
            return place.Offset < 0 ? 0 : abi.Convention.IncomingStackArgumentOffset(abi.DataLayout) + Math.Max(abi.Convention.ShadowSpaceSize, signature.StackSize);
        return accesses.Where(a => a.Space == place.Space).Select(a => a.Offset + Math.Max(1, a.Size)).Append(place.Offset + 1).Max();
    }

    /// <summary>从 place 向下最远能访问到哪里：对象的开头；帧上到最低的一处访问为止。</summary>
    private long Lowest(Place place) => ObjectSize(place.Space) > 0 ? 0
        : accesses.Where(a => a.Space == place.Space).Select(a => a.Offset).Concat(openAccesses.Where(o => o.Place.Space == place.Space).Select(o => o.Place.Offset)).Min();

    private static Cell Make(int id, LocalSpace space, long start, long end, string? escape) =>
        new(id, space, start, checked((int)(end - start)), escape ?? (end - start > 4096 ? "单元超过 4096 字节" : null));

    private void Add(LocalSpace space, long offset, int size) => accesses.Add(new(space, offset, size, null));
    private void Escape(LocalSpace space, long offset, string reason) => accesses.Add(new(space, offset, 1, reason));

    /// <summary>经合流、选择或下标得到的地址被访问 size 字节：它可能指向的每一处都登记同样大小，单元不提升。size 不为正时范围未知。</summary>
    private void Reach(Expr address, int size, string reason, Func<Machine.Storage.FrameModel, long, long?>? bound = null)
    {
        foreach (var place in Places(address))
        {
            if (!place.Open && size > 0)
            {
                accesses.Add(new(place.Space, place.Offset, size, reason));
                continue;
            }
            var (open, end) = (place, (long?)null);
            if (place is { Open: true, Space.Kind: LocalKind.Frame })
            {
                frame ??= new(function, new CallMemoryEffects(shapes, abi, settled: true));
                // 数组后面紧跟着自己的计数时，下标取自那个计数槽，数组止于它。读与写各有各的判据，由帧模型给出。
                end = bound?.Invoke(frame, place.Offset);
                // 计数不会是负数：从计数为 0 的地方算起。
                if (place.Below && frame.IndexStart(address) is { } start) open = place with { Offset = Math.Min(start, place.Offset), Below = false };
            }
            // 范围未知的访问总是向上延伸，下标是减去的也一样。
            openAccesses.Add((size > 0 ? open : open with { Above = true }, end, Math.Max(1, size), reason));
        }
    }

    private void Collect(Stmt statement)
    {
        switch (statement)
        {
            case Define define:
                // 算出地址不是访问；它的每一处使用都会展开到来源。地址从栈槽取来时，取的那一下是访问。
                foreach (var load in ExprMap.Walk(define.Value).OfType<Load>().Where(incoming.ContainsKey)) Walk(load, "参与运算");
                if (Resolve(define.Value) is null)
                    if (Points(define.Value)) WalkIndices(define.Value, "参与运算");
                    else Walk(define.Value, "参与运算");
                break;
            case Phi phi:
                foreach (var source in phi.Sources)
                    if (source is not null && Resolve(new Use(source, 64)) is var (space, offset)) Escape(space, offset, "进入 φ");
                break;
            case Store store:
                if (Resolve(store.Target) is var (targetSpace, targetOffset)) Add(targetSpace, targetOffset, store.Value.Width / 8);
                else
                {
                    Reach(store.Target, store.Value.Width / 8, "经合流或下标的地址写入", (model, root) => model.IndexEnd(store.Target, root));
                    WalkIndices(store.Target, "地址运算");
                }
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
                    var effects = Effects(call);
                    // 同一次调用可观察 ref 实参之间的别名；重叠区间必须保留共同存储。
                    var references = effects.Where(e => shapes(call).Signature?.Arguments.Any(a => a.Index == e.Value && a.Transfer == Transfer.Reference) == true).ToArray();
                    foreach (var effect in references)
                        if (references.Any(other => other.Argument != effect.Argument && other.Space == effect.Space
                            && other.Offset < effect.Offset + effect.Size && effect.Offset < other.Offset + other.Size))
                            Escape(effect.Space, effect.Offset, "调用的 ref 实参重叠");
                    foreach (var effect in effects)
                        if (effect.Size <= 0) Escape(effect.Space, effect.Offset, "调用访问范围未知");
                        else accesses.Add(new(effect.Space, effect.Offset, effect.Size,
                            references.Contains(effect) && CallMemoryEffects.CarriesOut(shapes(call).Signature!, effect.Value) ? "调用可能把 ref 实参带出去" : null));
                    var covered = effects.Select(e => e.Argument).ToHashSet();
                    // 隐藏 MethodInfo 只是方法指针，位置上残留的旧值不是实参；它在栈上而位置不定时，被取走的可能是帧上任何一处的写入。
                    if (shapes(call).Signature?.MethodInfo is { } hidden && call.ArgumentIndex(hidden.Register) is >= 0 and var slot
                        && (call.Arguments[slot] is not Load { Address: var place } || Resolve(place) is not null)) covered.Add(slot);
                    // 指针实参经合流或下标得到时，它可能指向的每一处都被访问同样大小。
                    foreach (var (argument, size) in PointerArguments(call))
                        if (Resolve(call.Arguments[argument]) is null) Reach(call.Arguments[argument], size, "经合流或下标的地址传给调用");
                    for (var i = 0; i < call.Arguments.Length; i++)
                        if (!covered.Contains(i)) Walk(call.Arguments[i], shapes(call) is { Signature: null, IsRuntime: false } ? "未知调用的实参" : "调用实参");
                    if (call.DelegateReceiver is { } receiver) Walk(receiver, "委托接收者");
                    // 目标没有定下、SP 又算不出固定位置：从它可能指向的任何地方往上都可能是实参。
                    if (new CallMemoryEffects(shapes, abi).TakesStack(call) && Resolve(call.StackPointer!) is null) Reach(call.StackPointer!, 0, "目标未定的调用的栈实参");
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
            if (Resolve(load.Address) is var (space, offset)) Add(space, offset, load.Width / 8);
            else
            {
                Reach(load.Address, load.Width / 8, "经合流或下标的地址读取", (model, root) => model.ReadEnd(load, root));
                WalkIndices(load.Address, "地址运算");
            }
            return;
        }
        if (expression is not Const && Resolve(expression) is var (local, at))
        {
            Escape(local, at, reason);
            return;
        }
        if (Points(expression))
        {
            Reach(expression, 1, reason);
            WalkIndices(expression, reason);
            return;
        }
        foreach (var child in ExprMap.Children(expression)) Walk(child, reason);
    }

    /// <summary>地址算式里不是地址的部分（下标、选择的条件）各自检查；最内层的地址只是算式的一部分，没有被访问。</summary>
    private void WalkIndices(Expr address, string reason)
    {
        switch (address)
        {
            case Use or FrameAddress or StackAllocation or Entry:
                break;
            case Binary { Op: BinOp.Add or BinOp.Sub } sum when Points(sum):
                WalkIndices(sum.Left, reason);
                WalkIndices(sum.Right, reason);
                break;
            case Select select when Points(select):
                Walk(select.Condition, reason);
                WalkIndices(select.True, reason);
                WalkIndices(select.False, reason);
                break;
            default:
                Walk(address, reason);
                break;
        }
    }

    /// <summary>表达式的值可能是局部地址。两个地址之差不是地址。</summary>
    private bool Points(Expr expression) => expression switch
    {
        Use { Width: 64 } use when pointing.Contains(use.Variable) => true,
        Binary { Op: BinOp.Add } sum => Points(sum.Left) || Points(sum.Right),
        Binary { Op: BinOp.Sub } difference => Points(difference.Left) && !Points(difference.Right),
        Select { Width: 64 } select => Points(select.True) || Points(select.False),
        Const => false,
        _ => ResolveRaw(expression) is not null,
    };

    /// <summary>地址可能指向的各处局部内存：经定义、合流与选择追到每个来源，常量位移随之累加，变量下标与回路里的移动使那一侧没有边界；下标说不清正负时两侧都没有。</summary>
    private IReadOnlyCollection<Place> Places(Expr address)
    {
        var places = new HashSet<Place>();
        var visited = new Dictionary<(Variable Variable, bool Above, bool Below), long>();
        Visit(address, 0, false, false);
        return places;

        void Visit(Expr expression, long shift, bool above, bool below)
        {
            if (ResolveRaw(expression) is var (space, offset))
            {
                // 帧上的位置位移之后可能落进另一个空间（如实参回存区）。
                var (at, start) = space == LocalSpace.Frame ? MethodEnvironment.ResolveFrame(signature, abi, offset + shift) : (space, offset + shift);
                places.Add(new(at, start, above, below));
                return;
            }
            switch (expression)
            {
                case Binary { Op: BinOp.Add or BinOp.Sub, Right: Const c } moved:
                    Visit(moved.Left, shift + (moved.Op == BinOp.Add ? c.Signed : -c.Signed), above, below);
                    break;
                case Binary { Op: BinOp.Add, Left: Const c } moved:
                    Visit(moved.Right, shift + c.Signed, above, below);
                    break;
                case Binary { Op: BinOp.Add or BinOp.Sub } indexed when Points(indexed):
                    foreach (var (root, index) in new[] { (indexed.Left, indexed.Right), (indexed.Right, indexed.Left) })
                        if (Points(root)) Visit(root, shift, above || indexed.Op == BinOp.Add || !signs.NonNegative(index), below || indexed.Op == BinOp.Sub || !signs.NonNegative(index));
                    break;
                case Select select when Points(select):
                    Visit(select.True, shift, above, below);
                    Visit(select.False, shift, above, below);
                    break;
                case Use { Variable: var variable } when pointing.Contains(variable):
                    if (visited.TryGetValue((variable, above, below), out var first))
                    {
                        // 沿回路转了一圈又回到这里，位移变了：每转一圈都再移动一次。
                        if (first != shift && !(shift > first ? above : below)) Visit(expression, shift, above || shift > first, below || shift < first);
                        return;
                    }
                    visited.Add((variable, above, below), shift);
                    if (definitions.TryGetValue(variable, out var value) || callResults.TryGetValue(variable, out value)) Visit(value, shift, above, below);
                    else if (phis.TryGetValue(variable, out var phi))
                        foreach (var source in phi.Sources)
                            if (source is not null) Visit(new Use(source, source.Width), shift, above, below);
                    break;
            }
        }
    }

    /// <summary>调用经哪几个指针实参访问内存，各访问多少字节；范围未知时为 0。</summary>
    private IEnumerable<(int Argument, int Size)> PointerArguments(Call call)
    {
        var shape = shapes(call);
        if (call.Op is { } op && shape.IsRuntime)
            return (Runtime.RuntimeOps.Of(op.Kind)?.PointerEffects?.Invoke(call, abi) ?? []).Where(e => e.Argument < call.Arguments.Length).Select(e => (e.Argument, e.Size));
        return (shape.Signature?.Indirections ?? []).Select(v => (call.ArgumentIndex(v.Pieces[0].Register), v.Size)).Where(a => a.Item1 >= 0);
    }

    /// <summary>调用经指针实参访问的局部内存。</summary>
    private List<Effect> Effects(Call call)
    {
        var effects = new List<Effect>();
        if (call.Op is { } op && shapes(call).IsRuntime)
        {
            foreach (var effect in Runtime.RuntimeOps.Of(op.Kind)?.PointerEffects?.Invoke(call, abi) ?? [])
                if (effect.Argument < call.Arguments.Length && Resolve(call.Arguments[effect.Argument]) is var (space, offset))
                    effects.Add(new(effect.Argument, effect.Value, effect.Size * 8, 0, space, offset, effect.Size, effect.Access));
            return effects;
        }
        foreach (var value in shapes(call).Signature?.Indirections ?? [])
        {
            var position = call.ArgumentIndex(value.Pieces[0].Register);
            if (position < 0 || Resolve(call.Arguments[position]) is not var (space, offset)) continue;
            effects.Add(new(position, value.Index, value.Size * 8, 0, space, offset, value.Size, value.Access));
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
                    && shapes(call).Signature?.Arguments.Any(a => a.Index == e.Value && a.Transfer == Transfer.Reference) == true))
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
                statement = ExprMap.MapOperands(statement, Loads);
                if (statement is Call call)
                {
                    statement = WithEffects(call, Effects(call), layout);
                    // 间接返回取自调用方的结果缓冲区，尾调用本身的返回类型可以是 void。
                    // 先保留调用对单元的写入，再显式读取这些单元作为本方法的返回值。
                    if (call.Kind is CallKind.Tail or CallKind.TailIndirect && signature.Return is { Transfer: Transfer.ResultBuffer })
                    {
                        statement = ((Call)statement) with { Kind = call.Kind == CallKind.Tail ? CallKind.Direct : CallKind.Indirect };
                        block.Statements.Insert(i + 1, new Return(call.Address));
                    }
                }
                if (statement is Return ret && signature.Return is { Transfer: Transfer.ResultBuffer, Size: > 0 })
                    statement = ret with
                    {
                        Pieces = layout.Cells.Where(c => c.Space == LocalSpace.Result).OrderBy(c => c.Start)
                            .Select(c => new ReturnPiece((int)c.Start, new Read(c.Storage, c.Size * 8))).ToArray(),
                    };
                block.Statements[i] = statement;
            }
    }

    private static Call WithEffects(Call call, List<Effect> effects, MemoryLayout layout)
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
                    (int)(from - cell.Start) * 8, (int)(to - from) * 8, false);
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

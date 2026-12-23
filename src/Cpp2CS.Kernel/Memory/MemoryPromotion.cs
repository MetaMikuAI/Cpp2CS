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

    /// <summary>地址可能指向的一处局部内存。Above、Below 表示还加了变量下标或在回路里移动：从 Offset 起向上、向下到所在空间的尽头都可能被访问。</summary>
    private readonly record struct Place(LocalSpace Space, long Offset, bool Above, bool Below)
    {
        public bool Open => Above || Below;
    }

    /// <summary>调用经指针的一次效果：Argument 为指针在 Arguments 中的位置（栈实参为 -1）。</summary>
    private sealed record Effect(int Argument, int Value, int ValueWidth, int ValueBit, LocalSpace Space, long Offset, int Size, MemoryAccess Access);

    private readonly MachineFunction function;
    private readonly MachineSignature signature;
    private readonly Func<Call, CallShape> shapes;
    private readonly IManagedAbi abi;
    private readonly Dictionary<Variable, Expr> definitions = [];
    private readonly Dictionary<Variable, Expr> callResults = [];
    private readonly Dictionary<Storage, LocalSpace> pointers = [];
    private readonly Dictionary<long, LocalSpace> stackPointers = [];
    private readonly Dictionary<(Call, int ValueIndex), (LocalSpace Space, long Offset, int Size)> resolvedStackPointers = [];
    private readonly HashSet<Store> coveredPointerStores = new(ReferenceEqualityComparer.Instance);
    private readonly List<Access> accesses = [];
    private readonly List<(Place Place, long? End, int Size, string Reason)> openAccesses = [];
    private Machine.Storage.FrameModel? frame;
    private readonly Dictionary<Variable, Phi> phis = [];
    /// <summary>可能持有局部地址的变量；展开地址时只沿着它们走。</summary>
    private readonly HashSet<Variable> pointing = [];

    private MemoryPromotion(MachineFunction function, MachineSignature signature, Func<Call, CallShape> shapes, IManagedAbi abi)
    {
        this.function = function;
        this.signature = signature;
        this.shapes = shapes;
        this.abi = abi;
        foreach (var value in signature.Arguments.Where(a => a.Transfer == Transfer.Copy && a.Pieces[0].Register.Bank == Bank.Gpr))
            pointers[value.Pieces[0].Register] = LocalSpace.Copy(value.Index);
        if (signature.Return is { Transfer: Transfer.ResultBuffer } result && result.Pieces[0].Register.Bank == Bank.Gpr)
            pointers[result.Pieces[0].Register] = LocalSpace.Result;
        // 实参副本的指针经栈槽传入：槽里的 64 位值就是副本地址，只要函数不改写这个槽。
        var incomingBase = abi.Convention.IncomingStackArgumentOffset(abi.DataLayout);
        foreach (var value in signature.Arguments.Where(a => a.Transfer == Transfer.Copy && a.Pieces[0].Register.Bank == Bank.Stack))
        {
            var slot = incomingBase + (long)value.Pieces[0].Register.Index;
            if (!WritesFrame(slot, 8)) stackPointers[slot] = LocalSpace.Copy(value.Index);
        }
    }

    /// <summary>入口栈槽 [slot, slot+size) 是否被函数自己写入过。</summary>
    private bool WritesFrame(long slot, int size) => function.Blocks.SelectMany(b => b.Statements).OfType<Store>()
        .Any(s => s.Target is FrameAddress f && f.Offset < slot + size && slot < f.Offset + s.Value.Width / 8);

    public static RecoveryResult<MemoryLayout> Run(MachineFunction function, MachineSignature signature, Func<Call, CallShape> shapes,
        IManagedAbi abi, ICallModel calls, Storage stackPointer)
    {
        var promotion = new MemoryPromotion(function, signature, shapes, abi);
        promotion.TrimUnusedCallStacks();
        if (Machine.Storage.FrameForwarding.Run(function, new CallMemoryEffects(shapes, abi, settled: true), abi.Convention.PrivateHomeRange(abi.DataLayout))) Propagate.Run(function, Dominators.Compute(function));
        promotion.ResolveStackPointerArguments();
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

    /// <summary>完整签名只读取寄存器时，调用不依赖保存的 SP；移除记录后清理失去用途的地址计算。</summary>
    private void TrimUnusedCallStacks()
    {
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call { StackPointer: not null } call && shapes(call).Signature is { } callee
                    && callee.MethodInfo?.Register.Bank != Bank.Stack
                    && callee.Arguments.Concat(callee.Indirections).SelectMany(a => a.Pieces).All(p => p.Register.Bank != Bank.Stack))
                {
                    block.Statements[i] = call with { StackPointer = null };
                    changed = true;
                }
        if (changed) Propagate.RemoveDead(function);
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
            Load { Address: FrameAddress slot, Width: 64 } when stackPointers.TryGetValue(slot.Offset, out var space) => (space, 0),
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

    private bool PrivateSlot(long offset, int size) => offset <= -size
        || abi.Convention.PrivateHomeRange(abi.DataLayout) is var (start, end) && offset >= start && offset <= end - size;

    private void ResolveStackPointerArguments()
    {
        resolvedStackPointers.Clear();
        coveredPointerStores.Clear();
        CollectDefinitions();

        var frameModel = new FrameModel(function, new CallMemoryEffects(shapes, abi, settled: true));
        var hasUnknownCallStack = false;
        var observations = new List<(Block Block, int Index, long Start, long End)>();
        var callEffects = new CallMemoryEffects(shapes, abi, settled: true);

        foreach (var block in function.Blocks)
            for (var index = 0; index < block.Statements.Count; index++)
            {
                if (block.Statements[index] is Call call)
                {
                    // 寄存器传入的地址即使不逃逸，调用也能读到该位置上尚未覆盖的旧指针。
                    foreach (var range in frameModel.IndirectReads(call))
                        observations.Add((block, index, range.Start, range.End));
                    if (call.StackPointer is not { } sp || ResolveRaw(sp) is not (LocalSpace { Kind: LocalKind.Frame }, var spOff))
                    {
                        if (callEffects.StackRead(call) is null or > 0) hasUnknownCallStack = true;
                        continue;
                    }
                    if (shapes(call).Signature is { } callee)
                    {
                        var argBase = abi.Convention.CallStackArgumentOffset(abi.DataLayout, call.Kind is CallKind.Tail or CallKind.TailIndirect);
                        foreach (var value in callee.Arguments.Where(a => a.Transfer == Transfer.Value))
                            foreach (var piece in value.Pieces.Where(p => p.Register.Bank == Bank.Stack))
                                observations.Add((block, index, spOff + argBase + piece.Register.Index, spOff + argBase + piece.Register.Index + Math.Max(1, piece.Width / 8)));
                        if (callee.MethodInfo is { Register.Bank: Bank.Stack } info)
                            observations.Add((block, index, spOff + argBase + info.Register.Index, spOff + argBase + info.Register.Index + 8));
                    }
                    else
                    {
                        var read = callEffects.StackRead(call);
                        var argOff = spOff + callEffects.StackReadOffset(call);
                        if (read is null) observations.Add((block, index, argOff, long.MaxValue));
                        else if (read > 0) observations.Add((block, index, argOff, argOff + read.Value));
                    }
                }
            }

        var failedSlots = new HashSet<long>();
        var candidates = new List<(long SlotOffset, IReadOnlyList<Store> Stores)>();
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call call) continue;
                if (call.StackPointer is not { } sp || ResolveRaw(sp) is not (LocalSpace { Kind: LocalKind.Frame }, var spOff)) continue;
                if (shapes(call).Signature is not { } callee) continue;
                var argBase = abi.Convention.CallStackArgumentOffset(abi.DataLayout, call.Kind is CallKind.Tail or CallKind.TailIndirect);
                foreach (var value in callee.Indirections)
                {
                    if (value.Pointer is not { Register.Bank: Bank.Stack } pointer) continue;
                    var slotOffset = spOff + argBase + pointer.Register.Index;
                    var reach = frameModel.Reach(block, i, slotOffset, 8);
                    if (!reach.Complete || reach.Stores.Any(s => s.Value.Width != 64 || Resolve(s.Value) is null))
                    {
                        failedSlots.Add(slotOffset);
                        continue;
                    }
                    var targets = reach.Stores.Select(s => Resolve(s.Value)!.Value).Distinct().ToArray();
                    if (targets.Length != 1)
                    {
                        failedSlots.Add(slotOffset);
                        continue;
                    }
                    resolvedStackPointers[(call, value.Index)] = (targets[0].Space, targets[0].Offset, value.Size);
                    candidates.Add((slotOffset, reach.Stores));
                }
            }

        if (hasUnknownCallStack) return;
        foreach (var (slotOffset, stores) in candidates)
        {
            if (!PrivateSlot(slotOffset, 8) || failedSlots.Contains(slotOffset) || frameModel.Escaped(slotOffset, 8)) continue;
            if (frameModel.ReadsDirectly(slotOffset, 8)) continue;
            // 同一栈槽可先后传递指针和值。只排除能到达其他观察点的写入，部分覆盖或来源不明时保留逃逸。
            foreach (var store in stores)
            {
                if (ResolveRaw(store.Target) != (LocalSpace.Frame, slotOffset)) continue;
                if (observations.Any(r => r.Start < slotOffset + 8 && slotOffset < r.End
                    && MayObserve(r.Block, r.Index, Math.Max(r.Start, slotOffset), Math.Min(r.End, slotOffset + 8), store))) continue;
                coveredPointerStores.Add(store);
            }
        }

        CoverPrivateSpills(frameModel);

        // 只问观察点实际读到的字节：同一栈槽在别处只传一字节的值时，那里的写入也只有一字节，按整槽问会当成部分覆盖。
        bool MayObserve(Block block, int index, long start, long end, Store store)
        {
            var reach = frameModel.Reach(block, index, start, (int)(end - start));
            return reach.Exhausted || reach.Clobber is not null || reach.Stores.Contains(store) || reach.Stores.Any(s => ResolveRaw(s.Target) is null);
        }
    }

    /// <summary>转发后仍可能留下地址暂存，同槽在别的生存期有读取或调用效果。只忽略本次写入已无观察者的地址用途。</summary>
    private void CoverPrivateSpills(FrameModel model)
    {
        var size = abi.DataLayout.PointerSize;
        var effects = new CallMemoryEffects(shapes, abi);
        if (function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Any(c => c.StackPointer is not null && effects.StackRead(c) is null)) return;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Store store || store.Value.Width != size * 8 || coveredPointerStores.Contains(store)
                    || ResolveRaw(store.Target) is not ({ Kind: LocalKind.Frame }, var slot) || !PrivateSlot(slot, size)
                    || Resolve(store.Value) is not (var space, var offset)) continue;
                if (space.Kind == LocalKind.Frame && !PrivateSlot(offset, 1)
                    || space.Kind == LocalKind.Argument && !abi.Convention.ByValueCopyPrivate || space.Kind == LocalKind.Dynamic) continue;
                // 帧模型只记录寄存器实参的间接访问，另行排除经栈传指针可见的槽。
                if (resolvedStackPointers.Values.Any(r => r.Space == LocalSpace.Frame && r.Offset < slot + size
                    && (r.Size <= 0 || slot < r.Offset + r.Size))) continue;
                if (model.UnobservedAfter(block, i, slot, size, call =>
                    shapes(call).Signature?.Return is { Transfer: Transfer.ResultBuffer, Size: > 0, Pieces.Length: > 0 } result
                    && call.ArgumentIndex(result.Pieces[0].Register) is >= 0 and var arg
                    && ResolveRaw(call.Arguments[arg]) is ({ Kind: LocalKind.Frame }, var start)
                    && start <= slot && start + result.Size >= slot + size
                    && ResultDefines(result, (int)(slot - start), size)))
                    coveredPointerStores.Add(store);
            }
    }

    // ResultBuffer 的正常返回写入托管值。Size 还包含对齐填充，只有标量字段的字节能截断旧值的生存期。
    private bool ResultDefines(MachineValue result, int offset, int size)
    {
        if ((result.Access & MemoryAccess.Write) == 0 || abi.Size(result.Type) != result.Size) return false;
        bool Defined(TypeRef type, int at, int width)
        {
            if (at < 0 || at >= width) return false;
            var kind = abi.Kind(type);
            if (kind != ValueKind.Struct) return kind is ValueKind.Integer or ValueKind.Reference or ValueKind.Float or ValueKind.Double;
            if (type is not DefinitionRef definition || abi.Fields(definition) is not { } fields) return false;
            (TypeRef Type, int Offset, int Size)? owner = null;
            foreach (var field in fields)
            {
                var bytes = abi.Size(field.Type);
                if (bytes <= 0 || field.Offset < 0 || field.Offset > width - bytes) return false;
                if (at < field.Offset || at >= field.Offset + bytes) continue;
                if (owner is not null) return false;
                owner = (field.Type, field.Offset, bytes);
            }
            return owner is { } leaf && Defined(leaf.Type, at - leaf.Offset, leaf.Size);
        }
        for (var i = 0; i < size; i++)
            if (!Defined(result.Type, offset + i, result.Size)) return false;
        return true;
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
        return new MemoryLayout(cells);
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
            // 数组后面紧跟着自己的计数时，下标取自那个计数槽，数组止于它。读与写各有各的判据，由帧模型给出。
            var end = place is { Open: true, Space.Kind: LocalKind.Frame } ? bound?.Invoke(frame ??= new(function, new CallMemoryEffects(shapes, abi, settled: true)), place.Offset) : null;
            openAccesses.Add((place.Open ? place : place with { Above = true }, end, Math.Max(1, size), reason));
        }
    }

    private void Collect(Stmt statement)
    {
        switch (statement)
        {
            case Define define:
                // 算出地址不是访问；它的每一处使用都会展开到来源。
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
                if (!coveredPointerStores.Contains(store)) Walk(store.Value, "存入内存");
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
                        if (effect.Size > 0) Add(effect.Space, effect.Offset, effect.Size);
                        else Escape(effect.Space, effect.Offset, "调用访问范围未知");
                    var covered = effects.Select(e => e.Argument).ToHashSet();
                    // 隐藏 MethodInfo 的寄存器只传方法指针，里面残留的旧值不是实参。
                    if (shapes(call).Signature?.MethodInfo is { } hidden && call.ArgumentIndex(hidden.Register) is >= 0 and var slot) covered.Add(slot);
                    // 签名已知时，输入只有签名占用的寄存器；其余寄存器里是调用前残留的值，被调方不读取，不是实参。
                    var live = shapes(call).Signature is { } known ? InputRegisters(known) : null;
                    // 指针实参经合流或下标得到时，它可能指向的每一处都被访问同样大小。
                    foreach (var (argument, size) in PointerArguments(call))
                        if (Resolve(call.Arguments[argument]) is null) Reach(call.Arguments[argument], size, "经合流或下标的地址传给调用");
                    for (var i = 0; i < call.Arguments.Length; i++)
                        if (!covered.Contains(i) && (live is null || i >= call.Sources.Length || live.Contains(call.Sources[i]))) Walk(call.Arguments[i], shapes(call) is { Signature: null, IsRuntime: false } ? "未知调用的实参" : "调用实参");
                    if (call.DelegateReceiver is { } receiver) Walk(receiver, "委托接收者");
                    break;
                }
            default:
                foreach (var operand in ExprMap.Operands(statement)) Walk(operand, "语句操作数");
                break;
        }
    }

    /// <summary>机器签名读取的输入寄存器：实参、隐藏的 MethodInfo 与结果缓冲区指针。</summary>
    private static HashSet<Storage> InputRegisters(MachineSignature signature)
    {
        var registers = signature.Arguments.SelectMany(a => a.Pieces).Select(p => p.Register).ToHashSet();
        if (signature.MethodInfo is { } info) registers.Add(info.Register);
        if (signature.Return is { Transfer: Transfer.ResultBuffer } result) registers.Add(result.Pieces[0].Register);
        return registers;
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

    /// <summary>地址可能指向的各处局部内存：经定义、合流与选择追到每个来源，常量位移随之累加，变量下标与回路里的移动使那一侧没有边界。</summary>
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
                        if (Points(root)) Visit(root, shift, above || indexed.Op == BinOp.Add, below || indexed.Op == BinOp.Sub || Descends(index));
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

    /// <summary>下标会取负值：是某个值的相反数，或从负常量数起。看不出符号的下标按非负计，编译器把偏置并进了基址。</summary>
    private bool Descends(Expr index, int depth = 0) => depth <= 8 && index switch
    {
        Const c => c.Signed < 0,
        Binary { Op: BinOp.Sub, Left: Const } => true,
        Binary { Op: BinOp.Shl or BinOp.AShr, Right: Const } scaled => Descends(scaled.Left, depth + 1),
        Binary { Op: BinOp.Mul, Right: Const c } scaled => c.Signed < 0 || Descends(scaled.Left, depth + 1),
        Ir.Convert { Kind: ConvKind.SignExtend } extended => Descends(extended.Operand, depth + 1),
        Use use when definitions.TryGetValue(use.Variable, out var value) => Descends(value, depth + 1),
        Use use when phis.TryGetValue(use.Variable, out var phi) => phi.Sources.Any(v => v is not null
            && definitions.TryGetValue(v, out var start) && start is Const { Signed: < 0 }),
        _ => false,
    };

    /// <summary>调用经哪几个指针实参访问内存，各访问多少字节；范围未知时为 0。</summary>
    private IEnumerable<(int Argument, int Size)> PointerArguments(Call call)
    {
        var shape = shapes(call);
        if (call.Op is { } op && shape.IsRuntime)
            return (Runtime.RuntimeOps.Of(op.Kind)?.PointerEffects?.Invoke(call, abi) ?? []).Where(e => e.Argument < call.Arguments.Length).Select(e => (e.Argument, e.Size));
        return (shape.Signature?.Indirections ?? []).Select(v => (call.ArgumentIndex(v.Pieces[0].Register), v.Size)).Where(a => a.Item1 >= 0);
    }

    /// <summary>调用经指针实参与栈实参访问的局部内存。</summary>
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
        var shape = shapes(call);
        if (shape.Signature is not { } callee)
        {
            if (shape.HasMixedAbi && call.StackPointer is { } pendingSp && ResolveRaw(pendingSp) is (LocalSpace { Kind: LocalKind.Frame }, var pendingSpOffset))
            {
                var argBase = abi.Convention.CallStackArgumentOffset(abi.DataLayout, call.Kind is CallKind.Tail or CallKind.TailIndirect);
                foreach (var (_, candSig, _) in shape.CandidateForms)
                {
                    if (candSig is null) continue;
                    foreach (var (_, piece) in CallShapes.InputPieces(candSig))
                    {
                        if (piece.Register.Bank != Bank.Stack) continue;
                        var (slotSpace, slotOffset) = MethodEnvironment.ResolveFrame(signature, abi, pendingSpOffset + argBase + piece.Register.Index);
                        effects.Add(new(-1, 0, 0, 0, slotSpace, slotOffset, 0, MemoryAccess.Read));
                    }
                }
            }
            return effects;
        }
        foreach (var value in callee.Indirections)
        {
            var pointer = value.Pieces[0].Register;
            var position = call.ArgumentIndex(pointer);
            if (position < 0 || Resolve(call.Arguments[position]) is not var (space, offset)) continue;
            effects.Add(new(position, value.Index, value.Size * 8, 0, space, offset, value.Size, value.Access));
        }
        if (call.StackPointer is { } sp && ResolveRaw(sp) is (LocalSpace { Kind: LocalKind.Frame }, var spOffset))
        {
            var argBase = abi.Convention.CallStackArgumentOffset(abi.DataLayout, call.Kind is CallKind.Tail or CallKind.TailIndirect);
            foreach (var value in callee.Arguments.Where(a => a.Transfer == Transfer.Value))
                foreach (var piece in value.Pieces.Where(p => p.Register.Bank == Bank.Stack))
                {
                    var (slotSpace, slotOffset) = MethodEnvironment.ResolveFrame(signature, abi, spOffset + argBase + piece.Register.Index);
                    effects.Add(new(-1, value.Index, MethodEnvironment.ValueWidth(value), piece.Offset * 8, slotSpace,
                        slotOffset, piece.Width / 8, MemoryAccess.Read));
                }
            foreach (var value in callee.Indirections)
            {
                if (value.Pointer is not { Register: { Bank: Bank.Stack } pointer }) continue;
                var (slotSpace, slotOffset) = MethodEnvironment.ResolveFrame(signature, abi, spOffset + argBase + pointer.Index);
                effects.Add(new(-1, MachineSignature.StackPointerSlotValue(value.Index), 64, 0, slotSpace, slotOffset, 8, MemoryAccess.Read));
                if (resolvedStackPointers.TryGetValue((call, value.Index), out var resolved))
                    effects.Add(new(-1, value.Index, resolved.Size * 8, 0, resolved.Space, resolved.Offset, resolved.Size, value.Access));
            }
            // 栈上传递的隐藏 MethodInfo：共享泛型代码的调用由它指名确切实例。
            if (callee.MethodInfo is { Register.Bank: Bank.Stack } info)
            {
                var (slotSpace, slotOffset) = MethodEnvironment.ResolveFrame(signature, abi, spOffset + argBase + info.Register.Index);
                effects.Add(new(-1, MachineSignature.MethodInfoIndex, 64, 0, slotSpace, slotOffset, 8, MemoryAccess.Read));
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

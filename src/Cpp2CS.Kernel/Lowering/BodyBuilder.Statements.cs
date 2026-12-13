using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Lowering;
using Cpp2CS.Kernel.Models.Effects;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>机器语句的下降：读写、分支、跳转表、返回。</summary>
internal sealed partial class BodyBuilder
{
    private Terminator? Lower(Block block, int index, List<ManagedStatement> output)
    {
        var statement = block.Statements[index];
        var operands = values.Operands(statement);
        if (statement is Store && oracle.Decided(operands[0], block) is var decided && !ReferenceEquals(decided, operands[0]))
            operands = [decided, .. operands.Skip(1)];
        // 地址选择分发成条件读取时，只能快照整个选择，不能提前读取未选中的字段。
        if (statement is Define && operands is [OpSym { Op.Kind: OperatorKind.Select } selection]
            && Reads(statement).Any(uses.Materialized.Contains))
        {
            var selected = View(selection, oracle.TypeOf(selection), statement.Address);
            output.Add(new ManagedAssignment(statement.Address, Local(selection, selected.Type), selected));
            return null;
        }
        foreach (var read in Reads(statement).Concat(oracle.WholeReadsAt(statement)).Where(r => r.Order == MemoryOrder.None && uses.Materialized.Contains(r)))
        {
            // 相邻字段合并的读取逐字段落成局部，以该段的切片为键。
            if (oracle.Parts(read) is { } leaves)
            {
                foreach (var part in leaves)
                    output.Add(new ManagedAssignment(statement.Address, Local(values.Syms.Slice(read, part.Bit, part.Width), part.Leaf.Type), LocationValue(part.Leaf, statement.Address)));
                continue;
            }
            var value = Read(read, statement.Address);
            var assignment = new ManagedAssignment(statement.Address, Local(read, value.Type), value);
            output.Add(assignment);
            // 长度不可变；读取处已知非空，或正常路径上下一次访问会抛同样的空引用异常时，可以去掉无用的快照。
            var receiver = value is ArrayBoundValue && oracle.Locate(read.Address, read.Width) is { Base: { } array } ? array : oracle.Decompose(read.Address).Root;
            var length = value is ArrayLengthValue or ArrayBoundValue or StringLengthValue;
            if ((length || value is FieldValue { Accessor: null, Pending: null }) && (length && effects.KnownNonNull(block, index, receiver)
                || effects.Absorbed(block, index + 1, receiver, null))) omissibleReads.Add(assignment);
        }
        switch (statement)
        {
            case OrderedAccess access:
                LowerOrdered(access, operands, output);
                return null;
            case Define or Phi or Nop or Assign or CatchEntry:
                return null;
            case Rethrow rethrow:
                {
                    var enclosing = regions.FirstOrDefault(r => r.Handler.Contains(block));
                    if (enclosing is not { IsCatch: true, CatchEntry: { } entry })
                        return Fail(rethrow.Address, "异常 再抛语句不在捕获处理体内", terminal: true);
                    if (operands.Count > 0 && (SymTable.Resolve(operands[0]) is not CaughtExceptionSym caught || !ReferenceEquals(caught.Site, entry)))
                        return Fail(rethrow.Address, "异常 再抛对象不是当前捕获处理体的异常对象", terminal: true);
                    return new Statement(new ManagedRethrow(rethrow.Address));
                }
            case ContinueUnwind cu:
                return regions.FirstOrDefault(r => r.Handler.Contains(block)) is { IsCatch: false }
                    ? new Statement(new ManagedEndFault(cu.Address))
                    : Fail(cu.Address, "异常 继续展开语句不在清理处理体内", terminal: true);
            case Fence fence:
                if (fence.Kind == FenceKind.FullMemory && RuntimeOps.MemoryBarrier(types, fence.Address) is { } barrier)
                {
                    output.Add(barrier);
                    return null;
                }
                var reason = fence.Kind == FenceKind.FullMemory ? "屏障 无法解析 Thread.MemoryBarrier()"
                    : $"屏障 原生指令 {fence.Instruction} 的托管顺序语义未建模";
                return AddHole(output, Fail(fence.Address, reason, false, "recovery.MemoryOrder"));
            case Store store:
                {
                    // 写入组在第一个成员处写出整体值，其余成员不再单独写出。
                    if (oracle.StoreGroupOf(store) is { } group)
                    {
                        if (!ReferenceEquals(group.Members[0], store)) return null;
                        StoreTo(StoreLocation(group.Target, group.Value), group.Value, store.Address, output);
                        return null;
                    }
                    // 清零序列盖满的值类型字段：第一个触及它的写入整体写 default，其余写入里落在它里面的部分不再写。
                    var zeroed = ZeroPlan(store);
                    var own = zeroed.Count > 0 ? oracle.ZeroRun(store)!.First(m => ReferenceEquals(m.Store, store)) : default;
                    bool Planned(long from, long to, ulong address)
                    {
                        if (zeroed.FirstOrDefault(z => z.Start <= from && to <= z.End) is not { Place: not null } entry) return false;
                        if (ReferenceEquals(entry.Emitter, store) && emittedZeros.Add(entry.Place))
                            StoreTo(entry.Place, values.Syms.Zero((int)(entry.End - entry.Start) * 8), address, output);
                        return true;
                    }
                    var location = oracle.Locate(operands[0], store.Value.Width) ?? oracle.ViewLocate(operands[0], store.Value.Width, store);
                    if (location is not null && zeroed.Count > 0 && Planned(own.Start, own.End, store.Address)) return null;
                    if (location is not null) location = StoreLocation(location, operands[1]);
                    if (location is null && oracle.Split(operands[0], store.Value.Width) is { } leaves)
                    {
                        // 跨字段的写入按布局拆为逐字段写入（寄存器对、合并的清零等一次写入多个字段）；
                        // 只覆盖字段一部分的段写为读改写：f = (f & ~掩码) | (段 << 位移)，浮点字段在同宽整数的位型上改写。
                        var wholeEnd = 0;
                        foreach (var part in leaves)
                        {
                            if (part.Bit < wholeEnd) continue;
                            if (zeroed.Count > 0 && Planned(own.Start + part.Bit / 8, own.Start + (part.Bit + part.Width + 7) / 8, store.Address)) continue;
                            if (WholeStruct(part, store.Value.Width) is var (place, bit, size))
                            {
                                StoreTo(place, values.Syms.Slice(operands[1], bit, size), store.Address, output);
                                wholeEnd = bit + size;
                                continue;
                            }
                            var leaf = part.Leaf;
                            var slice = values.Syms.Slice(operands[1], part.Bit, part.Width);
                            var leafTarget = LocationValue(leaf, store.Address, store: true, storedValue: slice);
                            var width = Width(leaf.Type);
                            var mask = Expr.Mask(part.Width) << part.FieldBit;
                            ManagedValue Merged(ManagedValue current, ManagedValue bits, TypeRef type)
                            {
                                ManagedValue shifted = part.FieldBit == 0 ? bits : new BinaryValue(BinOp.Shl, bits, new ConstantValue((ulong)part.FieldBit, types.Int32, 32), type, width);
                                var kept = new BinaryValue(BinOp.And, current, new ConstantValue(~mask & Expr.Mask(width), type, width), type, width);
                                return new BinaryValue(BinOp.Or, kept, shifted, type, width);
                            }
                            var carrier = types.Kind(leaf.Type) is TypeKind.Float or TypeKind.Double ? types.Integer(width, signed: false) : leaf.Type;
                            ManagedValue leafValue;
                            if (part.FieldBit == 0 && part.Width == (ManagedTypes.IsReferenceType(leaf.Type) ? 64 : types.Size(leaf.Type) * 8))
                                leafValue = View(slice, leaf.Type, store.Address);
                            else if (types.Kind(leaf.Type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double && IntegerBits(slice, carrier, store.Address) is { } bits)
                            {
                                if (bits is ConstantValue constant && KnownConstant(output, leafTarget) is { } known)
                                {
                                    // 字段刚写过常量，中间没有别的写入：按位合并出新常量；值不变时这次写入不改变任何状态。
                                    var merged = known.Bits & ~mask | (constant.Bits & Expr.Mask(part.Width)) << part.FieldBit;
                                    if ((merged & Expr.Mask(width)) == (known.Bits & Expr.Mask(width))) continue;
                                    leafValue = known with { Bits = merged & Expr.Mask(width) };
                                }
                                else if (carrier == leaf.Type)
                                    leafValue = Merged(LocationValue(leaf, store.Address), bits, leaf.Type);
                                else
                                    leafValue = new ConversionValue(ConvKind.Bitcast,
                                        Merged(new ConversionValue(ConvKind.Bitcast, LocationValue(leaf, store.Address), carrier, width), bits, carrier), leaf.Type, width);
                            }
                            else
                                leafValue = Hole(store.Address, $"内存 字段 {leaf.Type} 的部分写入", leaf.Type);
                            output.Add(leafTarget is LocalValue leafLocal ? new ManagedAssignment(store.Address, leafLocal, leafValue) : new ManagedStore(store.Address, leafTarget, leafValue));
                        }
                        return null;
                    }
                    if (location is null)
                    {
                        var guard = GuardAccess(store.Address, operands[0], store.Value.Width, true);
                        var unknownLocation = guard?.Detail ?? $"内存 写入位置 {AccessLocation(operands[0], store.Value.Width)}";
                        return AddHole(output, Fail(store.Address, unknownLocation, false, "recovery.WriteLocation", guard?.Source));
                    }
                    StoreTo(location, operands[1], store.Address, output);
                    return null;
                }
            case Call call:
                return LowerCall(block, index, call, output);
            case Ir.Branch branch:
                return block.HasBranchSuccessors(branch)
                    ? new Branch(branch.Address, View(operands[0], types.Boolean, branch.Address))
                    : Fail(branch.Address, "控制 条件跳转的两臂与正常后继槽不匹配", terminal: true);
            case Ir.Jump jump:
                return block.NormalSuccessorCount == 1 && block.Successors[0].Start == jump.Target
                    ? new Jump(jump.Address) : Fail(jump.Address, "控制 跳转与正常后继槽不匹配", terminal: true);
            case Return ret:
                return new Statement(new ManagedReturn(ret.Address, ReturnValue(ret, operands)));
            case Trap trap:
                return Fail(trap.Address, $"控制 陷入 {trap.Kind}", terminal: true);
            case IndirectJump { Targets.Length: > 0 } jump when oracle.TableIndex(operands[0]) is { } tableIndex:
                return SwitchSides(block, jump.Targets) is { } sides
                    ? new Switch(jump.Address, View(tableIndex, types.Int32, jump.Address), sides)
                    : Fail(jump.Address, "控制 跳转表项无法定位到唯一的正常后继槽", terminal: true);
            case IndirectJump jump:
                return Fail(jump.Address, "控制 间接跳转的目标集合或下标未知", terminal: true);
            default:
                return AddHole(output, Fail(statement.Address, $"语句 {statement.GetType().Name}", terminal: false));
        }
    }

    // 整体写入可避开私有叶子，但命名路径及其所在结构体的所有位范围必须可核对。
    private (ValueProjection Leaf, int Width)? PrivateStructLeaf(DefinitionRef structure, IEnumerable<FieldRef> suffix)
    {
        if (types.BoundedProjections(structure, out var width) is not { } leaves
            || !leaves.Any(p => p.Path.Any(f => !fields.Accessible(f, f.DeclaringType)))) return null;
        var path = suffix.ToArray();
        return leaves.FirstOrDefault(p => p.Path.SequenceEqual(path, FieldRef.Representations)) is { } leaf ? (leaf, width) : null;
    }

    /// <summary>
    /// 段所在的值类型字段整个落在这次写入内、且含不可访问的叶子时，按整个字段写入（合并的清零跨过几个 Nullable 字段）：
    /// 两种写法写的是同一段字节，整体写入不需要访问私有叶子。取最外层整个落在写入内的值类型字段。
    /// </summary>
    private (Location Place, int Bit, int Width)? WholeStruct(AccessPart part, int width)
    {
        var path = part.Leaf.Path;
        for (var i = 1; i < path.Count; i++)
        {
            if (FieldType(path[i - 1], null) is not DefinitionRef structure || types.Kind(structure) != TypeKind.Struct) continue;
            if (PrivateStructLeaf(structure, path.Skip(i)) is not (var leaf, var size)) return null;
            var bit = part.Bit - part.FieldBit - leaf.Bit;
            if (!ValueProjection.Fits(bit, size, width)) continue;
            return (part.Leaf with { Path = path.Take(i).ToArray(), Type = structure }, bit, size);
        }
        return null;
    }

    /// <summary>
    /// 清零序列（<see cref="TypeOracle.ZeroRun"/>）盖满的值类型字段：取各写入拆出的叶子所在的最外层、含不可访问叶子的值类型字段，
    /// 序列的字节区间盖满它时整体写 default，写在序列中第一个触及它的写入处。序列都是零、之间没有读取，提前写零不改变结果，也不需要访问私有叶子。
    /// 区间相对序列的根，序列中各写入共用同一份计划。
    /// </summary>
    private List<(Location? Place, long Start, long End, Store? Emitter)> ZeroPlan(Store store)
    {
        if (zeroPlans.TryGetValue(store, out var known)) return known;
        var plan = new List<(Location? Place, long Start, long End, Store? Emitter)>();
        if (oracle.ZeroRun(store) is { Count: > 1 } run)
        {
            bool Covered(long start, long end)
            {
                var at = start;
                foreach (var (_, _, from, to) in run.OrderBy(m => m.Start))
                    if (from <= at && to > at) at = to;
                return at >= end;
            }
            foreach (var (member, address, offset, _) in run)
                foreach (var part in oracle.Split(address, values.Operands(member)[1].Width) ?? [])
                {
                    var path = part.Leaf.Path;
                    for (var i = 1; i < path.Count; i++)
                    {
                        if (FieldType(path[i - 1], null) is not DefinitionRef structure || types.Kind(structure) != TypeKind.Struct) continue;
                        if (PrivateStructLeaf(structure, path.Skip(i)) is not (var leaf, var size)) break;
                        var bit = part.Bit - part.FieldBit - leaf.Bit;
                        if (bit % 8 != 0) break;
                        var start = offset + bit / 8;
                        var end = start + size / 8;
                        if (plan.Any(z => z.Start == start && z.End == end)) break;
                        if (!Covered(start, end)) continue;
                        // 触及它的写入要么整个落在里面，要么按字段拆开写：否则那次写入按定位整体写出，跳不过这一段。
                        if (run.Any(m => m.Start < end && start < m.End && !(start <= m.Start && m.End <= end)
                            && (oracle.Locate(m.Address, (int)(m.End - m.Start) * 8) ?? oracle.ViewLocate(m.Address, (int)(m.End - m.Start) * 8, m.Store)) is not null)) break;
                        var emitter = run.First(m => m.Start < end && start < m.End).Store;
                        plan.Add((part.Leaf with { Path = path.Take(i).ToArray(), Type = structure }, start, end, emitter));
                        break;
                    }
                }
            // 计划之间不能相交：相交说明同一段字节有两种解释。
            if (plan.Any(a => plan.Any(b => !ReferenceEquals(a.Place, b.Place) && a.Start < b.End && b.Start < a.End))) plan.Clear();
            foreach (var (member, _, _, _) in run) zeroPlans[member] = plan;
        }
        zeroPlans[store] = plan;
        return plan;
    }

    /// <summary>
    /// 本块里 <paramref name="target"/> 最近一次写入的常量。其后只能是对其他字段的常量写入（合并的清零序列）：
    /// 中间写入的完整字段路径必须与目标及其接收者的读取互不重叠。
    /// </summary>
    private ConstantValue? KnownConstant(List<ManagedStatement> output, ManagedValue target)
    {
        if (target is not (FieldValue or StaticFieldValue)) return null;
        var reads = ManagedValues.Walk(target).Where(v => v is FieldValue or StaticFieldValue or ArrayElementValue or IndirectValue)
            .Select(v => MemoryFootprint.Of(v)).ToArray();
        for (var i = output.Count - 1; i >= 0; i--)
            switch (output[i])
            {
                case ManagedStore { Target: var written, Value: ConstantValue value } when written.Equals(target):
                    return value;
                case ManagedStore { Target: var written, Value: ConstantValue } when MemoryFootprint.Of(written) is { } changed
                    && reads.All(read => !MemoryFootprint.MayAlias(read, changed, types)):
                    continue;
                default:
                    return null;
            }
        return null;
    }

    private static Terminator? AddHole(List<ManagedStatement> output, Statement hole)
    {
        output.Add(hole.Value);
        return null;
    }

    private IReadOnlyList<ReadSym> Reads(Stmt statement) => values.ReadsAt(statement);

    /// <summary>
    /// 对位置的整体写入。值不能整体写出时（见 <see cref="Leafwise"/>）逐个字段写入对应的位段，
    /// 每个字段再按同一规则整体写入或继续分解，因而值类型字段可经其访问器整体写入。
    /// </summary>
    private void StoreTo(Location place, Sym bits, ulong address, List<ManagedStatement> output)
    {
        if (Leafwise(bits, place.Type) && oracle.FieldValues(bits, (DefinitionRef)place.Type) is { } fields)
        {
            foreach (var (projection, part) in fields)
                StoreTo(place with { Path = [.. place.Path, .. projection.Path], Type = projection.Type }, part, address, output);
            return;
        }
        var destination = LocationValue(place, address, store: true, storedValue: bits);
        var value = View(bits, place.Type, address);
        output.Add(destination is LocalValue local ? new ManagedAssignment(address, local, value) : new ManagedStore(address, destination, value));
    }

    /// <summary>表示链上的各层共享地址，写入的层级取值的定义类型；经过的值类型字段须可访问（写入目标以地址给出）。</summary>
    private Location StoreLocation(Location location, Sym value) =>
        oracle.TypeOf(value) is { } source && oracle.Inside(location.Type, source) is var (path, inner)
        && path.Take(types.Kind(inner) == TypeKind.Struct ? path.Count : path.Count - 1).All(f => fields.Accessible(f, f.DeclaringType))
        ? location with { Path = [.. location.Path, .. path], Type = inner } : location;

    private ManagedValue? ReturnValue(Return ret, IReadOnlyList<Sym> operands)
    {
        var type = oracle.ReturnType;
        if (ManagedTypes.IsVoid(type)) return null;
        // 不透明返回值存放在调用者的缓冲区，以局部承接。
        if (analysis.Signature.Return is { Transfer: Transfer.ResultBuffer, Size: < 0 })
            return analysis.Memory.Find(LocalSpace.Result, 0, 1) is { Promoted: false } ? CellLocal((LocalSym)values.Syms.Local(LocalSpace.Result, 0)) : Hole(ret.Address, "返回 不透明返回值未写入", type);
        if (ret.Pieces.Length == 0) return Hole(ret.Address, "返回 返回值缺失", type);
        var width = analysis.Signature.Return is { } r ? MethodEnvironment.ValueWidth(r) : Width(type);
        return View(values.ReturnContent(ret, operands, width), type, ret.Address);
    }
}

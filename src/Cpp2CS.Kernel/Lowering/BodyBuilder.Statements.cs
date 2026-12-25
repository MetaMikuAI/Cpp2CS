using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Lowering;

/// <summary>机器语句的下降：读写、分支、跳转表、返回。</summary>
internal sealed partial class BodyBuilder
{
    private Terminator? Lower(Block block, int index, List<ManagedStatement> output)
    {
        var statement = block.Statements[index];
        var operands = values.Operands(statement);
        if (statement is Store && oracle.Decided(operands[0], block) is var decided && !ReferenceEquals(decided, operands[0]))
            operands = [decided, .. operands.Skip(1)];
        var conditional = ConditionalReadGuards(statement);
        // 条件读取的快照：只在分支会执行的那一路求值；未被选中的一路给类型默认值。
        foreach (var read in Reads(statement).Where(r => materialized.Contains(r) && conditional.TryGetValue(r, out _)))
        {
            if (Kept(Read(read, statement.Address)) is not { } readValue) continue;
            ManagedValue? guard = null;
            foreach (var path in conditional[read])
            {
                ManagedValue? one = null;
                foreach (var (condition, negated) in path)
                {
                    ManagedValue value = View(condition, types.Boolean, statement.Address);
                    if (negated) value = new NegatedValue(value, types.Boolean);
                    one = one is null ? value : new BooleanValue(true, one, value, types.Boolean);
                }
                if (one is null) continue;
                guard = guard is null ? one : new BooleanValue(false, guard, one, types.Boolean);
            }
            if (guard is null) continue;
            ManagedValue fallback = types.Kind(readValue.Type) == TypeKind.Struct
                ? new ComposedValue(readValue.Type, [])
                : new ConstantValue(0, readValue.Type, Width(readValue.Type) > 0 ? Width(readValue.Type) : read.Width);
            output.Add(new ManagedAssignment(statement.Address, Local(read, readValue.Type),
                new ChoiceValue(guard, readValue, fallback, readValue.Type, Width(readValue.Type) > 0 ? Width(readValue.Type) : read.Width)));
        }
        foreach (var read in Reads(statement).Concat(oracle.WholeReadsAt(statement)).Where(r => materialized.Contains(r) && !conditional.ContainsKey(r)))
        {
            // 相邻字段合并的读取逐字段落成局部，以该段的切片为键。
            if (oracle.Parts(read) is { } leaves)
            {
                foreach (var part in leaves)
                    output.Add(new ManagedAssignment(statement.Address, Local(values.Syms.Slice(read, part.Bit, part.Width), part.Leaf.Type), LocationValue(part.Leaf, statement.Address)));
                continue;
            }
            if (Kept(Read(read, statement.Address)) is { } value)
            {
                var assignment = new ManagedAssignment(statement.Address, Local(read, value.Type), value);
                output.Add(assignment);
                // 只可能抛空引用，而且随后第一次访问同一对象时抛同样的异常：结果没人读就不用写。维长经 bounds 读取，判空的是所属数组。
                var receiver = value is ArrayBoundValue && oracle.Locate(read.Address, read.Width) is { Base: { } array } ? array : oracle.Decompose(read.Address).Root;
                if (value is ArrayLengthValue or ArrayBoundValue or StringLengthValue or FieldValue { Accessor: null, Pending: null }
                    && effects.Absorbed(block, index + 1, receiver, null)) omissibleReads.Add(assignment);
            }
        }
        if (shared.Count > 0) Share(statement, operands, block, index, output);
        switch (statement)
        {
            case Define or Phi or Nop or Assign:
                return null;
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
                    foreach (var (place, start, end, emitter) in zeroed)
                        if (ReferenceEquals(emitter, store)) StoreTo(place, values.Syms.Zero((int)(end - start) * 8), store.Address, output);
                    bool Planned(long from, long to) => zeroed.Any(z => z.Start <= from && to <= z.End);
                    var location = oracle.Locate(operands[0], store.Value.Width) ?? oracle.ViewLocate(operands[0], store.Value.Width, store);
                    if (location is not null && Planned(own.Start, own.End)) return null;
                    if (location is not null) location = StoreLocation(location, operands[1]);
                    if (location is null && oracle.Split(operands[0], store.Value.Width) is { } leaves)
                    {
                        // 跨字段的写入按布局拆为逐字段写入（寄存器对、合并的清零等一次写入多个字段）；
                        // 只覆盖字段一部分的段写为读改写：f = (f & ~掩码) | (段 << 位移)，浮点字段在同宽整数的位型上改写。
                        var wholeEnd = 0;
                        foreach (var part in leaves)
                        {
                            if (part.Bit < wholeEnd) continue;
                            if (Planned(own.Start + part.Bit / 8, own.Start + (part.Bit + part.Width + 7) / 8)) continue;
                            if (WholeStruct(part, store.Value.Width) is var (place, bit, size))
                            {
                                StoreTo(place, values.Syms.Slice(operands[1], bit, size), store.Address, output);
                                wholeEnd = bit + size;
                                continue;
                            }
                            var leaf = part.Leaf;
                            var leafTarget = LocationValue(leaf, store.Address, store: true);
                            var slice = values.Syms.Slice(operands[1], part.Bit, part.Width);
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
                    if (location is null) { var reason = $"内存 写入位置{oracle.Unlocated(operands[0], store.Value.Width)}{operands[0]}"; output.Add(new ManagedHole(store.Address, reason, false)); holes.Add(new(store.Address, reason)); return null; }
                    StoreTo(location, operands[1], store.Address, output);
                    return null;
                }
            case Call call:
                return LowerCall(block, index, call, operands, output);
            case Ir.Branch branch:
                return new Branch(branch.Address, View(operands[0], types.Boolean, branch.Address), branch.Target, branch.Fallthrough);
            case Ir.Jump jump:
                return new Jump(jump.Address, jump.Target);
            case Return ret:
                return new Statement(new ManagedReturn(ret.Address, ReturnValue(ret, operands)));
            case Trap trap:
                return Fail(trap.Address, $"控制 陷入 {trap.Kind}", terminal: true);
            case IndirectJump { Targets.Length: > 0 } jump when oracle.TableIndex(operands[0], jump.Table) is { } tableIndex:
                return new Switch(jump.Address, View(tableIndex, types.Int32, jump.Address), jump.Targets);
            case IndirectJump jump:
                return Fail(jump.Address, "控制 间接跳转的目标集合或下标未知", terminal: true);
            default:
                return Fail(statement.Address, $"语句 {statement.GetType().Name}", terminal: false) is Statement s ? AddHole(output, s) : null;
        }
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
            var inner = types.Projections(structure).ToArray();
            if (inner.Length == 0 || inner.Any(p => !p.Fits(types.StorageBits(structure)))) return null;
            var suffix = path.Skip(i).ToArray();
            if (inner.FirstOrDefault(p => p.Path.SequenceEqual(suffix)) is not { } leaf) return null;
            var bit = part.Bit - part.FieldBit - leaf.Bit;
            var size = types.Size(structure) * 8;
            if (size <= 0 || bit < 0 || bit + size > width) continue;
            if (!inner.Any(p => p.Path.Any(f => !fields.Accessible(f, f.DeclaringType)))) return null;
            return (part.Leaf with { Path = path.Take(i).ToArray(), Type = structure }, bit, size);
        }
        return null;
    }

    /// <summary>
    /// 清零序列（<see cref="TypeOracle.ZeroRun"/>）盖满的值类型字段：取各写入拆出的叶子所在的最外层、含不可访问叶子的值类型字段，
    /// 序列的字节区间盖满它时整体写 default，写在序列中第一个触及它的写入处。序列都是零、之间没有读取，提前写零不改变结果，也不需要访问私有叶子。
    /// 区间相对序列的根，序列中各写入共用同一份计划。
    /// </summary>
    private List<(Location Place, long Start, long End, Store Emitter)> ZeroPlan(Store store)
    {
        if (zeroPlans.TryGetValue(store, out var known)) return known;
        var plan = new List<(Location Place, long Start, long End, Store Emitter)>();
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
                        var inner = types.Projections(structure).ToArray();
                        var suffix = path.Skip(i).ToArray();
                        if (inner.Length == 0 || inner.FirstOrDefault(p => p.Path.SequenceEqual(suffix)) is not { } leaf) break;
                        if (!inner.Any(p => p.Path.Any(f => !fields.Accessible(f, f.DeclaringType)))) break;
                        // 这个字段自己就写不到时留给原来的写入：它按整个局部或外层的字段写。
                        if (!path.Take(i).All(f => fields.Accessible(f, f.DeclaringType))) break;
                        var bit = part.Bit - part.FieldBit - leaf.Bit;
                        if (bit % 8 != 0) break;
                        var start = offset + bit / 8;
                        var end = start + types.Size(structure);
                        if (plan.Any(z => z.Start == start && z.End == end)) break;
                        if (!Covered(start, end)) continue;
                        // 触及它的写入要么整个落在里面，要么按字段拆开写：否则那次写入按定位整体写出，跳不过这一段。
                        if (run.Any(m => m.Start < end && start < m.End && !(start <= m.Start && m.End <= end)
                            && (oracle.Locate(m.Address, (int)(m.End - m.Start) * 8) ?? oracle.ViewLocate(m.Address, (int)(m.End - m.Start) * 8, m.Store)) is not null)) break;
                        // 属于写入组的写入在组的第一个成员处整体写出，不经过这里，不能由它写；全都属于写入组时各组已经写齐。
                        if (run.FirstOrDefault(m => m.Start < end && start < m.End && oracle.StoreGroupOf(m.Store) is null).Store is not { } emitter) break;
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
    /// 字段不同就不会是同一位置；同一字段经别的接收者写入可能是别名，其余语句可能改写它，都不算已知。
    /// </summary>
    private static ConstantValue? KnownConstant(List<ManagedStatement> output, ManagedValue target)
    {
        var field = target switch { FieldValue f => f.Field, StaticFieldValue s => s.Field, _ => null };
        if (field is null) return null;
        for (var i = output.Count - 1; i >= 0; i--)
            switch (output[i])
            {
                case ManagedStore { Target: var written, Value: ConstantValue value } when written.Equals(target):
                    return value;
                case ManagedStore { Target: var written, Value: ConstantValue } when written switch { FieldValue f => f.Field, StaticFieldValue s => s.Field, _ => null } is { } other && !other.Equals(field):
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

    /// <summary>落成局部的读取：长度的局部是 int，按 64 位使用时再扩展。</summary>
    private static ManagedValue? Kept(ManagedValue? read) => read is ConversionValue { Kind: ConvKind.SignExtend, Operand: ArrayLengthValue or ArrayBoundValue } wide ? wide.Operand : read;

    private IReadOnlyList<ReadSym> Reads(Stmt statement) => values.ReadsAt(statement);

    /// <summary>
    /// 对位置的整体写入。值不能整体写出时（见 <see cref="Leafwise"/>）逐个字段写入对应的位段，
    /// 每个字段再按同一规则整体写入或继续分解，因而值类型字段可经其访问器整体写入。
    /// </summary>
    private void StoreTo(Location place, Sym bits, ulong address, List<ManagedStatement> output)
    {
        // 值类型构造函数写 this 的只读字段是合法的：按字段组成的值直接逐字段写回 this，不经过构造证明；
        // 整体读出的值仍整体写入。
        if (IsOwnStructCtorThis(place) && place.Type is DefinitionRef own && types.Kind(own) == TypeKind.Struct
            && oracle.Aggregate(bits, own) is { Whole: null, Snapshot: null } && oracle.WrittenFields(bits, own) is { } ownFields)
        {
            foreach (var (projection, part) in ownFields)
                StoreTo(place with { Path = [.. place.Path, .. projection.Path], Type = projection.Type }, part, address, output);
            return;
        }
        if (Leafwise(bits, place.Type!) && oracle.WrittenFields(bits, (DefinitionRef)place.Type!) is { } fields)
        {
            foreach (var (projection, part) in fields)
                StoreTo(place with { Path = [.. place.Path, .. projection.Path], Type = projection.Type }, part, address, output);
            return;
        }
        if (StoreThroughProperty(place, bits, address, output)) return;
        var destination = LocationValue(place, address, store: true);
        var value = View(bits, Stored(place.Path, place.Type, bits), address);
        output.Add(destination is LocalValue local ? new ManagedAssignment(address, local, value) : new ManagedStore(address, destination, value));
    }

    private bool IsOwnStructCtorThis(Location place)
    {
        var method = analysis.Method.Method;
        return method is { Name: ".ctor", IsStatic: false, Owner.IsValueType: true }
            && place is { Kind: LocationKind.Reference, Base: ArgSym { Index: -1 }, Path.Count: 0, Strided: false }
            && place.Type is DefinitionRef type && type.Definition == method.Owner && type.Arguments.Count == 0;
    }

    /// <summary>
    /// 写入经过不可访问的值类型字段，而该字段有证明过的 getter 和 setter 时，是 var t = o.P; t.f = v; o.P = t 内联后只留下的那次写入：
    /// 取值和写回都只访问这个字段，其余叶子写回原值，与只写一个叶子不可区分。
    /// </summary>
    private bool StoreThroughProperty(Location place, Sym bits, ulong address, List<ManagedStatement> output)
    {
        for (var i = 0; i + 1 < place.Path.Count; i++)
        {
            var type = FieldType(place.Path[i], null);
            if (types.Kind(type) != TypeKind.Struct) continue;
            var holder = place with { Path = place.Path.Take(i + 1).ToArray(), Type = type };
            if (LocationValue(holder, address) is not FieldValue { Pending: not null } read) continue;
            if (LocationValue(holder, address, store: true) is not FieldValue { Pending: not null } written
                || templates.Accessor(read.Field, type, false, read.Receiver.Type) is null
                || templates.Accessor(written.Field, type, true, written.Receiver.Type) is null) return false;
            var copy = NewLocal(type);
            output.Add(new ManagedAssignment(address, copy, read));
            var leaf = Nest(new AddressValue(copy), place.Path.Skip(i + 1).ToArray(), place.Type, true, address);
            output.Add(new ManagedStore(address, leaf, View(bits, place.Type, address)));
            output.Add(new ManagedStore(address, written, copy));
            return true;
        }
        return false;
    }

    /// <summary>表示链上的各层共享地址，写入的层级取值的定义类型；经过的值类型字段须可访问（写入目标以地址给出）。</summary>
    private Location StoreLocation(Location location, Sym value) =>
        oracle.TypeOf(value) is { } source && oracle.Inside(location.Type, source) is var (path, inner)
        && path.Take(types.Kind(inner) == TypeKind.Struct ? path.Count : path.Count - 1).All(f => fields.Accessible(f, f.DeclaringType))
        ? location with { Path = [.. location.Path, .. path], Type = inner } : location;

    /// <summary>
    /// 语句操作数中位于条件选择分支里的读取及其进入条件：每条路径记录（条件符号、是否取反）序列，只有选中的一支才执行，
    /// 不能提前无条件读出。条件表达式在写出读取时才求值，避免遍历无关的 φ 来源时提前访问尚未落成局部的调用结果。
    /// </summary>
    private Dictionary<ReadSym, List<List<(Sym Condition, bool Negated)>>> ConditionalReadGuards(Stmt statement)
    {
        var result = new Dictionary<ReadSym, List<List<(Sym Condition, bool Negated)>>>();
        var seen = new HashSet<(Sym, int)>();
        var active = new HashSet<Sym>();
        var nextPath = 0;
        foreach (var operand in values.Operands(statement)) Visit(operand, null, 0, 0);
        return result;

        void Visit(Sym symbol, List<(Sym Condition, bool Negated)>? path, int pathId, int depth)
        {
            if (depth > 64) return;
            symbol = SymTable.Resolve(symbol);
            // 符号图可含循环 φ：同一条展开路径上再次遇到同一项时停止；相同路径只展开一次。
            if (!active.Add(symbol) || !seen.Add((symbol, pathId))) return;
            try
            {
                switch (symbol)
                {
                    case ReadSym read:
                        if (path is null || !materialized.Contains(read)) break;
                        if (!result.TryGetValue(read, out var list)) result[read] = list = [];
                        list.Add([.. path]);
                        break;
                    case OpSym { Op.Kind: OperatorKind.Select } select when select.Args.Length >= 3:
                        Visit(select.Args[0], path, pathId, depth + 1);
                        var yes = path is null ? [(select.Args[0], false)] : new List<(Sym, bool)>(path) { (select.Args[0], false) };
                        var no = path is null ? [(select.Args[0], true)] : new List<(Sym, bool)>(path) { (select.Args[0], true) };
                        Visit(select.Args[1], yes, ++nextPath, depth + 1);
                        Visit(select.Args[2], no, ++nextPath, depth + 1);
                        break;
                    case OpSym operation:
                        foreach (var argument in operation.Args) Visit(argument, path, pathId, depth + 1);
                        break;
                    case SliceSym slice:
                        Visit(slice.Base, path, pathId, depth + 1);
                        break;
                    case ConcatSym concat:
                        foreach (var part in concat.Parts) Visit(part, path, pathId, depth + 1);
                        break;
                    case PhiSym phi:
                        foreach (var source in phi.Sources)
                            if (source is not null) Visit(source, path, pathId, depth + 1);
                        break;
                }
            }
            finally { active.Remove(symbol); }
        }
    }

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

using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

/// <summary>字段的已证明位来源；Projection 相对于待组成的整体。</summary>
public sealed record ProjectedSym(ValueProjection Projection, Sym Value)
{
    /// <summary>内层用完整值作底再改写字段。直接展平其改写会遗失快照中保留的字段。</summary>
    internal AggregatePlan? Update { get; init; }
}

/// <summary>结构体可取完整值、在读取快照上改写字段，或从零值组成各字段。</summary>
public sealed record AggregatePlan(Sym? Whole, IReadOnlyList<ProjectedSym> Fields)
{
    /// <summary>不为 null 时，值是这次整体读取（快照）改写 Fields 中的直接字段（<see cref="TypeOracle.UpdatedRead"/>）。</summary>
    public Sym? Snapshot { get; init; }

    internal bool HasUpdate => Snapshot is not null || Fields.Any(f => f.Update is not null);

    /// <summary>结构体 φ 之外，组成该值所需的实际输入。快照保留的部分只用整体来源。</summary>
    internal IEnumerable<(Sym Value, TypeRef Type)> Inputs(TypeRef type)
    {
        if (Whole is not null) { yield return (Whole, type); yield break; }
        if (Snapshot is not null) yield return (Snapshot, type);
        foreach (var field in Fields)
            if (field.Update is { } update)
                foreach (var input in update.Inputs(field.Projection.Type)) yield return input;
            else yield return (field.Value, field.Projection.Type);
    }
}

public sealed partial class TypeOracle
{
    /// <summary>没有自然结构体类型、按位解释的值；跨字段或非标准宽度的位片、相邻字段合并的读取没有自然类型，同样按位解释。</summary>
    public bool BitRepresentation(Sym value) => SymTable.Resolve(value) is ConcatSym or ConstSym
        || TypeOf(value) is null && (SymTable.Resolve(value) is SliceSym || SymTable.Resolve(value) is ReadSym merged && Parts(merged) is not null
            // 非标准宽度的运算结果不是 IL 标量（按位打包在寄存器里返回的小结构体），只能按位段取用。
            // 选择除外：两路整个值之间的选择（JoinedSelect）按期望的结构体类型选择两路，不拆成位段。
            || SymTable.Resolve(value) is OpSym { Width: not (1 or 8 or 16 or 32 or 64), Op.Kind: not OperatorKind.Select })
        || TypeOf(value) is { } scalar && types.Kind(scalar) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Pointer;

    /// <summary>
    /// 各段都是同一条件下的选择时，拼接就是按该条件在两路拼接之间选择（clang 把结构体值的条件选择拆到每一段上）；不成立时为 null。
    /// </summary>
    public Sym? JoinedSelect(ConcatSym bits)
    {
        Sym? condition = null;
        var (chosen, other) = (new List<Sym>(), new List<Sym>());
        foreach (var part in bits.Parts)
        {
            if (SymTable.Resolve(part) is not OpSym { Op.Kind: OperatorKind.Select, Args: [var test, var yes, var no] }
                || condition is not null && !ReferenceEquals(SymTable.Resolve(test), condition)) return null;
            condition = SymTable.Resolve(test);
            chosen.Add(yes);
            other.Add(no);
        }
        return condition is null ? null : values.Syms.Select(condition, values.Syms.Concat(chosen), values.Syms.Concat(other), bits.Width);
    }

    /// <summary>拼接可直接用哪个整体值表示。布局相同但类型无包含关系的结构体仍须按字段组成。</summary>
    public Sym? CompositeSource(ConcatSym bits, TypeRef? expected)
    {
        if (CompositeRead(bits) is { } whole && !(expected is not null && types.Kind(expected) == TypeKind.Struct &&
            TypeOf(whole) is { } read && !TypeRefs.Representations.Equals(read, expected) && Inside(read, expected) is null && Inside(expected, read) is null)) return whole;
        return OpenWholeRead(bits, expected) ?? (expected is not null && types.Kind(expected) == TypeKind.Struct ? JoinedSelect(bits) : null);
    }

    /// <summary>先证明整体读取，再按共享布局投影字段；只省略已知为零的位，不省略未知或未定义值。</summary>
    public AggregatePlan? Aggregate(Sym bits, DefinitionRef structure)
    {
        if (WholeRead(bits, structure) is { } whole) return new(whole, []);
        if (UpdatedRead(bits, structure) is var (snapshot, changed)) return new(null, changed) { Snapshot = snapshot };
        if (FieldValues(bits, structure) is not { } projected) return null;
        var fields = new List<ProjectedSym>();
        foreach (var (projection, part) in projected)
        {
            // 全部投影来自同一原始位串；可写整数视图已覆盖这个字段时，零位也由默认值保留。
            if (SymTable.Resolve(part) is ConstSym { Value: 0 } || WritableCover(projection.Path[0]) is not null) continue;
            // 一次宽读取的一段正好是内层结构体（q 寄存器复制跨过嵌套结构体）时，同样按叶子取。
            if (projection.Type is DefinitionRef nested && types.Kind(nested) == TypeKind.Struct && (BitRepresentation(part) || SymTable.Resolve(part) is SliceSym { Base: ReadSym }))
            {
                if (Aggregate(part, nested) is not { } inner) return null;
                if (inner.Whole is { } source) fields.Add(new(projection, source));
                else if (inner.Snapshot is not null) fields.Add(new(projection, part) { Update = inner });
                else
                    foreach (var field in inner.Fields)
                    {
                        var leaf = field.Projection.Within(projection);
                        if (!leaf.Fits(bits.Width)) return null;
                        fields.Add(field with { Projection = leaf });
                    }
            }
            else fields.Add(new(projection, part));
        }
        return new(null, fields);
    }

    /// <summary>
    /// clang 把结构体局部拆成叶子的 φ（SROA）后按叶子组成：字段都是同一块的 φ 或其片、其中有不可访问的字段时，下降还原成一个结构体 φ。
    /// 给出各字段对应的 φ 与片的低位；不成立时为 null。类型使用分析与下降共用这一判定。
    /// </summary>
    public IReadOnlyList<(ValueProjection Projection, PhiSym Phi, int Low)>? StructPhiLeaves(AggregatePlan plan)
    {
        if (plan.HasUpdate || plan.Fields.Count == 0 || !plan.Fields.Any(f => f.Projection.Path.Any(p => !ManagedAccess.Field(types, method, p, p.DeclaringType)))) return null;
        var leaves = new List<(ValueProjection, PhiSym, int)>();
        foreach (var field in plan.Fields)
            switch (SymTable.Resolve(field.Value))
            {
                case PhiSym phi: leaves.Add((field.Projection, phi, 0)); break;
                case SliceSym { Base: var root, Low: var low } when SymTable.Resolve(root) is PhiSym phi: leaves.Add((field.Projection, phi, low)); break;
                default: return null;
            }
        return leaves.All(l => l.Item2.Block == leaves[0].Item2.Block) ? leaves : null;
    }

    /// <summary>结构体 φ 在第 index 条入边上的整个值：各叶子 φ 在这条边上的来源按布局拼接，叶子之间的空位未定义。</summary>
    public Sym? StructPhiEdge(IReadOnlyList<(ValueProjection Projection, PhiSym Phi, int Low)> leaves, DefinitionRef structure, int index)
    {
        var total = types.StorageBits(structure);
        var parts = new List<Sym>();
        var at = 0;
        foreach (var (projection, phi, low) in leaves.OrderBy(l => l.Projection.Bit))
        {
            if (phi.Sources[index] is not { } source || projection.Bit < at || !projection.Fits(total)
                || !ValueProjection.Fits(low, projection.Width, source.Width)) return null;
            if (projection.Bit > at) parts.Add(values.Syms.Undef(projection.Bit - at));
            parts.Add(values.Syms.Slice(source, low, projection.Width));
            at = projection.Bit + projection.Width;
        }
        if (total <= 0 || at > total) return null;
        if (at < total) parts.Add(values.Syms.Undef(total - at));
        return values.Syms.Concat(parts);
    }

    /// <summary>
    /// 结构体 φ 在第 index 条入边上能整体取得的值：各叶子是同一个值在布局对应位置上的位段时就是这个值；
    /// 各叶子是对同一结构体位置的相邻读取时是对它的整体读取。都不成立时为 null，入边上的值只能按叶子组成。
    /// </summary>
    public Sym? StructPhiWhole(IReadOnlyList<(ValueProjection Projection, PhiSym Phi, int Low)> leaves, DefinitionRef structure, int index)
    {
        var total = types.StorageBits(structure);
        Sym? whole = null;
        foreach (var (projection, phi, low) in leaves)
        {
            if (phi.Sources[index] is not { } piece || !projection.Fits(total) || !ValueProjection.Fits(low, projection.Width, piece.Width)) return null;
            var part = SymTable.Resolve(values.Syms.Slice(piece, low, projection.Width));
            var (root, bit) = part switch
            {
                SliceSym slice => (SymTable.Resolve(slice.Base), slice.Low),
                { } entire when projection.Bit == 0 => (entire, 0),
                _ => (null, -1),
            };
            if (root is null || bit != projection.Bit || root.Width != total || whole is not null && !ReferenceEquals(whole, root)) { whole = null; break; }
            whole = root;
        }
        return whole ?? (StructPhiEdge(leaves, structure, index) is { } edge ? WholeRead(edge, structure) : null);
    }

    /// <summary>结构体 φ 的每条入边都能整体取得：值与写入都整体进行，不需要逐个访问叶子。</summary>
    public IReadOnlyList<(ValueProjection Projection, PhiSym Phi, int Low)>? WholeStructPhi(AggregatePlan plan, DefinitionRef structure) =>
        StructPhiLeaves(plan) is { } leaves && Enumerable.Range(0, leaves[0].Phi.Sources.Length).All(j => StructPhiWhole(leaves, structure, j) is not null) ? leaves : null;

    internal IReadOnlyList<ValueProjection>? WritableCover(FieldRef field)
    {
        bool CanWrite(FieldRef f) => ManagedAccess.CanWriteField(method, f) && ManagedAccess.Field(types, method, f, f.DeclaringType);
        return CanWrite(field) ? null : types.IntegerFieldCover(field, CanWrite);
    }

    /// <summary>直接字段的位来源，供值组成与逐字段写入共用。</summary>
    public IReadOnlyList<ProjectedSym>? FieldValues(Sym bits, DefinitionRef structure)
    {
        if (types.Kind(structure) != TypeKind.Struct || types.Layouts.Of(structure) is null) return null;
        var fields = types.Fields(structure).ToArray();
        return fields.Any(p => !p.Fits(bits.Width)) ? null
            : fields.Select(p => new ProjectedSym(p, values.Syms.Slice(bits, p.Bit, p.Width))).ToArray();
    }

    /// <summary>整体位写入可分解的非零叶子；整体读取、快照改写与各入边都能整体取得的结构体 φ 仍保留为整体复制。</summary>
    public IReadOnlyList<ValueProjection>? FieldStores(Sym bits, TypeRef type)
    {
        if (type is not DefinitionRef structure || types.Kind(type) != TypeKind.Struct || !BitRepresentation(bits)
            || types.StorageBits(type) is not (> 0 and var total) || total > bits.Width || Aggregate(bits, structure) is { } plan && (plan.Whole is not null || plan.HasUpdate || WholeStructPhi(plan, structure) is not null)) return null;
        var leaves = types.Projections(structure).ToArray();
        // 布局未知的叶子（共享泛型字段）没有位范围，整体不能按位分解。
        if (leaves.Any(p => !p.Fits(bits.Width))) return null;
        return leaves.Where(p => SymTable.Resolve(values.Syms.Slice(bits, p.Bit, p.Width)) is not ConstSym { Value: 0 }).ToArray();
    }
}

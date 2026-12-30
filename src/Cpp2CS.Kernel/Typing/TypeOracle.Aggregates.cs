using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

/// <summary>字段的已证明位来源；Projection 相对于待组成的整体。</summary>
public sealed record ProjectedSym(ValueProjection Projection, Sym Value);

/// <summary>结构体表示计划：优先使用完整读取，否则由非零字段组成，未列出的字段由 initobj 初始化。</summary>
public sealed record AggregatePlan(Sym? Whole, IReadOnlyList<ProjectedSym> Fields)
{
    /// <summary>不为 null 时，值是这次整体读取（快照）改写 Fields 中的直接字段（<see cref="TypeOracle.UpdatedRead"/>）。</summary>
    public Sym? Snapshot { get; init; }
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
            // 字段之间没有定义的填充、两路相同而已经化简掉选择的常量，两路都一样。
            if (SymTable.Resolve(part) is UndefSym or ConstSym)
            {
                chosen.Add(part);
                other.Add(part);
                continue;
            }
            var (whole, low) = SymTable.Resolve(part) is SliceSym slice ? (SymTable.Resolve(slice.Base), slice.Low) : (SymTable.Resolve(part), 0);
            if (whole is not OpSym { Op.Kind: OperatorKind.Select, Args: [var test, var yes, var no] }
                || condition is not null && !ReferenceEquals(SymTable.Resolve(test), condition)) return null;
            if (part.Width != whole.Width) (yes, no) = (values.Syms.Slice(yes, low, part.Width), values.Syms.Slice(no, low, part.Width));
            condition = SymTable.Resolve(test);
            chosen.Add(yes);
            other.Add(no);
        }
        return condition is null ? null : values.Syms.Select(condition, values.Syms.Concat(chosen), values.Syms.Concat(other), bits.Width);
    }

    /// <summary>先证明整体读取，再按共享布局投影字段；只省略已知为零的位，不省略未知或未定义值。</summary>
    public AggregatePlan? Aggregate(Sym bits, DefinitionRef structure)
    {
        if ((WholeRead(bits, structure) ?? WholeValue(bits, structure)) is { } whole) return new(whole, []);
        if (UpdatedRead(bits, structure) is var (snapshot, changed)) return new(null, changed) { Snapshot = snapshot };
        if (WrittenFields(bits, structure, fresh: true) is not { } projected) return null;
        var fields = new List<ProjectedSym>();
        foreach (var (projection, part) in projected)
        {
            if (SymTable.Resolve(part) is ConstSym { Value: 0 }) continue;
            // 一次宽读取的一段正好是内层结构体（q 寄存器复制跨过嵌套结构体）时，同样按叶子取。
            if (projection.Type is DefinitionRef nested && types.Kind(nested) == TypeKind.Struct && Decomposed(part))
            {
                if (Aggregate(part, nested) is not { } inner) return null;
                if (inner.Whole is { } source) fields.Add(new(projection, source));
                // 内层是快照改写：Fields 里只有改动的字段，整个内层字段留给下一层按快照写，原样的字段才不会当成零。
                else if (inner.Snapshot is not null) fields.Add(new(projection, part));
                else fields.AddRange(inner.Fields.Select(f => new ProjectedSym(f.Projection with
                {
                    Path = [.. projection.Path, .. f.Projection.Path],
                    Bit = projection.Bit + f.Projection.Bit,
                }, f.Value)));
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
        if (plan.Fields.Count == 0 || !plan.Fields.Any(f => f.Projection.Path.Any(p => !ManagedAccess.Field(types, method, p, p.DeclaringType)))) return null;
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
        var total = types.Size(structure) * 8;
        var parts = new List<Sym>();
        var at = 0;
        foreach (var (projection, phi, low) in leaves.OrderBy(l => l.Projection.Bit))
        {
            if (phi.Sources[index] is not { } source || projection.Bit < at) return null;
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
        Sym? whole = null;
        foreach (var (projection, phi, low) in leaves)
        {
            var part = phi.Sources[index] is { } piece ? SymTable.Resolve(values.Syms.Slice(piece, low, projection.Width)) : null;
            var (root, bit) = part switch
            {
                SliceSym slice => (SymTable.Resolve(slice.Base), slice.Low),
                { } entire when projection.Bit == 0 => (entire, 0),
                _ => (null, -1),
            };
            if (root is null || bit != projection.Bit || root.Width != types.Size(structure) * 8 || whole is not null && !ReferenceEquals(whole, root)) { whole = null; break; }
            whole = root;
        }
        return whole ?? (StructPhiEdge(leaves, structure, index) is { } edge ? Entire(edge, structure) : null);
    }

    /// <summary>这些位不逐个取叶子就写得出的整个值：默认值、对一处的整体读取、同一个值的各段、另一处结构体 φ，或同一条件下这样的两路之一。</summary>
    private Sym? Entire(Sym bits, DefinitionRef structure)
    {
        bits = SymTable.Resolve(bits);
        if (SymTable.Segments(bits).All(s => SymTable.IsZero(s) || s is UndefSym)) return values.Syms.Zero(bits.Width);
        if (structure.Equals(TypeOf(bits))) return bits;
        if ((WholeRead(bits, structure) ?? WholeValue(bits, structure)) is { } whole) return whole;
        if (bits is not ConcatSym parts) return null;
        if (JoinedSelect(parts) is OpSym { Args: [_, var yes, var no] } selected) return Entire(yes, structure) is not null && Entire(no, structure) is not null ? selected : null;
        return Aggregate(bits, structure) is { Whole: null, Snapshot: null } plan && StructPhiLeaves(plan) is not null ? bits : null;
    }

    /// <summary>全部叶子都是同一个结构体值在相同位置的位段：值就是它，叶子之间的填充不计。</summary>
    private Sym? WholeValue(Sym bits, DefinitionRef structure)
    {
        var total = types.Size(structure) * 8;
        Sym? whole = null;
        foreach (var (_, type, offset) in types.Leaves(structure))
            if (StorageBits(type) is not (> 0 and var width) || offset * 8 + width > bits.Width || !FromValue(bits, offset, width, total, ref whole)) return null;
        return whole is not null && !ReferenceEquals(whole, SymTable.Resolve(bits)) && structure.Equals(TypeOf(whole)) ? whole : null;
    }

    /// <summary>结构体 φ 的每条入边都能整体取得：值与写入都整体进行，不需要逐个访问叶子。</summary>
    public IReadOnlyList<(ValueProjection Projection, PhiSym Phi, int Low)>? WholeStructPhi(AggregatePlan plan, DefinitionRef structure) =>
        StructPhiLeaves(plan) is { } leaves && Enumerable.Range(0, leaves[0].Phi.Sources.Length).All(j => StructPhiWhole(leaves, structure, j) is not null) ? leaves : null;

    /// <summary>全部直接字段的位来源；显式布局里重叠的字段各列一次。</summary>
    public IReadOnlyList<ProjectedSym>? FieldValues(Sym bits, DefinitionRef structure)
    {
        if (types.Kind(structure) != TypeKind.Struct || types.Layouts.Of(structure) is null) return null;
        var fields = types.Fields(structure).ToArray();
        return fields.Any(p => !p.Fits(bits.Width)) ? null
            : fields.Select(p => new ProjectedSym(p, values.Syms.Slice(bits, p.Bit, p.Width))).ToArray();
    }

    /// <summary>写全整个值要写的直接字段，供值组成与逐字段写入共用。fresh：写在刚清零的新值上，已知为零的字节不必有字段盖住。字段写不全时为 null。</summary>
    public IReadOnlyList<ProjectedSym>? WrittenFields(Sym bits, DefinitionRef structure, bool fresh = false) =>
        FieldValues(bits, structure) is { } fields && !Truncates(bits, structure) ? Views(structure, fields, fresh ? (at, width) => Cleared(bits, at, width) : null) : null;

    /// <summary>
    /// 显式布局里重叠的字段是同一段字节的几种看法，写全一种就写全了这段字节。取互不重叠、恰好铺满的一组，
    /// 优先不用转换就能写的（长整数写进长整数字段，不拆成字节，也不另写一遍浮点字段）；铺不满时照旧全部列出。
    /// spare 说明哪一段（起始位、位宽）已经是要写的内容，可以空着：写在刚清零的新值上时是为零的一段，new Value { Single = x } 只写浮点字段，
    /// 不写成高位补零的长整数；改写别处复制来的值时是没有变的一段。
    /// 选中的字段都能直接写时才空着；有只能由构造函数写的，构造函数写的是整段，照旧铺满才对得上。
    /// </summary>
    private IReadOnlyList<ProjectedSym> Views(DefinitionRef structure, IReadOnlyList<ProjectedSym> fields, Func<int, int, bool>? spare)
    {
        if ((structure.Definition.Attributes & System.Reflection.TypeAttributes.LayoutMask) != System.Reflection.TypeAttributes.ExplicitLayout) return fields;
        var ordered = fields.OrderBy(f => f.Projection.Bit).ToArray();
        int End(ProjectedSym field) => field.Projection.Bit + field.Projection.Width;
        if (!ordered.Zip(ordered.Skip(1)).Any(p => End(p.First) > p.Second.Projection.Bit)) return fields;
        var chosen = new List<ProjectedSym>();
        for (var first = 0; first < ordered.Length;)
        {
            // 前后相接或重叠的一段：[first, last)，字节范围 [start, end)。
            var (start, end, last) = (ordered[first].Projection.Bit, End(ordered[first]), first + 1);
            for (; last < ordered.Length && ordered[last].Projection.Bit < end; last++) end = Math.Max(end, End(ordered[last]));
            // 从某一位起铺到末尾的最省的一组：这一位上写哪个字段（空着时为 null），接着从哪一位铺。
            var segment = ordered[first..last];
            var best = new Dictionary<int, (int Cost, ProjectedSym? Field, int Next)> { [end] = (0, null, end) };
            var bounds = segment.SelectMany(f => new[] { f.Projection.Bit, End(f) }).Distinct().OrderDescending().ToArray();
            for (var k = 1; k < bounds.Length; k++)
            {
                var (at, next) = (bounds[k], bounds[k - 1]);
                if (spare is not null && best.TryGetValue(next, out var rest) && spare(at, next - at)) best[at] = (rest.Cost, null, next);
                foreach (var field in segment.Where(f => f.Projection.Bit == at).Reverse())
                    if (best.TryGetValue(End(field), out var after) && after.Cost + ViewCost(field) is var cost && (!best.TryGetValue(at, out var known) || cost <= known.Cost)) best[at] = (cost, field, End(field));
            }
            if (!best.ContainsKey(start)) return fields;
            for (var at = start; at < end; at = best[at].Next)
                if (best[at].Field is { } field) chosen.Add(field);
            first = last;
        }
        return spare is not null && chosen.Any(f => !Writable(f)) ? Views(structure, fields, null) : chosen;
    }

    /// <summary>作为结构体使用时要按字段取，不是一个现成的结构体值。</summary>
    private bool Decomposed(Sym value) => BitRepresentation(value) || SymTable.Resolve(value) is SliceSym { Base: ReadSym };

    /// <summary>固定缓冲区首元素之后的内容没有字段可写：那里不为零时，按字段组成会丢掉它们。</summary>
    private bool Truncates(Sym bits, DefinitionRef structure)
    {
        var from = types.Fields(structure).Select(f => (f.Bit + f.Width + 7) / 8).DefaultIfEmpty(0).Max();
        return from > 0 && from * 8 < bits.Width && types.IsDeclaredTail(structure, from) && !Cleared(bits, from * 8, bits.Width - from * 8);
    }

    /// <summary>这一段全是零；超过 64 位的零是几节常量。</summary>
    private bool Cleared(Sym bits, int low, int width) => SymTable.Segments(values.Syms.Slice(bits, low, width)).All(SymTable.IsZero);

    /// <summary>方法里能直接写这个字段：可访问，也不是只读的。</summary>
    private bool Writable(ProjectedSym field) =>
        field.Projection.Path.All(f => (f.Field.Attributes & System.Reflection.FieldAttributes.InitOnly) == 0 && ManagedAccess.Field(types, method, f, f.DeclaringType));

    /// <summary>用这个字段写它那段字节的代价：字段不可直接写或写不全、值没有定义、要拼接、要在整数与浮点之间按位转换，依次更不愿意选；同样合适时字段少的优先。</summary>
    private int ViewCost(ProjectedSym field)
    {
        const int Each = 4, Signedness = 2, Part = 6, Joined = 10, Reinterpreted = 40, Undefined = 200, Hidden = 1000;
        var (value, type) = (SymTable.Resolve(field.Value), field.Projection.Type);
        var cost = Each;
        if (!Writable(field) || type is DefinitionRef structure && types.Kind(type) == TypeKind.Struct && Decomposed(value) && WholeRead(value, structure) is null && Truncates(value, structure)) cost += Hidden;
        if (SymTable.Segments(value).Any(s => s is UndefSym or UnknownSym)) return cost + Undefined;
        if (value is ConstSym { Value: 0 }) return cost;
        if (value is ConcatSym concat) return cost + Joined * concat.Parts.Length + (types.Kind(type) == TypeKind.Int && !concat.Parts.Any(p => TypeOf(p) is { } part && types.Kind(part) is TypeKind.Float or TypeKind.Double) ? 0 : Reinterpreted);
        var natural = TypeOf(value);
        if (type.Equals(natural)) return cost;
        if (types.Kind(type) is TypeKind.Bool or TypeKind.Float or TypeKind.Double || natural is not null && types.Kind(natural) is TypeKind.Float or TypeKind.Double) return cost + Reinterpreted;
        return cost + Signedness + (value is SliceSym ? Part : 0);
    }

    /// <summary>整体位写入可分解的非零叶子；整体读取、快照改写与各入边都能整体取得的结构体 φ 仍保留为整体复制。</summary>
    public IReadOnlyList<ValueProjection>? FieldStores(Sym bits, TypeRef type)
    {
        if (type is not DefinitionRef structure || types.Kind(type) != TypeKind.Struct || !BitRepresentation(bits)
            || types.StorageBits(type) > bits.Width || Aggregate(bits, structure) is { } plan && (plan.Whole is not null || plan.Snapshot is not null || WholeStructPhi(plan, structure) is not null)) return null;
        var leaves = types.Projections(structure).ToArray();
        // 布局未知的叶子（共享泛型字段）没有位范围，整体不能按位分解。
        if (leaves.Any(p => !p.Fits(bits.Width))) return null;
        return leaves.Where(p => SymTable.Resolve(values.Syms.Slice(bits, p.Bit, p.Width)) is not ConstSym { Value: 0 }).ToArray();
    }
}

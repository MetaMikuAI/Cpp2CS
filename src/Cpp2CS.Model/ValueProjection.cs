namespace Cpp2CS.Model;

/// <summary>值类型整体内的字段：路径、具体类型与位范围；不包含对象头。</summary>
public sealed record ValueProjection(IReadOnlyList<FieldRef> Path, TypeRef Type, int Bit, int Width)
{
    public bool Contains(int bit, int width) => Bit >= 0 && width > 0 && bit >= Bit && (long)bit + width <= (long)Bit + Width;
    public bool Fits(int width) => Fits(Bit, Width, width);
    internal static bool Fits(int bit, int width, int available) => bit >= 0 && width > 0 && (long)bit + width <= available;

    // 调用方已经验证两个投影的边界。同根的两个半开位区间接壤时没有重叠。
    internal bool Overlaps(ValueProjection other) => Bit < (long)other.Bit + other.Width && other.Bit < (long)Bit + Width;

    // 嵌套字段必须先落在其直接父字段内。未知偏移不能通过与父偏移相加变回正数。
    internal int OffsetIn(int parentBit, int parentWidth) =>
        parentBit >= 0 && (long)parentBit + parentWidth <= int.MaxValue && Fits(parentWidth) ? parentBit + Bit : -1;

    internal ValueProjection Within(ValueProjection parent) =>
        this with { Path = [.. parent.Path, .. Path], Bit = OffsetIn(parent.Bit, parent.Width) };

    /// <summary>选择互不重叠的完整字段，覆盖所有候选字段实际占用的位；分离的区间之间可以有填充。</summary>
    internal static IReadOnlyList<ValueProjection>? SelectCover(IEnumerable<ValueProjection> candidates, bool preferNarrow)
    {
        var fields = candidates.OrderBy(f => f.Bit).ToArray();
        if (fields.Any(f => !f.Fits(int.MaxValue))) return null;
        var selected = new List<ValueProjection>();
        var routes = new Dictionary<int, ValueProjection>();
        for (var first = 0; first < fields.Length;)
        {
            var end = fields[first].Bit + fields[first].Width;
            var limit = first + 1;
            while (limit < fields.Length && fields[limit].Bit < end)
            {
                end = Math.Max(end, fields[limit].Bit + fields[limit].Width);
                limit++;
            }
            // 从同一重叠区的终点反推，首选宽度不能把余下位困在没有字段起点的位置。
            for (var i = limit - 1; i >= first; i--)
            {
                var field = fields[i];
                var after = field.Bit + field.Width;
                if (after != end && !routes.ContainsKey(after)) continue;
                if (!routes.TryGetValue(field.Bit, out var previous) || (preferNarrow ? field.Width <= previous.Width : field.Width >= previous.Width))
                    routes[field.Bit] = field;
            }
            for (var at = fields[first].Bit; at < end;)
            {
                if (!routes.TryGetValue(at, out var route)) return null;
                selected.Add(route);
                at += route.Width;
            }
            first = limit;
        }
        return selected;
    }

    /// <summary>已加载值内的连续字段片段。Bit 是片段在值中的起点；每一位必须恰好属于一个完整可取的字段。</summary>
    internal static IReadOnlyList<(ValueProjection Field, int Bit, int Width)>? Cover(IEnumerable<ValueProjection> fields,
        int low, int width, int valueWidth)
    {
        if (!Fits(low, width, valueWidth)) return null;
        var end = low + width;
        var next = low;
        var pieces = new List<(ValueProjection, int, int)>();
        foreach (var field in fields.OrderBy(f => f.Bit))
        {
            if (field.Bit >= end) break;
            if (field.Bit < 0 || field.Width <= 0) return null;
            if ((long)field.Bit + field.Width <= low) continue;
            var start = Math.Max(low, field.Bit);
            if (start != next || !field.Fits(valueWidth)) return null;
            next = Math.Min(end, field.Bit + field.Width);
            pieces.Add((field, start, next - start));
        }
        return next == end ? pieces : null;
    }
}

public sealed partial class ManagedTypes
{
    /// <summary>存储位宽；与结构体不占标量栈位的 ValueWidth 分开。</summary>
    public int StorageBits(TypeRef type) => ValueRepresentation.StorageBits(type, Kind(type), Layouts);

    /// <summary>直接字段投影，保留嵌套结构体整体。</summary>
    public IEnumerable<ValueProjection> Fields(DefinitionRef structure)
    {
        if (Layouts.Of(structure) is not { } layout) yield break;
        var extent = Math.Min(int.MaxValue, (long)layout.ValueSize * 8);
        foreach (var slot in layout.Fields.OrderBy(f => f.Offset))
        {
            var bit = ((long)slot.Offset - layout.DataLayout.ObjectHeaderSize) * 8;
            var width = StorageBits(slot.Type);
            // 宽度未知的字段仍可有已知起点，因而不会遮蔽此前已证实的固定前缀。
            var fits = bit >= 0 && bit <= extent && (width <= 0 || bit + width <= extent);
            yield return new([new FieldRef(slot.Field, structure)], slot.Type, fits ? (int)bit : -1, width);
        }
    }

    /// <summary>标量叶子投影；嵌套路径和位偏移只在此展开。</summary>
    public IEnumerable<ValueProjection> Projections(DefinitionRef structure)
    {
        foreach (var field in Fields(structure))
            if (field.Bit >= 0 && field.Width > 0 && field.Type is DefinitionRef inner && Kind(inner) == TypeKind.Struct)
                foreach (var leaf in Projections(inner))
                    yield return leaf.Within(field);
            else yield return field;
    }

    /// <summary>值内位范围对应的唯一字段；具名字段的重叠视图由下面的路径查询核对。</summary>
    public ValueProjection? Project(DefinitionRef structure, int bit, int width) =>
        Kind(structure) == TypeKind.Struct && bit >= 0 && bit % 8 == 0
        && FieldAt(structure, bit / 8, width, FieldStorage.Unboxed) is var (path, type)
            ? new(path, type, bit, StorageBits(type)) : null;

    /// <summary>已知字段路径的布局证明；不能跨过引用字段进入另一个存储根。</summary>
    public ValueProjection? Project(DefinitionRef structure, IReadOnlyList<FieldRef> path)
    {
        if (Kind(structure) != TypeKind.Struct || path.Count == 0) return null;
        var current = structure;
        var bit = 0;
        var width = StorageBits(structure);
        for (var i = 0; i < path.Count; i++)
        {
            if (Fields(current).FirstOrDefault(f => FieldRef.Representations.Equals(f.Path[0], path[i])) is not { } field) return null;
            bit = field.OffsetIn(bit, width);
            if (bit < 0) return null;
            if (i == path.Count - 1) return new(path, field.Type, bit, field.Width);
            width = field.Width;
            if (field.Type is not DefinitionRef nested || Kind(nested) != TypeKind.Struct) return null;
            current = nested;
        }
        return null;
    }

    /// <summary>显式布局中从字段起点到终点的一组连续整数视图，每一位恰由选中的一个字段提供。</summary>
    internal IReadOnlyList<ValueProjection>? IntegerFieldCover(FieldRef field, Func<FieldRef, bool> available)
    {
        if (field.DeclaringType is not DefinitionRef owner || (owner.Definition.Attributes & System.Reflection.TypeAttributes.LayoutMask)
            != System.Reflection.TypeAttributes.ExplicitLayout || Project(owner, [field]) is not { } target || Kind(target.Type) != TypeKind.Int) return null;
        var candidates = Fields(owner).Where(p => target.Contains(p.Bit, p.Width) && Kind(p.Type) == TypeKind.Int
            && !FieldRef.Representations.Equals(p.Path[0], field) && available(p.Path[0]));
        var pieces = ValueProjection.SelectCover(candidates, preferNarrow: false);
        // 候选都在目标内且所选字段不重叠，位数相等才说明目标没有遗漏。
        return pieces is not null && pieces.Sum(p => p.Width) == target.Width ? pieces : null;
    }

    /// <summary>判定存储间隙或整值写入之前，每个叶子的位范围必须已知且位于结构体内。</summary>
    internal ValueProjection[]? BoundedProjections(DefinitionRef structure, out int width)
    {
        width = StorageBits(structure);
        if (width <= 0) return null;
        var leaves = Projections(structure).ToArray();
        foreach (var leaf in leaves)
            if (!leaf.Fits(width)) return null;
        return leaves.Length == 0 ? null : leaves;
    }

    /// <summary>每一位都由一个完整字段叶子覆盖。空隙、重叠和越界均不构成完整来源。</summary>
    internal IReadOnlyList<ValueProjection>? CompleteProjections(DefinitionRef structure) =>
        BoundedProjections(structure, out var width) is { } leaves
            ? ValueProjection.Cover(leaves, 0, width, width)?.Select(p => p.Field).ToArray() : null;

    public IReadOnlyList<ValueProjection>? IntegerPieces(DefinitionRef structure) =>
        CompleteProjections(structure) is { } fields && fields.All(f => Kind(f.Type) is TypeKind.Int or TypeKind.Bool) ? fields : null;
}

namespace Cpp2CS.Model;

/// <summary>值类型整体内的字段：路径、具体类型与位范围；不包含对象头。</summary>
public sealed record ValueProjection(IReadOnlyList<FieldRef> Path, TypeRef Type, int Bit, int Width)
{
    public bool Contains(int bit, int width) => width > 0 && bit >= Bit && (long)bit + width <= (long)Bit + Width;
    public bool Overlaps(ValueProjection other) => Bit < (long)other.Bit + other.Width && other.Bit < (long)Bit + Width;
    public bool Fits(int width) => Bit >= 0 && Width > 0 && (long)Bit + Width <= width;
}

public sealed partial class ManagedTypes
{
    /// <summary>存储位宽；与结构体不占标量栈位的 ValueWidth 分开。</summary>
    public int StorageBits(TypeRef type) => IsReferenceType(type) || type is ByRefRef or PointerRef ? 64
        : Kind(type) is not { } kind ? -1 : kind == TypeKind.Struct ? Size(type) * 8 : Math.Max(1, Bits(type));

    private readonly System.Runtime.CompilerServices.ConditionalWeakTable<TypeLayout, ValueProjection[]> fields = [];

    /// <summary>
    /// 直接字段投影，保留嵌套结构体整体。同一个类型会问很多遍，状态机有几百个字段，算过就跟着布局记住。
    /// 含类型形参的不记：形参相等不看绑定，路径里却带着它。
    /// </summary>
    public IReadOnlyList<ValueProjection> Fields(DefinitionRef structure)
    {
        if (Layouts.Of(structure) is not { } layout) return [];
        return structure.ContainsGenericParameter() ? Direct(layout) : fields.GetValue(layout, Direct);
        ValueProjection[] Direct(TypeLayout from) => from.Fields.OrderBy(f => f.Offset).Select(f => new ValueProjection([new FieldRef(f.Field, structure)], f.Type,
            (f.Offset - TypeLayout.ObjectHeaderSize) * 8, StorageBits(f.Type))).ToArray();
    }

    /// <summary>标量叶子投影；嵌套路径和位偏移只在此展开。</summary>
    public IEnumerable<ValueProjection> Projections(DefinitionRef structure)
    {
        foreach (var field in Fields(structure))
            if (field.Type is DefinitionRef inner && Kind(inner) == TypeKind.Struct)
                foreach (var leaf in Projections(inner))
                    yield return leaf with { Path = [.. field.Path, .. leaf.Path], Bit = field.Bit + leaf.Bit };
            else yield return field;
    }

    /// <summary>声明了大小的类型（固定缓冲区只有首元素一个字段）在最后一个字段之后的字节也是内容。没有字段的结构体只占位，没有内容。</summary>
    public bool IsDeclaredTail(DefinitionRef structure, int offset) => structure.Definition.ClassSizeIsDefault == false
        && Fields(structure).ToArray() is { Length: > 0 } fields && fields.All(f => (f.Bit + f.Width + 7) / 8 <= offset);

    /// <summary>第 offset 字节是对齐留下的填充，不属于任何字段。</summary>
    public bool IsPadding(DefinitionRef structure, int offset)
    {
        var fields = Fields(structure).ToArray();
        if (fields.Any(f => f.Bit / 8 <= offset && offset < (f.Bit + f.Width + 7) / 8 && !(f.Type is DefinitionRef inner && Kind(inner) == TypeKind.Struct && IsPadding(inner, offset - f.Bit / 8)))) return false;
        return !IsDeclaredTail(structure, offset);
    }

    /// <summary>
    /// 位范围恰好对应一个字段；不跨字段、不解释填充。布尔最低位可代表整个布尔字段。
    /// 显式布局中同一段位可能既是直接字段又在重叠的结构体字段之内，取直接字段；布局不重叠时两者不会同时成立。
    /// </summary>
    public ValueProjection? Project(DefinitionRef structure, int bit, int width)
    {
        if (Kind(structure) != TypeKind.Struct || bit < 0 || width <= 0 || (long)bit + width > StorageBits(structure)) return null;
        var fields = Fields(structure).Where(f => f.Contains(bit, width)).ToArray();
        if (fields.FirstOrDefault(f => bit == f.Bit && (width == f.Width || width == 1 && Kind(f.Type) == TypeKind.Bool)) is { } exact) return exact;
        foreach (var field in fields)
            if (field.Type is DefinitionRef inner && Kind(inner) == TypeKind.Struct && Project(inner, bit - field.Bit, width) is { } leaf)
                return leaf with { Path = [.. field.Path, .. leaf.Path], Bit = field.Bit + leaf.Bit };
        return null;
    }

    /// <summary>已知字段路径的布局证明；不能跨过引用字段进入另一个存储根。</summary>
    public ValueProjection? Project(DefinitionRef structure, IReadOnlyList<FieldRef> path)
    {
        if (Kind(structure) != TypeKind.Struct || path.Count == 0) return null;
        var current = structure;
        var bit = 0;
        for (var i = 0; i < path.Count; i++)
        {
            if (Fields(current).FirstOrDefault(f => f.Path[0].Equals(path[i])) is not { } field) return null;
            bit += field.Bit;
            if (i == path.Count - 1)
            {
                var projection = new ValueProjection(path, field.Type, bit, field.Width);
                return projection.Fits(StorageBits(structure)) ? projection : null;
            }
            if (field.Type is not DefinitionRef nested || Kind(nested) != TypeKind.Struct) return null;
            current = nested;
        }
        return null;
    }

    /// <summary>结构体全部位由互不重叠的整数叶子覆盖，才可按字段打包成整数。</summary>
    public IReadOnlyList<ValueProjection>? IntegerPieces(DefinitionRef structure)
    {
        var fields = Projections(structure).OrderBy(f => f.Bit).ToArray();
        var bit = 0;
        foreach (var field in fields)
        {
            if (Kind(field.Type) is not (TypeKind.Int or TypeKind.Bool) || field.Width <= 0 || field.Bit != bit) return null;
            bit += field.Width;
        }
        return fields.Length > 0 && bit == StorageBits(structure) ? fields : null;
    }
}

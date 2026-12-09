namespace Cpp2CS.Model;

/// <summary>机器内存访问相对于对象、未装箱值或对应的静态存储区。</summary>
public enum FieldStorage : byte { Instance, Unboxed, Static, ThreadStatic }

public sealed partial class ManagedTypes
{
    /// <summary>托管值已知的标量位宽；聚合或开放类型的完整值使用 0。</summary>
    public int ValueWidth(TypeRef type) => Math.Max(0, Bits(type));

    /// <summary>不含引用的非托管类型：基元，或全部叶子都是基元的值类型，可以被 fixed 固定。</summary>
    public bool Unmanaged(TypeRef type) => Kind(type) switch
    {
        TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double => true,
        TypeKind.Struct => type is DefinitionRef structure && Projections(structure).ToArray() is { Length: > 0 } leaves && leaves.All(l => Unmanaged(l.Type)),
        _ => false,
    };

    internal bool SingleReferenceAggregate(TypeRef type) => ((type as GenericParameterRef)?.NativeAggregate ?? type) is DefinitionRef owner
        && Kind(owner) == TypeKind.Struct && StorageBits(owner) == 64 && FixedFieldLayout(owner, FieldStorage.Unboxed)
        && Layouts.FixedInstanceFieldType(owner, 0, 64, FieldStorage.Unboxed) is { } field && IsReferenceType(field);

    internal bool CopyableAggregate(TypeRef type) => type is DefinitionRef value && Kind(value) == TypeKind.Struct
        && FixedFieldLayout(value, FieldStorage.Unboxed) && Layouts.Of(value) is { HasReferences: false } && Unmanaged(value);

    // 一维与多维数组使用同一个元素存储区。常量位移可以指向整个元素或其中唯一的字段。
    internal (int Size, long Index, IReadOnlyList<FieldRef> Path, TypeRef Type)? ArrayAccessAt(TypeRef element, long offset, int width)
    {
        var size = Size(element);
        if (size <= 0 || offset < long.MinValue + Layouts.DataLayout.ArrayDataOffset) return null;
        var index = Math.DivRem(offset - Layouts.DataLayout.ArrayDataOffset, size, out var inside);
        if (inside < 0) { index--; inside += size; }
        if (inside == 0 && WholeElement(element, width)) return (size, index, [], element);
        return FieldAt(element, inside, width, FieldStorage.Unboxed) is var (path, type) ? (size, index, path, type) : null;
    }

    // 内存位宽在寄存器扩展之前确定。布尔最低位和按位置传递的不透明值保留各自的表示。
    internal bool WholeElement(TypeRef element, int width) => width switch
    {
        -1 => SharedTypes.IsVariableSized(element),
        1 => Kind(element) == TypeKind.Bool,
        > 0 => width == StorageBits(element),
        _ => false,
    };

    /// <summary>值类型的标量叶子字段：路径、类型与相对给定起点的字节偏移。未知或不可表示的偏移为 -1。</summary>
    public IEnumerable<(IReadOnlyList<FieldRef> Path, TypeRef Type, int Offset)> Leaves(DefinitionRef structure, int at = 0)
    {
        foreach (var field in Projections(structure))
        {
            var offset = (long)at + field.Bit / 8;
            yield return (field.Path, field.Type, field.Bit < 0 || offset is < int.MinValue or > int.MaxValue ? -1 : (int)offset);
        }
    }

    internal IEnumerable<TypeLayout?> FieldLayouts(TypeRef owner, FieldStorage area) => Layouts.FieldLayouts(owner, area);

    /// <summary>原生字段偏移可取自元数据，或按所有相关成员的已知存储布局计算。开放形参本身没有默认指针宽度。</summary>
    internal bool FixedFieldLayout(DefinitionRef owner, FieldStorage area) => Layouts.FixedFieldLayout(owner, area);

    /// <summary>按字节偏移和位宽求唯一字段路径。嵌套字段按值布局进入，实例字段的声明者保留基类的具体实参。</summary>
    public (IReadOnlyList<FieldRef> Path, TypeRef Type)? FieldAt(TypeRef owner, long offset, int width, FieldStorage storage = FieldStorage.Instance) =>
        Layouts.FieldAt(owner, offset, width, storage);
}

internal static class LayoutFields
{
    internal static bool FixedFieldLayout(this ITypeLayouts layouts, DefinitionRef owner, FieldStorage area)
    {
        if (!owner.HasInstantiation()) return false;
        if (owner.Arguments.Count == 0) return layouts.Of(owner) is { FromMetadata: true };
        return (owner.Definition.Attributes & System.Reflection.TypeAttributes.ExplicitLayout) == 0
            && layouts.KnownLayout(owner)?.Complete(area) == true
            && (area is FieldStorage.Static or FieldStorage.ThreadStatic
                || owner.Definition.BaseType?.Substitute(owner.Arguments, []) is not DefinitionRef parent || layouts.FixedFieldLayout(parent, FieldStorage.Instance));
    }

    // 固定对象或未装箱值中的物理字段。完整字节范围必须位于该值之内，路径上不能有显式重叠布局。
    internal static TypeRef? FixedInstanceFieldType(this ITypeLayouts layouts, DefinitionRef owner, int offset, int width, FieldStorage area)
    {
        if (area is not (FieldStorage.Instance or FieldStorage.Unboxed) || offset < 0 || width <= 0 || width % 8 != 0
            || !layouts.FixedFieldLayout(owner, area) || layouts.Of(owner) is not { } layout) return null;
        var size = area == FieldStorage.Unboxed ? layout.ValueSize : layout.InstanceSize;
        return offset <= size - width / 8 && layouts.FieldAt(owner, offset, width, area) is { } field && field.Type.HasInstantiation()
            && field.Path.All(f => !f.Field.Owner.Attributes.HasFlag(System.Reflection.TypeAttributes.ExplicitLayout)) ? field.Type : null;
    }

    /// <summary>对象沿实例化基类链查找；内嵌值和静态区域只含本声明上的字段。</summary>
    internal static IEnumerable<TypeLayout?> FieldLayouts(this ITypeLayouts layouts, TypeRef owner, FieldStorage area)
    {
        for (var declaring = owner as DefinitionRef; declaring is not null; declaring = area == FieldStorage.Instance
            ? declaring.Definition.BaseType?.Substitute(declaring.Arguments, []) as DefinitionRef : null)
            yield return layouts.KnownLayout(declaring);
    }

    /// <summary>按字节偏移和位宽求唯一字段路径。嵌套字段按值布局进入，实例字段的声明者保留基类的具体实参。</summary>
    internal static (IReadOnlyList<FieldRef> Path, TypeRef Type)? FieldAt(this ITypeLayouts layouts, TypeRef owner, long offset, int width, FieldStorage storage = FieldStorage.Instance)
    {
        int StorageBits(TypeRef t) => ValueRepresentation.StorageBits(t, ValueRepresentation.Kind(t), layouts);
        if (owner is not DefinitionRef root || offset is < 0 or > int.MaxValue || width <= 0) return null;
        if (storage == FieldStorage.Unboxed)
        {
            if (!root.Definition.IsValueType || StorageBits(root) is > 0 and var bits && offset * 8 + width > bits) return null;
            offset += layouts.DataLayout.ObjectHeaderSize;
        }
        (IReadOnlyList<FieldRef> Path, TypeRef Type)? found = null;
        return Unique(root, offset, storage, []) ? found : null;

        bool Unique(DefinitionRef type, long at, FieldStorage area, IReadOnlyList<FieldRef> prefix)
        {
            foreach (var layout in layouts.FieldLayouts(type, area))
            {
                if (layout is null) return false;
                foreach (var slot in layout.Slots(area))
                {
                    var inside = at - slot.Offset;
                    if (slot.Offset < 0 || inside < 0) continue;
                    var bits = StorageBits(slot.Type);
                    if (bits <= 0 && (inside == 0 || layout.Type.Definition.Attributes.HasFlag(System.Reflection.TypeAttributes.ExplicitLayout))) return false;
                    if (inside * 8 + width > bits) continue;
                    if (inside == 0 && (bits == width || width == 1 && ValueRepresentation.Kind(slot.Type) == TypeKind.Bool))
                    {
                        // 显式重叠布局可能有多个同宽字段。仅有地址时不能选择其中一个。
                        if (found is not null) return false;
                        found = ([.. prefix, new FieldRef(slot.Field, layout.Type)], slot.Type);
                    }
                    else if (slot.Type is DefinitionRef nested && ValueRepresentation.Kind(nested) == TypeKind.Struct
                        && !Unique(nested, inside + layouts.DataLayout.ObjectHeaderSize, FieldStorage.Unboxed, [.. prefix, new FieldRef(slot.Field, layout.Type)]))
                        return false;
                }
            }
            return true;
        }
    }
}

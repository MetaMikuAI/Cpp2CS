using System.Reflection;

namespace Cpp2CS.Kernel.Models.Effects;

/// <summary>可别名存储的字段路径；引用可能指向同一根，未知位置不能证明互不重叠。</summary>
public sealed record MemoryFootprint(MemoryKind Kind, TypeRef? Statics, TypeRef? Root, IReadOnlyList<FieldRef> Path)
{
    public static MemoryFootprint? Of(ManagedValue location, Func<ManagedValue, ManagedValue>? unwrap = null)
    {
        var path = new List<FieldRef>();
        var value = Unwrapped(location);
        for (var steps = 0; steps < 32; steps++)
        {
            switch (value)
            {
                case FieldValue field:
                    path.Insert(0, field.Field);
                    var receiver = Unwrapped(field.Receiver);
                    // 值类型字段内的字段属于同一存储；对象引用开始新的根。
                    if (receiver is FieldValue or StaticFieldValue or ArrayElementValue && !ManagedTypes.IsReferenceType(receiver.Type))
                    {
                        value = receiver;
                        continue;
                    }
                    return receiver.Type is ByRefRef or PointerRef
                        ? new(MemoryKind.Reference, null, receiver.Type is ByRefRef byRef ? byRef.Element : ((PointerRef)receiver.Type).Element, path)
                        : new(MemoryKind.Instance, null, receiver.Type, path);
                case StaticFieldValue field:
                    path.Insert(0, field.Field);
                    return new(MemoryKind.Static, field.Field.DeclaringType, null, path);
                case ArrayElementValue element:
                    return new(MemoryKind.Element, null, element.Type, path);
                default:
                    return null;
            }
        }
        return null;

        ManagedValue Unwrapped(ManagedValue value)
        {
            value = unwrap?.Invoke(value) ?? value;
            while (value is AddressValue or IndirectValue)
                value = unwrap?.Invoke(value is AddressValue a ? a.Target : ((IndirectValue)value).Address)
                    ?? (value is AddressValue address ? address.Target : ((IndirectValue)value).Address);
            return value;
        }
    }

    /// <summary>
    /// 两个位置可能共享存储。根的种类相同（静态字段还须同一类型）时比较字段路径；经引用的位置可以落在另一位置中
    /// 任何被引用类型的值内，从那里起比较路径。不能识别的位置保守视为可能重叠。
    /// </summary>
    public static bool MayAlias(MemoryFootprint? x, MemoryFootprint? y, ManagedTypes? types = null)
    {
        if (x is null || y is null) return true;
        if (x.Kind == MemoryKind.Reference && y.Kind == MemoryKind.Reference)
            return Equals(x.Root, y.Root) ? Overlap(x.Path, y.Path, types) : Inside(x, y) || Inside(y, x);
        if (x.Kind == MemoryKind.Reference) return Inside(x, y);
        if (y.Kind == MemoryKind.Reference) return Inside(y, x);
        if (x.Kind != y.Kind || x.Kind == MemoryKind.Static && x.Statics is { } a && y.Statics is { } b && !HeapAlias.MaySameType(a, b)) return false;
        return Overlap(x.Path, y.Path, types);

        // 经引用的位置 reference 落在 other 中某个被引用类型的值内，从那里起路径重叠。
        bool Inside(MemoryFootprint reference, MemoryFootprint other)
        {
            for (var k = 0; k <= other.Path.Count; k++)
            {
                var container = k == 0 ? other.Root : other.Path[k - 1].Type;
                if (container is not null && reference.Root is { } root && HeapAlias.MaySameType(container, root) && Overlap(other.Path.Skip(k).ToArray(), reference.Path, types)) return true;
            }
            // 引用可以来自同一显式布局的另一种字段视图。
            return reference.Path.Any(Overlaid) || other.Path.Any(Overlaid);
        }
    }

    internal static bool Overlaid(FieldRef field) => !field.Field.IsStatic
        && (field.Field.Owner.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;

    /// <summary>同一存储根内从最外层字段开始比较。在显式布局处分叉时，以各自完整路径的实际位范围判定。</summary>
    public static bool Overlap(IReadOnlyList<FieldRef> x, IReadOnlyList<FieldRef> y, ManagedTypes? types = null)
    {
        for (var i = 0; i < Math.Min(x.Count, y.Count); i++)
        {
            var (a, b) = (x[i], y[i]);
            if (HeapAlias.MayShare(a, b)) continue;
            if (a.Field.Owner != b.Field.Owner || !Overlaid(a) || !Overlaid(b)
                || !HeapAlias.MaySameType(a.DeclaringType, b.DeclaringType)) return false;
            if (types is null || a.DeclaringType is not DefinitionRef owner || !TypeRefs.Representations.Equals(owner, b.DeclaringType)
                || types.Project(owner, x.Skip(i).ToArray()) is not { } left || types.Project(owner, y.Skip(i).ToArray()) is not { } right) return true;
            return left.Overlaps(right);
        }
        return true;
    }
}

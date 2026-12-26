namespace Cpp2CS.Managed;

/// <summary>位型不变、换一个类型看：标量之间，引用与指针之间。</summary>
public static class BitConversions
{
    /// <summary>
    /// caller 里把 from 的位型当作 to 时调用哪个方法。先用按引用的 Unsafe.As：换类型的是地址，读多少位由之后的读取决定；
    /// 核心库没有它、或 caller 引用不到，而同宽的 BitConverter 引用得到时，用按值的后者。
    /// </summary>
    /// <returns>ByReference：实参与结果都是引用。核心库里两种都没有时为 null。</returns>
    public static (MethodRef Method, bool ByReference)? Choose(ManagedTypes types, TypeDef caller, TypeRef from, TypeRef to)
    {
        var byReference = UnsafeAs(types, from, to);
        if (byReference is not null && ManagedAccess.Method(types, caller, byReference, null)) return (byReference, true);
        if (Find(types, from, to) is { } byValue && (byReference is null || ManagedAccess.Method(types, caller, byValue, null))) return (byValue, false);
        return byReference is null ? null : (byReference, true);
    }

    /// <summary>同宽位重解释使用 BCL 契约，不通过不同类型的托管地址读取。</summary>
    public static MethodRef? Find(ManagedTypes types, TypeRef from, TypeRef to)
    {
        var width = types.Bits(from);
        if (width != types.Bits(to) || width is not (32 or 64)) return null;
        var fromKind = types.Kind(from);
        var toKind = types.Kind(to);
        var name = (fromKind, toKind) switch
        {
            (TypeKind.Float, TypeKind.Int) => "SingleToInt32Bits",
            (TypeKind.Double, TypeKind.Int) => "DoubleToInt64Bits",
            (TypeKind.Int, TypeKind.Float) => "Int32BitsToSingle",
            (TypeKind.Int, TypeKind.Double) => "Int64BitsToDouble",
            _ => null,
        };
        if (name is null) return null;
        var parameter = fromKind == TypeKind.Int ? types.Integer(width, true) : from;
        var expected = toKind == TypeKind.Int ? types.Integer(width, true) : to;
        return types.CorlibMethod("System.BitConverter", name, parameter) is { Method.IsStatic: true } method
            && method.Method.ReturnType.Equals(expected) ? method : null;
    }

    /// <summary>同宽位重解释的 Unsafe.As&lt;TFrom,TTo&gt;(ref TFrom) 不加 .cctor，也不产生托管调用事件。</summary>
    public static MethodRef? UnsafeAs(ManagedTypes types, TypeRef from, TypeRef to)
    {
        var definition = types.CorlibDefinition("System.Runtime.CompilerServices.Unsafe");
        var method = definition?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "As"
            && m.GenericParameters.Count == 2 && m.Parameters.Count == 1
            && m.Parameters[0].Type is ByRefRef { Element: GenericParameterRef { IsMethod: true, Position: 0 } }
            && m.ReturnType is ByRefRef { Element: GenericParameterRef { IsMethod: true, Position: 1 } });
        return method is null ? null : new MethodRef(method, [], [from, to]);
    }

    /// <summary>指针当作 ref T：Unsafe.AsRef&lt;T&gt;(void*)。</summary>
    public static MethodRef? UnsafeAsRef(ManagedTypes types, TypeRef element) =>
        types.CorlibDefinition("System.Runtime.CompilerServices.Unsafe")?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "AsRef"
            && m.GenericParameters.Count == 1 && m.Parameters is [{ Type: PointerRef }]) is { } method ? new MethodRef(method, [], [element]) : null;

    /// <summary>ref T 当作指针：Unsafe.AsPointer&lt;T&gt;(ref T)。指针不能作泛型实参。</summary>
    public static MethodRef? UnsafeAsPointer(ManagedTypes types, TypeRef element) => element is PointerRef or ByRefRef ? null
        : types.CorlibDefinition("System.Runtime.CompilerServices.Unsafe")?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "AsPointer"
            && m.GenericParameters.Count == 1 && m.Parameters is [{ Type: ByRefRef }] && m.ReturnType is PointerRef) is { } method ? new MethodRef(method, [], [element]) : null;
}

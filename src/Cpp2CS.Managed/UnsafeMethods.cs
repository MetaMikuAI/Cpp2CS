using Cpp2CS.Ir;

namespace Cpp2CS.Managed;

/// <summary>
/// 核心库里按引用做地址运算的方法。ref 直接用 add 过不了 ILVerify，源码里也是写成这些方法的调用。
/// 偏移是个数乘 sizeof(T) 时按元素写 Unsafe.Add&lt;T&gt;，否则按字节写 Unsafe.AddByteOffset&lt;T&gt;。
/// </summary>
public static class UnsafeMethods
{
    private static TypeDef? Holder(ManagedTypes types) => types.CorlibDefinition("System.Runtime.CompilerServices.Unsafe");

    /// <summary>引用加整数（内联还原出来的式子是普通加法）与引用偏移是同一件事；不是这样的加法时为 null。</summary>
    public static PointerOffsetValue? Sum(ManagedValue value) =>
        value is BinaryValue { Op: BinOp.Add, Type: ByRefRef, Left.Type: ByRefRef, Right: { Type: not ByRefRef, Width: 64 } } sum ? new PointerOffsetValue(sum.Left, sum.Right) : null;

    /// <summary>引用加偏移要调用的方法与它的第二个实参；不是引用、或核心库里没有这样的方法时为 null。</summary>
    public static (MethodRef Method, ManagedValue Amount)? Offset(ManagedTypes types, PointerOffsetValue value)
    {
        if (value.Pointer.Type is not ByRefRef { Element: var element }) return null;
        var native = types.Corlib("System.IntPtr");
        if (value.Offset is BinaryValue { Op: BinOp.Mul, Left: var count, Right: ConversionValue { Operand: SizeOfValue { Target: var target } } } && target.Equals(element))
        {
            var narrow = count switch
            {
                ConversionValue { Kind: ConvKind.SignExtend, Operand: { Width: 32 } operand } => operand,
                ConversionValue { Kind: ConvKind.ZeroExtend, Operand: { Width: < 32 } operand } => new ConversionValue(ConvKind.ZeroExtend, operand, types.Int32, 32),
                ConstantValue { Bits: var bits } when (long)bits is >= int.MinValue and <= int.MaxValue => new ConstantValue((uint)bits, types.Int32, 32),
                _ => null,
            };
            if (narrow is not null && Find(types, "Add", types.Int32, element) is { } byIndex) return (byIndex, narrow);
            if (native is not null && Find(types, "Add", native, element) is { } byCount) return (byCount, count);
        }
        return native is not null && Find(types, "AddByteOffset", native, element) is { } byBytes ? (byBytes, value.Offset) : null;
    }

    private static MethodRef? Find(ManagedTypes types, string name, TypeRef amount, TypeRef element) =>
        Holder(types)?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == name && m.GenericParameters.Count == 1 && m.Parameters.Count == 2 && m.Parameters[1].Type.Equals(amount)
            && m.Parameters[0].Type is ByRefRef { Element: GenericParameterRef { IsMethod: true } } && m.ReturnType is ByRefRef { Element: GenericParameterRef { IsMethod: true } })
            is { } method ? new MethodRef(method, [], [element]) : null;

    /// <summary>
    /// 取数组数据区的引用、不检查长度：Unsafe.As&lt;byte, T&gt;(ref array.GetRawSzArrayData())；元素是 byte 时不用换类型。核心库里没有时为 null。
    /// </summary>
    public static (MethodRef Data, MethodRef? Cast)? ArrayData(ManagedTypes types, TypeRef element)
    {
        if (types.CorlibDefinition("System.Array")?.Methods.FirstOrDefault(m => m is { Name: "GetRawSzArrayData", IsStatic: false, Parameters.Count: 0 })
            is not { ReturnType: ByRefRef { Element: var raw } } data) return null;
        if (raw.Equals(element)) return (new MethodRef(data, [], []), null);
        return Holder(types)?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "As" && m.GenericParameters.Count == 2 && m.Parameters is [{ Type: ByRefRef }]) is { } cast
            ? (new MethodRef(data, [], []), new MethodRef(cast, [], [raw, element])) : null;
    }

    /// <summary>不检查地把一个对象当作 target：Unsafe.As&lt;T&gt;(object)。核心库里没有时为 null。</summary>
    public static MethodRef? Reinterpreted(ManagedTypes types, TypeRef target) =>
        Holder(types)?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "As" && m.GenericParameters.Count == 1 && m.Parameters is [{ Type: var taken }] && taken.Equals(types.Object)
            && m.ReturnType is GenericParameterRef { IsMethod: true }) is { } method ? new MethodRef(method, [], [target]) : null;

    /// <summary>caller 能不能把一个引用换成别的元素类型（Unsafe.As&lt;TFrom, TTo&gt;）。</summary>
    public static bool Casts(ManagedTypes types, TypeDef caller) =>
        Holder(types)?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "As" && m.GenericParameters.Count == 2 && m.Parameters is [{ Type: ByRefRef }]) is { } cast && Usable(types, caller, new MethodRef(cast, [], [types.Int32, types.Int32]));

    /// <summary>取字符串首字符的引用的方法；核心库里没有、或 caller 引用不到时为 null。</summary>
    public static MethodRef? StringData(ManagedTypes types, TypeDef caller) =>
        types.CorlibDefinition("System.String")?.Methods.FirstOrDefault(m => m is { Name: "GetRawStringData", IsStatic: false, Parameters.Count: 0, ReturnType: ByRefRef }) is { } data
        && new MethodRef(data, [], []) is var method && Usable(types, caller, method) ? method : null;

    /// <summary>
    /// 引用不到上面那个内部方法时，取字符串首字符的引用的公开写法：MemoryMarshal.GetReference(MemoryExtensions.AsSpan(s, 0, s.Length))。核心库里没有、或 caller 就是它们所在的类时为 null。
    /// </summary>
    public static (MethodRef Span, MethodRef Reference)? StringSpan(ManagedTypes types, TypeDef caller)
    {
        var span = types.CorlibDefinition("System.MemoryExtensions")?.Methods.FirstOrDefault(m => m is { Name: "AsSpan", IsStatic: true, GenericParameters.Count: 0, Parameters.Count: 3 }
            && m.Parameters[0].Type.Equals(types.String) && m.Parameters[1].Type.Equals(types.Int32) && m.Parameters[2].Type.Equals(types.Int32));
        if (span?.ReturnType is not DefinitionRef { Arguments: [var character] } view) return null;
        var reference = types.CorlibDefinition("System.Runtime.InteropServices.MemoryMarshal")?.Methods.FirstOrDefault(m => m is { Name: "GetReference", IsStatic: true, GenericParameters.Count: 1 }
            && m.Parameters is [{ Type: DefinitionRef { Arguments: [GenericParameterRef { IsMethod: true }] } taken }] && taken.Definition == view.Definition);
        if (reference is null) return null;
        var (first, second) = (new MethodRef(span, [], []), new MethodRef(reference, [], [character]));
        return Usable(types, caller, first) && Usable(types, caller, second) ? (first, second) : null;
    }

    /// <summary>
    /// caller 能不能按引用访问元素为 element 的数组：上面几个方法都有、都引用得到，并且不是它自己所在的类（方法体不能写成调用自己）。
    /// </summary>
    public static bool Reaches(ManagedTypes types, TypeDef caller, TypeRef element) =>
        ArrayData(types, element) is var (data, cast) && Find(types, "Add", types.Int32, element) is { } add
        && types.Corlib("System.IntPtr") is { } native && Find(types, "AddByteOffset", native, element) is { } bytes
        && new[] { data, cast, add, bytes }.All(m => m is null || Usable(types, caller, m));

    public static bool Usable(ManagedTypes types, TypeDef caller, MethodRef method) => method.Method.Owner != caller && ManagedAccess.Method(types, caller, method, null);
}

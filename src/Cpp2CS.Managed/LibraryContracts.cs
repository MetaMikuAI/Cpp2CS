namespace Cpp2CS.Managed;

/// <summary>
/// 契约表：声明类型丢了信息、库的约定说得清指向什么的。只收“某个库类型的某个字段指向它的类型实参”，不收方法名和形状。
/// ByReference&lt;T&gt; 的值就是一个 ref T（字段声明成 IntPtr）；NativeArray&lt;T&gt; 的缓冲区声明成 void*，只经 ReadArrayElement/WriteArrayElement&lt;T&gt; 访问。
/// </summary>
public static class LibraryContracts
{
    private static readonly (string Type, string? Field)[] Table = [("System.ByReference", null), ("Unity.Collections.NativeArray", "m_Buffer")];

    private static TypeRef? Find(TypeRef? holder, string? field) => holder is DefinitionRef { Definition: var definition, Arguments: [var element] }
        && Table.Contains((definition.FullName.Split('`')[0], field)) ? element : null;

    /// <summary>值本身就是一个 ref T 的库类型：所指的类型；其他类型为 null。</summary>
    public static TypeRef? Referent(TypeRef? type) => Find(type, null);

    /// <summary>声明成无类型指针的字段实际指向的元素类型；没有登记时为 null。</summary>
    public static TypeRef? Pointee(FieldRef field) => Find(field.DeclaringType, field.Field.Name);

    /// <summary>返回字符串首字符偏移的方法，fixed 语句用它。</summary>
    public static bool StringDataOffset(MethodRef method) => method.Method is { Name: "get_OffsetToStringData", Owner.FullName: "System.Runtime.CompilerServices.RuntimeHelpers" };

    /// <summary>
    /// 往 ByReference&lt;T&gt; 里面的字段写一个引用：源码写的是 new ByReference&lt;T&gt;(ref x)，给出这个构造函数。
    /// 恢复过程里一直保持成写字段，构造和内联的证明按字段比较；只有写出和写出前的检查用它。
    /// </summary>
    public static MethodRef? Wrapping(FieldRef field, ManagedValue value) => value.Type is ByRefRef or PointerRef && Referent(field.DeclaringType) is not null
        && field.DeclaringType is DefinitionRef holder && holder.Definition.Methods.FirstOrDefault(m => m is { Name: ".ctor", IsStatic: false, Parameters: [{ Type: ByRefRef }] }) is { } constructor
            ? new MethodRef(constructor, holder.Arguments, []) : null;
}

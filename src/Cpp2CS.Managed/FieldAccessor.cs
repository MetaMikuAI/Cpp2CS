
namespace Cpp2CS.Managed;

/// <summary>单字段访问器：完整方法体证明或自动属性语言定义；写出和执行证据由恢复闭包另行检查。</summary>
public sealed record FieldAccessor(MethodRef Method, FieldRef Field, TypeRef ValueType, int Width, bool Write)
{
    /// <summary>字段与访问器的编译器特性、属性关联和签名符合自动属性语言定义；不是执行验证标记。</summary>
    public bool LanguageDefined { get; init; }
    /// <summary>联合执行或语义摘要实际采用的方法体。原生调用的本地副本和源码重组没有这份证明。</summary>
    internal ManagedBody? ProofBody { get; init; }

    /// <summary>静态方法的第一个参数承接实例字段的接收者。</summary>
    public bool ReceiverParameter => Method.Method.IsStatic && !Field.Field.IsStatic;

    /// <summary>getter 返回字段是否非零的布尔值，只能替换与零比较中的字段读取。</summary>
    public bool BoolTest { get; init; }

    public static FieldRef? FieldOf(ManagedValue value) => value switch { FieldValue f => f.Field, StaticFieldValue f => f.Field, _ => null };
    public static TypeRef? ReceiverType(ManagedValue value) => value is FieldValue f ? f.Receiver.Type : null;

    /// <summary>注解的签名、接收者和访问权限必须与当前字段操作一致。</summary>
    public bool Matches(ManagedTypes types, TypeDef caller, ManagedValue value, bool write) => Write == write
        && Field.Equals(FieldOf(value)) && ValueType.Equals(value.Type) && Width == value.Width
        && (Method.Concrete(Write ? Method.Method.Parameters[0].Type : Method.Method.ReturnType).Equals(ValueType)
            || !Write && types.WideningInteger(ValueType, Method.Concrete(Method.Method.ReturnType))
            || !Write && BoolTest && Method.Concrete(Method.Method.ReturnType).Equals(types.Boolean)
            || !Write && ManagedTypes.IsReferenceType(ValueType)
                && types.IsAssignable(ValueType, Method.Concrete(Method.Method.ReturnType)))
        && (value is StaticFieldValue ? Method.Method.IsStatic : value is FieldValue f && (ReceiverParameter
            ? !write && Method.Method.Parameters.Count == 1 && types.IsAssignable(f.Receiver.Type, Method.Method.Parameters[0].Type)
            : !Method.Method.IsStatic && (types.IsAssignable(f.Receiver.Type, Method.DeclaringType)
                || Method.Method.Owner.IsValueType && f.Receiver.Type is ByRefRef { Element: var element } && element.Equals(Method.DeclaringType))))
        && ManagedAccess.Method(types, caller, Method, Method.Method.IsStatic ? null : ReceiverType(value));

}

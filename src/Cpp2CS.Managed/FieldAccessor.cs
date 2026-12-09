namespace Cpp2CS.Managed;

/// <summary>以完整方法体证明的单字段读写。定义的可发布性由透明依赖闭包检查。</summary>
public sealed record FieldAccessor(MethodRef Method, FieldRef Field, TypeRef ValueType, int Width, bool Write)
{
    /// <summary>被直接取代的原生访问位置；同一访问器声明可以用于不同位置。</summary>
    public ulong? NativeSite { get; init; }

    // 值类型实例 getter 的 this 已经是地址，或需从变量取址；其它值先按原表达式求值。
    public static ManagedValue StructReceiver(ManagedValue receiver) =>
        receiver.Type is not ByRefRef && receiver is LocalValue or ArgumentValue { Index: >= 0 } ? new AddressValue(receiver) : receiver;

    public bool ReceiverParameter => Method.Method.IsStatic && !Field.Field.IsStatic;

    public static FieldRef? FieldOf(ManagedValue value) => value switch { FieldValue f => f.Field, StaticFieldValue f => f.Field, _ => null };

    /// <summary>恢复和写出共用的访问器签名。外部调用方仍需单独证明调用合法且行为等价。</summary>
    internal static bool Accepts(ManagedTypes types, MethodRef method, FieldRef field, TypeRef valueType, bool write, TypeRef? receiver)
    {
        var definition = method.Method;
        var receiverParameter = definition.IsStatic && !field.Field.IsStatic;
        if (!TypeRefs.Representations.Equals(field.Type, valueType) || field.Field.IsStatic != (receiver is null)
            || definition.Parameters.Count != (write || receiverParameter ? 1 : 0)) return false;
        if (receiverParameter)
        {
            if (write || !ManagedTypes.IsReferenceType(field.DeclaringType)
                || !TypeRefs.Representations.Equals(method.Concrete(definition.Parameters[0].Type), field.DeclaringType)
                || !types.IsAssignable(receiver!, field.DeclaringType)) return false;
        }
        else if (definition.IsStatic != field.Field.IsStatic || receiver is not null
            && !types.IsAssignable(receiver, method.DeclaringType)
            && !(definition.Owner.IsValueType && receiver is ByRefRef address && TypeRefs.Representations.Equals(address.Element, method.DeclaringType))) return false;

        if (write) return ManagedTypes.IsVoid(definition.ReturnType) && TypeRefs.Representations.Equals(method.Concrete(definition.Parameters[0].Type), valueType);
        var result = method.Concrete(definition.ReturnType);
        return !ManagedTypes.IsVoid(result) && (TypeRefs.Representations.Equals(result, valueType) || ManagedTypes.IsReferenceType(valueType)
            && ManagedTypes.IsReferenceType(result) && types.IsAssignable(valueType, result));
    }

    public bool Matches(ManagedTypes types, TypeDef caller, ManagedValue value, bool write)
    {
        var receiver = value is FieldValue f ? f.Receiver.Type : null;
        return Write == write && FieldRef.Representations.Equals(Field, FieldOf(value)) && TypeRefs.Representations.Equals(ValueType, value.Type) && Width == value.Width
            && Accepts(types, Method, Field, ValueType, write, receiver) && ManagedAccess.Method(types, caller, Method, receiver);
    }
}

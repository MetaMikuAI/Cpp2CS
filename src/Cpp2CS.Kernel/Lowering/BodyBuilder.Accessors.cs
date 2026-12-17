namespace Cpp2CS.Recovery.Lowering;

internal sealed partial class BodyBuilder
{
    /// <summary>字段访问：可访问时为字段本身，否则记为待证，由模板层按访问器或多语句内联的逆证明，证明不成立时记为洞。</summary>
    private ManagedValue FieldAccess(ManagedValue receiver, FieldRef field, TypeRef type, bool write, ulong address)
    {
        var value = new FieldValue(receiver, field, type, Width(type));
        if (!fields.Accessible(field, receiver.Type))
            return value with { Pending = new(address, $"内存 字段 {field.Field.Owner.FullName}.{field.Field.Name} 对调用方不可访问", write) };
        if (write && !WritableDirectly(field.Field))
            return value with { Pending = new(address, $"内存 字段 {field.Field.Owner.FullName}.{field.Field.Name} 为只读字段，只能在所属类型的初始化中直接写入", write) };
        return value;
    }

    private ManagedValue StaticFieldAccess(FieldRef field, TypeRef type, bool write, ulong address)
    {
        var value = new StaticFieldValue(field, type, Width(type));
        if (!fields.Accessible(field, null))
            return value with { Pending = new(address, $"内存 静态字段 {field.Field.Owner.FullName}.{field.Field.Name} 对调用方不可访问", write) };
        if (write && !WritableDirectly(field.Field))
            return value with { Pending = new(address, $"内存 静态字段 {field.Field.Owner.FullName}.{field.Field.Name} 为只读字段，只能在所属类型的初始化中直接写入", write) };
        return value;
    }

    /// <summary>只读字段只能在所属类型的实例构造函数或静态构造函数中直接写入。</summary>
    private bool WritableDirectly(FieldDef field)
    {
        if ((field.Attributes & System.Reflection.FieldAttributes.InitOnly) == 0) return true;
        return IsOwnerInitializer(field);
    }

    internal static bool IsOwnerInitializer(MethodDef method, FieldDef field) =>
        method.Owner == field.Owner
        && (field.IsStatic ? method.Name == ".cctor" && method.IsStatic : method.Name == ".ctor" && !method.IsStatic);

    private bool IsOwnerInitializer(FieldDef field) => IsOwnerInitializer(analysis.Method.Method, field);
}

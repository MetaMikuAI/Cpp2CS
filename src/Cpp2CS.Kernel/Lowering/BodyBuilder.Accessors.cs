namespace Cpp2CS.Kernel.Lowering;

internal sealed partial class BodyBuilder
{
    /// <summary>字段访问：可访问时为字段本身，否则记为待证，由模板层按访问器或多语句内联的逆证明，证明不成立时记为洞。</summary>
    private ManagedValue FieldAccess(ManagedValue receiver, FieldRef field, TypeRef type, bool write, ulong address) =>
        ManagedProjections.BindField(types, fields.Caller, receiver, field, type, write ? FieldUse.Write : FieldUse.Read, deferAt: address)!;
}

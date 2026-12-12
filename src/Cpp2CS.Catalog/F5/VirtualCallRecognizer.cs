using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F5;

/// <summary>
/// 目录项 f5.virtual-call（模板目录 §2.9；il2cpp-codegen-il2cpp.h；ECMA-335 III.4.2）：
/// 识别经 obj->klass->vtable[slot].methodPtr 与 .method 执行的虚方法间接调用，
/// 按接收者静态类型与虚表槽号解析声明虚方法并产出 ManagedCallIdentity(Virtual)。
/// </summary>
public sealed class VirtualCallRecognizer : IRecognizer
{
    public string Id => "f5.virtual-call";
    public string Family => "F5";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var call = vocabulary.Call(callId);
            if (!call.IsIndirect || call.ResolvedMethod is not null || call.ResolvedOp is not null)
                continue;

            if (vocabulary.Target(callId) is not { } targetVal
                || vocabulary.LoadAccess(targetVal) is not { } ptrAccess
                || vocabulary.Location(ptrAccess) is not RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.Class,
                    Field: RuntimeFieldKind.ClassVtableMethodPointer,
                    ConstantIndex: int slot,
                    Base: var klassVal,
                })
                continue;

            if (!TryKlassOwner(vocabulary, klassVal, out var receiverVal))
                continue;

            if (vocabulary.TypeOf(receiverVal) is not { } receiverType
                || vocabulary.ResolveVirtualSlot(receiverType, slot) is not { } method)
                continue;

            var operands = vocabulary.ManagedOperands(callId, method);
            if (operands is not { Receiver: { } callReceiver, HiddenMethodInfo: { } hiddenVal })
                continue;
            if (!vocabulary.SameValue(callReceiver, receiverVal))
                continue;

            if (vocabulary.LoadAccess(hiddenVal) is not { } miAccess
                || vocabulary.Location(miAccess) is not RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.Class,
                    Field: RuntimeFieldKind.ClassVtableMethodInfo,
                    ConstantIndex: int miSlot,
                    Base: var miKlassVal,
                }
                || miSlot != slot)
                continue;

            if (!vocabulary.SameValue(miKlassVal, klassVal)
                && !(TryKlassOwner(vocabulary, miKlassVal, out var miOwner) && vocabulary.SameValue(miOwner, receiverVal)))
                continue;

            var identity = new ManagedCallIdentity(method, ManagedDispatchKind.Virtual, VtableSlot: slot);
            var spec = new ManagedSignatureSpec(method);
            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                [SiteRef.From(callId), SiteRef.From(ptrAccess), SiteRef.From(miAccess)],
                ["vtable-method-ptr-slot", "vtable-method-info-slot-match", "receiver-klass-match"]);

            sink.Emit(new CallFact(callId, identity, spec, DoesNotReturn: false, credential));
        }
    }

    internal static bool TryKlassOwner(IVocabulary vocabulary, ValueId klassVal, out ValueId ownerVal)
    {
        ownerVal = default;
        if (vocabulary.LoadAccess(klassVal) is not { } klassAccess)
            return false;
        if (vocabulary.Location(klassAccess) is not RuntimeFieldLocation
            {
                Field: RuntimeFieldKind.ObjectKlass,
                Base: var objVal,
            })
            return false;
        ownerVal = objVal;
        return true;
    }
}

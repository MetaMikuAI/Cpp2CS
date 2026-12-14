using Cpp2CS.Catalog.F5;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F11;

/// <summary>
/// 目录项 f11.generic-virtual-call（模板目录 §2.11；il2cpp-codegen-il2cpp.h:398-423；ECMA-335 III.4.2）：
/// 识别经 OpKind.ResolveGenericVirtual 返回的 MethodInfo.virtualMethodPointer 与同一次 MethodInfo 实参执行的泛型虚调用，
/// 产出 ManagedCallIdentity(GenericVirtual)。
/// </summary>
public sealed class GenericVirtualCallRecognizer : IRecognizer
{
    public string Id => "f11.generic-virtual-call";
    public string Family => "F11";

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
                    Struct: RuntimeStructKind.MethodInfo,
                    Field: RuntimeFieldKind.MethodVirtualPointer,
                    Base: var resolvedMi,
                })
                continue;

            if (vocabulary.CallResult(resolvedMi) is not { ResultIndex: 0, IsWriteBack: false, Call: var resolveCall })
                continue;

            if (vocabulary.Call(resolveCall).ResolvedOp is not
                {
                    Kind: OpKind.ResolveGenericVirtual,
                    Operand: MethodRef { Method: { IsStatic: false, IsVirtual: true } } method,
                }
                || method.MethodArguments.Count == 0)
                continue;

            var operands = vocabulary.ManagedOperands(callId, method);
            if (operands is not { Receiver: { } callReceiver, HiddenMethodInfo: { } hiddenVal })
                continue;
            if (!vocabulary.SameValue(hiddenVal, resolvedMi))
                continue;

            if (!TryResolveReceiver(vocabulary, resolveCall, method, out var lookupReceiver)
                || !vocabulary.SameValue(callReceiver, lookupReceiver))
                continue;

            var identity = new ManagedCallIdentity(method, ManagedDispatchKind.GenericVirtual);
            var spec = new ManagedSignatureSpec(method);
            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                [SiteRef.From(callId), SiteRef.From(resolveCall), SiteRef.From(ptrAccess)],
                ["resolve-generic-virtual-ptr", "resolve-generic-virtual-method-info", "receiver-match"]);

            sink.Emit(new CallFact(callId, identity, spec, DoesNotReturn: false, credential));
        }
    }

    private static bool TryResolveReceiver(
        IVocabulary vocabulary,
        CallSiteId resolveCall,
        MethodRef method,
        out ValueId receiver)
    {
        receiver = default;
        if (vocabulary.Argument(resolveCall, 0) is not { } declVal
            || vocabulary.LoadAccess(declVal) is not { } declAccess)
            return false;

        var loc = vocabulary.Location(declAccess);
        if (method.Method.Owner.IsInterface)
        {
            if (loc is RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.VirtualInvokeData,
                    Field: RuntimeFieldKind.VirtualInvokeDataMethodInfo,
                    Base: var dataVal,
                }
                && vocabulary.CallResult(dataVal) is { ResultIndex: 0, IsWriteBack: false, Call: var ifaceCall }
                && vocabulary.Call(ifaceCall).ResolvedOp is { Kind: OpKind.InterfaceInvokeData }
                && vocabulary.Argument(ifaceCall, 0) is { } ifaceReceiver)
            {
                receiver = ifaceReceiver;
                return true;
            }
            return false;
        }

        if (loc is RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.Class,
                Field: RuntimeFieldKind.ClassVtableMethodInfo,
                ConstantIndex: int slot,
                Base: var klassVal,
            }
            && slot == method.Method.Slot
            && VirtualCallRecognizer.TryKlassOwner(vocabulary, klassVal, out var ownerVal))
        {
            receiver = ownerVal;
            return true;
        }
        return false;
    }
}

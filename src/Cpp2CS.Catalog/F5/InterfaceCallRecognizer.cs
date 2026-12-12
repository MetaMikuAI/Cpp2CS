using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F5;

/// <summary>
/// 目录项 f5.interface-call（模板目录 §2.10；il2cpp-codegen-il2cpp.h:384-394；ECMA-335 III.4.2）：
/// 识别经 OpKind.InterfaceInvokeData 返回的 VirtualInvokeData.methodPtr 与 .method 执行的接口方法调用，
/// 解析接口方法并产出 ManagedCallIdentity(Interface)。
/// </summary>
public sealed class InterfaceCallRecognizer : IRecognizer
{
    public string Id => "f5.interface-call";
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
                    Struct: RuntimeStructKind.VirtualInvokeData,
                    Field: RuntimeFieldKind.VirtualInvokeDataMethodPointer,
                    Base: var dataVal,
                })
                continue;

            if (vocabulary.CallResult(dataVal) is not { ResultIndex: 0, IsWriteBack: false, Call: var lookupCall })
                continue;

            var lookupInfo = vocabulary.Call(lookupCall);
            if (lookupInfo.ResolvedOp is not
                {
                    Kind: OpKind.InterfaceInvokeData,
                    Operand: ValueTuple<object?, int> { Item1: DefinitionRef { Definition.IsInterface: true } ifaceType, Item2: int slot },
                })
                continue;

            if (vocabulary.ResolveInterfaceSlot(ifaceType, slot) is not { } method)
                continue;

            var operands = vocabulary.ManagedOperands(callId, method);
            if (operands is not { Receiver: { } callReceiver, HiddenMethodInfo: { } hiddenVal })
                continue;

            if (vocabulary.Argument(lookupCall, 0) is not { } lookupReceiver
                || !vocabulary.SameValue(callReceiver, lookupReceiver))
                continue;

            if (vocabulary.LoadAccess(hiddenVal) is not { } miAccess
                || vocabulary.Location(miAccess) is not RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.VirtualInvokeData,
                    Field: RuntimeFieldKind.VirtualInvokeDataMethodInfo,
                    Base: var miDataVal,
                }
                || !vocabulary.SameValue(miDataVal, dataVal))
                continue;

            var identity = new ManagedCallIdentity(
                method,
                ManagedDispatchKind.Interface,
                VtableSlot: slot,
                InterfaceType: ifaceType);
            var spec = new ManagedSignatureSpec(method);
            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                [SiteRef.From(callId), SiteRef.From(lookupCall), SiteRef.From(ptrAccess), SiteRef.From(miAccess)],
                ["interface-invoke-data-method-ptr", "interface-invoke-data-method-info", "receiver-match"]);

            sink.Emit(new CallFact(callId, identity, spec, DoesNotReturn: false, credential));
        }
    }
}

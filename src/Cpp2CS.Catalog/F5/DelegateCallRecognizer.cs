using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F5;

/// <summary>
/// 目录项 f5.delegate-call（模板目录 §2.13；il2cpp-codegen-il2cpp.h；ECMA-335 II.14.6）：
/// 识别经 Il2CppDelegate.invoke_impl / method_code / method 执行的委托 Invoke 调用，
/// 产出 ManagedCallIdentity(Delegate) 并携带委托接收者值。
/// </summary>
public sealed class DelegateCallRecognizer : IRecognizer
{
    public string Id => "f5.delegate-call";
    public string Family => "F5";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var call = vocabulary.Call(callId);
            if (!call.IsIndirect || call.ResolvedMethod is not null || call.ResolvedOp is not null)
                continue;

            if (vocabulary.Target(callId) is not { } targetVal
                || vocabulary.LoadAccess(targetVal) is not { } invokeAccess
                || vocabulary.Location(invokeAccess) is not RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.Delegate,
                    Field: RuntimeFieldKind.DelegateInvokeImpl,
                    Base: var delegateVal,
                })
                continue;

            if (vocabulary.TypeOf(delegateVal) is not { } delegateType
                || vocabulary.ResolveDelegateInvoke(delegateType) is not { } invoke)
                continue;

            if (!vocabulary.AvailableBefore(delegateVal, SiteRef.From(callId)))
                continue;

            var operands = vocabulary.ManagedOperands(callId, invoke);
            if (operands is not { Receiver: { } ctxVal, HiddenMethodInfo: { } hiddenVal })
                continue;

            if (vocabulary.LoadAccess(ctxVal) is not { } ctxAccess
                || vocabulary.Location(ctxAccess) is not RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.Delegate,
                    Field: RuntimeFieldKind.DelegateMethodCode,
                    Base: var ctxDel,
                }
                || !vocabulary.SameValue(ctxDel, delegateVal))
                continue;

            if (vocabulary.LoadAccess(hiddenVal) is not { } methodAccess
                || vocabulary.Location(methodAccess) is not RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.Delegate,
                    Field: RuntimeFieldKind.DelegateMethod,
                    Base: var methodDel,
                }
                || !vocabulary.SameValue(methodDel, delegateVal))
                continue;

            var identity = new ManagedCallIdentity(
                invoke,
                ManagedDispatchKind.Delegate,
                DelegateReceiver: delegateVal);
            var spec = new ManagedSignatureSpec(invoke);
            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                [SiteRef.From(callId), SiteRef.From(invokeAccess), SiteRef.From(ctxAccess), SiteRef.From(methodAccess)],
                ["delegate-invoke-impl", "delegate-method-code", "delegate-method-info"]);

            sink.Emit(new CallFact(callId, identity, spec, DoesNotReturn: false, credential));
        }
    }
}

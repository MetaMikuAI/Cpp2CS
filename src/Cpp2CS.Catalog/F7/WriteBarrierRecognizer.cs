using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F7;

/// <summary>
/// 目录项 f7.write-barrier（模板目录 §2.1；图纸 K3；il2cpp-codegen-gc.h）：
/// 识别纯 GC 写屏障通知 helper（Il2CppCodeGenWriteBarrier / ForClass / ForType），
/// 按其活跃参数位收窄 C 原型并绑定为 OpKind.WriteBarrier（不发射 IL）。
/// </summary>
public sealed class WriteBarrierRecognizer : IRecognizer
{
    public string Id => "f7.write-barrier";
    public string Family => "F7";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var call = vocabulary.Call(callId);
            if (!call.IsDirect || call.ResolvedMethod is not null || call.ResolvedOp is not null)
                continue;

            var helper = vocabulary.Helper(callId);
            if (helper is not { Kind: HelperKind.WriteBarrier, WriteBarrier: { IsPureNotification: true } barrier })
                continue;

            var active = barrier.ActiveParameterIndices;
            var paramCount = active.Count == 0 ? 0 : active[^1] + 1;
            var parameters = new CValueKind[paramCount];
            for (var i = 0; i < paramCount; i++)
                parameters[i] = CValueKind.IntegerOrPointer;

            var spec = new CPrototypeSignatureSpec(parameters, null, active);
            var identity = new RuntimeOpCallIdentity(new RuntimeOp(OpKind.WriteBarrier, null));
            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                [SiteRef.From(callId)],
                ["helper-write-barrier", "pure-gc-notification"]);

            sink.Emit(new CallFact(callId, identity, spec, DoesNotReturn: false, credential));
        }
    }
}

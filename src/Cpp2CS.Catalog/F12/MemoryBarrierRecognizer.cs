using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F12;

/// <summary>完全栅栏辅助函数没有操作数，顺序效果由运行时操作保留。</summary>
public sealed class MemoryBarrierRecognizer : IRecognizer
{
    public string Id => "f12.memory-barrier";
    public string Family => "F12";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null) continue;
            if (vocabulary.Helper(callId) is not { Kind: HelperKind.MemoryBarrier, Prototype: { } prototype }) continue;

            var site = SiteRef.From(callId);
            sink.Emit(new CallFact(
                callId,
                new RuntimeOpCallIdentity(new RuntimeOp(OpKind.MemoryBarrier, null)),
                CPrototypeSignatureSpec.FromHelperPrototype(prototype),
                DoesNotReturn: false,
                new FactCredential(Id, site, [site], ["helper-memory-barrier"])));
        }
    }
}

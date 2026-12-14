using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;

namespace Cpp2CS.Catalog.F11;

/// <summary>
/// 目录项 f11.constrained-direct-call（模板目录 §2.12；il2cpp-codegen-il2cpp.h；ECMA-335 III.2.1）：
/// 识别隐藏 MethodInfo 为 Constrained(constraint, declared) 的直接托管调用，
/// 产出 ManagedCallIdentity(ConstrainedDirect) 与 ManagedSignatureForm.Constrained。
/// </summary>
public sealed class ConstrainedDirectCallRecognizer : IRecognizer
{
    public string Id => "f11.constrained-direct-call";
    public string Family => "F11";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.HiddenMethodInfo is not { } hiddenVal)
                continue;

            if (vocabulary.Entity(hiddenVal) is not
                {
                    Kind: MetadataEntityKind.Constrained,
                    Type: { } constraint,
                    Method: { Method: { IsStatic: false, IsVirtual: true } } declared,
                })
                continue;

            var identity = new ManagedCallIdentity(
                declared,
                ManagedDispatchKind.ConstrainedDirect,
                Constraint: constraint);
            var spec = new ManagedSignatureSpec(declared, ManagedSignatureForm.Constrained, constraint);
            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                [SiteRef.From(callId)],
                ["constrained-hidden-method-info", "direct-constrained-call"]);

            sink.Emit(new CallFact(callId, identity, spec, DoesNotReturn: false, credential));
        }
    }
}

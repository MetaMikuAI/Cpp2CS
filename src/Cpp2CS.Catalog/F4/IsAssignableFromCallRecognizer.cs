using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F4;

/// <summary>
/// 目录项 f4.is-assignable-from-call（模板目录 §2.14、§2.17；il2cpp-codegen-il2cpp.h；ECMA-335 III.4.6）：
/// 识别静态目标类与对象类指针的 HelperKind.IsAssignableFrom(Class&lt;T&gt;, obj-&gt;klass) 直接调用，
/// 绑定为 OpKind.IsAssignableFrom。
/// </summary>
public sealed class IsAssignableFromCallRecognizer : IRecognizer
{
    public string Id => "f4.is-assignable-from-call";
    public string Family => "F4";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null)
                continue;

            var helper = vocabulary.Helper(callId);
            if (helper is not { Kind: HelperKind.IsAssignableFrom, Prototype: { } proto })
                continue;

            if (vocabulary.Argument(callId, 0) is not { } targetArg
                || vocabulary.Entity(targetArg) is not { Kind: MetadataEntityKind.Class, Type: not null, IsSlotAddress: false })
                continue;

            if (vocabulary.Argument(callId, 1) is not { } klassArg
                || !TypeHierarchyCheckRecognizer.TryKlassOwner(vocabulary, klassArg, out _))
                continue;

            var site = SiteRef.From(callId);
            var credential = new FactCredential(
                Id,
                site,
                [site],
                ["helper-is-assignable-from", "static-class-arg0", "object-klass-arg1"]);

            sink.Emit(new CallFact(
                callId,
                new RuntimeOpCallIdentity(new RuntimeOp(OpKind.IsAssignableFrom, null)),
                CPrototypeSignatureSpec.FromHelperPrototype(proto),
                DoesNotReturn: false,
                credential));
        }
    }
}

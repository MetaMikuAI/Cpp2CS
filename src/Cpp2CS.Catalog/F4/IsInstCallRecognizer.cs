using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F4;

/// <summary>
/// 目录项 f4.isinst-call（模板目录 §2.14；il2cpp-codegen-il2cpp.h:230-258；ECMA-335 III.4.6）：
/// 识别静态目标类的 HelperKind.IsInst(obj, Class&lt;T&gt;) 直接调用，绑定为 OpKind.IsInst(T)。
/// 数组元素动态类（array-&gt;klass-&gt;element_class）的 IsInst 不具备元数据类实体，留给 f7.array-element-type-check。
/// </summary>
public sealed class IsInstCallRecognizer : IRecognizer
{
    public string Id => "f4.isinst-call";
    public string Family => "F4";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null)
                continue;

            var helper = vocabulary.Helper(callId);
            if (helper is not { Kind: HelperKind.IsInst, Prototype: { } proto })
                continue;

            if (vocabulary.Argument(callId, 1) is not { } classArg
                || vocabulary.Entity(classArg) is not { Kind: MetadataEntityKind.Class, Type: { } targetType, IsSlotAddress: false })
                continue;

            var site = SiteRef.From(callId);
            var credential = new FactCredential(
                Id,
                site,
                [site],
                ["helper-isinst", "static-class-argument"]);

            sink.Emit(new CallFact(
                callId,
                new RuntimeOpCallIdentity(new RuntimeOp(OpKind.IsInst, targetType)),
                CPrototypeSignatureSpec.FromHelperPrototype(proto),
                DoesNotReturn: false,
                credential));
        }
    }
}

using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F1;

/// <summary>
/// 目录项 f1.metadata-inline-init（模板目录 §1.5、§2.5；il2cpp-codegen-il2cpp.cpp:112-115；口径 K3）：
/// 识别冷路径上的就地元数据初始化调用 il2cpp_codegen_initialize_runtime_metadata_inline(&amp;slot)，
/// 绑定为返回元数据的 InitializeRuntimeMetadata 运行时操作，其返回值在符号值模型中直接对应槽的元数据实体。
/// </summary>
public sealed class InlineMetadataInitRecognizer : IRecognizer
{
    public string Id => "f1.metadata-inline-init";
    public string Family => "F1";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null)
                continue;

            var helper = vocabulary.Helper(callId);
            if (helper is not { Kind: HelperKind.InitMetadata, ReturnsInitializedMetadata: true, Prototype: { } proto })
                continue;

            if (vocabulary.Argument(callId, 0) is not { } slotArg
                || !MetadataGuardRecognizer.IsMetadataSlotAddress(vocabulary, slotArg))
                continue;

            var site = SiteRef.From(callId);
            sink.Emit(new CallFact(
                callId,
                new RuntimeOpCallIdentity(new RuntimeOp(OpKind.InitializeRuntimeMetadata, null)),
                CPrototypeSignatureSpec.FromHelperPrototype(proto),
                DoesNotReturn: false,
                new FactCredential(Id, site, [site], ["helper-init-metadata-inline", "arg0-metadata-slot-address"])));
        }
    }
}

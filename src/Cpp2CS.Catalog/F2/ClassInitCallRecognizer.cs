using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F2;

/// <summary>
/// 目录项 f2.class-init-call（模板目录 §2.4；il2cpp-codegen-il2cpp.h:665-671）：
/// 识别未被内联为守卫菱形的直接类初始化 helper 调用（如未内联的 il2cpp_codegen_runtime_class_init_inline
/// 或独立 il2cpp_codegen_runtime_class_init），绑定为 RunClassConstructor(ownerType)。
/// </summary>
public sealed class ClassInitCallRecognizer : IRecognizer
{
    public string Id => "f2.class-init-call";
    public string Family => "F2";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null)
                continue;

            var helper = vocabulary.Helper(callId);
            if (helper is not { Kind: HelperKind.ClassInit, Prototype: { } proto })
                continue;

            if (IsInsideClassInitGuardColdArm(vocabulary, info.Block))
                continue;

            if (vocabulary.Argument(callId, 0) is not { } arg0
                || vocabulary.Entity(arg0) is not { Kind: MetadataEntityKind.Class, Type: { } ownerType })
                continue;

            var site = SiteRef.From(callId);
            sink.Emit(new CallFact(
                callId,
                new RuntimeOpCallIdentity(new RuntimeOp(OpKind.RunClassConstructor, ownerType)),
                CPrototypeSignatureSpec.FromHelperPrototype(proto),
                DoesNotReturn: false,
                new FactCredential(Id, site, [site], ["helper-class-init", "arg0-class-entity"])));
        }
    }

    private static bool IsInsideClassInitGuardColdArm(IVocabulary vocabulary, BlockId block)
    {
        var incoming = vocabulary.IncomingEdges(block);
        if (incoming.Count != 1 || vocabulary.IsExceptionalEdge(incoming[0]))
            return false;

        var predEdge = incoming[0];
        var predBlock = vocabulary.SourceBlock(predEdge);
        if (vocabulary.BranchIn(predBlock) is not { } predBranchId)
            return false;

        var pred = vocabulary.Branch(predBranchId).ConditionForEdge(predEdge);
        if (pred is not ({ Kind: ConditionKind.EqualZero } or { Kind: ConditionKind.BitZero }))
            return false;

        return vocabulary.LoadAccess(pred.Left) is { } flagRead
            && vocabulary.Location(flagRead) is RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.Class,
                Field: RuntimeFieldKind.ClassCctorFinishedOrNoCctor,
            };
    }
}

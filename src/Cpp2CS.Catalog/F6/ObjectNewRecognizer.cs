using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F6;

/// <summary>
/// 目录项 f6.object-new（模板目录 §2.8、§2.13；il2cpp_codegen_object_new → vm::Object::New）：
/// 识别对象分配 helper 调用，绑定为 OpKind.NewObject（与后续构造函数的配对交由效果与下降阶段完成）。
/// 若实参 0 尚未解析为具体类实体（如待拆分的合流类指针或动态泛型类），先以空类操作数收窄签名，
/// 后续轮次一旦实参 0 解析为具体类元数据实体再单调精化类操作数。
/// </summary>
public sealed class ObjectNewRecognizer : IRecognizer
{
    public string Id => "f6.object-new";
    public string Family => "F6";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedMethod is not null)
                continue;

            var refiningNullOperand = info.ResolvedOp is { Kind: OpKind.NewObject, Operand: null };
            if (info.ResolvedOp is not null && !refiningNullOperand)
                continue;

            var helper = vocabulary.Helper(callId);
            if (helper is not { Kind: HelperKind.ObjectNew, Prototype: { } proto })
                continue;

            TypeRef? allocatedType = vocabulary.Argument(callId, 0) is { } arg0
                && vocabulary.Entity(arg0) is { Kind: MetadataEntityKind.Class, IsSlotAddress: false, Type: { } t }
                ? t
                : null;

            if (refiningNullOperand && allocatedType is null)
                continue;

            var site = SiteRef.From(callId);
            var conditions = allocatedType is not null
                ? new[] { "helper-object-new", "arg0-class-entity" }
                : new[] { "helper-object-new", "arg0-pending-class" };

            sink.Emit(new CallFact(
                callId,
                new RuntimeOpCallIdentity(new RuntimeOp(OpKind.NewObject, allocatedType)),
                CPrototypeSignatureSpec.FromHelperPrototype(proto),
                DoesNotReturn: false,
                new FactCredential(Id, site, [site], conditions)));
        }
    }
}

using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F7;

/// <summary>
/// 目录项 f7.new-array（模板目录 §2.3、§2.23；il2cpp-codegen-il2cpp.h:715-721、cpp:204-207；ECMA-335 III.4.20）：
/// 识别数组分配 helper（SZArrayNew / ArrayNewSpecific / GenArrayNew / il2cpp_array_new_full），
/// 绑定为 OpKind.NewArray(arrayType)；当实参 0 尚待拆分或初始化而未解析时先以 null 占位并在后续轮次单调精化。
/// </summary>
public sealed class NewArrayRecognizer : IRecognizer
{
    public string Id => "f7.new-array";
    public string Family => "F7";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var call = vocabulary.Call(callId);
            if (!call.IsDirect || call.ResolvedMethod is not null)
                continue;

            var isRefining = call.ResolvedOp is { Kind: OpKind.NewArray, Operand: null };
            if (call.ResolvedOp is not null && !isRefining)
                continue;

            var helper = vocabulary.Helper(callId);
            if (helper is not { Kind: HelperKind.NewArray or HelperKind.NewArrayFull })
                continue;

            var isFull = helper.Kind == HelperKind.NewArrayFull;
            var arity = helper.Prototype?.ParameterCount ?? 2;
            if (arity is not (2 or 3))
                continue;
            if (arity == 3)
            {
                if (!isFull)
                    continue;
                if (vocabulary.Argument(callId, 2) is not { } lowerBounds
                    || vocabulary.Constant(lowerBounds) is not { RawBits: 0 })
                    continue;
            }

            ArrayRef? arrayType = null;
            if (vocabulary.Argument(callId, 0) is { } arg0
                && vocabulary.Entity(arg0) is { Kind: MetadataEntityKind.Class, Type: ArrayRef candidate, IsSlotAddress: false })
            {
                if (isFull == !candidate.IsVector)
                    arrayType = candidate;
                else
                    continue;
            }

            if (isRefining && arrayType is null)
                continue;

            CPrototypeSignatureSpec spec = arity == 3
                ? new(
                    [CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer],
                    CValueKind.IntegerOrPointer,
                    [0, 1])
                : new(
                    [CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer],
                    CValueKind.IntegerOrPointer);

            var identity = new RuntimeOpCallIdentity(new RuntimeOp(OpKind.NewArray, arrayType));
            var conditions = arrayType is not null
                ? new[] { isFull ? "helper-new-array-full" : "helper-new-array", "array-class-entity-resolved" }
                : new[] { isFull ? "helper-new-array-full" : "helper-new-array", "array-class-entity-pending" };
            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                [SiteRef.From(callId)],
                conditions);

            sink.Emit(new CallFact(callId, identity, spec, DoesNotReturn: false, credential));
        }
    }
}

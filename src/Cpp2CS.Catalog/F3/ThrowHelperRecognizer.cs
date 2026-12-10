using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F3;

/// <summary>
/// 目录项 f3.throw-helper（模板目录 §2.2、§2.19；il2cpp-codegen-il2cpp.h:50-54；il2cpp-codegen-il2cpp.cpp:368-411）：
/// 将未绑定的直接检查与异常抛出 helper 调用（NullCheck / Raise / Rethrow / Throw / 无参 GetException）
/// 绑定为对应的运行时操作与 C 原型签名。
/// </summary>
public sealed class ThrowHelperRecognizer : IRecognizer
{
    public string Id => "f3.throw-helper";
    public string Family => "F3";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null)
                continue;

            if (vocabulary.Helper(callId) is not { } helper)
                continue;

            RuntimeOp? op = null;
            CPrototypeSignatureSpec? spec = null;
            var doesNotReturn = false;
            string? conditionTag = null;

            switch (helper.Kind)
            {
                case HelperKind.NullCheck when helper.Prototype is { Operation: OpKind.NullCheck } proto:
                    op = new RuntimeOp(OpKind.NullCheck, null);
                    spec = CPrototypeSignatureSpec.FromHelperPrototype(proto);
                    doesNotReturn = false;
                    conditionTag = "helper-null-check";
                    break;

                case HelperKind.Raise:
                    op = new RuntimeOp(OpKind.Throw, null);
                    spec = helper.Prototype is { Operation: OpKind.Throw } raiseProto
                        ? CPrototypeSignatureSpec.FromHelperPrototype(raiseProto)
                        : new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer], null);
                    doesNotReturn = true;
                    conditionTag = "helper-raise";
                    break;

                case HelperKind.Rethrow when helper.Prototype is { Operation: OpKind.Rethrow } proto:
                    op = new RuntimeOp(OpKind.Rethrow, null);
                    spec = CPrototypeSignatureSpec.FromHelperPrototype(proto);
                    doesNotReturn = true;
                    conditionTag = "helper-rethrow";
                    break;

                case HelperKind.Throw when helper.Prototype is { Operation: OpKind.ThrowNew } proto && helper.ExceptionType is { } throwEx:
                    op = new RuntimeOp(OpKind.ThrowNew, throwEx);
                    spec = CPrototypeSignatureSpec.FromHelperPrototype(proto);
                    doesNotReturn = true;
                    conditionTag = "helper-throw-new";
                    break;

                case HelperKind.GetException when helper.Prototype is { Operation: OpKind.NewException, ParameterCount: 0 } proto && helper.ExceptionType is { } factoryEx:
                    op = new RuntimeOp(OpKind.NewException, factoryEx);
                    spec = CPrototypeSignatureSpec.FromHelperPrototype(proto);
                    doesNotReturn = false;
                    conditionTag = "helper-new-exception";
                    break;
            }

            if (op is null || spec is null || conditionTag is null)
                continue;

            var site = SiteRef.From(callId);
            sink.Emit(new CallFact(
                callId,
                new RuntimeOpCallIdentity(op),
                spec,
                doesNotReturn,
                new FactCredential(Id, site, [site], [conditionTag])));
        }
    }
}

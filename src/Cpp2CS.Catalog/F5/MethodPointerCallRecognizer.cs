using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F5;

/// <summary>
/// 目录项 f5.method-pointer-call（模板目录 §2.9、§2.10；il2cpp-codegen-il2cpp.h；ECMA-335 III.3.19）：
/// 识别经已知 MethodInfo.methodPointer 或方法指针实体执行的间接托管调用，
/// 产出 ManagedCallIdentity(MethodPointer)。
/// </summary>
public sealed class MethodPointerCallRecognizer : IRecognizer
{
    public string Id => "f5.method-pointer-call";
    public string Family => "F5";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var call = vocabulary.Call(callId);
            if (!call.IsIndirect || call.ResolvedMethod is not null || call.ResolvedOp is not null)
                continue;

            if (vocabulary.Target(callId) is not { } targetVal)
                continue;

            MethodRef? method = null;
            var involved = new List<SiteRef> { SiteRef.From(callId) };

            if (vocabulary.Entity(targetVal) is { Kind: MetadataEntityKind.MethodPointer, Method: { } directPtrMethod })
            {
                method = directPtrMethod;
            }
            else if (vocabulary.LoadAccess(targetVal) is { } ptrAccess
                && vocabulary.Location(ptrAccess) is RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.MethodInfo,
                    Field: RuntimeFieldKind.MethodPointer,
                    Base: var miVal,
                }
                && vocabulary.Entity(miVal) is { Kind: MetadataEntityKind.Method, Method: { } loadedMethod, IsSlotAddress: false })
            {
                method = loadedMethod;
                involved.Add(SiteRef.From(ptrAccess));
            }

            if (method is null)
                continue;

            var operands = vocabulary.ManagedOperands(callId, method);
            if (operands is null)
                continue;

            if (operands.HiddenMethodInfo is { } hiddenVal
                && vocabulary.Entity(hiddenVal) is { Kind: MetadataEntityKind.Method, Method: { } hiddenMethod }
                && !NativeBindings.MethodInstances.Equals(hiddenMethod, method))
                continue;

            var identity = new ManagedCallIdentity(method, ManagedDispatchKind.MethodPointer);
            var spec = new ManagedSignatureSpec(method);
            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                involved,
                ["method-info-pointer-target"]);

            sink.Emit(new CallFact(callId, identity, spec, DoesNotReturn: false, credential));
        }
    }
}

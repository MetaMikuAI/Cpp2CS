using Cpp2CS.Catalog.F5;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F11;

/// <summary>
/// 目录项 f11.generic-virtual-resolve（模板目录 §2.11；il2cpp-codegen-il2cpp.h:398-423；ECMA-335 III.4.2）：
/// 识别 HelperKind.GenericVirtualResolver(declMethod, requestedMethod) 直接调用，
/// 绑定为 RuntimeOp(OpKind.ResolveGenericVirtual, requestedMethod)。
/// </summary>
public sealed class GenericVirtualResolveRecognizer : IRecognizer
{
    public string Id => "f11.generic-virtual-resolve";
    public string Family => "F11";

    private static readonly CPrototypeSignatureSpec HelperSpec = new(
        [CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer],
        CValueKind.IntegerOrPointer);

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedMethod is not null || info.ResolvedOp is not null)
                continue;
            if (vocabulary.Helper(callId) is not { Kind: HelperKind.GenericVirtualResolver })
                continue;

            if (vocabulary.Argument(callId, 1) is not { } reqVal
                || vocabulary.Entity(reqVal) is not
                {
                    Kind: MetadataEntityKind.Method,
                    Method: { Method: { IsStatic: false, IsVirtual: true } } requested,
                    IsSlotAddress: false,
                }
                || requested.MethodArguments.Count == 0
                || requested.Method.Slot < 0)
                continue;

            if (vocabulary.Argument(callId, 0) is not { } declVal
                || vocabulary.LoadAccess(declVal) is not { } declAccess)
                continue;

            var declLoc = vocabulary.Location(declAccess);
            if (requested.Method.Owner.IsInterface)
            {
                if (declLoc is not RuntimeFieldLocation
                    {
                        Struct: RuntimeStructKind.VirtualInvokeData,
                        Field: RuntimeFieldKind.VirtualInvokeDataMethodInfo,
                        Base: var dataVal,
                    })
                    continue;
                if (vocabulary.CallResult(dataVal) is not { ResultIndex: 0, IsWriteBack: false, Call: var ifaceCall })
                    continue;
                if (vocabulary.Call(ifaceCall).ResolvedOp is not
                    {
                        Kind: OpKind.InterfaceInvokeData,
                        Operand: ValueTuple<object?, int> { Item1: DefinitionRef ifaceType, Item2: int slot },
                    }
                    || !TypeRefs.Representations.Equals(ifaceType, requested.DeclaringType)
                    || slot != requested.Method.Slot)
                    continue;
            }
            else
            {
                if (declLoc is not RuntimeFieldLocation
                    {
                        Struct: RuntimeStructKind.Class,
                        Field: RuntimeFieldKind.ClassVtableMethodInfo,
                        ConstantIndex: int slot,
                        Base: var klassVal,
                    }
                    || slot != requested.Method.Slot
                    || !VirtualCallRecognizer.TryKlassOwner(vocabulary, klassVal, out _))
                    continue;
            }

            var credential = new FactCredential(
                Id,
                SiteRef.From(callId),
                [SiteRef.From(callId), SiteRef.From(declAccess)],
                ["helper-generic-virtual-resolver", "requested-generic-virtual-method", "decl-slot-match"]);

            sink.Emit(new CallFact(
                callId,
                new RuntimeOpCallIdentity(new RuntimeOp(OpKind.ResolveGenericVirtual, requested)),
                HelperSpec,
                DoesNotReturn: false,
                credential));
        }
    }
}

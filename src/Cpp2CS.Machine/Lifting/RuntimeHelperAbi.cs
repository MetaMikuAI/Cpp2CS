using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Lifting;

/// <summary>按腰（W4/W6）将运行时 helper 原型换算为调用寄存器签名。</summary>
public static class RuntimeHelperAbi
{
    public static HelperPrototype? Find(RuntimeHelper helper) =>
        helper.Prototype ?? HelperPrototypes.Fixed(helper.Kind, helper.Detail, helper.ReturnsInitializedMetadata);

    public static CallSignature? Signature(RuntimeHelper helper, CallingConvention convention) =>
        Find(helper) is { } prototype ? convention.PrototypeSignature(prototype) : null;
}

/// <summary>接口慢路径查找的三项原生实参与 VirtualInvokeData* 结果。</summary>
public sealed record InterfaceLookupOperands(Expr Receiver, Expr Contract, Expr Slot, Variable Data)
{
    public static CallSignature Signature(CallingConvention convention) =>
        convention.PrototypeSignature(HelperPrototypes.Fixed(HelperKind.InterfaceLookup)!);

    public static InterfaceLookupOperands? Bind(Call call, CallingConvention convention, bool conservative = false)
    {
        var signature = Signature(convention);
        if (signature.Capture(call, conservative) is not [var receiver, var contract, var slot]
            || call.Defines.Length != call.Results.Length || !conservative && call.Results.Length != 1) return null;
        var at = Array.IndexOf(call.Results, signature.Results[0]);
        return at >= 0 && at == Array.LastIndexOf(call.Results, signature.Results[0]) && call.Defines[at].Width == 64
            ? new(receiver, contract, slot, call.Defines[at]) : null;
    }
}

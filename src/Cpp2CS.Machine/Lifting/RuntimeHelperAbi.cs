using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Lifting;

/// <summary>按腰（W4/W6）将已证固定原型的运行时 helper 换算为调用寄存器签名。读取列表既用于 SSA 捕获，也用于按来源取回实参。</summary>
public static class RuntimeHelperAbi
{
    public static HelperPrototype? Find(RuntimeHelper helper, IPlatformImports? platformImports = null) =>
        helper.Prototype
        ?? (helper.Kind == HelperKind.Import && helper.Detail is { } imp ? platformImports?.ImportHelperPrototype(imp) : null)
        ?? HelperPrototypes.Fixed(helper.Kind, helper.Detail, helper.ReturnsInitializedMetadata);

    public static CallSignature? Signature(RuntimeHelper helper, CallingConvention convention, IPlatformImports? platformImports = null) =>
        Find(helper, platformImports) is { } prototype ? convention.PrototypeSignature(prototype) : null;
}

/// <summary>对象重载的三项原生实参与一个 VirtualInvokeData* 结果。探查运行时导出时保守调用模型还会捕获额外寄存器。</summary>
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

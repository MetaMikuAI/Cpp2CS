using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Calls;

/// <summary>从 callvirt 或 ldvirtftn 的实际操作数找回同一接收者、方法槽和原生查找。查找的异常与求值次序由调用方核实。</summary>
internal static class DispatchLookupSource
{
    internal readonly record struct Source(Call Lookup, Call? InterfaceLookup, Sym Receiver, int? DelegatePointer = null);

    internal static Source? Of(Call call, MethodAnalysis analysis, TypeOracle oracle)
    {
        if (call.Kind == CallKind.Direct) return ForDelegate(call, analysis, oracle);
        if (call.Kind is not (CallKind.Indirect or CallKind.TailIndirect)
            || call.Op?.Kind is not (null or OpKind.CallInterface or OpKind.CallGenericVirtual or OpKind.InvokeVirtualGeneric)
            || call.Op is null && call.Resolved is null
            || analysis.Environment.Shape(call).Signature is not { This: { } self, MethodInfo: { } info }
            || oracle.Callee(call) is not { Method: { IsStatic: false, IsVirtual: true } } callee) return null;
        var values = analysis.Values;
        var operands = values.Operands(call);
        if (operands.Count == 0) return null;
        var arguments = values.Arguments(call);
        var receiver = SymTable.Resolve(values.ArgumentContent(call, self, arguments));
        if (receiver is UnknownSym or UndefSym) return null;
        var invoker = call.Op?.Kind == OpKind.InvokeVirtualGeneric;
        // invoker 的三个原生位置（invoker_method、virtualMethodPointer、MethodInfo）已一起验证，
        // 拆包后的 Target 保留原始查找结果。普通间接调用的 Target 则仍是读取的方法指针。
        var result = invoker ? operands[0] as ResultSym : FromField(operands[0], VtableField.MethodPointer, oracle);
        if (result is not { Index: 0 }) return null;
        var lookup = result.Site;
        if (lookup.Op?.Kind == OpKind.InterfaceInvokeData)
        {
            if (call.Op?.Kind == OpKind.CallGenericVirtual || callee.Method.GenericParameters.Count != 0
                || !InterfaceMatches(lookup, receiver, callee, oracle) || !invoker && !oracle.InterfaceMethodInfo(call, callee, result)) return null;
            return new(lookup, null, receiver);
        }
        if (lookup.Op is not { Kind: OpKind.ResolveGenericVirtual, Operand: MethodRef requested } || call.Op?.Kind == OpKind.CallInterface
            || requested.MethodArguments.Count == 0 || !NativeBindings.MethodInstances.Equals(callee, requested)
            || values.Operands(lookup) is not [_, ReadSym { Width: 64 } declaration, EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef actual } }, ..]
            || !NativeBindings.MethodInstances.Equals(requested, actual)) return null;
        if (!invoker && !ReferenceEquals(values.BoundInput(call, info, MachineSignature.MethodInfoIndex)?.Value, result)) return null;
        if (requested.Method.Owner.IsInterface)
            return FromField(declaration, VtableField.MethodInfo, oracle) is { } fromInterface && InterfaceMatches(fromInterface.Site, receiver, requested, oracle)
                ? new(lookup, fromInterface.Site, receiver) : null;
        var (root, slotOffset, index, _) = oracle.Decompose(declaration.Address);
        return index is null && oracle.RuntimeLayout.VtableEntryAt(slotOffset) is (var slot, VtableField.MethodInfo) && slot == requested.Method.Slot
            && ReferenceEquals(oracle.ClassOwner(root), receiver) && oracle.TypeOf(receiver) is { } owner
            && oracle.Types.IsAssignable(owner, requested.DeclaringType) ? new(lookup, null, receiver) : null;
    }

    // 运行时委托构造的 IntPtr 实参必须来自同一接收者同一接口槽的 MethodInfo。
    // 方法实体本身不足以区分 ldftn、ldvirtftn 或另一次查找。
    private static Source? ForDelegate(Call call, MethodAnalysis analysis, TypeOracle oracle)
    {
        if (call.Op is not null || oracle.Callee(call) is not { Method.Name: ".ctor" } constructor
            || analysis.Environment.Shape(call).Signature is not { } signature) return null;
        var values = analysis.Values;
        var arguments = values.Arguments(call);
        var contents = signature.Arguments.Select(a => values.ArgumentContent(call, a, arguments)).ToArray();
        if (oracle.ConstructedDelegate(constructor, signature, contents) is not BoundDelegateTarget { Binding: DelegateBinding.VirtualInstance } target
            || TypeOracle.AllocatedReceiver(constructor, signature, contents) is not { } allocation
            || oracle.ClassOperand(allocation.Site) is not { } allocated || !TypeRefs.SameInstantiation(allocated, constructor.DeclaringType)
            || signature.Arguments[2] is not { Transfer: Transfer.Value } pointer) return null;
        var index = pointer.PointerArgumentIndex(call, oracle.Types.Layouts.DataLayout);
        if (index < 0 || FromField(contents[2], VtableField.MethodInfo, oracle) is not { } result) return null;
        var receiver = SymTable.Resolve(contents[1]);
        return receiver is not (UnknownSym or UndefSym) && !target.Method.Method.IsStatic && target.Method.Method.IsVirtual
            && target.Method.Method.GenericParameters.Count == 0 && InterfaceMatches(result.Site, receiver, target.Method, oracle)
            ? new(result.Site, null, receiver, index) : null;
    }

    private static bool InterfaceMatches(Call lookup, Sym receiver, MethodRef method, TypeOracle oracle) =>
        oracle.InterfaceSlot(lookup, receiver) is { } entry
        && DispatchResolution.Slot(entry.Contract, entry.Slot, interfaceOnly: true, methodArguments: method.MethodArguments) is { } declared
        && NativeBindings.MethodInstances.Equals(declared, method);

    // VirtualInvokeData 的两个字段必须来自同一次查找的首个返回值。泛型虚方法解析直接返回 MethodInfo，只在其 virtualMethodPointer 位置提供代码指针。
    internal static ResultSym? FromField(Sym? value, VtableField expected, TypeOracle oracle)
    {
        return value is not null && SymTable.Resolve(value) is ReadSym { Order: MemoryOrder.None } read
            && read.Width == oracle.Types.Layouts.DataLayout.PointerBits
            && oracle.Decompose(read.Address) is (ResultSym source, var offset, null, _)
            && ResultField(source, offset, oracle.RuntimeLayout) == expected ? source : null;
    }

    internal static VtableField? ResultField(Sym root, long offset, RuntimeStructLayout runtimeLayout) => root switch
    {
        ResultSym { Index: 0, Site.Op.Kind: OpKind.InterfaceInvokeData } => runtimeLayout.InvokeDataField(offset),
        ResultSym { Index: 0, Site.Op.Kind: OpKind.ResolveGenericVirtual } when offset == runtimeLayout.MethodVirtualPointer => VtableField.MethodPointer,
        _ => null,
    };
}

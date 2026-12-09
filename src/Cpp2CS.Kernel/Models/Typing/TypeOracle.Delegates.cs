using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

public abstract record DelegateTarget;
public sealed record BoundDelegateTarget(MethodRef Method, DelegateBinding Binding) : DelegateTarget;
public sealed record SelectedDelegateTarget(Sym Condition, DelegateTarget True, DelegateTarget False) : DelegateTarget;

public sealed partial class TypeOracle
{
    /// <summary>只有实际调用是当前闭合委托的运行时构造，才能用 ldftn 或 ldvirtftn 表示入口指针。</summary>
    internal DelegateTarget? ConstructedDelegate(MethodRef constructor, MachineSignature signature, IReadOnlyList<Sym> contents)
    {
        if (signature.Arguments is not [{ Index: -1 }, { Index: 0 }, { Index: 1 }] || contents is not [_, var receiver, var pointer]
            || constructor.DeclaringType is not DefinitionRef type || !DelegateFacts.IsRuntimeMethod(constructor.Method)
            || DelegateFacts.Constructor(type) is not { } declared || !declared.SameInstantiation(constructor)) return null;
        return DelegateTargetOf(pointer, receiver);
    }

    /// <summary>委托绑定的目标及选择条件；每个分支都必须有直接方法或虚表槽的证据。</summary>
    public DelegateTarget? DelegateTargetOf(Sym pointer, Sym receiver)
    {
        pointer = SymTable.Resolve(pointer);
        if (pointer is EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef method } })
        {
            if (!method.Method.IsStatic && method.DeclaringType is DefinitionRef { Definition.IsInterface: true }) return null;
            return new BoundDelegateTarget(method, method.Method.IsStatic ? DelegateBinding.Static : DelegateBinding.ClosedInstance);
        }
        if (pointer is OpSym { Op.Kind: OperatorKind.Select, Args: [var condition, var yes, var no] }
            && DelegateTargetOf(yes, receiver) is { } taken && DelegateTargetOf(no, receiver) is { } fallthrough)
            return new SelectedDelegateTarget(condition, taken, fallthrough);
        return VirtualMethod(pointer, receiver, VtableField.MethodInfo) is { } dispatched ? new BoundDelegateTarget(dispatched, DelegateBinding.VirtualInstance) : null;
    }
}

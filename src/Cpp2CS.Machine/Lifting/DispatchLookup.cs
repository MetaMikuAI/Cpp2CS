using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Lifting;

/// <summary>分派字段读取的物理来源。地址形态与 lookup 结果的 SSA 身份分别核实。</summary>
public static class DispatchLookup
{
    // 只穿过 64 位寄存器副本。内存读取须沿用同一个 SSA 值，不能把后来从相同地址的另一次读取视作同一对象。
    public static Expr? Source(Expr value, IReadOnlyDictionary<Variable, Expr> definitions)
    {
        if (value is Symbol { Width: 64 }) return value;
        if (value is not Use { Width: 64 } input || ExprMap.CopySource(input, u => definitions.GetValueOrDefault(u.Variable)) is not (var source, var definition)
            || definition is not null && ExprMap.Walk(definition).Any(e => e is Unknown or Use { Variable.Version: < 0 })) return null;
        return definition is Symbol symbol ? symbol : source;
    }

    public static (Expr Basis, long Offset)? Field(Expr expanded)
    {
        if (expanded is not Load { Width: 64, Address.Width: 64 } load) return null;
        var address = AddressForm.Decompose(load.Address, 64);
        return address is { Root: { Width: 64 } root, Terms: [] } ? (root, address.Offset) : null;
    }

    public static Use? FieldBase(Expr expanded, int offset) =>
        Field(expanded) is (Use result, var displacement) && displacement == offset ? result : null;

    private static (Expr Receiver, int Slot)? VtableMember(RuntimeStructLayout layout, Expr pointer, VtableField expected) =>
        Field(pointer) is (Load { Width: 64, Address.Width: 64 } klass, var offset)
        && layout.VtableEntryAt(offset) is (var slot, var member) && member == expected ? (klass.Address, slot) : null;

    // 已有签名时只取其 this。无签名的原生分派只能使用后端保证不受隐藏返回缓冲影响的位置。
    public static AbiPiece? ReceiverPiece(Call call, AbiPiece? unbound, MachineSignature? signature)
    {
        if (signature is not null) return signature.ReceiverPointer(call.Target.Width);
        return call.Resolved is null && unbound is { Register.Bank: Bank.Gpr or Bank.Stack } && unbound.Width == call.Target.Width ? unbound : null;
    }

    public static (int Slot, Expr Input)? VirtualSlot(RuntimeStructLayout layout, Call call, IReadOnlyDictionary<Variable, Expr> definitions, AbiPiece? self)
    {
        if (call.Kind is not (CallKind.Indirect or CallKind.TailIndirect) || call.Target.Width != 64
            || call.Sources.Length != call.Arguments.Length || self is not { Register.Bank: Bank.Gpr } || self.Width != call.Target.Width
            || self.CapturedPointerIndex(call) is not (>= 0 and var index)
            || Source(call.Arguments[index], definitions) is not { } receiver) return null;
        var target = ExprMap.Expand(call.Target, definitions, 32, (receiver as Use)?.Variable);
        return VtableMember(layout, target, VtableField.MethodPointer) is { } entry && ExprMap.SameSource(entry.Receiver, receiver) ? (entry.Slot, call.Arguments[index]) : null;
    }

    public static Expr? DeclaringReceiver(RuntimeStructLayout layout, Expr slotMethod, MethodRef method) =>
        !method.Method.Owner.IsInterface && VtableMember(layout, slotMethod, VtableField.MethodInfo) is { } entry
        && entry.Slot == method.Method.Slot ? entry.Receiver : null;

    public static (object?, int) InterfaceSlot(Expr owner, int slot) =>
        (owner is Symbol { Kind: SymbolKind.Class, Value: DefinitionRef { Definition.IsInterface: true } itf } ? itf : null, slot);
}

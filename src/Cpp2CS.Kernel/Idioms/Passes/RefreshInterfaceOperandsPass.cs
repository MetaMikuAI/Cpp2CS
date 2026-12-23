using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

/// <summary>接口查找认出来时，接口或槽号可能还是合流值；定下来之后补到查找和用它结果的调用上。</summary>
internal static class RefreshInterfaceOperandsPass
{
    internal static bool RefreshInterfaceOperands(this IdiomState state)
    {
        var changed = false;
        var lookups = new Dictionary<Variable, (object?, int)>();
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call { Op: { Kind: OpKind.InterfaceInvokeData, Operand: ValueTuple<object?, int> known }, Arguments: [_, var iface, var number, ..], Defines: [var result] } data)
                {
                    var operand = (known.Item1 ?? (state.defs.Expand(iface) is Symbol { Kind: SymbolKind.Class } itf ? itf.Value : null),
                        known.Item2 == InterfaceLookups.ChosenSlot && state.defs.Pure(number) is Const slot ? (int)slot.Value : known.Item2);
                    lookups[result] = operand;
                    if (operand == known) continue;
                    block.Statements[i] = data with { Op = new RuntimeOp(OpKind.InterfaceInvokeData, operand) };
                    state.interfaceData[result] = operand;
                    changed = true;
                }

        // 调用可能在后一轮才拆到查找的路径上，那时查找早已补过。
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call { Op: { Kind: OpKind.CallInterface, Operand: ValueTuple<object?, int> known } } call && (known.Item1 is null || known.Item2 == InterfaceLookups.ChosenSlot) && state.defs.Expand(call.Target) is Load { Address: var address }
                    && SplitPass.Split(address) is (Use { Variable: var data }, 0) && lookups.TryGetValue(data, out var operand) && operand != known)
                {
                    block.Statements[i] = call with { Op = new RuntimeOp(OpKind.CallInterface, operand) };
                    changed = true;
                }
        return changed;
    }
}

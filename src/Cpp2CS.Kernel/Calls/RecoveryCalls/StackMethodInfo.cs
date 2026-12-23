using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;

namespace Cpp2CS.Recovery.Calls;

/// <summary>
/// 隐藏的 MethodInfo 是最后一个实参，寄存器放不下时经栈传递。调用的签名未知时，栈上哪些字节是实参也未知，要反过来由 MethodInfo 指名：
/// 存进栈的方法实体，按它自己的签名 MethodInfo 恰好落在这个位置，且每条路径上到达这次调用的都是它，就补成调用的实参，
/// 之后与经寄存器传入的 MethodInfo 用同一套规则核实。须在内存提升之前做：签名未知的调用不读栈，提升会删去这条写入。
/// </summary>
internal static class StackMethodInfo
{
    public static bool Attach(MachineFunction function, Func<Call, CallShape> shapes, IManagedAbi abi)
    {
        var stored = function.Blocks.SelectMany(b => b.Statements).OfType<Store>()
            .Select(s => s.Value is Symbol { Kind: SymbolKind.Method, Value: MethodRef method } ? method : null).OfType<MethodRef>().Distinct()
            .Select(m => (Method: m, Position: abi.Machine(m, out _)?.MethodInfo?.Register))
            .Where(m => m.Position is { Bank: Bank.Stack }).Select(m => (m.Method, Position: m.Position!.Value)).ToArray();
        if (stored.Length == 0) return false;
        FrameModel? model = null;
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op: null, Resolved: null, Kind: CallKind.Direct or CallKind.Tail, StackPointer: { } pointer } call
                    || shapes(call) is not { Signature: null } shape) continue;
                model ??= new(function, new CallMemoryEffects(shapes, abi));
                if (model.Slot(pointer) is not { } sp) continue;
                var start = sp + abi.Convention.CallStackArgumentOffset(abi.DataLayout, call.Kind == CallKind.Tail);
                var named = stored.Where(m => (shape.Candidates.Count == 0 || shape.Candidates.Any(c => c.Method == m.Method.Method))
                    && model.Reach(block, i, start + m.Position.Index, 8) is { Complete: true } reach
                    && reach.Stores.All(s => s.Value is Symbol { Kind: SymbolKind.Method, Value: MethodRef value } && value == m.Method)).ToArray();
                if (named is not [var (method, position)]) continue;
                block.Statements[i] = call with { Arguments = [.. call.Arguments, new Symbol(SymbolKind.Method, method)], Sources = [.. call.Sources, position] };
                changed = true;
            }
        return changed;
    }
}

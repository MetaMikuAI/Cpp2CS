using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;

namespace Cpp2CS.Recovery.Calls;

/// <summary>
/// 隐藏的 MethodInfo 是最后一个实参，寄存器放不下时经栈传递。调用的签名未知时，栈上哪些字节是实参也未知，要反过来由 MethodInfo 指名：
/// 存进栈的方法实体，按它自己的签名 MethodInfo 恰好落在这个位置，且每条路径上到达这次调用的都是它，就补成调用的实参，
/// 之后与经寄存器传入的 MethodInfo 用同一套规则核实。须在内存提升之前做：签名未知的调用不读栈，提升会删去这条写入。
/// 传出实参区由各次调用共用，留在里面的可能是给上一次调用的实参：写入与这次调用之间隔着别的调用时不算。
/// 方法实体也可以是普通实参（方法句柄）：入口登记了候选时定义须是其中之一，实例之后另行核实；没有候选可核对时，
/// 须由被调方自己的机器码证明它把这个位置的输入当作 MethodInfo 使用。
/// </summary>
internal static class StackMethodInfo
{
    /// <param name="consumes">给定入口的函数把栈实参区中这个偏移处的输入当作 MethodInfo 使用。</param>
    public static bool Attach(MachineFunction function, Func<Call, CallShape> shapes, IManagedAbi abi, Func<ulong, int, bool> consumes)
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
                if (block.Statements[i] is not Call { Op: null, Resolved: null, Kind: CallKind.Direct or CallKind.Tail, StackPointer: { } pointer, Target: Const target } call
                    || shapes(call) is not { Signature: null } shape) continue;
                model ??= new(function, new CallMemoryEffects(shapes, abi));
                if (model.Slot(pointer) is not { } sp) continue;
                var start = sp + abi.Convention.CallStackArgumentOffset(abi.DataLayout, call.Kind == CallKind.Tail);
                var named = stored.Where(m => (shape.Candidates.Count == 0 || shape.Candidates.Any(c => c.Method == m.Method.Method))
                    && model.Reach(block, i, start + m.Position.Index, 8) is { Complete: true } reach && Passed(function, block, i, reach.Stores)
                    && reach.Stores.All(s => s.Value is Symbol { Kind: SymbolKind.Method, Value: MethodRef value } && value == m.Method)
                    && (shape.Candidates.Count > 0 || consumes(target.Value, m.Position.Index))).ToArray();
                if (named is not [var (method, position)]) continue;
                block.Statements[i] = call with { Arguments = [.. call.Arguments, new Symbol(SymbolKind.Method, method)], Sources = [.. call.Sources, position] };
                changed = true;
            }
        return changed;
    }

    /// <summary>
    /// 从调用往回，每条路径都先遇到这些写入之一，中间没有别的调用。经异常边进入的块之前是没有正常返回的调用。
    /// </summary>
    private static bool Passed(MachineFunction function, Block block, int index, IReadOnlyList<Store> stores)
    {
        var visited = new HashSet<Block>();
        var pending = new Stack<(Block Block, int End)>([(block, index)]);
        while (pending.TryPop(out var current))
        {
            var i = current.End - 1;
            while (i >= 0 && current.Block.Statements[i] is not Call && !(current.Block.Statements[i] is Store store && stores.Contains(store))) i--;
            if (i >= 0 && current.Block.Statements[i] is Call || i < 0 && current.Block == function.EntryBlock) return false;
            if (i >= 0) continue;
            foreach (var predecessor in current.Block.Predecessors)
                if (!predecessor.NormalSuccessors.Contains(current.Block)) return false;
                else if (visited.Add(predecessor)) pending.Push((predecessor, predecessor.Statements.Count));
        }
        return true;
    }

    /// <summary>
    /// 函数从入口处的帧偏移 slot 取出一个指针，并读取它的声明类或泛型上下文字段：把它当 MethodInfo 解引用。
    /// 生成代码不会解引用方法句柄实参。编译器会把实参槽复用成局部变量，因此取出的须是入口时的内容：
    /// 每条路径上到那次读取为止都没有写入，槽的地址也从不逃逸。
    /// </summary>
    internal static bool Dereferences(MachineFunction function, long slot, RuntimeStructLayout layout, IFrameCallEffects effects)
    {
        if (!function.Blocks.SelectMany(b => b.Statements).SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).Any(e => e is Load { Width: 64 })) return false;
        var model = new FrameModel(function, effects);
        if (model.Escaped(slot, 8)) return false;
        var definitions = new Dictionary<Variable, Expr>();
        var inputs = new HashSet<Variable>();
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Define define)
                {
                    definitions[define.Target] = define.Value;
                    if (Input(define.Value, block, i)) inputs.Add(define.Target);
                }
        var full = new Idioms.Expansion(v => inputs.Contains(v) ? null : definitions.GetValueOrDefault(v));
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                foreach (var load in ExprMap.Operands(block.Statements[i]).SelectMany(ExprMap.Walk).OfType<Load>())
                    if (load.Width == 64 && Idioms.InterfaceDispatchPass.Linear(full.Of(load.Address)) is var (field, terms)
                        && (field == (ulong)layout.MethodKlass || field == (ulong)layout.MethodRgctxData) && terms.ToArray() is [{ Key: var root, Value: 1 }]
                        && (root is Use { Width: 64, Variable: var held } ? inputs.Contains(held) : Input(root, block, i))) return true;
        return false;

        bool Input(Expr value, Block block, int index) => value is Load { Width: 64 } read && model.Slot(read.Address) == slot
            && model.Reach(block, index, slot, 8) is { Stores.Count: 0, FromEntry: true, Clobber: null, Exhausted: false };
    }
}

using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Convert = Cpp2CS.Ir.Convert;

namespace Cpp2CS.Idioms;

/// <summary>异常暂存栈的 push 后立即 peek：下标相同的栈数组写入与读取之间没有其他写入时，读取即写入的 SSA 值。</summary>
internal static class ExceptionStackValues
{
    private static Expr Strip(Expr value) => value is Convert c ? Strip(c.Operand) : value;

    /// <summary>
    /// 栈深是常量的路径：下标在帧提升之后才折叠成常量，读写都落在提升时没有划出单元的固定帧槽上，留着就没有托管表达。
    /// 这时按帧模型再转发一次。所有写入都属于某个单元时不做，单元内的读写由提升决定；残留的读写碰到已提升的单元时也不做：
    /// 那个单元的写入已经变成 SSA 值，帧模型看不见，会转发到过期的写入。
    /// </summary>
    public static bool FixedSlots(MachineFunction function, MemoryLayout layout, IFrameCallEffects effects, (long Start, long End)? privateHome,
        Func<long, (LocalSpace Space, long Offset)>? resolve = null)
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        (LocalSpace Space, long Offset) At(long offset) => resolve?.Invoke(offset) ?? (LocalSpace.Frame, offset);
        bool Promoted(long offset, int bytes) => At(offset) is var (space, start)
            && layout.Cells.Any(c => c.Promoted && c.Space == space && c.Start < start + bytes && start < c.Start + c.Size);
        if (!statements.Any(s => s is Store { Target: FrameAddress target } store
            && At(target.Offset) is var (space, start) && layout.Find(space, start, store.Value.Width / 8) is null)) return false;
        if (statements.OfType<Store>().Any(s => s.Target is FrameAddress target && Promoted(target.Offset, s.Value.Width / 8))
            || statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).Any(e => e is Load { Address: FrameAddress from } load && Promoted(from.Offset, load.Width / 8))) return false;
        return FrameForwarding.Run(function, effects, privateHome);
    }

    /// <summary>
    /// 活动异常栈的 top()：data[size - 1] 的下标是常量的 φ，读取按入边分别取到达的写入，换成值的 φ。
    /// 下标为负的入边上栈是空的，读到的是未定义内容，这条入边上取 0。
    /// </summary>
    public static bool SelectedSlots(MachineFunction function, IFrameCallEffects effects, Func<Variable> fresh)
    {
        var stacks = new ActiveExceptionStacks(function, effects);
        long? Constant(Variable variable) => stacks.Value(variable) is Const c ? c.Signed : null;
        FrameModel? model = null;
        var changed = false;
        foreach (var block in function.Blocks)
        {
            var phis = block.Statements.OfType<Phi>().ToDictionary(p => p.Target);
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Define { Value: Load { Width: 64, Address: var address } } load
                    || stacks.At(address) is not { Root: var buffer, Index: Use index } || !phis.TryGetValue(index.Variable, out var phi)
                    || phi.Sources.Any(source => Constant(source) is null)) continue;
                // 从块首到读取之间不能有改变内存的语句。
                if (block.Statements.Take(i).Any(s => s is Store or Call)) continue;
                model ??= new FrameModel(function, effects);
                var sources = new Variable?[phi.Sources.Length];
                var known = true;
                for (var k = 0; k < sources.Length && known; k++)
                {
                    var slot = Constant(phi.Sources[k])!.Value;
                    if (slot < 0)
                    {
                        // 只有异常栈的下标可以为负（空栈）。
                        known = stacks.Holds(buffer);
                        continue;
                    }
                    var predecessor = block.Predecessors[k];
                    var reach = model.Reach(predecessor, predecessor.Statements.Count, buffer + slot * 8, 8);
                    known = reach.Complete && reach.Stores is [{ Value: Use { Width: 64 } use }] && Available(use.Variable, predecessor);
                    if (known) sources[k] = ((Use)reach.Stores[0].Value).Variable;
                }
                if (!known || sources.All(s => s is null)) continue;
                for (var k = 0; k < sources.Length; k++)
                {
                    if (sources[k] is not null) continue;
                    var predecessor = block.Predecessors[k];
                    var undefined = fresh();
                    var at = predecessor.Statements.LastOrDefault() is Jump or Branch ? predecessor.Statements.Count - 1 : predecessor.Statements.Count;
                    predecessor.Statements.Insert(at, new Define(load.Address, undefined, Expr.C(0, 64)));
                    sources[k] = undefined;
                }
                var selected = fresh();
                block.Statements[i] = load with { Value = new Use(selected, 64) };
                block.Statements.Insert(block.Statements.TakeWhile(s => s is Phi).Count(), new Phi(load.Address, selected, sources!));
                changed = true;
                model = null;
                i++;
            }
        }
        return changed;

        bool Available(Variable variable, Block at)
        {
            var dominators = Dominators.Compute(function);
            var home = function.Blocks.FirstOrDefault(b => b.Statements.Any(s => s is Define d && d.Target == variable || s is Phi p && p.Target == variable || s is Call c && c.Defines.Contains(variable)));
            return home is not null && dominators.Dominates(home.Index, at.Index);
        }
    }

    /// <param name="layout">内存提升之后运行时的单元划分：已提升的槽是 SSA 值，数组的边界和看不见的写入要从这里看。</param>
    public static bool Run(MachineFunction function, IFrameCallEffects effects, MemoryLayout? layout = null)
    {
        var stacks = new ActiveExceptionStacks(function, effects, layout);
        Expr Depth(Expr index)
        {
            index = Strip(index);
            if (index is Binary { Op: BinOp.Sub, Right: Const after } sub
                && Strip(sub.Left) is Binary { Op: BinOp.Add, Right: Const before } add && before.Value == after.Value) return Depth(add.Left);
            // 长度字段放在栈槽时每次使用都重新读取：同一个槽的读取是同一个下标，前提是两次读取之间没有写它（见下面的回溯）。
            return index is Use use && stacks.Value(use.Variable) is { } read && Strip(read) is Load { Address: FrameAddress } field ? field : index;
        }
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>().ToArray())
                {
                    // 数组的地址传出去之后，或者可能有元素已经提升，中间的写入就看不全了。
                    if (load.Width != 64 || stacks.At(load.Address) is not { Root: var buffer, Index: { } offset } || !stacks.Holds(buffer)
                        || stacks.Exposed(buffer, buffer + 8) || stacks.Hidden(buffer, stacks.End(buffer))) continue;
                    var index = Depth(stacks.Expand(offset));
                    var current = block;
                    var at = i - 1;
                    Store? push = null;
                    var seen = new HashSet<Block>();
                    var steps = 0;
                    var stale = false;
                    while (push is null && !stale && steps < 32 && seen.Add(current))
                    {
                        for (; at >= 0 && push is null && !stale; at--, steps++)
                        {
                            if (current.Statements[at] is not Store store) continue;
                            if (stacks.At(store.Target) is { Index: not null } target && target.Root == buffer) push = store;
                            else stale = stacks.MayWrite(store, buffer)
                                || index is Load { Address: FrameAddress length } && store.Target is FrameAddress written && written.Offset == length.Offset;
                        }
                        if (stale) break;
                        if (push is not null || current.Predecessors is not [var previous] || !previous.NormalSuccessors.Contains(current)) break;
                        current = previous;
                        at = current.Statements.Count - 1;
                    }
                    if (push is not { Value: { Width: 64 } value } || stacks.At(push.Target) is not { Index: { } pushed } || Depth(stacks.Expand(pushed)) != index
                        || ExprMap.Walk(value).Any(e => e is Load)) continue;
                    statement = ExprMap.MapOperands(statement, e => ExprMap.Map(e, part => part == load ? value : null));
                    block.Statements[i] = statement;
                    changed = true;
                }
            }
        return RemoveUnreadPushes(function, changed ? new ActiveExceptionStacks(function, effects, layout) : stacks, []) || changed;
    }

    /// <summary>
    /// 活动异常栈的内容只有 top() 才读取；所有读取都换成值或根本没有读取时，push 不再被观察。
    /// 下标写入和长度已知时折叠成固定偏移的写入都算 push；后者连同不再使用的长度，删到上方第一个还可能被读到的位置为止。
    /// </summary>
    /// <param name="known">读取已经换掉的数组：长度已知的 push 没有下标，从写入本身认不出基址。</param>
    private static bool RemoveUnreadPushes(MachineFunction function, ActiveExceptionStacks stacks, IEnumerable<long> known)
    {
        var removed = false;
        var indexed = stacks.IndexedWrites.ToHashSet();
        foreach (var buffer in indexed.Concat(known).Distinct().ToArray())
        {
            if (!stacks.Holds(buffer) || stacks.Observed(buffer)) continue;
            var above = stacks.Above(buffer);
            // 下标不定的 push 可能写到任何一个元素：上方第一个可能被读到的位置要已经在数组之外。
            if (indexed.Contains(buffer) && above < stacks.End(buffer)) continue;
            // 入口 SP 之上的固定写入可能是尾调用的栈实参。
            bool Written(Stmt statement) => statement is Store store && stacks.At(store.Target) is { } target
                && (target.Varies ? target.Root == buffer : target.Root >= buffer && target.Root < Math.Min(above, 0));
            // 跨过上方被读取位置的宽写入，不只是这个数组的内容。
            if (function.Blocks.SelectMany(b => b.Statements).Any(s => Written(s) && s is Store { Target: FrameAddress field } wide
                && field.Offset + wide.Value.Width / 8 > above)) continue;
            foreach (var block in function.Blocks) removed |= block.Statements.RemoveAll(Written) > 0;
        }
        return removed;
    }

    /// <summary>
    /// 活动异常栈的 top()：读取 data[i]，i 沿路径由常量、加减常量和 φ 给出（不同路径上栈深不同）。沿这个网络求出每条到达路径上栈顶的值，读取换成这些值的 φ。
    /// 地址要么直接以数组为基址，要么把 size - 1 的 -1 折叠进基址，两者由 push 写入的基址区分。下标为 -1 的路径上栈是空的，读到的是未定义内容，取 0。
    /// 长度字段可能在栈槽里，所以放在内存提升之后运行。
    /// </summary>
    public static bool TopValues(MachineFunction function, IFrameCallEffects effects, Func<Variable> fresh, MemoryLayout? layout = null)
    {
        var stacks = new ActiveExceptionStacks(function, effects, layout);
        var phis = function.Blocks.SelectMany(b => b.Statements.OfType<Phi>().Select(p => (Phi: p, Block: b))).ToDictionary(p => p.Phi.Target);
        var dominators = Dominators.Compute(function);
        FrameModel? model = null;
        var changed = false;
        var buffers = new HashSet<long>();
        foreach (var block in function.Blocks.ToArray())
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Define { Value: Load { Width: 64, Address: var address } } load
                    || stacks.At(address) is not { Root: var root, Index: { } offset }) continue;
                // 直接以数组为基址时变量就是下标；基址低一格时变量是 size，下标是它减一。
                long buffer;
                int initial;
                if (stacks.Written(root + 8) && !stacks.Written(root)) (buffer, initial) = (root + 8, -1);
                else if (stacks.Written(root)) (buffer, initial) = (root, 0);
                else continue;
                // 空栈的内容取 0、把 -1 折叠进基址，都只对异常栈成立：普通数组从第一个元素读起。
                if (!stacks.Holds(buffer) || stacks.Exposed(Math.Min(root, buffer), buffer + 16)) continue;
                model ??= new FrameModel(function, effects);
                var plannedPhis = new List<(Block Block, Phi Phi)>();
                var plannedDefines = new List<(Block Block, Define Define)>();
                var memo = new Dictionary<(Variable, int), Variable?>();
                // 在 at 之前最近一次写入数组的就是按 index 下标的 push 时，它写入的值。
                Variable? Pushed(Expr pushedIndex, Block at, int end)
                {
                    if (stacks.Hidden(buffer, stacks.End(buffer))) return null;
                    var visited = new HashSet<Block>();
                    for (var current = at; current is not null && visited.Add(current); current = current.Predecessors is [var only] ? only : null)
                        for (var k = (ReferenceEquals(current, at) ? end : current.Statements.Count) - 1; k >= 0; k--)
                            if (stacks.MayWrite(current.Statements[k], buffer))
                                return current.Statements[k] is Store { Value: Use { Width: 64 } value } store && stacks.At(store.Target) is { Index: { } pushed } target
                                    && target.Root == buffer && Strip(stacks.Expand(pushed)) == pushedIndex ? value.Variable : null;
                    return null;
                }
                // 从 from 的 φ 之后到 to 的第 end 条语句之前，某条路径上写了数组内容。
                bool WrittenBetween(Block from, Block to, int end)
                {
                    HashSet<Block> Reach(Block start, Block stop, Func<Block, IEnumerable<Block>> next)
                    {
                        var reached = new HashSet<Block>();
                        var pending = new Stack<Block>([start]);
                        while (pending.TryPop(out var current))
                            if (reached.Add(current) && !ReferenceEquals(current, stop))
                                foreach (var following in next(current)) pending.Push(following);
                        return reached;
                    }
                    var on = Reach(from, to, b => b.Successors);
                    on.IntersectWith(Reach(to, from, b => b.Predecessors));
                    return on.Any(b => (ReferenceEquals(b, to) ? b.Statements.Take(end) : b.Statements).Any(s => stacks.MayWrite(s, buffer)));
                }
                // 下标取 value + delta 时、在 pred 的第 end 条语句之前可用的栈顶值。
                Variable? AtEnd(Expr value, int delta, Block pred, int end, int depth)
                {
                    if (depth > 32) return null;
                    value = Strip(value);
                    // φ 之后又写了数组时，入边上的内容不是这里的栈顶。
                    if (value is Use merged && phis.TryGetValue(merged.Variable, out var merge) && WrittenBetween(merge.Block, pred, end)) return null;
                    switch (value)
                    {
                        case Const constant:
                            {
                                var slot = unchecked((int)constant.Signed) + delta;
                                if (slot is < -1 or > 8) return null;
                                if (slot == -1)
                                {
                                    var undefined = fresh();
                                    plannedDefines.Add((pred, new Define(load.Address, undefined, Expr.C(0, 64))));
                                    return undefined;
                                }
                                var element = buffer + slot * 8L;
                                if (stacks.Hidden(element, element + 8)) return null;
                                // 数组的地址没有传给任何调用，调用改不了它。
                                var reach = model.Reach(pred, end, element, 8, throughCalls: true);
                                return reach is { Complete: true, Stores: [{ Value: Use { Width: 64 } pushed }] } && Defining(pushed.Variable) is { } home && dominators.Dominates(home.Index, pred.Index)
                                    ? pushed.Variable : null;
                            }
                        case Binary { Op: BinOp.Add, Right: Const { Value: 1 } } increment:
                            // 下标正好是这次 push 的位置：值就是 push 写入的值。
                            if (delta == -1 && Pushed(Strip(stacks.Expand(increment.Left)), pred, end) is { } written) return written;
                            return AtEnd(increment.Left, delta + 1, pred, end, depth + 1);
                        case Binary { Op: BinOp.Sub, Right: Const { Value: 1 } } decrement:
                            return AtEnd(decrement.Left, delta - 1, pred, end, depth + 1);
                        case Binary { Op: BinOp.Add, Right: Const { Value: 0xffffffff or ulong.MaxValue } } wrapped:
                            return AtEnd(wrapped.Left, delta - 1, pred, end, depth + 1);
                        case Use use when memo.TryGetValue((use.Variable, delta), out var known):
                            return known;
                        case Use use when phis.TryGetValue(use.Variable, out var source):
                            {
                                var top = fresh();
                                memo[(use.Variable, delta)] = top;
                                var sources = new Variable?[source.Phi.Sources.Length];
                                for (var k = 0; k < sources.Length; k++)
                                    if ((sources[k] = AtEnd(new Use(source.Phi.Sources[k], use.Variable.Width), delta, source.Block.Predecessors[k], source.Block.Predecessors[k].Statements.Count, depth + 1)) is null) return memo[(use.Variable, delta)] = null;
                                plannedPhis.Add((source.Block, new Phi(source.Phi.Address, top, sources!)));
                                return top;
                            }
                        case Use use when stacks.Value(use.Variable) is { } definition:
                            return AtEnd(definition, delta, pred, end, depth + 1);
                        default:
                            return null;
                    }
                }
                Block? Defining(Variable variable) => function.Blocks.FirstOrDefault(b => b.Statements.Any(s => s is Define d && d.Target == variable || s is Phi p && p.Target == variable || s is Call c && c.Defines.Contains(variable)));
                if (AtEnd(Strip(stacks.Expand(offset)), initial, block, i, 0) is not { } value) continue;
                foreach (var (target, define) in plannedDefines)
                    target.Statements.Insert(target.Statements.LastOrDefault() is Jump or Branch or Call ? target.Statements.Count - 1 : target.Statements.Count, define);
                foreach (var (target, phi) in plannedPhis) target.Statements.Insert(0, phi);
                i = block.Statements.IndexOf(load);
                block.Statements[i] = load with { Value = new Use(value, 64) };
                buffers.Add(buffer);
                changed = true;
                model = null;
            }
        // 所有读取换掉之后，长度已知时折叠成固定偏移的 push 就没有下标写入可供识别了，按这里求出的数组删除。
        if (changed) RemoveUnreadPushes(function, new ActiveExceptionStacks(function, effects, layout), buffers);
        return changed;
    }
}

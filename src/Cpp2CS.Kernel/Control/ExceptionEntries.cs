using Cpp2CS.Ir;
using Cpp2CS.Managed.Analysis;
using Cpp2CS.Recovery.Effects;

namespace Cpp2CS.Recovery.Control;

/// <summary>
/// IL 只能从 try 的第一条指令进入。原生代码没有这个限制：状态机的分派被线程化后，会直接跳到 try 中间的恢复点。
/// 这里把多个入口收拢成 try 开头的分派块：从外部进入的边先写入口序号，再由分派块跳到原来的目标。
/// 分派块只读刚写入的局部，不会抛出，放进 try 不改变异常语义。
/// </summary>
internal static class ExceptionEntries
{
    /// <summary>分派块的地址不对应原生代码，取高位以免与原生块重合。</summary>
    private const ulong SyntheticAddress = 1UL << 63;
    private const ulong NativeAddressMask = (1UL << 48) - 1;

    /// <summary>这个地址是分派块。其他步骤新建的块用不同的高位。</summary>
    public static bool IsDispatch(ulong address) => address >> 62 == 2;

    /// <summary>异常边的值要在受保护的操作之前就绪。分配等调用下降为表达式后仍有原来的调用位置。</summary>
    internal static int ArrivalIndex(Block block, List<ManagedStatement> statements)
    {
        if (block.Statements.OfType<Call>().LastOrDefault() is { } call)
        {
            var at = statements.FindIndex(s => s.Address == call.Address && ManagedEffects.Statement(s).MayThrow);
            if (at >= 0) return at;
        }
        return statements.FindLastIndex(s => s is ManagedCall or ManagedCheck or ManagedThrow);
    }

    /// <summary>
    /// 同一块里、受保护的操作之前，托管写法也可能抛出（读静态字段触发类初始化），原生代码却不会：异常边的值要在这些语句之前就绪。
    /// 赋的是现成的局部或常量时提前到第一条这样的语句之前；不越过改写来源、用到目标、或可能经地址改写它们的语句。
    /// </summary>
    internal static int ArrivalIndex(Block block, List<ManagedStatement> statements, IReadOnlyList<ManagedCopy> copies)
    {
        // 受保护的操作可能已并入后面的访问，块里没有对应的语句：放在块末。
        var at = ArrivalIndex(block, statements) is >= 0 and var guarded ? guarded : statements.Count;
        if (copies.Any(c => c.Value is not (LocalValue or ConstantValue))) return at;
        var involved = copies.SelectMany(c => new[] { c.Target, c.Value }).OfType<LocalValue>().Select(l => l.Variable).ToHashSet();
        var targets = copies.Select(c => c.Target.Variable).ToHashSet();
        var first = at;
        for (var i = at - 1; i >= 0; i--)
        {
            var statement = statements[i];
            if (statement is not (ManagedAssignment or ManagedCheck) || LocalDefinitions.Definition(statement) is { } defined && involved.Contains(defined.Variable)) break;
            var values = (statement is ManagedAssignment a ? [a.Value] : ManagedValues.Of(statement)).SelectMany(ManagedValues.Walk).ToArray();
            if (values.Any(v => v is LocalValue l && targets.Contains(l.Variable) || v is AddressValue or StaticCallValue or NewObjectValue)) break;
            if (ManagedEffects.Statement(statement).MayThrow) first = i;
        }
        return first;
    }

    /// <summary>
    /// 共同支配者扩入 try 的前缀可能在处理体所需的局部赋值之前抛出。将这段前缀留在 try 外，
    /// 只越过原生表明确未保护的连续语句。是否可能抛出只决定切点，不决定能否越过。
    /// </summary>
    internal static ManagedBody TrimPrefix(ManagedBody body, MachineFunction function,
        IReadOnlyDictionary<ManagedStatement, ulong> sites)
    {
        var code = body.Blocks.ToDictionary(b => b.Address);
        // 条件抛出折叠后，分支和实际抛出调用有不同来源。即使检查被吸收，剩下的同址跳转也不能跨过抛出点。
        var exceptionSites = function.Blocks.SelectMany(b => b.Statements).OfType<Call>()
            .Where(c => c.NativeExceptionSite.HasValue).ToLookup(c => c.Address, c => c.NativeExceptionSite!.Value);
        var fresh = 1UL << 60;
        foreach (var handler in body.Regions.Select(r => r.HandlerEntry).ToArray())
        {
            var region = body.Regions.Single(r => r.HandlerEntry == handler);
            var nested = body.Regions.Where(r => region.Try.Contains(r.HandlerEntry)).SelectMany(r => r.Try.Concat(r.Handler)).ToHashSet();
            ulong? barrier = null;
            bool Unprotected(ulong pc)
            {
                var covered = function.IsProtected(pc);
                if (covered == true) barrier = pc;
                return covered == false;
            }
            var last = -1;
            var split = 0;
            for (var i = 0; i < region.Try.Count; i++)
            {
                var address = region.Try[i];
                if (nested.Contains(address)) break;
                var statements = code[address].Statements;
                var j = 0;
                for (; j < statements.Count; j++)
                {
                    var statement = statements[j];
                    if (!sites.TryGetValue(statement, out var site)) break;
                    if (!Unprotected(site) || !exceptionSites[site].All(Unprotected)) break;
                    if (ManagedEffects.Statement(statement).MayThrow) (last, split) = (i, j + 1);
                }
                if (j != statements.Count) break;
            }
            if (barrier is not null)
            {
                region = region with { ProtectedPrefix = barrier };
                body = body with { Regions = body.Regions.Select(r => r.HandlerEntry == handler ? region : r).ToArray() };
            }
            if (last < 0) continue;
            var block = code[region.Try[last]];
            if (split == block.Statements.Count)
            {
                if (last + 1 == region.Try.Count) continue;
                body = body with { Regions = body.Regions.Select(r => r == region ? r with { Try = r.Try.Skip(last + 1).ToArray() } : r).ToArray() };
                continue;
            }
            while (code.ContainsKey(fresh)) fresh++;
            var tail = new ManagedBlock(fresh++, block.Statements.Skip(split).ToArray());
            var head = new ManagedBlock(block.Address, [.. block.Statements.Take(split), new ManagedJump(tail.Statements[0].Address, new(tail.Address, []))]);
            var blocks = body.Blocks.ToList();
            var at = blocks.IndexOf(block);
            blocks[at] = head;
            blocks.Insert(at + 1, tail);
            code[head.Address] = head;
            code.Add(tail.Address, tail);
            IReadOnlyList<ulong> Extend(IReadOnlyList<ulong> list)
            {
                var position = list.ToList().IndexOf(block.Address);
                return position < 0 ? list : [.. list.Take(position + 1), tail.Address, .. list.Skip(position + 1)];
            }
            body = body with
            {
                Blocks = blocks,
                Regions = body.Regions.Select(r => r == region ? r with { Try = [tail.Address, .. r.Try.Skip(last + 1)] }
                    : r with { Try = Extend(r.Try), Handler = Extend(r.Handler) }).ToArray(),
            };
        }
        return body;
    }

    public static ManagedBody Run(ManagedBody body, Func<LocalValue> newLocal)
    {
        var count = 0UL;
        // 从内向外：外层可能因此以内层的分派块作为入口，再次收拢时结构不变。
        // 次序在开始前定下：收拢内层后，外层的成员会多出分派块。
        foreach (var i in Enumerable.Range(0, body.Regions.Count).OrderBy(i => body.Regions[i].Try.Count).ToArray())
        {
            // 开头可能已经是内层的分派块，只取原生地址部分，编号才不会重叠。
            var address = SyntheticAddress | count << 48 | body.Regions[i].Try[0] & NativeAddressMask;
            if (Collapse(body, body.Regions[i], address, newLocal) is not { } collapsed) continue;
            body = collapsed;
            count++;
        }
        return body;
    }

    private static ManagedBody? Collapse(ManagedBody body, ManagedRegion region, ulong address, Func<LocalValue> newLocal)
    {
        var members = region.Try.ToHashSet();
        var first = region.Try[0];
        var outside = body.Blocks.Where(b => !members.Contains(b.Address)).SelectMany(b => b.Statements).SelectMany(ManagedValues.Edges)
            .Select(e => e.Target).Where(members.Contains).Distinct().ToList();
        // 方法入口也是一个入口。局部初值为 0，所以它固定是第 0 项。
        var method = body.Blocks[0].Address;
        if (members.Contains(method)) { outside.Remove(method); outside.Insert(0, method); }
        if (outside.Count == 0 || outside is [var only] && only == first) return null;
        var index = newLocal();
        var cases = outside.Select((target, i) => (target, i)).ToDictionary(p => p.target, p => p.i);
        var copy = (int i) => new ManagedCopy(index, new ConstantValue((ulong)i, index.Type, index.Width));
        ManagedEdge Enter(ManagedEdge edge) => cases.TryGetValue(edge.Target, out var i)
            ? new ManagedEdge(address, [.. edge.Copies, copy(i)]) : edge;
        var blocks = body.Blocks.Select(b => members.Contains(b.Address) ? b
            : b with { Statements = b.Statements.Select(s => ManagedValues.MapEdges(s, Enter)).ToArray() }).ToList();
        ManagedStatement dispatch = outside is [var single]
            ? new ManagedJump(single, new ManagedEdge(single, []))
            : new ManagedSwitch(outside[0], index, outside.Select(t => new ManagedEdge(t, [])).ToArray());
        blocks.Insert(blocks.FindIndex(b => b.Address == first), new ManagedBlock(address, [dispatch]));
        // 分派块属于这个 try，也属于包含它的区域。
        IReadOnlyList<ulong> Extend(IReadOnlyList<ulong> list)
        {
            var at = list.ToList().IndexOf(first);
            return at < 0 ? list : [.. list.Take(at), address, .. list.Skip(at)];
        }
        return body with
        {
            Blocks = blocks,
            EntryDefaults = members.Contains(method) ? [.. body.EntryDefaults, index.Variable] : body.EntryDefaults,
            Regions = body.Regions.Select(r => r with { Try = Extend(r.Try), Handler = Extend(r.Handler) }).ToArray(),
        };
    }
}

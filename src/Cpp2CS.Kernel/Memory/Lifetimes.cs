using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Recovery.Memory;

/// <summary>
/// 一段栈上先后放过几个局部：前一次写的内容经某条路径到达后一次读，两次访问才是同一个局部的。逐字节算，写入只盖住它写到的那些字节。
/// </summary>
internal static class Lifetimes
{
    /// <summary>对这段栈的一次访问。Leaks 表示地址从这里交了出去。</summary>
    internal readonly record struct Use(Stmt Site, long Start, long End, MemoryAccess Kind, bool Leaks);

    /// <summary>往回找写入时一共最多看多少个块。</summary>
    private const int Budget = 1 << 16;

    /// <summary>
    /// 能搬走的各组访问。留在原处的不列出：地址交了出去的、内容可能来自入口的；都没有时留下第一组。说不清时一组也不给。
    /// </summary>
    public static IReadOnlyList<int[]> Split(MachineFunction function, Use[] uses, long start, long end)
    {
        // 按访问的边界切成几段，一段之内的字节同进同出。
        var cuts = uses.SelectMany(u => new[] { u.Start, Math.Min(u.End, end) }).Append(start).Append(end).Distinct().Order().ToArray();
        if (cuts.Length > 65) return [];
        ulong Mask(Use use) => Enumerable.Range(0, cuts.Length - 1).Where(i => cuts[i] < use.End && use.Start < cuts[i + 1]).Aggregate(0UL, (mask, i) => mask | 1UL << i);
        var masks = uses.Select(Mask).ToArray();
        var parent = Enumerable.Range(0, uses.Length).ToArray();
        int Find(int i) => parent[i] == i ? i : parent[i] = Find(parent[i]);
        void Join(int a, int b) => parent[Find(a)] = Find(b);

        var sites = Enumerable.Range(0, uses.Length).ToLookup(i => uses[i].Site, ReferenceEqualityComparer.Instance);
        var events = new Dictionary<Block, List<(int Index, int[] Uses)>>();
        var places = new Dictionary<Stmt, (Block Block, int Index)>(ReferenceEqualityComparer.Instance);
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (sites.Contains(block.Statements[i]))
                {
                    if (!events.TryGetValue(block, out var list)) events.Add(block, list = []);
                    list.Add((i, [.. sites[block.Statements[i]]]));
                    places.Add(block.Statements[i], (block, i));
                }
        if (uses.Any(u => !places.ContainsKey(u.Site))) return [];
        // 同一条语句里重叠的访问看得到彼此。
        foreach (var group in sites)
            foreach (var a in group)
                foreach (var b in group)
                    if (a < b && (masks[a] & masks[b]) != 0) Join(a, b);

        // 连着几次清零是对整个局部的一次赋值，编译器按机器宽度拆开；其中几段随后就被盖住也还是它的一部分。
        foreach (var (_, list) in events)
        {
            var cleared = -1;
            foreach (var use in list.SelectMany(e => e.Uses))
            {
                var clears = uses[use].Site is Store { Value: Const { Value: 0 } };
                if (clears && cleared >= 0) Join(cleared, use);
                cleared = clears ? use : -1;
            }
        }

        var entered = new HashSet<int>();
        var steps = 0;
        for (var reader = 0; reader < uses.Length; reader++)
        {
            if ((uses[reader].Kind & MemoryAccess.Read) == 0) continue;
            var (at, index) = places[uses[reader].Site];
            // Whole：从正常出口进来，块里的写入盖得住；否则是从异常边进来，写入都可能到达，也都盖不住。
            var visited = new Dictionary<(Block Block, bool Whole), ulong>();
            var pending = new Stack<(Block Block, int End, ulong Left, bool Whole)>();
            pending.Push((at, index, masks[reader], true));
            while (pending.TryPop(out var current))
            {
                if (++steps > Budget) return [];
                var left = current.Left;
                if (events.TryGetValue(current.Block, out var list))
                    for (var i = list.Count - 1; i >= 0 && left != 0; i--)
                    {
                        if (list[i].Index >= current.End) continue;
                        var covered = 0UL;
                        foreach (var use in list[i].Uses)
                            if ((uses[use].Kind & MemoryAccess.Write) != 0 && (masks[use] & left) != 0)
                            {
                                Join(use, reader);
                                covered |= masks[use];
                            }
                        if (current.Whole) left &= ~covered;
                    }
                if (left == 0) continue;
                if (current.Block == function.EntryBlock) entered.Add(reader);
                foreach (var predecessor in current.Block.Predecessors)
                {
                    var whole = predecessor.NormalSuccessors.Contains(current.Block);
                    foreach (var mode in predecessor.Handler == current.Block ? whole ? new[] { true, false } : [false] : [true])
                    {
                        var known = visited.GetValueOrDefault((predecessor, mode));
                        if ((left & ~known) == 0) continue;
                        visited[(predecessor, mode)] = known | left;
                        pending.Push((predecessor, int.MaxValue, left & ~known, mode));
                    }
                }
            }
        }
        // 地址交出去之后，能执行到的访问都可能经它进行。
        for (var leak = 0; leak < uses.Length; leak++)
        {
            if (!uses[leak].Leaks) continue;
            var (block, index) = places[uses[leak].Site];
            var reached = new HashSet<Block>();
            for (var pending = new Stack<Block>(block.Successors); pending.TryPop(out var next);)
                if (reached.Add(next)) foreach (var further in next.Successors) pending.Push(further);
            for (var other = 0; other < uses.Length; other++)
                if (places[uses[other].Site] is var (where, order) && (reached.Contains(where) || where == block && order > index)) Join(other, leak);
        }
        var webs = Enumerable.Range(0, uses.Length).GroupBy(Find).Select(g => g.ToArray()).ToArray();
        bool Stays(int[] web) => web.Any(i => uses[i].Leaks || end > 0 && entered.Contains(i));
        var kept = webs.Any(Stays);
        return [.. webs.OrderBy(w => w[0]).Where((web, order) => !Stays(web) && (kept || order > 0))];
    }
}

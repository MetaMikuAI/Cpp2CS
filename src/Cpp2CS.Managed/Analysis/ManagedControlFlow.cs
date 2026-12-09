namespace Cpp2CS.Managed.Analysis;

internal static class ManagedControlFlow
{
    /// <summary>按给定的入口和边顺序遍历。缺失目标是否可达由提供后继的调用方决定。</summary>
    internal static List<ulong> Postorder(IEnumerable<ulong> roots, Func<ulong, IEnumerable<ulong>> successors)
    {
        var post = new List<ulong>();
        var visited = new HashSet<ulong>();
        var stack = new Stack<(ulong Block, IEnumerator<ulong> Edges)>();
        foreach (var root in roots)
        {
            if (!visited.Add(root)) continue;
            stack.Push((root, successors(root).GetEnumerator()));
            while (stack.TryPeek(out var top))
            {
                if (top.Edges.MoveNext())
                {
                    var target = top.Edges.Current;
                    if (visited.Add(target)) stack.Push((target, successors(target).GetEnumerator()));
                    continue;
                }
                top.Edges.Dispose();
                stack.Pop();
                post.Add(top.Block);
            }
        }
        return post;
    }

    /// <summary>Cooper–Harvey–Kennedy 直接支配者。所有入口接同一虚根，结果只含有实际直接支配者的可达块。</summary>
    internal static Dictionary<ulong, ulong> ImmediateDominators(IReadOnlyCollection<ulong> roots,
        Func<ulong, IEnumerable<ulong>> successors, Func<ulong, IEnumerable<ulong>> predecessors)
    {
        var post = Postorder(roots, successors);
        var number = post.Select((block, i) => (block, i)).ToDictionary(p => p.block, p => p.i);
        var virtualRoot = post.Count;
        var idom = new int[post.Count];
        Array.Fill(idom, -1);
        foreach (var root in roots) idom[number[root]] = virtualRoot;

        int Intersect(int a, int b)
        {
            while (a != b)
            {
                while (a < b) a = idom[a];
                while (b < a) b = idom[b];
            }
            return a;
        }
        for (var changed = true; changed;)
        {
            changed = false;
            for (var i = post.Count - 1; i >= 0; i--)
            {
                if (roots.Contains(post[i])) continue;
                var best = -1;
                foreach (var predecessor in predecessors(post[i]))
                    if (number.TryGetValue(predecessor, out var from) && idom[from] >= 0)
                        best = best < 0 ? from : Intersect(from, best);
                if (best < 0 || idom[i] == best) continue;
                idom[i] = best;
                changed = true;
            }
        }
        var result = new Dictionary<ulong, ulong>();
        for (var i = 0; i < post.Count; i++)
            if (idom[i] >= 0 && idom[i] != virtualRoot) result.Add(post[i], post[idom[i]]);
        return result;
    }
}

using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>在块入口已成立、或在一条语句正常返回后才成立的事实所支配的使用位置。</summary>
internal sealed class DominatedRegion
{
    private readonly Dominators tree;
    private readonly Block start;
    private readonly int first;
    private readonly Block? handler;
    private readonly int exceptionInput;
    private readonly HashSet<Block>? bypass;

    private DominatedRegion(Dominators tree, Block start, int first)
    {
        this.tree = tree;
        this.start = start;
        this.first = first;
        handler = first == 0 ? null : start.Handler;
        if (handler is null) return;
        exceptionInput = MachineFunction.PredecessorIndex(start, start.Successors.Count - 1);
        bypass = [];
        var pending = new Stack<Block>();
        pending.Push(handler);
        while (pending.TryPop(out var block))
            if (block != start && bypass.Add(block))
                foreach (var successor in block.Successors) pending.Push(successor);
    }

    internal static DominatedRegion AtEntry(Dominators tree, Block start) => new(tree, start, 0);
    internal static DominatedRegion After(Dominators tree, Block start, int statement) => new(tree, start, statement + 1);

    internal bool Contains(Block block, int position) => (block != start || position >= first) && ContainsBlock(block);

    // φ 的使用位于对应入边。即使一个正常后继与 handler 同址，两个来源仍有各自的槽位。
    internal bool ContainsInput(Block join, int input) =>
        !(join == handler && input == exceptionInput) && ContainsBlock(join.Predecessors[input]);

    private bool ContainsBlock(Block block) => tree.Dominates(start.Index, block.Index) && bypass?.Contains(block) != true;
}

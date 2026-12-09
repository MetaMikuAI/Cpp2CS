using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>条件成立或不成立的一条正常边。相同目标的分支无法单凭目标块证明条件。</summary>
internal readonly record struct BranchEdge(Block From, Block To, int Side)
{
    public static BranchEdge? Get(Block from, Branch branch, bool truth)
    {
        if (branch.Target == branch.Fallthrough || from.Successors.Count - (from.Handler is null ? 0 : 1) != 2
            || from.Successors[0].Start != branch.Target || from.Successors[1].Start != branch.Fallthrough) return null;
        var side = truth ? 0 : 1;
        return new(from, from.Successors[side], side);
    }

    public bool DominatesEntry(Block block, Dominators dominators) => NormalEntryDominates(From, To, block, dominators);

    public static bool NormalEntryDominates(Block from, Block to, Block block, Dominators dominators) =>
        to.Index != 0 && !to.IsLandingPad && from.Handler != to && to.Predecessors.Count == 1 && to.Predecessors[0] == from
        && dominators.Dominates(to.Index, block.Index);

    public bool ProvesInput(Block join, int index, Dominators dominators)
    {
        var predecessor = join.Predecessors[index];
        if (predecessor == From && join == To)
            return index == MachineFunction.PredecessorIndex(From, Side);
        return DominatesEntry(predecessor, dominators);
    }
}

using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

/// <summary>
/// 没有作用的条件分支：条件是常量，或者两侧只经过空块就到同一块、那里各个 φ 从两侧取同一个值。
/// 尾合并、守卫被删去之后都会留下这种分支，条件的求值没有别的用处。清理时改成跳转，调用方随后清理不可达块。
/// </summary>
public static class ControlFlow
{
    public static bool Simplify(MachineFunction function)
    {
        var changed = false;
        foreach (var block in function.Blocks)
        {
            if (Kept(block) is not { } kept) continue;
            block.Statements[^1] = new Jump(block.Statements[^1].Address, block.Successors[kept].Start);
            MachineFunction.RemoveEdgeAt(block, 1 - kept);
            changed = true;
        }
        return changed;
    }

    /// <summary>块末的条件分支没有作用。</summary>
    internal static bool Idle(Block block) => Kept(block) is not null;

    /// <summary>条件分支没有作用时该留下哪一侧；有作用、或条件的求值不能省时为 null。</summary>
    private static int? Kept(Block block)
    {
        // 条件里读内存可能抛出，不能省。
        if (block.Statements.LastOrDefault() is not Branch branch || ExprMap.Walk(branch.Condition).Any(e => e is Load or Intrinsic)) return null;
        var normal = block.NormalSuccessors.ToArray();
        if (normal.Length != 2 || normal[0].Start != branch.Target || normal[1].Start != branch.Fallthrough) return null;
        return Fold.Simplify(branch.Condition) is Const constant ? constant.Value != 0 ? 0 : 1 : Meets(block) ? 0 : null;
    }

    /// <summary>两侧各自沿空块走下去，到第一个共同的块时 φ 的输入都相同。</summary>
    private static bool Meets(Block head)
    {
        var (first, second) = (Path(head, 0), Path(head, 1));
        for (var i = 0; i < first.Count; i++)
        {
            var join = first[i].Block;
            var j = second.FindIndex(s => s.Block == join);
            if (j < 0) continue;
            return join.Statements.OfType<Phi>().All(phi => Arriving(phi, first, i).Equals(Arriving(phi, second, j)));
        }
        return false;
    }

    /// <summary>从 head 的一侧出发依次到达的块与进入它的边在前驱里的位置；走到第一个不空的块为止。</summary>
    private static List<(Block Block, int Edge)> Path(Block head, int side)
    {
        var path = new List<(Block Block, int Edge)>();
        var seen = new HashSet<Block> { head };
        for (var (from, successor) = (head, side); ; (from, successor) = (path[^1].Block, 0))
        {
            var next = from.Successors[successor];
            if (!seen.Add(next)) return path;
            path.Add((next, MachineFunction.PredecessorIndex(from, successor)));
            if (next.Handler is not null || next.IsLandingPad || next.Successors.Count != 1 || !next.Statements.All(s => s is Phi or Nop { Text: not "barrier" } or Jump)) return path;
        }
    }

    /// <summary>沿这条路到达时 φ 取的值：来源是途中空块的 φ 时，换成它在这条路上取的值。</summary>
    private static Variable Arriving(Phi phi, List<(Block Block, int Edge)> path, int at)
    {
        var value = phi.Sources[path[at].Edge];
        for (var i = at - 1; i >= 0; i--)
            if (path[i].Block.Statements.OfType<Phi>().FirstOrDefault(p => p.Target.Equals(value)) is { } passed) value = passed.Sources[path[i].Edge];
        return value;
    }
}

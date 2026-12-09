using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Algebra;

/// <summary>沿唯一正常后继逐语句访问。无显式终结语句的块也按 CFG 顺延；合流处默认停止。</summary>
internal static class StraightLine
{
    public static IEnumerable<(Block Block, Stmt Statement)> Following(Block block, int index,
        bool allowLandingPad = false, Func<Block, Block, bool>? join = null)
    {
        foreach (var next in Blocks(block, allowLandingPad, join))
        {
            for (var i = index + 1; i < next.Statements.Count; i++)
            {
                if (next.Statements[i] is Jump) break;
                yield return (next, next.Statements[i]);
            }
            index = -1;
        }
    }

    internal static IEnumerable<Block> Blocks(Block block, bool allowLandingPad = false, Func<Block, Block, bool>? join = null)
    {
        var visited = new HashSet<Block>();
        while (visited.Add(block))
        {
            yield return block;
            if (block.NormalSuccessorCount != 1) yield break;
            var next = block.Successors[0];
            if (!allowLandingPad && next.IsLandingPad) yield break;
            if (next.Predecessors.Count != 1 && join?.Invoke(block, next) != true) yield break;
            block = next;
        }
    }
}

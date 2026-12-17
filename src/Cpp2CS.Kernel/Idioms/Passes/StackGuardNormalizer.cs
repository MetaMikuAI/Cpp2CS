using Cpp2CS.Contracts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

/// <summary>线程局部存储栈保护配对；保护值的读取形式与失败符号由栈保护合同判定，保存值已由帧提升证明未被改写。</summary>
internal static class StackGuardNormalizer
{
    internal static bool Run(MachineFunction function, RuntimeStructLayout layout, IStackGuardContract stackGuard)
    {
        var definitions = new IdiomRewriter.Defs(function, layout);
        var changed = false;
        foreach (var block in function.Blocks)
        {
            if (block.Statements.LastOrDefault() is not Branch
                { Condition: Compare { Cond: Cond.Eq or Cond.Ne } comparison } branch
                || !stackGuard.IsGuardLoad(definitions.Expand(comparison.Left))
                || !stackGuard.IsGuardLoad(definitions.Expand(comparison.Right))) continue;
            var failureAddress = comparison.Cond == Cond.Ne ? branch.Target : branch.Fallthrough;
            var failure = block.NormalSuccessors.FirstOrDefault(b => b.Start == failureAddress);
            // 失败一侧可能先经只有跳转的块（尾部合并后的落地块）。
            for (var hops = 0; hops < 4 && failure is { Statements: [Jump], NormalSuccessors: var next } && next.Count() == 1; hops++)
                failure = next.First();
            if (failure is null || failure.Statements.OfType<Call>().ToArray() is not
                [{ Op: { Kind: OpKind.Import, Operand: string import } }]
                || !stackGuard.IsFailureImport(import)
                || failure.Statements.Any(s => s is not (Define or Nop or Call))) continue;
            var successors = block.NormalSuccessors.ToArray();
            if (successors.Length != 2 || successors[0].Start != branch.Target || successors[1].Start != branch.Fallthrough) continue;
            block.Statements[^1] = new Jump(branch.Address, comparison.Cond == Cond.Ne ? branch.Fallthrough : branch.Target);
            MachineFunction.RemoveEdgeAt(block, comparison.Cond == Cond.Ne ? 0 : 1);
            changed = true;
        }
        return changed;
    }
}

using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

/// <summary>同一回边上的线性递推共用单位计数器。已知数组元素跨度时可以另建同宽下标。</summary>
internal static class AffineInduction
{
    internal static bool Run(MachineFunction function, Func<Expr, Expr?> definition,
        Func<Block, InductionVariable, Phi?, (Phi Index, Expr Initial)?>? bindArray = null)
    {
        var changed = false;
        foreach (var block in function.Blocks)
        {
            if (block.Predecessors.Count != 2) continue;
            var phis = block.Statements.OfType<Phi>().ToArray();
            for (var seed = 0; seed < 2; seed++)
            {
                var recurrences = phis.Select(p => InductionVariables.Read(block, p, seed, definition))
                    .OfType<InductionVariable>().Where(v => v.Width == 64).ToArray();
                var index = recurrences.FirstOrDefault(v => v is { Initial: Const { Value: 0 }, Step: 1 })?.Phi;
                foreach (var recurrence in recurrences)
                {
                    if (recurrence.Phi == index || recurrence.Step == 0) continue;
                    var binding = index is not null && recurrence is { Initial: Const, Step: > 1 }
                        ? (Index: index, Initial: recurrence.Initial) : bindArray?.Invoke(block, recurrence, index);
                    if (binding is not { } found) continue;
                    index = found.Index;
                    recurrence.DefineFrom(block, index, found.Initial);
                    changed = true;
                }
            }
        }
        return changed;
    }
}

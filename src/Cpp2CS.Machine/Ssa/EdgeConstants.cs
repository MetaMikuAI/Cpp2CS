using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

/// <summary>在条件边支配的区域传播已比较的低位；只有覆盖整个来源时才改写 φ 实参。</summary>
public static class EdgeConstants
{
    public static int Run(MachineFunction function) => Run(function, Dominators.Compute(function));

    internal static int Run(MachineFunction function, Dominators dominators)
    {
        var replaced = 0;
        var facts = new BranchValues(function, dominators);
        if (facts.Empty) return 0;
        (BranchEdge Edge, Const Value)? Proven(Use use, Block block, int input = -1) =>
            use.Width is > 0 and <= 64 && facts.Prove(use.Variable, Expr.Mask(use.Width), block, input) is { } proof
                ? (proof.Edge, Expr.C(proof.Value, use.Width)) : null;

        Expr? Constant(Expr value, Block block)
        {
            if (value is Use use) return Proven(use, block)?.Value;
            if (value is Binary { Op: BinOp.And, Left: Use source, Right: Const mask } operation
                && operation.Width == source.Width && mask.Width == source.Width && source.Width is > 0 and <= 64
                && facts.Prove(source.Variable, mask.Value, block) is { } subset)
                return Expr.C(subset.Value, operation.Width);
            return null;
        }
        var materialized = new Dictionary<(Block, Const), Variable>();
        foreach (var join in function.Blocks)
            for (var index = 0; index < join.Statements.Count; index++)
            {
                if (join.Statements[index] is not Phi phi)
                {
                    var statement = join.Statements[index];
                    var rewritten = ExprMap.MapOperands(statement, e =>
                    {
                        var mapped = ExprMap.Map(e, part => Constant(part, join));
                        return ReferenceEquals(mapped, e) ? e : Fold.Simplify(mapped);
                    });
                    if (ReferenceEquals(statement, rewritten)) continue;
                    join.Statements[index] = rewritten;
                    replaced++;
                    continue;
                }
                if (phi.Sources.Length != join.Predecessors.Count) continue;
                Variable[]? sources = null;
                for (var i = 0; i < phi.Sources.Length; i++)
                {
                    if (phi.Sources[i].Width != phi.Target.Width || Proven(new Use(phi.Sources[i], phi.Target.Width), join, i) is not { } chosen) continue;
                    var from = chosen.Edge.From;
                    if (!materialized.TryGetValue((from, chosen.Value), out var temp))
                    {
                        materialized[(from, chosen.Value)] = temp = function.FreshTemporary(chosen.Value.Width);
                        from.Statements.Insert(from.Statements.Count - 1, new Define(from.Statements[^1].Address, temp, chosen.Value));
                    }
                    sources ??= (Variable[])phi.Sources.Clone();
                    sources[i] = temp;
                    replaced++;
                }
                if (sources is not null) join.Statements[index] = phi with { Sources = sources };
            }
        return replaced;
    }
}

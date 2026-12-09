using System.Numerics;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>条件边实际约束的 SSA 位。普通使用查询块入口，φ 实参查询对应的正常入边。</summary>
internal sealed class BranchValues
{
    private readonly record struct Bits(ulong Mask, ulong Value);
    private readonly Dominators dominators;
    private readonly Dictionary<Variable, List<(BranchEdge Edge, Bits Bits)>> bySource = [];
    internal bool Empty => bySource.Count == 0;

    internal BranchValues(MachineFunction function, Dominators dominators)
    {
        this.dominators = dominators;
        foreach (var from in function.Blocks)
        {
            if (from.Statements.LastOrDefault() is not Branch branch) continue;
            for (var side = 0; side < 2; side++)
            {
                if (BranchEdge.Get(from, branch, side == 0) is not { } edge) continue;
                foreach (var (source, value) in Constraints(branch.Condition, side == 0))
                {
                    if (!bySource.TryGetValue(source, out var facts)) bySource[source] = facts = [];
                    facts.Add((edge, value));
                }
            }
        }
    }

    internal (BranchEdge Edge, ulong Value)? Prove(Variable source, ulong mask, Block block, int input = -1)
    {
        if (mask == 0 || !bySource.TryGetValue(source, out var facts)) return null;
        (BranchEdge Edge, ulong Value)? proof = null;
        foreach (var (edge, bits) in facts)
        {
            if ((bits.Mask & mask) != mask || !(input < 0 ? edge.DominatesEntry(block, dominators)
                : edge.ProvesInput(block, input, dominators))) continue;
            var value = bits.Value & mask;
            if (proof is { } previous && previous.Value != value) return null;
            proof = (edge, value);
        }
        return proof;
    }

    private static Dictionary<Variable, Bits> Constraints(Expr condition, bool taken)
    {
        var known = new Dictionary<Variable, Bits>();
        var conflicts = new HashSet<Variable>();
        void Add(Use use, ulong mask, ulong value)
        {
            if (use.Variable.Version < 0 || use.Width is <= 0 or > 64 || use.Width > use.Variable.Width || conflicts.Contains(use.Variable)) return;
            known.TryGetValue(use.Variable, out var previous);
            if (((value ^ previous.Value) & mask & previous.Mask) != 0)
            {
                known.Remove(use.Variable);
                conflicts.Add(use.Variable);
                return;
            }
            known[use.Variable] = new(previous.Mask | mask, previous.Value | (value & mask));
        }
        void Visit(Expr e, bool truth)
        {
            switch (e)
            {
                case Not not: Visit(not.Operand, !truth); return;
                case Logical logical when logical.IsAnd == truth:
                    Visit(logical.Left, truth); Visit(logical.Right, truth); return;
                case Compare compare when compare.Cond == (truth ? Cond.Eq : Cond.Ne):
                    if (compare is { Left: Use left, Right: Const right } && left.Width == right.Width)
                    { Add(left, Expr.Mask(left.Width), right.Value); return; }
                    if (compare is { Left: Const literal, Right: Use used } && literal.Width == used.Width)
                    { Add(used, Expr.Mask(used.Width), literal.Value); return; }
                    break;
            }
            if (BitCondition<Use>.Parse(e) is { } test && BitOperations.IsPow2(test.Bits)
                && test.ClearBitSide(BitOperations.TrailingZeroCount(test.Bits)) is { } clear)
                Add(test.Source, test.Bits, (truth ? 0 : 1) == clear ? 0 : test.Bits);
        }
        Visit(condition, taken);
        return known;
    }
}

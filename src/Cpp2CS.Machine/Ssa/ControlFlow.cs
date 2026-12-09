using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

/// <summary>转发无效果的跳转臂，并删除已确定或等价的条件边；调用方随后清理不可达块。</summary>
public static class ControlFlow
{
    public static bool Simplify(MachineFunction function, bool constantsOnly = false)
    {
        var changed = false;
        FiniteConditions? finite = null;
        foreach (var block in function.Blocks)
        {
            if (block.Statements.LastOrDefault() is not Branch branch || !block.HasBranchSuccessors(branch)) continue;
            if (SkipEmptyArms(function, block, branch))
            {
                changed = true;
                continue;
            }
            if (ExprMap.Walk(branch.Condition).Any(e => e is Load or Intrinsic)) continue;
            var normal = block.Successors;
            void Keep(int side)
            {
                block.Statements[^1] = new Jump(branch.Address, normal[side].Start);
                MachineFunction.RemoveEdgeAt(block, 1 - side);
                changed = true;
            }
            if (Fold.Simplify(branch.Condition) is Const constant)
            {
                Keep(constant.Value != 0 ? 0 : 1);
                continue;
            }
            if (constantsOnly) continue;
            if (branch.Condition is Compare { Cond: Cond.Eq or Cond.Ne, Left: Use, Right: Const }
                && (finite ??= new(function)).Side(block, branch) is { } side)
            {
                Keep(side);
                continue;
            }
            if (block.Handler is not null) continue;
            var left = new Arrival(block, 0);
            var right = new Arrival(block, 1);
            if (left.Target == right.Target)
            {
                if (left.AgreesWith(right)) Keep(0);
                continue;
            }
            var viaLeft = left.Forward(function);
            var viaRight = right.Forward(function);
            if (viaLeft?.AgreesWith(right) == true) Keep(1);
            else if (viaRight?.AgreesWith(left) == true || viaRight is not null && viaLeft?.AgreesWith(viaRight) == true) Keep(0);
        }
        return changed;
    }

    // 只绕过独占的空臂，保持条件的原址求值。两条物理边各自携带完整 φ 行。
    private static bool SkipEmptyArms(MachineFunction function, Block head, Branch branch)
    {
        var left = NativePaths.ThroughEmptyJumps(function, head, 0, exclusive: true) ?? (From: head, Side: 0);
        var right = NativePaths.ThroughEmptyJumps(function, head, 1, exclusive: true) ?? (From: head, Side: 1);
        if (left.From == head && right.From == head) return false;
        if (NativePaths.Incoming(left.From, left.Side) is not { } first || NativePaths.Incoming(right.From, right.Side) is not { } second)
            return false;
        var yes = left.From.Successors[left.Side];
        var no = right.From.Successors[right.Side];
        MachineFunction.ReplaceNormalExits(head, [], branch with { Target = yes.Start, Fallthrough = no.Start }, (yes, first), (no, second));
        return true;
    }

    /// <summary>一条正常边带入汇合块的 SSA 值；经过空中间块时按该入边并行代入它的 φ。</summary>
    private sealed record Arrival(Block From, int Edge, IReadOnlyDictionary<Variable, Variable>? Copies = null)
    {
        public Block Target => From.Successors[Edge];

        public Arrival? Forward(MachineFunction function) =>
            NativePaths.CanForward(function, From, Target, projectPhis: true) && NativePaths.Incoming(From, Edge) is { } row
                ? new(Target, 0, row) : null;

        public bool AgreesWith(Arrival other) => NativePaths.SameNormalInputs((From, Edge), (other.From, other.Edge),
            (_, a, b) => (Copies?.GetValueOrDefault(a, a) ?? a) == (other.Copies?.GetValueOrDefault(b, b) ?? b));
    }
}

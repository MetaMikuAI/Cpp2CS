using Cpp2CS.Ir;
using Cpp2CS.Kernel.Lowering;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Spine;

/// <summary>在同一分析副本上分别下降两臂，保留局部身份与全部边赋值。只在本轮第一次需要证明时下降。</summary>
internal sealed class RepeatedBranchProof
{
    private LoweredBody? lowered;

    public bool Verify(AnalysisSnapshot snapshot, RepeatedBranchExit exit, HashSet<Block> interior,
        HashSet<Variable> regionDefs, out string? reason)
    {
        var fast = snapshot.Index.Edge(exit.Arm).ToG;
        if (!interior.Contains(fast) || interior.Where(b => b != fast).ToArray() is not [var cold])
        {
            reason = "复制分支的两臂必须独占各自的块";
            return false;
        }
        // 原分支要移至替换操作后。只搬运入口前就有的值，不搬运读取、臂内计算或调用破坏的值。
        foreach (var block in interior)
        {
            if (block.Statements.LastOrDefault() is not Branch { Condition: Compare { Cond: Cond.Eq or Cond.Ne,
                    Left: Use input, Right: Const { Value: 0 } } }
                || input.Variable.Version < 0 || regionDefs.Contains(input.Variable))
            {
                reason = "复制分支不是对入口前既有值的判零";
                return false;
            }
        }
        lowered ??= BodyBuilder.Build(snapshot.ToMethodAnalysis(), snapshot.Types, snapshot.TypeUses,
            new InlineEvidence(snapshot.Types.Types, snapshot.Method), NullInlineProof.Instance);
        if (lowered.Body is not { } body || !TryGetBranch(body, fast, null, out var left)
            || !TryGetBranch(body, cold, snapshot.Types.Types, out var right)
            || !ManagedStructure.Same(left, right))
        {
            reason = "两臂未恢复出相同的托管分支及出口赋值";
            return false;
        }
        reason = null;
        return true;
    }

    private static bool TryGetBranch(ManagedBody body, Block arm, ManagedTypes? coldTypes, out ManagedBranch result)
    {
        result = null!;
        if (body.Blocks.Where(b => b.Address == arm.Start).ToArray() is not [var block]
            || block.Statements.LastOrDefault() is not ManagedBranch { Condition: ComparisonValue { Condition: Cond.Eq or Cond.Ne } test } branch
            || branch.Address != arm.Statements[^1].Address
            || branch.Taken.Target != arm.Successors[0].Start || branch.Fallthrough.Target != arm.Successors[1].Start
            || ManagedValues.InputsAndCopies(branch).SelectMany(ManagedValues.Walk).Any(v => v is HoleValue))
            return false;
        // 初始化已由应用器独立核对。若下降未按触发规则省去它，只剥离同一处、同一类的显式初始化。
        if (block.Statements.Count != 1 && (coldTypes is null || block.Statements is not [ManagedCall call, _]
            || arm.Statements.OfType<Call>().ToArray() is not [{ Op: { Kind: OpKind.RunClassConstructor, Operand: TypeRef owner } } init]
            || RuntimeOps.ClassConstructor(coldTypes, init.Address, owner) is not { } expected
            || !ManagedStructure.Same(call, expected))) return false;

        // 以相等边为 Taken。原生站点不同，不改变边目标、值、类型、局部编号或赋值顺序。
        result = test.Condition == Cond.Eq ? branch with { Address = 0 }
            : new ManagedBranch(0, test with { Condition = Cond.Eq }, branch.Fallthrough, branch.Taken);
        return true;
    }
}

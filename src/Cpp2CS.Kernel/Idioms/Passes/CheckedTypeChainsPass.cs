using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

/// <summary>
/// 抛出形式的内联继承检查：先比层级深度，再比该层的类，不成立即抛出。castclass 抛 InvalidCast；
/// (x as T).M() 的 isinst 失败得到 null，随后的访问抛空引用，clang 把两者合成同样的检查链。两次抛出必须是同一种异常。
/// 几次检查共用后一次比较的，拆开之后那次比较还是分支，失败一侧是抛出同一种异常的块。
/// 也可能深度不够才直接抛空引用，那一层的类不符时先得到 null，走到随后的判空再抛：两条路的结果一样，中间又没有别的效果。
/// </summary>
internal static class CheckedTypeChainsPass
{
    internal static bool CheckedTypeChains(this IdiomState state)
    {
        var changed = false;
        foreach (var head in state.function.Blocks)
            for (var index = 0; index < head.Statements.Count; index++)
            {
                if (head.Statements[index] is not Call { Op.Kind: OpKind.ThrowIf, Op.Operand: "System.InvalidCastException" or "System.NullReferenceException", Arguments: [Compare { Cond: Cond.Ult } depth] } first || StripConversionsPass.StripConversions(state.defs.Full(depth.Left)) is not Load { Width: 8, Address: Binary { Op: BinOp.Add, Right: Const { Value: var objectDepthOffset } } objectDepth } || objectDepthOffset != (ulong)state.facts.RuntimeLayout.ClassTypeHierarchyDepth || TypeChecksPass.DepthOf(state, depth.Right) is not { } type)
                    continue;
                var klass = TypeChecksPass.Depth(state, depth.Left);
                var objectClass = klass is Load { Address: Binary { Left: var basis } } ? basis : objectDepth.Left;
                var hierarchy = new Load(Fold.Simplify(new Binary(BinOp.Add, objectDepth.Left, Expr.C((ulong)state.facts.RuntimeLayout.ClassTypeHierarchy, 64), 64)), 64);
                bool OfType(Expr compare) => state.defs.Full(compare) is Compare test && test.Right == type && test.Left is Load { Width: 64 } item && TermsPass.Terms(item.Address).Contains(hierarchy);
                Variable Insert()
                {
                    var result = state.Fresh();
                    head.Statements.Insert(index++, new Call(first.Address, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.TypeCheck, type.Value), Arguments = [objectClass], Results = [result.Storage], Defines = [result], });
                    state.Result.Hit(Template.InlineTypeCheck);
                    changed = true;
                    return result;
                }
                (Block Block, Define Define, Select Value)? picked = null;
                foreach (var (block, statement) in StraightLine.Following(head, index, StraightLinePolicy.Allocation))
                {
                    if (statement is Define { Value: Select { Condition: Compare { Cond: Cond.Eq or Cond.Ne } } chosen } define && OfType(chosen.Condition)) picked = (block, define, chosen);
                    if (statement is Define or Nop)
                        continue;
                    if (picked is var (from, selected, value) && statement is Call { Op.Kind: OpKind.NullCheck, Arguments: [var needed] } && first.Op!.Operand is "System.NullReferenceException" && block.Handler == head.Handler
                        && (needed is Const { Value: 0 } || needed is Use use && use.Variable == selected.Target && (((Compare)value.Condition).Cond == Cond.Eq ? value.False : value.True) is Const { Value: 0 }))
                    {
                        var known = new Compare(((Compare)value.Condition).Cond == Cond.Eq ? Cond.Ne : Cond.Eq, new Use(Insert(), 64), Expr.C(0, 64));
                        head.Statements[index] = new Nop(first.Address, "TypeCheck");
                        from.Statements[from.Statements.IndexOf(selected)] = selected with { Value = value with { Condition = known } };
                        break;
                    }
                    Block? failing = null;
                    if (statement is Branch { Condition: Compare { Cond: Cond.Eq or Cond.Ne } tested } branch && branch.Target != branch.Fallthrough)
                        failing = block.NormalSuccessors.FirstOrDefault(b => b.Start == (tested.Cond == Cond.Ne ? branch.Target : branch.Fallthrough) && Throws(state, b, (string)first.Op!.Operand!, head.Handler));
                    if ((statement is Call { Op: { Kind: OpKind.ThrowIf, Operand: var thrown }, Arguments: [Compare { Cond: Cond.Ne } condition] } && Equals(thrown, first.Op!.Operand) ? condition
                        : failing is not null ? (Compare)((Branch)statement).Condition with { Cond = Cond.Ne } : null) is not { } compare)
                        break;
                    if (!OfType(compare))
                        break;
                    var result = new Use(Insert(), 64);
                    head.Statements[index] = first with { Arguments = [new Compare(Cond.Eq, result, Expr.C(0, 64))] };
                    if (failing is not null) MachineFunction.RemoveEdge(block, failing);
                    block.Statements[block.Statements.IndexOf(statement)] = failing is null ? new Nop(statement.Address, "TypeCheck") : new Jump(statement.Address, block.NormalSuccessors.Single().Start);
                    break;
                }
            }

        return changed;
    }

    /// <summary>块只抛出这种异常，由同一个处理块接住；途中可以经过不做事的跳转。</summary>
    private static bool Throws(IdiomState state, Block block, string exception, Block? handler)
    {
        for (var steps = 0; steps < 4; steps++, block = block.Successors[0])
        {
            var work = block.Statements.Where(s => s is not (Phi or Nop or Jump or Define { Value: Const })).ToArray();
            if (work is [Call call]) return block.Handler == handler && (call.Op is { Kind: OpKind.ThrowNew, Operand: var thrown } ? Equals(thrown, exception)
                : call.Op is null && state.owner.HelperOf(call) is { Kind: HelperKind.Throw, Detail: var named } && named == exception);
            if (work.Length > 0 || block.Successors.Count != 1) return false;
        }
        return false;
    }
}

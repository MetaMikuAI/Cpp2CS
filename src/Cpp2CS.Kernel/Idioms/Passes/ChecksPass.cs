using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class ChecksPass
{
    internal static bool Checks(this IdiomState state)
    {
        var changed = false;
        foreach (var block in state.function.Blocks.ToArray())
        {
            var head = block;
            if (state.removed.Contains(head) || head.Statements.LastOrDefault() is not Branch branch)
                continue;
            var normal = head.NormalSuccessors.ToArray();
            // 抛异常之前核对栈保护值：条件不是抛不抛，两边都不返回。留给栈保护归一处理。
            if (normal.Length != 2 || normal[0] == normal[1] || normal.Any(state.FailsStackGuard))
                continue;
            for (var side = 0; side < 2; side++)
            {
                if (state.ThrowBlock(normal[side]) is not { } helper || state.ThrowBlock(normal[1 - side]) is not null)
                    continue;
                if (!FoldedCheckEdges.Preserve(state.function, ref head, normal[side], side, state.Fresh))
                    continue;
                var condition = Fold.Simplify(side == 0 ? branch.Condition : new Not(branch.Condition));
                var (kind, template, arguments) = (helper.Detail, condition) switch
                {
                    ("System.NullReferenceException", Compare { Cond: Cond.Eq, Left: { Width: 64 } value, Right: Const { Value: 0 } }) => (OpKind.NullCheck, Template.NullCheck, new[] { value }),
                    ("System.IndexOutOfRangeException", Compare { Cond: Cond.Uge or Cond.Ugt or Cond.Ule or Cond.Ult } compare) => (OpKind.BoundsCheck, Template.BoundsCheck, BoundsPass.Bounds(compare)),
                    _ => (OpKind.ThrowIf, Template.ThrowIf, new[] { condition }),
                };
                var op = new Call(branch.Address, CallKind.Direct, ((Call)normal[side].Statements[^1]).Target)
                {
                    Op = new RuntimeOp(kind, kind == OpKind.ThrowIf ? helper.Detail : null),
                    Arguments = arguments,
                    NativeExceptionSite = normal[side].Statements[^1].Address,
                };
                head.Statements[^1] = op;
                head.Statements.Add(new Jump(branch.Address, normal[1 - side].Start));
                MachineFunction.RemoveEdgeAt(head, side);
                state.Result.Hit(template);
                changed = true;
                break;
            }
        }

        return changed;
    }

    /// <summary>块只报告栈保护值被改写，随后终止进程。</summary>
    private static bool FailsStackGuard(this IdiomState state, Block block) => block.Statements.OfType<Call>().FirstOrDefault() is { } call
        && (call.Op is { Kind: OpKind.Import, Operand: string known } ? known : state.owner.HelperOf(call) is { Kind: HelperKind.Import, Detail: { } named } ? named : null) is { } import
        && state.facts.Machine.StackGuard.IsFailureImport(import);
}

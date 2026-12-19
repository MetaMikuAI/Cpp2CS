using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

internal static class UnboxGuardsPass
{
    internal static bool UnboxGuards(this IdiomState state)
    {
        var elementOffset = (ulong)state.facts.RuntimeLayout.ClassElementClass;
        var changed = false;
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op.Kind: OpKind.ThrowIf, Op.Operand: "System.InvalidCastException", Arguments: [Compare { Cond: Cond.Ne } compare] } check)
                    continue;
                if (!MatchOperands(e => state.defs.Expand(e), compare.Left, compare.Right, elementOffset, out var obj, out var type)
                    && !MatchOperands(e => state.defs.Expand(e), compare.Right, compare.Left, elementOffset, out obj, out type))
                    continue;
                var (unboxBlock, unboxIndex, unbox) = FindFollowingUnbox(block, i);
                if (unbox is null || unbox.Arguments.Length == 0 || !Equals(state.defs.Expand(unbox.Arguments[0]), state.defs.Expand(obj!)))
                    continue;
                if (unbox.Arguments.Length > 1 && state.defs.Expand(unbox.Arguments[1]) is Symbol { Kind: SymbolKind.Class } expected
                    && !Equals(expected.Value, type)) continue;
                if (unbox.Op?.Operand is { } existing)
                {
                    if (!Equals(existing, type)) continue;
                }
                else if (unbox.Op is not null)
                {
                    // 单参 unbox 缺失显式类型实参时，由前置类型等式检查唯一补全拆箱目标类型。
                    unboxBlock!.Statements[unboxIndex] = unbox with { Op = unbox.Op with { Operand = type } };
                }
                // unbox 在同一位置执行类型与 null 检查，原生 element_class 检查不另造托管字段访问。
                block.Statements[i] = new Nop(check.Address, "拆箱类型检查");
                changed = true;
            }

        return changed;
    }

    private static bool MatchOperands(
        Func<Expr, Expr> expand,
        Expr objectSide,
        Expr typeSide,
        ulong elementOffset,
        out Expr? obj,
        out TypeRef? type)
    {
        obj = null;
        type = null;
        if (expand(objectSide) is not Load { Width: 64, Address: Binary { Op: BinOp.Add } leftAdd }
            || !MatchAddOffset(leftAdd, elementOffset, out var klassExpr)
            || expand(klassExpr!) is not Load { Width: 64, Address: var targetObj })
            return false;
        if (expand(typeSide) is not Load { Width: 64, Address: Binary { Op: BinOp.Add } rightAdd }
            || !MatchAddOffset(rightAdd, elementOffset, out var symbolExpr)
            || expand(symbolExpr!) is not Symbol { Kind: SymbolKind.Class, Value: TypeRef targetType })
            return false;
        obj = targetObj;
        type = targetType;
        return true;
    }

    private static bool MatchAddOffset(Binary add, ulong expectedOffset, out Expr? baseExpr)
    {
        if (add.Right is Const { Value: var r } && r == expectedOffset) { baseExpr = add.Left; return true; }
        if (add.Left is Const { Value: var l } && l == expectedOffset) { baseExpr = add.Right; return true; }
        baseExpr = null;
        return false;
    }

    private static (Block? Block, int Index, Call? Unbox) FindFollowingUnbox(Block block, int checkIndex)
    {
        for (var j = checkIndex + 1; j < block.Statements.Count; j++)
        {
            if (SkippableBeforeUnbox(block.Statements[j])) continue;
            return block.Statements[j] is Call { Op.Kind: OpKind.Unbox } call ? (block, j, call) : (null, -1, null);
        }
        if (block.NormalSuccessors.ToArray() is [var next] && next.Predecessors.Count == 1)
        {
            for (var j = 0; j < next.Statements.Count; j++)
            {
                if (SkippableBeforeUnbox(next.Statements[j])) continue;
                return next.Statements[j] is Call { Op.Kind: OpKind.Unbox } call ? (next, j, call) : (null, -1, null);
            }
        }
        return (null, -1, null);
    }

    private static bool SkippableBeforeUnbox(Stmt statement) => statement switch
    {
        Nop or Jump => true,
        Define d => IsPureBeforeUnbox(d.Value),
        Store s => IsPrivateFrameAddress(s.Target) && IsPureBeforeUnbox(s.Value),
        _ => false,
    };

    private static bool IsPrivateFrameAddress(Expr target) => target switch
    {
        FrameAddress or StackAllocation => true,
        Binary { Op: BinOp.Add or BinOp.Sub, Left: var left, Right: Const } => left is FrameAddress or StackAllocation,
        _ => false,
    };

    private static bool IsPureBeforeUnbox(Expr expr) => !ExprMap.Walk(expr).Any(e => e is Load or Binary { Op: BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem });
}

using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Spine;

/// <summary>
/// 统一的“主图 G 上可用性与表达式物化”判定器。
/// 词汇接口 <see cref="IVocabulary.AvailableBefore"/> 与应用器 <see cref="FactApplier"/> 共用同一套实现，
/// 确保识别器判断为可用的值在应用器提交时必然可以物化为支配目标点的主图 G 表达式。
/// </summary>
internal static class GraphMaterializer
{
    private const int MaxDepth = 16;

    public static bool TrySiteLocationG(SiteRef site, AnalysisIndex index, out Block blockG, out int stmtIndexG)
    {
        switch (site.Kind)
        {
            case SiteKind.Call when site.AsCall is { } cid && index.IsValid(cid):
                var c = index.Call(cid);
                blockG = c.GraphBlock;
                stmtIndexG = c.GraphStatementIndex;
                return stmtIndexG >= 0 && stmtIndexG < blockG.Statements.Count;

            case SiteKind.Branch when site.AsBranch is { } bid && index.IsValid(bid):
                var b = index.Branch(bid);
                blockG = b.GraphBlock;
                stmtIndexG = blockG.Statements.Count - 1;
                return stmtIndexG >= 0 && blockG.Statements[stmtIndexG] is Branch;

            case SiteKind.Access when site.AsAccess is { } aid && index.IsValid(aid):
                var a = index.Access(aid);
                blockG = a.GraphBlock;
                stmtIndexG = FindAccessStatementIndexG(blockG, a.Address, a.Kind == AccessKind.Write, a.Ordinal);
                return stmtIndexG >= 0;

            case SiteKind.Block when site.AsBlock is { } blkid && index.IsValid(blkid):
                blockG = index.GraphBlock(blkid);
                stmtIndexG = 0;
                return true;

            default:
                blockG = null!;
                stmtIndexG = -1;
                return false;
        }
    }

    public static bool TryMaterialize(
        ValueId valueId,
        Block targetBlockG,
        int targetStmtIndexG,
        AnalysisSnapshot snapshot,
        out Expr? expr,
        out string? reason)
    {
        var index = snapshot.Index;
        if (!index.IsValid(valueId))
        {
            expr = null;
            reason = $"值句柄 {valueId} 无效";
            return false;
        }

        var sym = SymTable.Resolve(index.Value(valueId));
        if (TryMaterializeSym(sym, targetBlockG, targetStmtIndexG, snapshot, depth: 0, new HashSet<Sym>(), out expr))
        {
            reason = null;
            return true;
        }

        expr = null;
        reason = $"值 {valueId} 在主图 G 的 {targetBlockG}#{targetStmtIndexG} 处不可用或无法物化";
        return false;
    }

    public static bool VariableAvailableBefore(
        Variable variable,
        Block targetBlockG,
        int targetStmtIndexG,
        AnalysisSnapshot snapshot)
    {
        if (variable.Version == 0) return true;
        if (variable.Version < 0) return false;
        if ((uint)targetBlockG.Index >= (uint)snapshot.GraphG.Blocks.Count) return false;
        if (!snapshot.Index.TryGraphVarDefinition(variable, out var defBlockG, out var defStmtIndexG))
            return false;
        if ((uint)defBlockG.Index >= (uint)snapshot.GraphG.Blocks.Count) return false;
        if (!snapshot.DominatorsG.Dominates(defBlockG.Index, targetBlockG.Index)) return false;
        return !ReferenceEquals(defBlockG, targetBlockG) || defStmtIndexG < targetStmtIndexG;
    }

    private static bool TryMaterializeSym(
        Sym sym,
        Block targetBlockG,
        int targetStmtIndexG,
        AnalysisSnapshot snapshot,
        int depth,
        HashSet<Sym> visiting,
        out Expr? expr)
    {
        expr = null;
        if (depth > MaxDepth) return false;
        sym = SymTable.Resolve(sym);
        if (!visiting.Add(sym)) return false;

        try
        {
            // 1. 优先复用主图 G 中已经存在且支配目标点的 SSA 变量
            foreach (var v in snapshot.Index.GraphVariablesFor(sym))
            {
                if (!VariableAvailableBefore(v, targetBlockG, targetStmtIndexG, snapshot)) continue;
                if (v.Width == sym.Width)
                {
                    expr = new Use(v, v.Width);
                    return true;
                }
                if (v.Width > sym.Width)
                {
                    expr = new Ir.Convert(ConvKind.Truncate, new Use(v, v.Width), sym.Width);
                    return true;
                }
            }

            // 2. 常量与元数据实体
            if (sym is ConstSym c)
            {
                expr = Expr.C(c.Value, c.Width);
                return true;
            }
            if (sym is EntitySym e)
            {
                expr = e.Symbol;
                return true;
            }

            // 3. 切片、投影 φ 与零扩展拼接
            if (sym is PhiSym { Projection: { } proj })
            {
                if (!TryMaterializeSym(proj.Whole, targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var wholeExpr))
                    return false;
                expr = proj.Low == 0
                    ? (wholeExpr!.Width == sym.Width ? wholeExpr : new Ir.Convert(ConvKind.Truncate, wholeExpr, sym.Width))
                    : new Extract(wholeExpr!, proj.Low, sym.Width);
                return true;
            }

            if (sym is SliceSym slice)
            {
                if (!TryMaterializeSym(slice.Base, targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var baseExpr))
                    return false;
                expr = slice.Low == 0
                    ? (baseExpr!.Width == slice.Width ? baseExpr : new Ir.Convert(ConvKind.Truncate, baseExpr, slice.Width))
                    : new Extract(baseExpr!, slice.Low, slice.Width);
                return true;
            }

            if (sym is ConcatSym { Parts: [var lowPart, ..] } concat
                && concat.Parts.Skip(1).All(static p => p is ConstSym { Value: 0 }))
            {
                if (!TryMaterializeSym(lowPart, targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var lowExpr))
                    return false;
                expr = lowExpr!.Width == concat.Width ? lowExpr : new Ir.Convert(ConvKind.ZeroExtend, lowExpr, concat.Width);
                return true;
            }

            // 4. 纯标量运算（比较、二元/一元运算、类型转换、选择、布尔逻辑）
            if (sym is OpSym op)
            {
                switch (op.Op.Kind)
                {
                    case OperatorKind.Binary when op.Args.Length == 2:
                        if (!TryMaterializeSym(op.Args[0], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var b0)
                            || !TryMaterializeSym(op.Args[1], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var b1))
                            return false;
                        expr = new Binary(op.Op.Binary, b0!, b1!, op.Width);
                        return true;

                    case OperatorKind.Unary when op.Args.Length == 1:
                        if (!TryMaterializeSym(op.Args[0], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var u0))
                            return false;
                        expr = new Unary(op.Op.Unary, u0!, op.Width);
                        return true;

                    case OperatorKind.Compare when op.Args.Length == 2:
                        if (!TryMaterializeSym(op.Args[0], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var c0)
                            || !TryMaterializeSym(op.Args[1], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var c1))
                            return false;
                        if (c0!.Width != c1!.Width) return false;
                        expr = new Compare(op.Op.Cond, c0, c1);
                        return true;

                    case OperatorKind.Convert when op.Args.Length == 1:
                        if (!TryMaterializeSym(op.Args[0], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var cv))
                            return false;
                        expr = new Ir.Convert(op.Op.Conversion, cv!, op.Width) { FloatOverflow = op.Op.FloatOverflow };
                        return true;

                    case OperatorKind.Select when op.Args.Length == 3:
                        if (!TryMaterializeSym(op.Args[0], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var s0)
                            || !TryMaterializeSym(op.Args[1], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var s1)
                            || !TryMaterializeSym(op.Args[2], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var s2))
                            return false;
                        expr = new Select(s0!, s1!, s2!, op.Width);
                        return true;

                    case OperatorKind.And when op.Args.Length == 2:
                        if (!TryMaterializeSym(op.Args[0], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var and0)
                            || !TryMaterializeSym(op.Args[1], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var and1))
                            return false;
                        expr = new Binary(BinOp.And, and0!, and1!, 1);
                        return true;

                    case OperatorKind.Or when op.Args.Length == 2:
                        if (!TryMaterializeSym(op.Args[0], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var or0)
                            || !TryMaterializeSym(op.Args[1], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var or1))
                            return false;
                        expr = new Binary(BinOp.Or, or0!, or1!, 1);
                        return true;

                    case OperatorKind.Not when op.Args.Length == 1:
                        if (!TryMaterializeSym(op.Args[0], targetBlockG, targetStmtIndexG, snapshot, depth + 1, visiting, out var not0))
                            return false;
                        expr = new Compare(Cond.Eq, not0!, Expr.C(0, not0!.Width));
                        return true;
                }
            }

            return false;
        }
        finally
        {
            visiting.Remove(sym);
        }
    }

    private static int FindAccessStatementIndexG(Block blockG, ulong address, bool isWrite, int ordinal)
    {
        var count = 0;
        for (var i = 0; i < blockG.Statements.Count; i++)
        {
            var st = blockG.Statements[i];
            if (st.Address != address) continue;
            var matches = isWrite
                ? st is Store or OrderedAccess { Stored: not null }
                : st is OrderedAccess { Stored: null } || ExprMap.Operands(st).SelectMany(ExprMap.Walk).Any(e => e is Load);
            if (matches && count++ == ordinal) return i;
        }
        return -1;
    }
}

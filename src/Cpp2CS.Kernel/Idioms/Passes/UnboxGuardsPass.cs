using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

/// <summary>
/// 运行时的拆箱只接收对象，要拆成的类型由前面的 element_class 检查给出（il2cpp-codegen-il2cpp.h 的 UnBox）。
/// 几处拆箱的尾部常被合在一起，检查各在自己的入边上：到达拆箱的每条路径都刚检查过这个对象，类型就由那些检查给出，
/// 几条路径类型不同时是合流值，由路径拆分分开。
/// </summary>
internal static class UnboxGuardsPass
{
    /// <summary>找到的检查，以及类型在各层合流处要补的 φ：来源是各入边上的类。</summary>
    private sealed class Plan
    {
        public List<(Block Block, int Index)> Guards { get; } = [];
        public List<(Block Block, Variable Target, Expr[] Sources)> Joins { get; } = [];
    }

    internal static bool UnboxGuards(this IdiomState state)
    {
        var changed = false;
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op.Kind: OpKind.Unbox, Arguments.Length: > 0 } unbox) continue;
                var plan = new Plan();
                if (Checked(state, block, i, state.defs.Full(unbox.Arguments[0]), plan, []) is not { } klass) continue;
                if (unbox.Arguments.Length > 1 && state.defs.Expand(unbox.Arguments[1]) is Symbol { Kind: SymbolKind.Class } bound && bound != klass) continue;
                var type = (klass as Symbol)?.Value;
                if (unbox.Op!.Operand is { } existing)
                {
                    if (!Equals(existing, type)) continue;
                }
                else block.Statements[i] = unbox with { Op = unbox.Op with { Operand = type }, Arguments = [unbox.Arguments[0], klass] };
                // unbox 在同一位置执行类型与 null 检查，原生 element_class 检查不另造托管字段访问。
                foreach (var (from, index) in plan.Guards) from.Statements[index] = new Nop(from.Statements[index].Address, "拆箱类型检查");
                foreach (var (merge, target, sources) in plan.Joins)
                {
                    merge.Statements.Insert(0, new Phi(merge.Start, target, sources.Select((source, edge) => Named(state, merge.Predecessors[edge], source)).ToArray()));
                    if (merge == block) i++;
                }
                changed = true;
            }
        return changed;
    }

    /// <summary>
    /// 到达 block 的第 end 条语句的每条路径都刚检查过对象 obj 时，检查用的类。检查与这里之间只有不影响检查结果的语句，也没有别的去处：
    /// 移到拆箱处一起做不会越过别的效果。检查与拆箱出自同一个模板，在同一个 try 里；每个抛出点各有自己的落地块，不能拿来比较。
    /// </summary>
    private static Expr? Checked(IdiomState state, Block block, int end, Expr obj, Plan plan, HashSet<Block> visited)
    {
        for (var i = end - 1; i >= 0; i--)
        {
            var statement = block.Statements[i];
            if (statement is Call { Op.Kind: OpKind.ThrowIf, Op.Operand: "System.InvalidCastException", Arguments: [Compare { Cond: Cond.Ne } compare] })
            {
                var elementOffset = (ulong)state.facts.RuntimeLayout.ClassElementClass;
                if (!MatchOperands(e => state.defs.Expand(e), compare.Left, compare.Right, elementOffset, out var tested, out var klass)
                    && !MatchOperands(e => state.defs.Expand(e), compare.Right, compare.Left, elementOffset, out tested, out klass)
                    || state.defs.Full(tested!) != obj) return null;
                plan.Guards.Add((block, i));
                return klass;
            }
            if (statement is not Phi && !SkippableBeforeUnbox(statement)) return null;
        }
        if (block.Predecessors.Count == 0 || block.IsLandingPad || !visited.Add(block)) return null;
        var joins = block.Statements.OfType<Phi>().ToDictionary(p => p.Target);
        var classes = new Expr[block.Predecessors.Count];
        for (var edge = 0; edge < classes.Length; edge++)
        {
            var from = block.Predecessors[edge];
            if (from.NormalSuccessors.ToArray() is not [var only] || only != block) return null;
            var arriving = state.defs.Full(ExprMap.Map(obj, part => part is Use use && joins.TryGetValue(use.Variable, out var phi) ? use with { Variable = phi.Sources[edge] } : null));
            if (Checked(state, from, from.Statements.Count, arriving, plan, visited) is not { } klass) return null;
            classes[edge] = klass;
        }
        // 同一个类：它的定义支配每一处检查，也就支配这里。
        if (classes.Distinct().Count() == 1) return classes[0];
        var target = state.Fresh();
        plan.Joins.Add((block, target, classes));
        return new Use(target, 64);
    }

    /// <summary>类在入边上的变量；是元数据符号时在前驱末尾定义一个。</summary>
    private static Variable Named(IdiomState state, Block from, Expr klass)
    {
        if (klass is Use { Width: 64 } use && use.Variable.Width == 64) return use.Variable;
        var variable = state.Fresh();
        var at = from.Statements.LastOrDefault() is Jump ? from.Statements.Count - 1 : from.Statements.Count;
        from.Statements.Insert(at, new Define(from.Statements.LastOrDefault()?.Address ?? from.Start, variable, klass));
        return variable;
    }

    private static bool MatchOperands(
        Func<Expr, Expr> expand,
        Expr objectSide,
        Expr typeSide,
        ulong elementOffset,
        out Expr? obj,
        out Expr? klass)
    {
        obj = null;
        klass = null;
        if (expand(objectSide) is not Load { Width: 64, Address: Binary { Op: BinOp.Add } leftAdd }
            || !MatchAddOffset(leftAdd, elementOffset, out var klassExpr)
            || expand(klassExpr!) is not Load { Width: 64, Address: var targetObj })
            return false;
        if (expand(typeSide) is not Load { Width: 64, Address: Binary { Op: BinOp.Add } rightAdd }
            || !MatchAddOffset(rightAdd, elementOffset, out var expected))
            return false;
        obj = targetObj;
        klass = expand(expected!);
        return klass is Symbol { Kind: SymbolKind.Class } or Use;
    }

    private static bool MatchAddOffset(Binary add, ulong expectedOffset, out Expr? baseExpr)
    {
        if (add.Right is Const { Value: var r } && r == expectedOffset) { baseExpr = add.Left; return true; }
        if (add.Left is Const { Value: var l } && l == expectedOffset) { baseExpr = add.Right; return true; }
        baseExpr = null;
        return false;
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

using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

internal static class IncomingValues
{
    /// <summary>在所有入边投影纯计算，整组可表达时才写入。前驱有其他出口时，额外求值也不可读取内存、分配或抛出。</summary>
    internal static Variable? Project(Block join, ulong address, int width, Func<IReadOnlyDictionary<Variable, Variable>, Expr?> project,
        Func<int, Variable> fresh)
    {
        var edges = NativePaths.ComputationPlacements(join);
        if (edges.Length == 0) return null;
        var values = new Expr[edges.Length];
        for (var i = 0; i < edges.Length; i++)
        {
            if (project(edges[i].Sources) is not { } value || !Pure(value, metadata: false)) return null;
            values[i] = value;
        }
        var target = fresh(width);
        Define(join, edges, address, target, values, fresh);
        return target;
    }

    internal static bool Pure(Expr value) => Pure(value, metadata: true);

    internal static bool Pure(Expr value, bool metadata = true, Func<Variable, bool>? available = null) =>
        (metadata || value is not (Symbol or ClassProperty)) && PureNode(value)
        && (value is not Use use || available is null || available(use.Variable))
        && ExprMap.Children(value).All(child => Pure(child, metadata, available));

    internal static bool PureNode(Expr value) => value is Const or Use { Variable.Version: >= 0 } or Symbol or Entry or FrameAddress or ClassProperty
        or Binary { Op: BinOp.Add or BinOp.Sub or BinOp.Mul or BinOp.Shl or BinOp.LShr or BinOp.AShr or BinOp.Ror or BinOp.And or BinOp.Or or BinOp.Xor }
        or Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate or ConvKind.Bitcast }
        or Unary { Op: UnOp.Neg or UnOp.Not } or Compare or Select or Logical or Not or Extract or Insert;

    // 独立的读取或调用结果保留各自的 SSA 身份，只有可重算的定义才能用于比较两条入边。
    internal static Expr Expand(Expr expression, Func<Variable, Expr?> definition, int remaining = 16) =>
        remaining <= 0 ? expression : ExprMap.Map(expression, node =>
        {
            if (node is not Use use || definition(use.Variable) is not { } source || !Pure(source)) return null;
            var value = Expand(source, definition, remaining - 1);
            return use.FromDefinition(value);
        });

    internal static void Define(Block join, IncomingPlacement[] edges, ulong address, Variable target, Expr[] values,
        Func<int, Variable> fresh)
    {
        var sources = new Variable[edges.Length];
        for (var i = 0; i < edges.Length; i++)
        {
            sources[i] = fresh(target.Width);
            edges[i].Predecessor.Statements.Insert(edges[i].Index, new Define(address, sources[i], values[i]));
        }
        join.Statements.Insert(join.Statements.TakeWhile(s => s is Phi).Count(), new Phi(address, target, sources));
    }
}

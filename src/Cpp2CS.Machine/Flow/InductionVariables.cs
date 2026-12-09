using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

/// <summary>双入边合流上的同宽递推：初值来自 Seed 边，另一条边每次增加 Step，运算按 Width 取模。</summary>
internal sealed record InductionVariable(Phi Phi, int Seed, Expr Initial, ulong Step, int Width)
{
    // 在循环头保留原 SSA 变量；普通读取、窄读取和出边的 φ 来源仍使用各自的位宽。
    internal void DefineFrom(Block header, Phi index, Expr initial)
    {
        var scaled = Fold.Binary(BinOp.Mul, new Use(index.Target, Width), Expr.C(Step, Width), Width);
        var expression = Fold.Binary(BinOp.Add, initial, scaled, Width);
        header.Statements.Remove(Phi);
        header.Statements.Insert(header.Statements.TakeWhile(s => s is Ir.Phi).Count(), new Define(Phi.Address, Phi.Target, expression));
    }
}

internal static class InductionVariables
{
    /// <summary>只读取机器 SSA 的递推事实；初值的不变性与用途由使用方检查。</summary>
    public static InductionVariable? Read(Block block, Phi phi, int seed, Func<Expr, Expr?> definition)
    {
        var width = phi.Target.Width;
        if (block.Predecessors.Count != 2 || phi.Sources.Length != 2 || seed is not (0 or 1)
            || width is not (32 or 64) || phi.Sources.Any(s => s is null || s.Width != width)) return null;
        var input = new Use(phi.Sources[seed], width);
        var initial = definition(input) ?? input;
        if (initial.Width != width || definition(new Use(phi.Sources[1 - seed], width)) is not Binary
            { Op: BinOp.Add, Left: Use previous, Right: Const step } update
            || update.Width != width || previous.Width != width || ExprMap.CopySource(previous, definition)?.Source.Variable != phi.Target || step.Width != width) return null;
        return new(phi, seed, initial, step.Value & Expr.Mask(width), width);
    }

}

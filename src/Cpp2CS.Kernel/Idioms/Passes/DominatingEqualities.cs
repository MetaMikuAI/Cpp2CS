using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

/// <summary>
/// 支配边上的相等事实：条件分支一侧的目的块只有这一个前驱时，“某变量的一段位等于常量”在它支配的块里都成立。
/// 只作只读查询，不修改控制流或表达式。
/// </summary>
internal sealed class DominatingEqualities
{
    private readonly record struct Slice(Variable Variable, int Low, int Width);

    private readonly Dominators dominators;
    private readonly Dictionary<Variable, Expr> aliases = [];
    private readonly Dictionary<Variable, List<(Block Scope, Slice Bits, ulong Value)>> facts = [];
    private readonly List<(Block Scope, Variable Variable, Symbol Class)> classes = [];

    private DominatingEqualities(MachineFunction function)
    {
        dominators = Dominators.Compute(function);
        foreach (var define in function.Blocks.SelectMany(b => b.Statements).OfType<Define>())
            if (define.Value is Use or Extract or Ir.Convert { Kind: ConvKind.Truncate }) aliases[define.Target] = define.Value;
        foreach (var block in function.Blocks)
        {
            if (block.Statements.LastOrDefault() is not Branch branch || block.NormalSuccessors.ToArray() is not [var taken, var fallthrough] || taken == fallthrough) continue;
            foreach (var (scope, truth) in new[] { (taken, true), (fallthrough, false) })
            {
                if (scope.Predecessors is not [_] || scope == function.EntryBlock) continue;
                if (Equality(branch.Condition, truth) is var (bits, value))
                {
                    if (!facts.TryGetValue(bits.Variable, out var known)) facts[bits.Variable] = known = [];
                    known.Add((scope, bits, value));
                }
                if (ClassEquality(branch.Condition, truth) is var (subject, type)) classes.Add((scope, subject, type));
            }
        }
    }

    /// <summary>块的编号与次序不一致，或有到不了的块时，支配关系算不出来。</summary>
    internal static DominatingEqualities? TryCreate(MachineFunction function)
    {
        if (function.Blocks.Count == 0 || function.Blocks.Where((block, i) => block.Index != i).Any()) return null;
        var reachable = new HashSet<Block>();
        for (var pending = new Stack<Block>([function.EntryBlock]); pending.TryPop(out var block);)
            if (reachable.Add(block)) foreach (var next in block.Successors) pending.Push(next);
        return reachable.Count == function.Blocks.Count ? new(function) : null;
    }

    /// <summary>表达式在给定块入口已知等于的常量；要完全落在一条事实的位段内，几条事实说法不同时不算。</summary>
    internal bool TryConstant(Expr expr, Block at, out ulong value)
    {
        value = 0;
        if (Bits(expr) is not { } part || !facts.TryGetValue(part.Variable, out var known)) return false;
        var values = known.Where(f => dominators.Dominates(f.Scope.Index, at.Index) && part.Low >= f.Bits.Low && part.Low + part.Width <= f.Bits.Low + f.Bits.Width)
            .Select(f => f.Value >> (part.Low - f.Bits.Low) & Expr.Mask(part.Width)).Distinct().ToArray();
        if (values is not [var only]) return false;
        value = only;
        return true;
    }

    /// <summary>
    /// 表达式在给定块入口已知等于的类。判断过“对象的类就是 T”之后，编译器把对象的类当成 T 用，后面 T 的初始化、分配里就只剩对象的类。
    /// </summary>
    internal Symbol? Class(Expr expr, Block at) => Bits(expr) is { Low: 0, Width: 64 } whole
        && classes.Where(f => f.Variable == whole.Variable && dominators.Dominates(f.Scope.Index, at.Index)).Select(f => f.Class).Distinct().ToArray() is [var only] ? only : null;

    /// <summary>把表达式中在给定块入口已知等于常量的部分代入后化简。</summary>
    internal Expr Substitute(Expr expr, Block at) =>
        Fold.Simplify(ExprMap.Map(expr, part => part.Width is > 0 and <= 64 && TryConstant(part, at, out var value) ? Expr.C(value, part.Width) : null));

    private (Variable Subject, Symbol Class)? ClassEquality(Expr condition, bool truth)
    {
        while (condition is Not not) (condition, truth) = (not.Operand, !truth);
        if (condition is not Compare compare || compare.Cond != (truth ? Cond.Eq : Cond.Ne)) return null;
        var (subject, type) = compare is { Left: Symbol { Kind: SymbolKind.Class } left } ? (compare.Right, left) : (compare.Left, compare.Right as Symbol);
        return type is { Kind: SymbolKind.Class } && Bits(subject) is { Low: 0, Width: 64 } whole ? (whole.Variable, type) : null;
    }

    private (Slice Bits, ulong Value)? Equality(Expr condition, bool truth)
    {
        while (condition is Not not) (condition, truth) = (not.Operand, !truth);
        if (condition is not Compare { Right: Const { Width: > 0 and <= 64 } constant } compare || compare.Cond != (truth ? Cond.Eq : Cond.Ne)) return null;
        var tested = compare.Left;
        while (tested is Ir.Convert { Kind: ConvKind.ZeroExtend } widened) tested = widened.Operand;
        // 扩展出来的高位是零，常量的高位不是零时两边不会相等。
        return tested.Width is > 0 and <= 64 && (constant.Value & ~Expr.Mask(tested.Width)) == 0 && Bits(tested) is { } bits ? (bits, constant.Value) : null;
    }

    /// <summary>表达式是哪个变量的哪一段位；从运算结果里取出来的追不到别的变量，就算它自己的。</summary>
    private Slice? Bits(Expr expr, int depth = 0) => (expr, depth) switch
    {
        (_, > 16) => null,
        (Use { Width: > 0 and <= 64 } use, _) when use.Width <= use.Variable.Width => aliases.TryGetValue(use.Variable, out var alias) && Bits(alias, depth + 1) is { } bits
            ? use.Width <= bits.Width ? bits with { Width = use.Width } : null : new(use.Variable, 0, use.Width),
        (Extract { Low: >= 0, Width: > 0 and <= 64 } part, _) => Bits(part.Operand, depth + 1) is { } bits && part.Low + part.Width <= bits.Width ? new(bits.Variable, bits.Low + part.Low, part.Width) : null,
        (Ir.Convert { Kind: ConvKind.Truncate, Width: > 0 and <= 64 } narrow, _) => Bits(narrow.Operand, depth + 1) is { } bits && narrow.Width <= bits.Width ? bits with { Width = narrow.Width } : null,
        _ => null,
    };
}

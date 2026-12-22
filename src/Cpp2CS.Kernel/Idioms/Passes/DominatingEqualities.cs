using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

/// <summary>
/// 支配边上的相等事实查询：从“某 SSA 变量的一段位等于常量”（或其否定）的条件分支出边收集事实；
/// 仅当出边目的块只有唯一前驱且分支的两个目的块不同时，在该目的块及其支配的块内成立。
/// 只作只读查询，不修改控制流或表达式。
/// </summary>
internal sealed class DominatingEqualities
{
    private readonly record struct Slice(Variable Variable, int Low, int Width);
    private readonly record struct Fact(Block Scope, int Low, int Width, ulong Value);

    private readonly Dominators dominators;
    private readonly Dictionary<Variable, List<Fact>> facts;
    private readonly Dictionary<Variable, Expr> pureAliases;
    private readonly HashSet<Variable> duplicateDefs;

    private DominatingEqualities(
        Dominators dominators,
        Dictionary<Variable, List<Fact>> facts,
        Dictionary<Variable, Expr> pureAliases,
        HashSet<Variable> duplicateDefs)
    {
        this.dominators = dominators;
        this.facts = facts;
        this.pureAliases = pureAliases;
        this.duplicateDefs = duplicateDefs;
    }

    internal static DominatingEqualities? TryCreate(MachineFunction function)
    {
        if (function.Blocks.Count == 0) return null;
        for (var i = 0; i < function.Blocks.Count; i++)
            if (function.Blocks[i].Index != i) return null;

        var reachable = new HashSet<Block>();
        var queue = new Queue<Block>();
        reachable.Add(function.Blocks[0]);
        queue.Enqueue(function.Blocks[0]);
        while (queue.TryDequeue(out var block))
            foreach (var next in block.Successors)
                if (reachable.Add(next)) queue.Enqueue(next);
        if (reachable.Count != function.Blocks.Count) return null;

        var defined = new HashSet<Variable>();
        var duplicateDefs = new HashSet<Variable>();
        var pureAliases = new Dictionary<Variable, Expr>();
        void RecordDef(Variable variable)
        {
            if (!defined.Add(variable)) duplicateDefs.Add(variable);
        }

        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
            {
                switch (stmt)
                {
                    case Define define:
                        RecordDef(define.Target);
                        if (IsPureSliceOrUse(define.Value)) pureAliases[define.Target] = define.Value;
                        break;
                    case Phi phi:
                        RecordDef(phi.Target);
                        break;
                    case Call call:
                        foreach (var target in call.Defines) RecordDef(target);
                        break;
                    case OrderedAccess { Defined: { } target }:
                        RecordDef(target);
                        break;
                }
            }
        foreach (var duplicate in duplicateDefs) pureAliases.Remove(duplicate);

        var dominators = Dominators.Compute(function);
        var facts = new Dictionary<Variable, List<Fact>>();
        foreach (var block in function.Blocks)
        {
            if (block.Statements.LastOrDefault() is not Branch branch || branch.Target == branch.Fallthrough) continue;
            var normal = block.NormalSuccessors.ToArray();
            if (normal.Length != 2 || normal[0] == normal[1]) continue;
            var taken = normal.FirstOrDefault(b => b.Start == branch.Target);
            var fallthrough = normal.FirstOrDefault(b => b.Start == branch.Fallthrough);
            if (taken is null || fallthrough is null || taken == fallthrough) continue;

            void RecordEdge(Block scope, bool truth)
            {
                if (scope == function.Blocks[0] || scope.Predecessors.Count != 1 || scope.Predecessors[0] != block) return;
                if (!TryExtractEquality(branch.Condition, truth, pureAliases, duplicateDefs, out var slice, out var value)) return;
                if (!facts.TryGetValue(slice.Variable, out var list))
                    facts[slice.Variable] = list = [];
                list.Add(new Fact(scope, slice.Low, slice.Width, value));
            }

            RecordEdge(taken, truth: true);
            RecordEdge(fallthrough, truth: false);
        }

        return new DominatingEqualities(dominators, facts, pureAliases, duplicateDefs);
    }

    /// <summary>查询表达式在给定块入口是否已知等于某个常量（位段必须完全落在支配边事实的位段内）。</summary>
    internal bool TryConstant(Expr expr, Block at, out ulong value)
    {
        value = 0;
        if (!TryBitSlice(expr, pureAliases, duplicateDefs, 0, out var slice)) return false;
        if (!facts.TryGetValue(slice.Variable, out var list)) return false;
        var found = false;
        ulong result = 0;
        foreach (var fact in list)
        {
            if (!dominators.Dominates(fact.Scope.Index, at.Index)) continue;
            if (slice.Low < fact.Low || slice.Low + slice.Width > fact.Low + fact.Width) continue;
            var candidate = (fact.Value >> (slice.Low - fact.Low)) & Mask(slice.Width);
            if (found && candidate != result) return false;
            found = true;
            result = candidate;
        }
        if (!found) return false;
        value = result;
        return true;
    }

    /// <summary>把表达式中在给定块入口已知等于常量的部分代入后化简。</summary>
    internal Expr Substitute(Expr expr, Block at) =>
        Fold.Simplify(ExprMap.Map(expr, part => part.Width is > 0 and <= 64 && TryConstant(part, at, out var value) ? Expr.C(value, part.Width) : null));

    /// <summary>检查表达式或其沿纯别名链追踪到的任一变量是否出现在给定重定义集合中。</summary>
    internal bool TouchesOverwritten(Expr expr, IReadOnlyDictionary<Variable, Expr> overwritten)
    {
        if (overwritten.Count == 0) return false;
        foreach (var use in ExprMap.Walk(expr).OfType<Use>())
            if (TouchesVariable(use.Variable, overwritten, 0)) return true;
        return false;
    }

    private bool TouchesVariable(Variable variable, IReadOnlyDictionary<Variable, Expr> overwritten, int depth)
    {
        if (depth > 16) return true;
        if (overwritten.ContainsKey(variable) || duplicateDefs.Contains(variable)) return true;
        if (!pureAliases.TryGetValue(variable, out var target)) return false;
        foreach (var use in ExprMap.Walk(target).OfType<Use>())
            if (TouchesVariable(use.Variable, overwritten, depth + 1)) return true;
        return false;
    }

    private static bool IsPureSliceOrUse(Expr expr) => expr switch
    {
        Use => true,
        Extract e => IsPureSliceOrUse(e.Operand),
        Ir.Convert { Kind: ConvKind.Truncate } t => IsPureSliceOrUse(t.Operand),
        _ => false,
    };

    private static bool TryExtractEquality(
        Expr condition,
        bool truth,
        Dictionary<Variable, Expr> pureAliases,
        HashSet<Variable> duplicateDefs,
        out Slice slice,
        out ulong value)
    {
        slice = default;
        value = 0;
        while (condition is Not not)
        {
            condition = not.Operand;
            truth = !truth;
        }
        if (condition is not Compare compare) return false;
        if (compare.Cond != (truth ? Cond.Eq : Cond.Ne)) return false;

        if (compare.Right is Const rightConst && TryComparedSlice(compare.Left, rightConst, pureAliases, duplicateDefs, out slice, out value))
            return true;
        if (compare.Left is Const leftConst && TryComparedSlice(compare.Right, leftConst, pureAliases, duplicateDefs, out slice, out value))
            return true;
        return false;
    }

    private static bool TryComparedSlice(
        Expr expr,
        Const constant,
        Dictionary<Variable, Expr> pureAliases,
        HashSet<Variable> duplicateDefs,
        out Slice slice,
        out ulong value)
    {
        slice = default;
        value = 0;
        if (constant.Width is <= 0 or > 64) return false;
        var rawValue = constant.Value & Mask(constant.Width);
        while (expr is Ir.Convert { Kind: ConvKind.ZeroExtend } zext)
        {
            if (zext.Operand.Width is <= 0 or > 64) return false;
            if ((rawValue & ~Mask(zext.Operand.Width)) != 0) return false;
            expr = zext.Operand;
        }
        if (!TryBitSlice(expr, pureAliases, duplicateDefs, 0, out slice)) return false;
        if (expr.Width != slice.Width || slice.Width > constant.Width) return false;
        if ((rawValue & ~Mask(slice.Width)) != 0) return false;
        value = rawValue;
        return true;
    }

    private static bool TryBitSlice(
        Expr expr,
        Dictionary<Variable, Expr> pureAliases,
        HashSet<Variable> duplicateDefs,
        int depth,
        out Slice slice)
    {
        slice = default;
        if (depth > 16) return false;
        switch (expr)
        {
            case Use use:
                if (use.Width <= 0 || use.Width > 64 || use.Width > use.Variable.Width) return false;
                if (duplicateDefs.Contains(use.Variable)) return false;
                if (pureAliases.TryGetValue(use.Variable, out var target))
                {
                    if (!TryBitSlice(target, pureAliases, duplicateDefs, depth + 1, out var aliased) || use.Width > aliased.Width)
                        return false;
                    slice = new Slice(aliased.Variable, aliased.Low, use.Width);
                    return true;
                }
                slice = new Slice(use.Variable, 0, use.Width);
                return true;
            case Extract extract:
                if (extract.Low < 0 || extract.Width <= 0 || extract.Width > 64) return false;
                if (!TryBitSlice(extract.Operand, pureAliases, duplicateDefs, depth + 1, out var parent)) return false;
                if (extract.Low + extract.Width > parent.Width) return false;
                slice = new Slice(parent.Variable, parent.Low + extract.Low, extract.Width);
                return true;
            case Ir.Convert { Kind: ConvKind.Truncate } trunc:
                if (trunc.Width <= 0 || trunc.Width > 64) return false;
                if (!TryBitSlice(trunc.Operand, pureAliases, duplicateDefs, depth + 1, out var widened)) return false;
                if (trunc.Width > widened.Width) return false;
                slice = new Slice(widened.Variable, widened.Low, trunc.Width);
                return true;
            default:
                return false;
        }
    }

    private static ulong Mask(int width) => width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
}

using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

/// <summary>
/// 运行时的拆箱只接收对象，要拆成的类型由前面的 element_class 检查给出（il2cpp-codegen-il2cpp.h 的 UnBox）。
/// 几处拆箱的尾部常被合在一起，检查各在自己的入边上：到达拆箱的每条路径都刚检查过这个对象，类型就由那些检查给出，
/// 几条路径类型不同时是合流值，由路径拆分分开。检查与拆箱之间隔着可能抛出的求值时，检查不能移过去，改为把拆箱提到检查处。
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
                var (plan, obj, held) = (new Plan(), state.defs.Full(unbox.Arguments[0]), (unbox.Arguments[0] as Use)?.Variable);
                var klass = Checked(state, block, i, obj, held, plan, [], branches: false);
                if (klass is null && Raise(state, block, i, unbox))
                {
                    changed = true;
                    continue;
                }
                if ((klass ?? Checked(state, block, i, obj, held, plan = new(), [], branches: true)) is not { } found) continue;
                if (Typed(state, unbox, found) is not { } typed || ReferenceEquals(typed, unbox) && plan.Guards.Count == 0) continue;
                block.Statements[i] = typed;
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

    /// <summary>类型由检查给出的拆箱；它原来就有类型、与检查的不同时为 null。</summary>
    private static Call? Typed(IdiomState state, Call unbox, Expr klass)
    {
        if (unbox.Arguments.Length > 1 && state.defs.Expand(unbox.Arguments[1]) is Symbol { Kind: SymbolKind.Class } bound && bound != klass) return null;
        var type = (klass as Symbol)?.Value;
        if (unbox.Op!.Operand is { } existing) return Equals(existing, type) ? unbox : null;
        return unbox with { Op = unbox.Op with { Operand = type }, Arguments = [unbox.Arguments[0], klass] };
    }

    /// <summary>
    /// 拆箱只算出对象里的地址，不写内存；空引用与类型不符在检查处已经抛出。所以它能移过途中的求值，在检查的位置一起做，
    /// 途中的读取照旧在检查之后。只走没有岔路的一段；对象是途中才算出来的，检查处还没有它，不移。
    /// </summary>
    private static bool Raise(IdiomState state, Block block, int end, Call unbox)
    {
        if (unbox.Memory.Length > 0) return false;
        var obj = state.defs.Full(unbox.Arguments[0]);
        var needed = ExprMap.Walk(unbox.Arguments[0]).OfType<Use>().Select(u => u.Variable).ToHashSet();
        var visited = new HashSet<Block> { block };
        var (from, i) = (block, end - 1);
        while (true)
        {
            if (i < 0)
            {
                if (from.IsLandingPad || from.Predecessors is not [var before] || !visited.Add(before) || before.NormalSuccessors.ToArray() is not [_]) return false;
                (from, i) = (before, before.Statements.Count - 1);
                continue;
            }
            var statement = from.Statements[i];
            if (IsGuard(statement, out var compare))
            {
                if (Match(state, compare!, obj) is not { } klass || Typed(state, unbox, klass) is not { } typed) return false;
                from.Statements[i] = typed with { Address = statement.Address, StackPointer = ((Call)statement).StackPointer };
                block.Statements[end] = new Nop(unbox.Address, "拆箱提到类型检查处");
                return true;
            }
            if (statement is Define define ? needed.Contains(define.Target) : !SkippableBeforeUnbox(statement)) return false;
            i--;
        }
    }

    private static bool IsGuard(Stmt statement, out Compare? compare)
    {
        compare = statement is Call { Op.Kind: OpKind.ThrowIf, Op.Operand: "System.InvalidCastException", Arguments: [Compare { Cond: Cond.Ne } found] } ? found : null;
        return compare is not null;
    }

    /// <summary>检查比较的是对象 obj 时，检查用的类。</summary>
    private static Expr? Match(IdiomState state, Compare compare, Expr obj)
    {
        var elementOffset = (ulong)state.facts.RuntimeLayout.ClassElementClass;
        if (!MatchOperands(e => state.defs.Expand(e), compare.Left, compare.Right, elementOffset, out var tested, out var klass)
            && !MatchOperands(e => state.defs.Expand(e), compare.Right, compare.Left, elementOffset, out tested, out klass)
            || state.defs.Full(tested!) != obj) return null;
        return klass;
    }

    /// <summary>
    /// 到达 block 的第 end 条语句的每条路径都刚检查过对象 obj 时，检查用的类。检查与这里之间只有不影响检查结果的语句，也没有别的去处：
    /// 移到拆箱处一起做不会越过别的效果。检查与拆箱出自同一个模板，在同一个 try 里；每个抛出点各有自己的落地块，不能拿来比较。
    /// </summary>
    /// <param name="branches">没有找到刚做过的检查时，更早的分支比较过对象的类也算。</param>
    private static Expr? Checked(IdiomState state, Block block, int end, Expr obj, Variable? held, Plan plan, HashSet<Block> visited, bool branches)
    {
        var (guards, joins) = (plan.Guards.Count, plan.Joins.Count);
        var klass = Guarded(state, block, end, obj, held, plan, visited, branches);
        if (klass is not null || !branches) return klass;
        plan.Guards.RemoveRange(guards, plan.Guards.Count - guards);
        plan.Joins.RemoveRange(joins, plan.Joins.Count - joins);
        return Tested(state, block, obj, held);
    }

    private static Expr? Guarded(IdiomState state, Block block, int end, Expr obj, Variable? held, Plan plan, HashSet<Block> visited, bool branches)
    {
        for (var i = end - 1; i >= 0; i--)
        {
            var statement = block.Statements[i];
            if (IsGuard(statement, out var compare))
            {
                if (Match(state, compare!, obj) is not { } klass) return null;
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
            var carried = held is not null && joins.TryGetValue(held, out var merged) ? merged.Sources[edge] : held;
            if (Checked(state, from, from.Statements.Count, arriving, carried, plan, visited, branches) is not { } klass) return null;
            classes[edge] = klass;
        }
        // 同一个类：它的定义支配每一处检查，也就支配这里。
        if (classes.Distinct().Count() == 1) return classes[0];
        var target = state.Fresh();
        plan.Joins.Add((block, target, classes));
        return new Use(target, 64);
    }

    /// <summary>
    /// 走到这里的分支比较过对象的类，相等的一侧就是那个类（<c>obj is int</c> 之后拆箱，编译器去掉了重复的检查）。
    /// 对象的类不会变，中间隔着什么都不要紧；对象本身要是同一个值：同一个变量 held，或算式里不读内存。经内存重读的不算。
    /// </summary>
    private static Expr? Tested(IdiomState state, Block block, Expr obj, Variable? held)
    {
        var steady = !ExprMap.Walk(obj).Any(e => e is Load);
        bool Same(Expr header, Expr tested) => held is not null && (state.RawDefinition(header) ?? header) is Load { Width: 64, Address: Use { Width: 64 } from } && from.Variable == held || steady && tested == obj;
        var seen = new HashSet<Block>();
        for (; !block.IsLandingPad && block.Predecessors is [var before] && seen.Add(block); block = before)
            if (before.Statements.LastOrDefault() is Branch branch && branch.Target != branch.Fallthrough
                && branch.Condition is Compare { Left: var header } && state.defs.Full(branch.Condition) is Compare { Cond: Cond.Eq or Cond.Ne, Left: Load { Width: 64, Address: var tested }, Right: Symbol { Kind: SymbolKind.Class } klass } compare
                && Same(header, tested) && (compare.Cond == Cond.Eq ? branch.Target : branch.Fallthrough) == block.Start) return klass;
        return null;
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

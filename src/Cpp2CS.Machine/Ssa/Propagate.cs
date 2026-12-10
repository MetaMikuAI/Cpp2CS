using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

/// <summary>
/// SSA 上的传播与清理：复制/常量/栈地址传播，无 Load 的标志位定义代入条件，平凡 φ 消除，
/// 表达式化简，以及条件边上的 φ 常量来源，然后删除无使用的纯定义。
/// 条件边只约束其支配的普通读取与 φ 入边，并保留未比较的高位。
/// 带 Load 的表达式不移动（中间可能有写内存），留给后续按区间判定的表达式合并。
/// </summary>
public static class Propagate
{
    public static void Run(MachineFunction function, Dominators dominators)
    {
        while (true)
        {
            var changed = Substitute(function, dominators);
            changed |= EdgeConstants.Run(function, dominators) > 0;
            if (!changed) break;
            RemoveDead(function);
        }
        RemoveDead(function);
    }

    /// <summary>可无条件复制到使用处的定义值：叶子、叶子的扩展/截断、叶子加常量、无 Load 的标志位。</summary>
    private static bool Movable(Expr value) => value switch
    {
        Const or Use or FrameAddress or Symbol => true,
        Ir.Convert { Operand: Const or Use or FrameAddress } => true,
        Binary { Op: BinOp.Add or BinOp.Sub, Left: Use or Symbol or FrameAddress, Right: Const } => true,
        Flags or ConditionalFlags or MergeFlags or ExplicitFlags => !ExprMap.Walk(value).Any(e => e is Load or Intrinsic),
        _ => false,
    };

    private static bool Substitute(MachineFunction function, Dominators dominators)
    {
        var replace = new Dictionary<Variable, Expr>();
        var unions = new Dictionary<Variable, Binary>();
        var renamed = new Dictionary<Variable, Variable>();
        var definitions = new Dictionary<Variable, (int Block, Expr? Value)>();
        var phis = new Dictionary<Variable, Phi>();
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
            {
                if (stmt is Phi phi) phis.Add(phi.Target, phi);
                foreach (var target in stmt.Definitions()) definitions[target] = (block.Index, (stmt as Define)?.Value);
            }
        // 来源 v 在 φ 所在块入口可用：入口值，或定义块严格支配该块
        bool Reaches(Variable v, int block) => v.Version == 0 || definitions.TryGetValue(v, out var at) && at.Block != block && dominators.Dominates(at.Block, block);
        var division = new ConstantDivision(v => definitions.GetValueOrDefault(v).Value);

        var observesFlags = phis.Keys.Any(v => v.Storage.Bank == Bank.Flags);
        var tests = new HashSet<TestFlags>();
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
            {
                if (observesFlags)
                    foreach (var test in ExprMap.Operands(stmt).SelectMany(ExprMap.Walk).OfType<TestFlags>())
                        if (test.FlagsValue is Use { Variable.Storage.Bank: Bank.Flags } u && phis.ContainsKey(u.Variable)) tests.Add(test);
                if (stmt is Define define && Movable(define.Value))
                {
                    replace[define.Target] = define.Value;
                    if (define.Value is Use use && use.Width == define.Target.Width && use.Variable.Width == use.Width)
                        renamed[define.Target] = use.Variable;
                }
                else if (stmt is Define union)
                {
                    // 32 位寄存器写在 SSA 中会零扩展到 64 位；只给使用相同低位宽度的零测试提供原值。
                    var value = union.Value;
                    if (value is Ir.Convert { Kind: ConvKind.ZeroExtend } extended && extended.Width > extended.Operand.Width)
                        value = extended.Operand;
                    if (value is Binary { Op: BinOp.Or } bits) unions[union.Target] = bits;
                }
                else if (stmt is Phi phi)
                {
                    // 被调用破坏的寄存器在该路径上没有已知值，不能借用另一条路径的值。
                    var sources = phi.Sources.Where(v => v != phi.Target).Distinct().ToArray();
                    if (sources is [var source] && source.Width == phi.Target.Width)
                    {
                        replace[phi.Target] = source.Read(phi.Target.Width);
                        renamed[phi.Target] = source;
                    }
                }
            }

        Variable Chase(Variable v)
        {
            var seen = new HashSet<Variable>();
            while (renamed.TryGetValue(v, out var next) && seen.Add(v)) v = next;
            return v;
        }

        var resolved = new Dictionary<Variable, Expr>();
        var resolving = new HashSet<Variable>();
        Expr Value(Variable variable)
        {
            if (resolved.TryGetValue(variable, out var cached)) return cached;
            // φ 环上的复制：保留变量本身
            if (!resolving.Add(variable)) return new Use(variable, variable.Width);
            var value = Resolve(replace[variable]);
            resolving.Remove(variable);
            return resolved[variable] = value;
        }
        var predicates = new Dictionary<TestFlags, Use>();
        Expr? Projection(Expr e) => e is TestFlags test ? predicates.GetValueOrDefault(test) : null;
        Expr? Replacement(Expr e)
        {
            if (Projection(e) is { } projected) return projected;
            if (e is Compare { Left: Use subject } test && unions.TryGetValue(subject.Variable, out var bits)
                && subject.Width == bits.Width && subject.Width <= subject.Variable.Width
                && Fold.SplitZeroTest(test.Cond, bits, test.Right) is { } predicate) return predicate;
            if (e is Binary binary) return division.Simplify(binary);
            if (e is not Use use || !replace.ContainsKey(use.Variable)) return null;
            var value = Value(use.Variable);
            return use.FromDefinition(value);
        }
        Expr Resolve(Expr expr) => Fold.Simplify(ExprMap.Map(expr, Replacement));
        Expr RewriteOperand(Expr expr)
        {
            var mapped = ExprMap.Map(expr, Replacement);
            return ReferenceEquals(mapped, expr) ? expr : Fold.Simplify(mapped);
        }
        // 可在合流入口重现的值。读取此前已定义的寄存器快照不会重新访问内存。
        bool Available(Expr value, int block) => value switch
        {
            Const or Symbol or FrameAddress => true,
            Use use => Reaches(use.Variable, block) && use.Width <= use.Variable.Width,
            Binary { Op: BinOp.Add or BinOp.Sub, Right: Const } offset => Available(offset.Left, block),
            Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate or ConvKind.Bitcast } conversion
                => Available(conversion.Operand, block),
            _ => false,
        };
        // 不同前驱可分别装载同一个常量或元数据符号；寄存器版本不同不代表值不同。
        for (var added = true; added;)
        {
            added = false;
            foreach (var phi in phis.Values)
            {
                if (replace.ContainsKey(phi.Target)) continue;
                // 环上每个外部输入必须给出同一个在合流入口可用的值。没有外部输入的环不构成证明。
                var at = definitions[phi.Target].Block;
                Expr? common = null;
                var pending = new Stack<Variable>(phi.Sources);
                var seen = new HashSet<Variable>();
                var valid = true;
                while (pending.TryPop(out var source))
                {
                    if (!seen.Add(source)) continue;
                    if (source.Version < 0 || source.Width < phi.Target.Width) { valid = false; break; }
                    var value = Resolve(new Use(source, phi.Target.Width));
                    if (value is Use use && use.Width == use.Variable.Width && phis.TryGetValue(use.Variable, out var next))
                        foreach (var incoming in next.Sources) pending.Push(incoming);
                    else if (Available(value, at) && (common is null || ExprMap.SameSource(common, value))) common ??= value;
                    else { valid = false; break; }
                }
                if (!valid || common is null) continue;
                replace[phi.Target] = common;
                if (common is Use alias && alias.Width == phi.Target.Width && alias.Variable.Width == alias.Width) renamed[phi.Target] = alias.Variable;
                // 新叶子可使已有地址计算成为常量；旧展开缓存不能阻断上游循环 φ 的再次求值。
                resolved.Clear();
                added = true;
            }
        }
        // 只对实际观察到的条件投影。每个条件共用一个布尔 φ，入边只使用 SSA 快照。
        foreach (var test in tests)
        {
            var flags = ((Use)test.FlagsValue).Variable;
            if (replace.ContainsKey(flags)) continue;
            var target = IncomingValues.Project(function.Blocks[definitions[flags].Block], phis[flags].Address, 1,
                row => row[flags] is { Version: > 0 } input && replace.ContainsKey(input)
                    ? Fold.TestFlags(Value(input), test.Code) : null, function.FreshTemporary);
            if (target is not null) predicates.Add(test, new Use(target, 1));
        }
        if (predicates.Count != 0) resolved.Clear();
        var phiInputs = phis.Values.SelectMany(p => p.Sources).ToHashSet();

        var changed = false;
        foreach (var block in function.Blocks)
        {
            var statements = block.Statements;
            List<Define>? incomingValues = null;
            for (var i = 0; i < statements.Count; i++)
            {
                var stmt = statements[i];
                Stmt rewritten;
                if (stmt is Phi phi)
                {
                    // φ 输入只能引用变量；在合流处保留公共表达式的定义，其他 φ 才能按边读取它。
                    if (phiInputs.Contains(phi.Target) && !renamed.ContainsKey(phi.Target) && replace.TryGetValue(phi.Target, out var common))
                    {
                        (incomingValues ??= []).Add(new Define(phi.Address, phi.Target, common));
                        statements.RemoveAt(i--);
                        changed = true;
                        continue;
                    }
                    var sources = phi.Sources.Select(Chase).ToArray();
                    rewritten = sources.AsSpan().SequenceEqual(phi.Sources) ? phi : phi with { Sources = sources };
                }
                else if (stmt is Define define && replace.ContainsKey(define.Target))
                {
                    if (predicates.Count == 0) continue;
                    rewritten = ExprMap.MapOperands(stmt, e => ExprMap.Map(e, Projection));
                }
                else rewritten = ExprMap.MapOperands(stmt, RewriteOperand);
                if (ReferenceEquals(rewritten, stmt)) continue;
                statements[i] = rewritten;
                changed = true;
            }
            if (incomingValues is not null) statements.InsertRange(statements.TakeWhile(s => s is Phi).Count(), incomingValues);
        }
        return changed;
    }

    /// <summary>从调用、写内存及控制流反向保留纯定义；没有外部使用的 φ 环也会删除。</summary>
    public static void RemoveDead(MachineFunction function)
    {
        var definitions = new Dictionary<Variable, Stmt>();
        var work = new Stack<Variable>();
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
            {
                if (stmt is Define d) definitions[d.Target] = stmt;
                else if (stmt is Phi p) definitions[p.Target] = stmt;
                else foreach (var input in stmt.Inputs()) work.Push(input);
            }
        var live = new HashSet<Variable>();
        while (work.TryPop(out var variable))
        {
            if (!live.Add(variable) || !definitions.TryGetValue(variable, out var stmt)) continue;
            foreach (var input in stmt.Inputs()) work.Push(input);
        }
        var dead = definitions.Where(p => !live.Contains(p.Key)).Select(p => p.Value).ToHashSet(ReferenceEqualityComparer.Instance);
        if (dead.Count == 0) return;
        foreach (var block in function.Blocks)
        {
            foreach (var stmt in block.Statements)
                if (stmt is Define d && dead.Contains(stmt)) function.Dead.Add((block, d));
            block.Statements.RemoveAll(dead.Contains);
        }
    }
}

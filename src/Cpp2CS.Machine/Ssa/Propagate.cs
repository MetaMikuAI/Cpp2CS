using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using IrStorage = Cpp2CS.Ir.Storage;

namespace Cpp2CS.Machine.Ssa;



/// <summary>
/// SSA 上的传播与清理：复制/常量/栈地址传播，无 Load 的标志位定义代入条件，平凡 φ 消除，
/// 表达式化简，以及条件边上的 φ 常量来源，然后删除无使用的纯定义。
/// SSA 下变量取值处处相同；条件边的常量仅替换对应的 φ 输入。
/// 带 Load 的表达式不移动（中间可能有写内存），留给后续按区间判定的表达式合并。
/// </summary>
public static class Propagate
{
    public static void Run(MachineFunction function, Dominators dominators, IrStorage? stackPointer = null)
    {
        for (var first = true; ; first = false)
        {
            var changed = Substitute(function, dominators, stackPointer);
            changed |= EdgeConstants.Run(function) > 0;
            // 先删死定义再改写法：删去的记录里是原来写入的值，不是改写之后的。
            RemoveDead(function);
            changed |= CanonicalForm.Run(function, first);
            if (!changed) break;
        }
    }

    /// <summary>
    /// 可无条件复制到使用处的定义值：叶子、叶子的扩展/截断、叶子的常数倍、叶子或它的常数倍加常量、无 Load 的标志位。
    /// 编译器把一次下标计算拆成几条取址指令，搬到使用处才合得成一个倍数。
    /// </summary>
    private static bool Movable(Expr value) => value switch
    {
        Const or Use or FrameAddress or Symbol => true,
        Ir.Convert { Operand: Const or Use or FrameAddress } => true,
        Binary { Op: BinOp.Add or BinOp.Sub, Left: Use or FrameAddress, Right: Const } => true,
        Binary { Op: BinOp.Shl or BinOp.Mul, Left: Use, Right: Const, Width: 64 } => true,
        Binary { Op: BinOp.Add, Left: Binary { Op: BinOp.Shl or BinOp.Mul, Left: Use, Right: Const }, Right: Const, Width: 64 } => true,
        Flags or ConditionalFlags or MergeFlags or ExplicitFlags => !ExprMap.Walk(value).Any(e => e is Load or Intrinsic),
        _ => false,
    };

    private static bool Substitute(MachineFunction function, Dominators dominators, IrStorage? stackPointer)
    {
        var replace = new Dictionary<Variable, Expr>();
        var renamed = new Dictionary<Variable, Variable>();
        var definedIn = new Dictionary<Variable, int>();
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
                foreach (var target in Targets(stmt))
                    definedIn[target] = block.Index;
        // 来源 v 在 φ 所在块入口可用：入口值，或定义块严格支配该块
        bool Reaches(Variable v, int block) => v.Version == 0 || definedIn.TryGetValue(v, out var at) && at != block && dominators.Dominates(at, block);

        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
            {
                if (stmt is Define define && Movable(define.Value))
                {
                    replace[define.Target] = define.Value;
                    if (define.Value is Use use && use.Width == define.Target.Width && use.Variable.Width == use.Width)
                        renamed[define.Target] = use.Variable;
                }
                else if (stmt is Phi phi)
                {
                    // 平凡 φ：除自身与未定义值外只有一个来源。未定义值可取任意值，所以并入唯一来源在语义上成立，
                    // 但带未定义来源时只有该来源支配 φ 所在块才保持 SSA 形式
                    var sources = phi.Sources.Where(v => v != phi.Target).Distinct().ToList();
                    var defined = sources.Where(v => v.Version >= 0).ToList();
                    if (defined.Count == 0)
                    {
                        if (sources.Count > 0) replace[phi.Target] = new Unknown($"{phi.Target.Storage} 被调用破坏", phi.Target.Width, UnknownKind.Clobbered);
                    }
                    else if (defined.Count == 1 && (sources.Count == 1 || Reaches(defined[0], block.Index)))
                    {
                        replace[phi.Target] = new Use(defined[0], phi.Target.Width);
                        renamed[phi.Target] = defined[0];
                    }
                }
            }
        if (replace.Count == 0) return false;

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
        Expr Resolve(Expr expr) => Fold.Simplify(ExprMap.Map(expr, e =>
        {
            if (e is not Use use) return null;
            // 入口栈指针读作 FrameAddress(0)；经循环 φ 传回入口值后同样归一，避免暴露成无法定位的入口寄存器。
            if (stackPointer is { } sp && use.Variable.Version == 0 && use.Variable.Storage == sp)
                return Fold.Convert(ConvKind.Truncate, new FrameAddress(0), use.Width);
            if (!replace.ContainsKey(use.Variable)) return null;
            var value = Value(use.Variable);
            return use.Width == value.Width ? value : Fold.Convert(ConvKind.Truncate, value, use.Width);
        }));
        // 不同前驱可分别装载同一个常量或元数据符号；寄存器版本不同不代表值不同。
        var phis = function.Blocks.SelectMany(b => b.Statements).OfType<Phi>().ToDictionary(p => p.Target);
        for (var added = true; added;)
        {
            added = false;
            foreach (var phi in phis.Values)
            {
                if (replace.ContainsKey(phi.Target)) continue;
                // 循环可把不变的元数据地址传过多个 φ。只折叠所有外部来源相同的叶子，纯环没有常量证据。
                // 入口值（版本 0）在整个函数中不变且支配所有块，同样可作叶子（共享泛型的隐藏方法参数经循环传递）。
                var inputs = new HashSet<Expr>();
                var pending = new Stack<Variable>(phi.Sources);
                var seen = new HashSet<Variable>();
                var valid = true;
                while (pending.TryPop(out var source))
                {
                    if (!seen.Add(source)) continue;
                    var value = Resolve(new Use(source, phi.Target.Width));
                    if (value is Const or Symbol or FrameAddress || value is Use { Variable.Version: 0 } entry && entry.Width == entry.Variable.Width) inputs.Add(value);
                    else if (value is Use use && use.Width == use.Variable.Width && phis.TryGetValue(use.Variable, out var next))
                        foreach (var incoming in next.Sources) pending.Push(incoming);
                    else { valid = false; break; }
                    if (inputs.Count > 1) break;
                }
                if (!valid || inputs.Count != 1 || pending.Count != 0) continue;
                replace[phi.Target] = inputs.Single();
                // 新叶子可使已有地址计算成为常量；旧展开缓存不能阻断上游循环 φ 的再次求值。
                resolved.Clear();
                added = true;
            }
        }
        bool Mentions(Expr expr) => ExprMap.Walk(expr).Any(e => e is Use u && replace.ContainsKey(u.Variable));

        var changed = false;
        foreach (var block in function.Blocks)
        {
            var statements = block.Statements;
            for (var i = 0; i < statements.Count; i++)
            {
                var stmt = statements[i];
                Stmt rewritten;
                if (stmt is Phi phi)
                {
                    var sources = phi.Sources.Select(Chase).ToArray();
                    rewritten = sources.AsSpan().SequenceEqual(phi.Sources) ? phi : phi with { Sources = sources };
                }
                else if (stmt is Define define && replace.ContainsKey(define.Target)) continue;
                else rewritten = ExprMap.MapOperands(stmt, e => Mentions(e) ? Resolve(e) : e);
                if (ReferenceEquals(rewritten, stmt)) continue;
                statements[i] = rewritten;
                changed = true;
            }
        }
        return changed;
    }

    private static IEnumerable<Variable> Targets(Stmt stmt) => stmt switch
    {
        Define d => [d.Target],
        Phi p => [p.Target],
        Call c => c.Defines.Where(v => v is not null),
        _ => [],
    };

    /// <summary>从调用、写内存及控制流反向保留纯定义；没有外部使用的 φ 环也会删除。</summary>
    public static void RemoveDead(MachineFunction function)
    {
        var definitions = new Dictionary<Variable, Stmt>();
        static IEnumerable<Variable> Inputs(Stmt statement) => statement is Phi phi ? phi.Sources
            : ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Use>().Select(u => u.Variable);
        var work = new Stack<Variable>();
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
            {
                if (stmt is Define d) definitions[d.Target] = stmt;
                else if (stmt is Phi p) definitions[p.Target] = stmt;
                else foreach (var input in Inputs(stmt)) work.Push(input);
            }
        var live = new HashSet<Variable>();
        while (work.TryPop(out var variable))
        {
            if (!live.Add(variable) || !definitions.TryGetValue(variable, out var stmt)) continue;
            foreach (var input in Inputs(stmt)) work.Push(input);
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

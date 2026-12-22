using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

/// <summary>
/// 大结构体赋值的复制循环：较大的定长复制被编译成每轮搬运固定字节的单块循环，源指针、目的指针和计数都是循环变量。
/// 次数为常量时逐轮展开成直线代码，读写的次序与宽度不变，两个指针随之成为起点加常量，归入普通的定长复制。
/// 只展开纯粹的搬运：每轮从源指针读出连续的若干字节，写到目的指针的相同偏移，两个指针都前进这么多字节，除此之外只有地址与计数的运算。
/// 不足一轮的尾段在循环之后读写，展开后与唯一的后继并成一块，同一个结构体的各段才在同一块内。
/// </summary>
internal static class CopyLoops
{
    private const int MaxIterations = 64;
    private const int MaxBytes = 8192;

    public static bool Run(MachineFunction function, Func<int, Variable> fresh)
    {
        var unrolledBlocks = new List<Block>();
        Dictionary<Variable, Stmt>? definitions = null;
        foreach (var block in function.Blocks)
        {
            // 后继包括异常边：受保护的循环有三个后继，不在此列。
            if (block.IsLandingPad || block.Predecessors.Count != 2 || block.Successors.Count != 2
                || block.Statements.LastOrDefault() is not Branch branch || block.Predecessors.IndexOf(block) is not (>= 0 and var back)) continue;
            var exit = block.Successors[0] == block ? block.Successors[1] : block.Successors[0];
            if (exit == block || (branch.Target == block.Start) == (branch.Fallthrough == block.Start)) continue;
            var phis = block.Statements.OfType<Phi>().ToArray();
            var body = block.Statements.Skip(phis.Length).SkipLast(1).Where(s => s is not Nop).ToArray();
            if (!body.All(s => s is Define or Store)) continue;

            definitions ??= Definitions(function);
            var locals = body.OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
            if (Step(phis, body, locals, back) is not { } step
                || Iterations(phis, locals, definitions, branch, back, stays: branch.Target == block.Start) is not { } count || count * step > MaxBytes) continue;

            // 中间各轮的变量改用新名字，最后一轮保留原名：循环之后的使用读到的正是最后一轮的值。
            var previous = new Dictionary<Variable, Variable>();
            var unrolled = new List<Stmt>();
            for (var round = 1; round <= count; round++)
            {
                var names = new Dictionary<Variable, Variable>();
                foreach (var target in phis.Select(p => p.Target).Concat(locals.Keys)) names[target] = round == count ? target : fresh(target.Width);
                foreach (var phi in phis)
                {
                    var source = round == 1 ? phi.Sources[1 - back] : previous.GetValueOrDefault(phi.Sources[back], phi.Sources[back]);
                    unrolled.Add(new Define(phi.Address, names[phi.Target], new Use(source, source.Width)));
                }
                Expr Renamed(Expr e) => ExprMap.Map(e, x => x is Use use && names.TryGetValue(use.Variable, out var name) ? use with { Variable = name } : null);
                foreach (var statement in body)
                    unrolled.Add(statement switch
                    {
                        Define define => new Define(define.Address, names[define.Target], Renamed(define.Value)),
                        Store store => store with { Target = Renamed(store.Target), Value = Renamed(store.Value) },
                        _ => throw new InvalidOperationException(),
                    });
                previous = names;
            }
            unrolled.Add(new Jump(branch.Address, exit.Start));
            block.Statements.RemoveRange(0, block.Statements.Count);
            block.Statements.InsertRange(0, unrolled);
            MachineFunction.RemoveEdge(block, block);
            unrolledBlocks.Add(block);
            definitions = null;
        }
        // 从后往前：两个循环首尾相接时，后一个先与它的后继合并。
        foreach (var block in Enumerable.Reverse(unrolledBlocks)) Join(function, block);
        return unrolledBlocks.Count > 0;
    }

    private static Dictionary<Variable, Stmt> Definitions(MachineFunction function)
    {
        var definitions = new Dictionary<Variable, Stmt>();
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements))
            if (statement is Define define) definitions[define.Target] = define;
            else if (statement is Phi phi) definitions[phi.Target] = phi;
        return definitions;
    }

    /// <summary>
    /// 展开后的块只剩一个后继；后继也只有它一个前驱时并成一块。block 里没有调用，不会抛出异常，
    /// 因此后继末尾调用的异常边可以原样交给合并后的块；后继是落地块时两者处在不同的异常上下文，不合并。
    /// </summary>
    private static void Join(MachineFunction function, Block block)
    {
        if (block is not { Handler: null, Successors: [var next] } || next == block || next.IsLandingPad || next.Predecessors.Count != 1
            || next == function.EntryBlock) return;
        if (block.Statements.LastOrDefault() is Jump) block.Statements.RemoveAt(block.Statements.Count - 1);
        // 唯一前驱上的 φ 只有一个来源，就是复制。
        var tail = next.Statements.ToArray();
        next.Statements.Clear();
        block.Statements.AddRange(tail.Select(s => s is Phi phi ? new Define(phi.Address, phi.Target, new Use(phi.Sources[0], phi.Target.Width)) : s));
        block.Successors.Clear();
        block.Successors.AddRange(next.Successors);
        block.Handler = next.Handler;
        block.End = next.End;
        // 前驱的位置对应后继中 φ 的来源，原位替换。
        foreach (var successor in next.Successors.Distinct())
            for (var i = 0; i < successor.Predecessors.Count; i++)
                if (successor.Predecessors[i] == next) successor.Predecessors[i] = block;
        next.Successors.Clear();
        next.Predecessors.Clear();
        function.Blocks.Remove(next);
    }

    /// <summary>每轮搬运的字节数；循环体不是纯粹的搬运时为 null。</summary>
    private static long? Step(Phi[] phis, Stmt[] body, Dictionary<Variable, Expr> locals, int back)
    {
        // 地址表示为循环变量加常量；读取结果不参与地址运算。
        (Variable Base, long Offset)? Address(Expr address) => Expand(address, locals) switch
        {
            Use use when phis.Any(p => p.Target == use.Variable) => (use.Variable, 0),
            Binary { Op: BinOp.Add, Left: Use use, Right: Const offset } when phis.Any(p => p.Target == use.Variable) => (use.Variable, offset.Signed),
            _ => null,
        };
        Load? Loaded(Expr value) => value is Load load ? load
            : value is Use use && locals.TryGetValue(use.Variable, out var defined) && defined is Load whole && whole.Width == use.Width ? whole : null;

        Variable? source = null, destination = null;
        var pieces = new List<(long Offset, int Bytes)>();
        foreach (var store in body.OfType<Store>())
        {
            if (Loaded(store.Value) is not { } load || load.Width % 8 != 0
                || Address(store.Target) is not var (to, offset) || Address(load.Address) is not var (from, read) || read != offset
                || (destination ??= to) != to || (source ??= from) != from) return null;
            pieces.Add((offset, load.Width / 8));
        }
        if (source is null || destination is null || source == destination) return null;
        var loads = locals.Values.Concat(body.OfType<Store>().Select(s => s.Value)).Concat(body.OfType<Store>().Select(s => s.Target))
            .SelectMany(ExprMap.Walk).OfType<Load>().Distinct(ReferenceEqualityComparer.Instance).Count();
        if (loads != pieces.Count) return null;

        // 写入恰好不重不漏地盖满 [0, step)，两个指针每轮都前进 step。
        long at = 0;
        foreach (var (offset, bytes) in pieces.OrderBy(p => p.Offset))
        {
            if (offset != at) return null;
            at += bytes;
        }
        long? Advance(Variable pointer) => Address(new Use(phis.Single(p => p.Target == pointer).Sources[back], 64)) is var (origin, moved) && origin == pointer ? moved : null;
        return Advance(source) == at && Advance(destination) == at ? at : null;
    }

    /// <summary>按常量逐轮求值循环条件得出的执行次数；条件不是由常量起始的计数决定、或超过上限时为 null。</summary>
    private static int? Iterations(Phi[] phis, Dictionary<Variable, Expr> locals, Dictionary<Variable, Stmt> definitions, Branch branch, int back, bool stays)
    {
        // 起始值可能经过别的合流：各来源是同一个常量时合流的值就是它。求值途中再次遇到的变量（循环）不当作常量。
        var constants = new Dictionary<Variable, Const?>();
        Const? Value(Variable variable)
        {
            if (constants.TryGetValue(variable, out var known)) return known;
            constants[variable] = null;
            return constants[variable] = definitions.GetValueOrDefault(variable) switch
            {
                Define define => Constant(define.Value),
                Phi { Sources: [{ } first, ..] sources } when Value(first) is { } common
                    && sources.Skip(1).All(s => s is not null && Value(s) is { } other && other.Value == common.Value && other.Width == common.Width) => common,
                _ => null,
            };
        }
        Const? Constant(Expr e) => e switch
        {
            Const c => c,
            Use use => Value(use.Variable) is { } c ? Fold.Simplify(Fold.Extract(c, 0, use.Width)) as Const : null,
            Ir.Convert convert => Constant(convert.Operand) is { } c ? Fold.Simplify(convert with { Operand = c }) as Const : null,
            _ => null,
        };
        var state = new Dictionary<Variable, Expr>();
        foreach (var phi in phis)
            if (Constant(new Use(phi.Sources[1 - back], phi.Sources[1 - back].Width)) is { } start) state[phi.Target] = start;
        for (var round = 1; round <= MaxIterations; round++)
        {
            Expr Known(Expr e) => Fold.Simplify(ExprMap.Map(Expand(e, locals), x => x is Use use && state.TryGetValue(use.Variable, out var value) ? Fold.Extract(value, 0, use.Width) : null));
            if (Known(branch.Condition) is not Const taken) return null;
            if (taken.Value != 0 != stays) return round;
            var next = new Dictionary<Variable, Expr>();
            foreach (var phi in phis)
                if (Known(new Use(phi.Sources[back], phi.Sources[back].Width)) is Const value) next[phi.Target] = value;
            state = next;
        }
        return null;
    }

    /// <summary>代入本块内不读内存的定义，并合并常量偏移。</summary>
    private static Expr Expand(Expr expression, Dictionary<Variable, Expr> locals) => Fold.Simplify(ExprMap.Map(expression, e =>
        e is Use use && locals.TryGetValue(use.Variable, out var value) && !ExprMap.Walk(value).Any(v => v is Load)
            ? Fold.Extract(Expand(value, locals), 0, use.Width) : null));
}

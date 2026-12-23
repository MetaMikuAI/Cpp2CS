using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

/// <summary>
/// 内联的接口查找。生成代码先逐项扫描接收者的接口表，命中就直接算出虚表项，扫完没有命中才调用完整查找；完整查找从头查同一张表，结果相同。
/// 与 <see cref="CompleteArm"/> 是同一个判据：命中的边都以“这一项就是要找的接口”为条件，不走这些边时一定没有效果地到达完整查找，
/// 所以删去命中的边，扫描本身也就不再有作用。命中一臂怎样算地址、两臂是否各自调用，都不必核对。
/// </summary>
internal static class InterfaceLookups
{
    internal static bool InterfaceDispatch(this IdiomState state)
    {
        var changed = false;
        // 跳过一处扫描之后，走不到的块要先清掉，支配关系才能重新计算。
        while (Next(state)) changed = true;
        return changed;
    }

    private static bool Next(IdiomState state)
    {
        var refused = new List<(ulong Address, string Reason)>();
        foreach (var lookup in state.function.Blocks)
        {
            if (lookup.Statements.OfType<Call>().FirstOrDefault() is not { Op: null, Arguments.Length: >= 3, Defines: [{ } result, ..] } call
                || state.owner.HelperOf(call)?.Kind != HelperKind.InterfaceLookup || state.defs.Full(call.Arguments[2]) is not Const slot || state.defs.Reads(call.Arguments[2]).Count > 0
                || !lookup.Statements.TakeWhile(s => !ReferenceEquals(s, call)).All(Silent)) continue;
            var (receiver, iface) = (state.defs.Full(call.Arguments[0]), state.defs.Full(call.Arguments[1]));
            if (Skip(state, lookup, lookup.Statements.IndexOf(call) + 1, receiver, iface) is { } reason)
            {
                refused.Add((call.Address, reason));
                continue;
            }
            var operand = (iface is Symbol { Kind: SymbolKind.Class } type ? type.Value : null, (int)slot.Value);
            lookup.Statements[lookup.Statements.IndexOf(call)] = new Call(call.Address, CallKind.Direct, call.Target)
            {
                Op = new RuntimeOp(OpKind.InterfaceInvokeData, operand), Arguments = [call.Arguments[0], call.Arguments[1], slot], Results = [result.Storage], Defines = [result],
            };
            state.interfaceData[result] = operand;
            state.Result.Hit(Template.InterfaceDispatch);
            state.Cleanup();
            return true;
        }
        foreach (var (address, reason) in refused) state.Reject("interface.lookup", address, reason);
        return false;
    }

    /// <summary>跳过查找之前的扫描；不成立时给出原因。</summary>
    private static string? Skip(IdiomState state, Block lookup, int index, Expr receiver, Expr iface)
    {
        // 不走命中的边时一定到达查找的块：从查找往回收集没有效果的块，再去掉另有出口的。扫描的开头可以在做完别的事的块里。
        var hits = new Dictionary<Block, Block>();
        var scan = new HashSet<Block>();
        for (var pending = new Stack<Block>(lookup.Predecessors); pending.TryPop(out var block);)
        {
            if (block == lookup || scan.Contains(block)) continue;
            if (Hit(state, block, receiver, iface) is { } hit) hits[block] = hit;
            if (block.IsLandingPad || block.Handler is not null || !block.Statements.All(Silent)) continue;
            scan.Add(block);
            foreach (var previous in block.Predecessors) pending.Push(previous);
        }
        if (hits.Count == 0) return "查找之前没有扫描接收者的接口表";
        bool Arrives(Block block) => block.NormalSuccessors.All(n => n == lookup || scan.Contains(n) || hits.GetValueOrDefault(block) == n);
        while (scan.RemoveWhere(b => !Arrives(b)) > 0) { }
        foreach (var block in hits.Keys.Where(b => !Arrives(b)).ToArray()) hits.Remove(block);
        if (hits.Count == 0) return "扫描另有出口";

        var dominators = Dominators.Compute(state.function);
        var head = lookup;
        do
        {
            if (head == state.function.EntryBlock) return "扫描没有唯一的开头";
            head = state.function.Blocks[dominators.Idom[head.Index]];
        }
        while (!hits.Keys.All(b => dominators.Dominates(head.Index, b.Index)));
        if (!Arrives(head) || head.Statements.LastOrDefault() is not Branch branch) return "扫描没有唯一的开头";
        scan.RemoveWhere(b => b == head || !dominators.Dominates(head.Index, b.Index));
        if (hits.Keys.Any(b => b != head && !scan.Contains(b))) return "扫描的中途有别的效果";
        if (hits.Any(h => CompleteArm.Contradicts(state, h.Key, h.Value, lookup, index))) return "命中一臂与查找一臂到汇合处的写入、调用或常量不同";
        var after = new HashSet<Block>();
        for (var pending = new Stack<Block>([lookup]); pending.TryPop(out var block);)
            if (!scan.Contains(block) && after.Add(block)) foreach (var next in block.Successors) pending.Push(next);
        bool Needed(Variable variable) => after.Any(b => b.Statements.Any(s => s is Phi phi
            ? phi.Sources.Where((source, edge) => source == variable && after.Contains(b.Predecessors[edge])).Any()
            : ExprMap.Operands(s).SelectMany(ExprMap.Walk).OfType<Use>().Any(u => u.Variable == variable)));

        // 扫描里算出、之后还用到的值搬到开头：这一段没有写入，读取得到同一个值。
        var defined = DefinedPass.Defined(scan);
        var inner = new Expansion(v => defined.Contains(v) ? state.defs.Raw(v) : null);
        var moved = new List<Stmt>();
        bool Outside(Expr value) => !ExprMap.Walk(value).OfType<Use>().Any(u => defined.Contains(u.Variable));
        foreach (var define in scan.SelectMany(b => b.Statements).OfType<Define>())
        {
            if (!Needed(define.Target)) continue;
            if (inner.Of(define.Value) is var value && !Outside(value)) return "扫描里的值在查找之后还要用";
            moved.Add(define with { Value = value });
        }
        var operands = new List<Variable>();
        foreach (var phi in lookup.Statements.TakeWhile(s => s is Phi).Cast<Phi>())
        {
            var sources = phi.Sources.Where((_, edge) => lookup.Predecessors[edge] == head || scan.Contains(lookup.Predecessors[edge])).Distinct().ToArray();
            if (sources is [var same] && !defined.Contains(same)) { operands.Add(same); continue; }
            var values = sources.Select(s => inner.Of(new Use(s, phi.Target.Width))).Distinct().ToArray();
            if (values is [var value] && Outside(value))
            {
                var variable = state.Fresh(phi.Target.Width);
                moved.Add(new Define(branch.Address, variable, value));
                operands.Add(variable);
            }
            else if (!state.Used(phi.Target, passed: true)) operands.Add(new(phi.Target.Storage, -1));
            else return "扫描的几个出口带来不同的值";
        }

        for (var edge = head.NormalSuccessors.Count() - 1; edge >= 0; edge--) MachineFunction.RemoveEdgeAt(head, edge);
        head.Statements.RemoveAt(head.Statements.Count - 1);
        head.Statements.AddRange(moved);
        head.Statements.Add(new Jump(branch.Address, lookup.Start));
        MachineFunction.AddEdge(head, lookup);
        for (var i = 0; i < operands.Count; i++) lookup.Statements[i] = (Phi)lookup.Statements[i] with { Sources = [.. ((Phi)lookup.Statements[i]).Sources, operands[i]] };
        return null;
    }

    private static bool Silent(Stmt statement) => statement is Phi or Nop or Jump or Branch || statement is Define define && !ExprMap.Walk(define.Value).Any(e => e is Intrinsic);

    /// <summary>块末以“接收者的接口表的某一项就是要找的接口”为条件时，给出命中的一侧。</summary>
    private static Block? Hit(IdiomState state, Block block, Expr receiver, Expr iface)
    {
        if (block.Statements.LastOrDefault() is not Branch branch || branch.Target == branch.Fallthrough
            || state.defs.Full(branch.Condition) is not Compare { Cond: Cond.Eq or Cond.Ne } compare
            || (compare.Right == iface ? compare.Left : compare.Left == iface ? compare.Right : null) is not Load { Width: 64 } listed
            || !OwnTable(state, new Load(receiver, 64), Linear(listed.Address).Terms)
            // 展开后没有读取互相抵消：条件只比较这两项。
            || state.defs.Reads(branch.Condition).Count != TopLoadsPass.TopLoads(compare).Distinct().Count()) return null;
        return block.NormalSuccessors.FirstOrDefault(b => b.Start == (compare.Cond == Cond.Eq ? branch.Target : branch.Fallthrough));
    }

    /// <summary>地址里恰有一项是这个类的接口表：表的地址本身，或从它出发、在循环里只加常量的指针。</summary>
    private static bool OwnTable(IdiomState state, Expr klass, Dictionary<Expr, ulong> terms)
    {
        var table = new Load(Fold.Simplify(new Binary(BinOp.Add, klass, Expr.C((ulong)state.facts.RuntimeLayout.ClassInterfaceOffsets, 64), 64)), 64);
        bool Rooted(Expr term, HashSet<Variable> seen)
        {
            if (term == table) return true;
            if (term is not Use { Width: 64, Variable: var pointer }
                || state.function.Blocks.SelectMany(b => b.Statements).OfType<Phi>().FirstOrDefault(p => p.Target == pointer) is not { } phi) return false;
            return !seen.Add(pointer) || phi.Sources.All(source =>
                Linear(state.defs.Full(new Use(source, 64))).Terms.ToArray() is [{ Value: 1, Key: var from }] && Rooted(from, seen));
        }
        return terms.Count(t => t.Value == 1 && Rooted(t.Key, [])) == 1;
    }

    /// <summary>
    /// 64 位地址写成 常量 + Σ 系数·原子（模 2^64）。左移、乘常量、与自身相加只是同一个系数的不同写法；
    /// 扩展与更窄的加法在溢出时不能拆开，整体当作原子。
    /// </summary>
    internal static (ulong Constant, Dictionary<Expr, ulong> Terms) Linear(Expr address)
    {
        var constant = 0UL;
        var terms = new Dictionary<Expr, ulong>();
        void Collect(Expr value, ulong factor)
        {
            switch (value)
            {
                case Const c: constant += c.Value * factor; break;
                case Binary { Op: BinOp.Add, Width: 64 } add: Collect(add.Left, factor); Collect(add.Right, factor); break;
                case Binary { Op: BinOp.Mul, Width: 64, Right: Const by } product: Collect(product.Left, factor * by.Value); break;
                case Binary { Op: BinOp.Shl, Width: 64, Right: Const { Value: < 64 } by } shifted: Collect(shifted.Left, factor << (int)by.Value); break;
                default: terms[value] = terms.GetValueOrDefault(value) + factor; break;
            }
        }
        Collect(address, 1);
        return (constant, terms);
    }
}

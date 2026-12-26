using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

/// <summary>
/// 内联的接口查找。生成代码先逐项扫描接收者的接口表，命中就直接算出虚表项，扫完没有命中才调用查找函数。
/// 判据与 <see cref="CompleteArm"/> 相同：命中的边都以“这一项就是要找的接口”为条件，不走这些边时一定没有效果地到达查找，所以删去命中的边和扫描。
/// 查找函数自己只处理变体接口，单独看并不包含命中的情形；结论成立，是因为扫描连同查找整个换成了一个操作，它的含义就是对这个接收者、接口和槽号的一次分派。
/// 命中一臂怎样算地址不必证明，但算得出来而是别的槽、别的对象，或传的一定是别的实参时，说明这不是同一次分派。
/// </summary>
internal static class InterfaceLookups
{
    /// <summary>槽号是几条路径合流出来的常量，各路径是各自的一次调用，尾部被合在一起；路径拆分把它们分开之后再定。</summary>
    internal const int ChosenSlot = -1;

    internal static bool InterfaceDispatch(this IdiomState state)
    {
        var changed = false;
        // 一轮里能折的都折掉再清理：每折一处就清理整个函数，接口调用多的大函数会慢成平方级。清理之后可能又有新的能折。
        while (Round(state)) changed = true;
        return changed;
    }

    private static bool Round(IdiomState state)
    {
        var refused = new List<(ulong Address, string Reason)>();
        Dominators? dominators = null;
        Unsettled? unsettled = null;
        DominatingEqualities? equalities = null;
        foreach (var lookup in state.function.Blocks.ToArray())
        {
            // 前面折掉的扫描里的块已经走不到。
            if (lookup.Index >= state.function.Blocks.Count || state.function.Blocks[lookup.Index] != lookup) continue;
            if (lookup.Statements.OfType<Call>().FirstOrDefault() is not { Op: null, Arguments.Length: >= 3, Defines: [{ } result, ..] } call
                || state.owner.HelperOf(call)?.Kind != HelperKind.InterfaceLookup || state.strayLookups.Contains(result)
                || Slot(state, lookup, call.Arguments[2], ref equalities) is not var (number, slot)
                || !lookup.Statements.TakeWhile(s => !ReferenceEquals(s, call)).All(Silent)) continue;
            var (receiver, iface) = (state.defs.Full(call.Arguments[0]), state.defs.Full(call.Arguments[1]));
            if (Skip(state, lookup, call, receiver, iface, result, number, dominators ??= Dominators.Compute(state.function), ref unsettled) is { } reason)
            {
                // 已成定论的当场记下：同一函数里另一处折叠之后会重新来过，这一处不再看。
                if (state.strayLookups.Contains(result)) state.Reject("interface.lookup", call.Address, reason);
                else refused.Add((call.Address, reason));
                continue;
            }
            var operand = (iface is Symbol { Kind: SymbolKind.Class } type ? type.Value : null, number);
            lookup.Statements[lookup.Statements.IndexOf(call)] = new Call(call.Address, CallKind.Direct, call.Target)
            {
                Op = new RuntimeOp(OpKind.InterfaceInvokeData, operand), Arguments = [call.Arguments[0], call.Arguments[1], slot], Results = [result.Storage], Defines = [result],
            };
            state.interfaceData[result] = operand;
            state.Result.Hit(Template.InterfaceDispatch);
            // 走不到的块要先去掉，支配关系才能重新计算。
            state.function.Renumber();
            unsettled!.Folded(lookup);
            (dominators, equalities) = (null, null);
        }
        if (unsettled is not null)
        {
            state.Cleanup();
            return true;
        }
        foreach (var (address, reason) in refused) state.Reject("interface.lookup", address, reason);
        return false;
    }

    /// <summary>
    /// 查找的槽号。生成代码里是常量，编译器可能拿一个已知等于它的寄存器来传（刚比较过相等），也可能把只差槽号的几次调用合成一次，槽号从入边上来。
    /// </summary>
    private static (int Number, Expr Argument)? Slot(IdiomState state, Block lookup, Expr argument, ref DominatingEqualities? equalities)
    {
        if (state.defs.Full(argument) is Const constant && state.defs.Reads(argument).Count == 0) return ((int)constant.Value, constant);
        // 槽号是 16 位的，扩展与截断都不影响它。
        for (var (value, steps) = (argument, 0); steps < 8; steps++)
        {
            if ((equalities ??= DominatingEqualities.TryCreate(state.function)) is { } known && known.TryConstant(Fold.Convert(ConvKind.Truncate, value, 16), lookup, out var equal))
                return ((int)equal, Expr.C(equal, argument.Width));
            if (value is Use { Width: >= 16 } use && Chosen(use.Variable, [])) return (ChosenSlot, argument);
            if (Carried(value) is not { } inner) return null;
            value = inner;
        }
        return null;

        Expr? Carried(Expr value) => value switch
        {
            Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate, Width: >= 16, Operand: { Width: >= 16 } operand } => operand,
            Use { Width: >= 16 } use => state.defs.Raw(use.Variable) is Use or Ir.Convert ? state.defs.Raw(use.Variable) : null,
            _ => null,
        };
        bool Chosen(Variable variable, HashSet<Variable> seen) => seen.Add(variable)
            && state.function.Blocks.SelectMany(b => b.Statements).OfType<Phi>().FirstOrDefault(p => p.Target == variable) is { } phi
            && phi.Sources.All(source => state.defs.Pure(new Use(source, source.Width)) is Const || Chosen(source, seen));
    }

    /// <summary>查找之前没有效果的块，以及以“这一项就是要找的接口”为条件的块和它命中的一侧。</summary>
    internal static (HashSet<Block> Silent, Dictionary<Block, Block> Hits) Before(IdiomState state, Block lookup, Expr receiver, Expr iface)
    {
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
        return (scan, hits);
    }

    /// <summary>跳过查找之前的扫描；不成立时给出原因。unsettled 不为 null 表示这一轮折过别的，还没有清理。</summary>
    private static string? Skip(IdiomState state, Block lookup, Call call, Expr receiver, Expr iface, Variable result, int slot, Dominators dominators, ref Unsettled? unsettled)
    {
        // 不走命中的边时一定到达查找的块：从查找往回收集没有效果的块，再去掉另有出口的。扫描的开头可以在做完别的事的块里。
        var (scan, hits) = Before(state, lookup, receiver, iface);
        if (hits.Count == 0) return "查找之前没有扫描接收者的接口表";
        bool Arrives(Block block) => block.NormalSuccessors.All(n => n == lookup || scan.Contains(n) || hits.GetValueOrDefault(block) == n);
        while (scan.RemoveWhere(b => !Arrives(b)) > 0) { }
        foreach (var block in hits.Keys.Where(b => !Arrives(b)).ToArray()) hits.Remove(block);
        if (hits.Count == 0) return "扫描另有出口";

        var head = lookup;
        do
        {
            if (head == state.function.EntryBlock) return "扫描没有唯一的开头";
            head = state.function.Blocks[dominators.Idom[head.Index]];
        }
        while (!hits.Keys.All(b => dominators.Dominates(head.Index, b.Index)));
        if (!Arrives(head) || head.Statements.LastOrDefault() is not Branch branch) return "扫描没有唯一的开头";
        // 扫描只在开头与查找之间：外层循环的回跳块也没有效果，也通到查找，却是查找之后才走到的。
        var between = new HashSet<Block>();
        for (var pending = new Stack<Block>(head.NormalSuccessors); pending.TryPop(out var block);)
            if (block != head && scan.Contains(block) && dominators.Dominates(head.Index, block.Index) && between.Add(block)) foreach (var next in block.NormalSuccessors) pending.Push(next);
        scan = between;
        if (hits.Keys.Any(b => b != head && !scan.Contains(b))) return "扫描的中途有别的效果";
        if (unsettled?.Concerns([.. scan.SelectMany(b => b.Statements), branch], hits.Values, lookup) == true) return "牵涉到这一轮别处的折叠，清理之后再判";
        if (hits.Select(h => Strays(state, h.Key, h.Value, receiver, result, slot, call.Arguments[2])).FirstOrDefault(r => r is not null) is { } stray)
        {
            state.strayLookups.Add(result);
            return stray;
        }
        if (hits.Any(h => CompleteArm.Contradicts(state, h.Key, h.Value, lookup, lookup.Statements.IndexOf(call) + 1))) return "命中一臂与查找一臂的写入、调用或常量不同";
        // 外面还有循环时会再次来到开头，那里重新开始扫描，不是对这一次的使用。
        var after = new HashSet<Block>();
        for (var pending = new Stack<Block>([lookup]); pending.TryPop(out var block);)
            if (block != head && !scan.Contains(block) && after.Add(block)) foreach (var next in block.Successors) pending.Push(next);
        // 开头的合流值经外层回边把这一次的值带到下一次，也是使用。
        var used = new HashSet<Variable>();
        foreach (var block in after.Append(head))
            foreach (var statement in block.Statements)
                if (statement is Phi phi) used.UnionWith(phi.Sources.Where((_, edge) => after.Contains(block.Predecessors[edge])));
                else if (block != head) used.UnionWith((ReferenceEquals(statement, call) ? call.Arguments.Take(slot == ChosenSlot ? 3 : 2) : ExprMap.Operands(statement)).SelectMany(ExprMap.Walk).OfType<Use>().Select(u => u.Variable));
        bool Needed(Variable variable) => used.Contains(variable);

        // 扫描里算出、之后还用到的值搬到开头：这一段没有写入，读取得到同一个值。
        var defined = DefinedPass.Defined(scan);
        // 开头本身是循环头时，删去回边之后里面的合流值从终值变成了初值，由它算出的值也一样。
        var restarted = new HashSet<Variable>();
        if (head.Predecessors.Any(scan.Contains))
            foreach (var statement in head.Statements)
                if (statement is Phi phi && phi.Sources.Where((source, edge) => scan.Contains(head.Predecessors[edge]) && source != phi.Target).Any()) restarted.Add(phi.Target);
                else if (statement is Define define && ExprMap.Walk(define.Value).OfType<Use>().Any(u => restarted.Contains(u.Variable))) restarted.Add(define.Target);
        if (restarted.Any(Needed)) return "扫描开头的循环变量在查找之后还要用";
        if (scan.SelectMany(b => b.Statements).OfType<Phi>().Any(p => Needed(p.Target))) return "扫描里的合流值在查找之后还要用";
        var inner = new Expansion(v => defined.Contains(v) ? state.defs.Raw(v) : null);
        var moved = new List<Stmt>();
        bool Outside(Expr value) => !ExprMap.Walk(value).OfType<Use>().Any(u => defined.Contains(u.Variable) || restarted.Contains(u.Variable));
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
            if (sources is [var same] && !defined.Contains(same) && !restarted.Contains(same)) { operands.Add(same); continue; }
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

        unsettled ??= new(state.function);
        for (var edge = head.NormalSuccessors.Count() - 1; edge >= 0; edge--) MachineFunction.RemoveEdgeAt(head, edge);
        head.Statements.RemoveAt(head.Statements.Count - 1);
        head.Statements.AddRange(moved);
        head.Statements.Add(new Jump(branch.Address, lookup.Start));
        MachineFunction.AddEdge(head, lookup);
        for (var i = 0; i < operands.Count; i++) lookup.Statements[i] = (Phi)lookup.Statements[i] with { Sources = [.. ((Phi)lookup.Statements[i]).Sources, operands[i]] };
        return null;
    }

    /// <summary>
    /// 命中一臂取的一定是别的槽或别的对象的虚表项时给出原因：那不是同一次分派。扫描的表已证明属于接收者，
    /// 所以只看取到的虚表项用在哪里：两臂合流它的地址，或命中一臂自己的那次调用。算不出来的不据此拒绝。
    /// </summary>
    private static string? Strays(IdiomState state, Block from, Block hit, Expr receiver, Variable result, int slot, Expr number)
    {
        var layout = state.facts.RuntimeLayout;
        // 类 + 接口偏移·16 + 常量；槽号可以先加到 32 位的偏移上。
        string? Entry(Expr address, ulong added)
        {
            var (constant, terms) = Linear(state.defs.Full(address));
            if (terms.Count != 2 || terms.FirstOrDefault(t => t.Value == 16).Key is not Ir.Convert { Kind: ConvKind.SignExtend, Operand: var offset } || terms.FirstOrDefault(t => t.Value == 1).Key is not { } klass) return null;
            if (CompleteArm.Differs(state, klass, new Load(receiver, 64))) return "命中一臂用的是另一个对象的虚表";
            var first = (ulong)layout.VtableMethodPointer(0) + added;
            // 槽号可以是同一个寄存器里的值，不必算出它是多少。
            Expr Low(Expr value) => Fold.Convert(ConvKind.Truncate, state.defs.Full(value), 16);
            if (constant == first && offset is Binary { Op: BinOp.Add } sum && (Low(sum.Left) == Low(number) || Low(sum.Right) == Low(number))) return null;
            if (slot == ChosenSlot) return "命中一臂的槽号不是查找的那一个";
            if (offset is Binary { Op: BinOp.Add, Right: Const within }) constant += within.Value * 16;
            var taken = (long)(constant - first) / layout.VirtualInvokeDataSize;
            return constant - added == (ulong)layout.VtableMethodPointer(slot) ? null : $"命中一臂取的是 {taken} 号槽，查找的是 {slot} 号槽";
        }

        var seen = new HashSet<Block>();
        for (var (previous, block) = (from, hit); seen.Add(block);)
        {
            var edge = block.Predecessors.IndexOf(previous);
            foreach (var phi in block.Statements.OfType<Phi>().Where(p => p.Target.Width == 64))
                foreach (var source in phi.Sources)
                    if (Linear(state.defs.Full(new Use(source, 64))) is { Terms: { Count: 1 } other, Constant: var added } && other.GetValueOrDefault(new Use(result, 64)) == 1
                        && Entry(new Use(phi.Sources[edge], 64), added) is { } merged) return merged;
            if (block.Statements.OfType<Call>().FirstOrDefault() is { } call) return state.defs.Full(call.Target) is Load { Width: 64 } target ? Entry(target.Address, 0) : null;
            if (block.NormalSuccessors.ToArray() is not [var next]) return null;
            (previous, block) = (block, next);
        }
        return null;
    }

    /// <summary>
    /// 折过一处、还没有清理时，清理之后会变的变量：少了入边的合流值，读函数自己帧的值（之前的存入可能因此能转发过来），以及由它们算出来的。
    /// 命中一臂与查找一臂对不对得上，是算得出来才拒绝；牵涉到这些变量时现在算不出来，不等于没有矛盾。
    /// </summary>
    private sealed class Unsettled
    {
        private readonly MachineFunction function;
        private readonly Dictionary<Variable, int> edges = [];
        private readonly Dictionary<Variable, List<Variable>> users = [];
        private readonly HashSet<Variable> changing = [];

        /// <summary>在这一轮第一次改动之前建立。</summary>
        public Unsettled(MachineFunction function)
        {
            this.function = function;
            var fromFrame = new List<Variable>();
            void Add(Variable target, Expr value)
            {
                foreach (var use in ExprMap.Walk(value).OfType<Use>()) Users(use.Variable).Add(target);
                if (ReadsFrame(value)) fromFrame.Add(target);
            }
            foreach (var (_, define) in function.Dead) Add(define.Target, define.Value);
            foreach (var statement in function.Blocks.SelectMany(b => b.Statements))
                if (statement is Define define) Add(define.Target, define.Value);
                else if (statement is Call { Op.Kind: OpKind.InitClass, Arguments: [var subject], Defines: [{ } initialized] }) Add(initialized, subject);
                else if (statement is Phi phi)
                {
                    edges[phi.Target] = phi.Sources.Length;
                    foreach (var source in phi.Sources) Users(source).Add(phi.Target);
                }
            fromFrame.ForEach(Mark);
        }

        /// <summary>lookup 之前的扫描已经折掉，走不到的块也去掉了。</summary>
        public void Folded(Block lookup)
        {
            foreach (var block in function.Blocks)
                foreach (var phi in block.Statements.OfType<Phi>())
                    if (block == lookup || edges.GetValueOrDefault(phi.Target) != phi.Sources.Length) Mark(phi.Target);
        }

        /// <summary>扫描、两臂直到汇合为止，有没有用到会变的变量；没有走到汇合的，清理掉没有作用的分支之后可能走得更远。</summary>
        public bool Concerns(IEnumerable<Stmt> scan, IEnumerable<Block> hits, Block lookup)
        {
            var complete = Line(lookup);
            return Touched(scan) || hits.Any(hit =>
            {
                var skipped = Line(hit);
                var join = skipped.FirstOrDefault(complete.Contains);
                if (join is null && !(Ends(skipped) && Ends(complete))) return true;
                return new[] { skipped, complete }.Any(line => line.TakeWhile(b => b != join).Any(b => Touched(b.Statements))) || join is not null && Touched(join.Statements.OfType<Phi>());
            });
            static bool Ends(List<Block> line) => !line[^1].NormalSuccessors.Any();
        }

        private static List<Block> Line(Block from)
        {
            var line = new List<Block>();
            for (var block = from; block is not null && !line.Contains(block); block = block.NormalSuccessors.ToArray() is [var next] ? next : null) line.Add(block);
            return line;
        }

        private bool Touched(IEnumerable<Stmt> statements) => statements.Any(s => s is Phi phi ? changing.Contains(phi.Target) || phi.Sources.Any(changing.Contains)
            : ExprMap.Operands(s).Any(o => ReadsFrame(o) || ExprMap.Walk(o).Any(e => e is Use use && changing.Contains(use.Variable))));

        private static bool ReadsFrame(Expr value) => ExprMap.Walk(value).Any(e => e is Load load && ExprMap.Walk(load.Address).Any(a => a is FrameAddress));

        private List<Variable> Users(Variable variable) => users.TryGetValue(variable, out var known) ? known : users[variable] = [];

        private void Mark(Variable variable)
        {
            for (var pending = new Stack<Variable>([variable]); pending.TryPop(out var next);)
                if (changing.Add(next)) foreach (var user in Users(next)) pending.Push(user);
        }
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
            || !state.defs.Intact(branch.Condition, compare)) return null;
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

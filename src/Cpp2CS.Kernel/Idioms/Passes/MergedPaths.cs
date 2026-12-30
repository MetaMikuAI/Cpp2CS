using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using static Cpp2CS.Idioms.IdiomRewriter;

namespace Cpp2CS.Idioms;

/// <summary>
/// 规则阶段要拆开的合流：几次接口查找共用慢路径、命中计算或间接调用，几处新建的对象共用一次构造。合流之后接收者、槽号、调用目标、对象
/// 都不再是单一的，分开之后各条路径各是一次查找、一次调用、一次构造。这里只给出需求，复制由 <see cref="MergeSplitting"/> 完成。
/// </summary>
internal static class MergedPaths
{
    internal static bool SplitMergedPaths(this IdiomState state)
    {
        var labels = new SplitLabels();
        var branched = state.BranchOnClasses(labels);
        var fresh = true;
        var split = MergeSplitting.Run(state.function, () =>
        {
            if (!fresh) state.defs = new Defs(state.function, state.facts.RuntimeLayout);
            fresh = false;
            return new Search(state).Demands();
        }, state.owner.calls, labels);
        if (split == 0) return branched;
        // 副本里的查找与解析有了新的结果变量，按变量记下的结论重新来过。
        state.Names = null;
        state.strayLookups.Clear();
        foreach (var call in state.function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
            if (call is { Op: { Operand: { } operand } op, Defines: [{ } result, ..] })
                if (op.Kind == OpKind.InterfaceInvokeData) state.interfaceData[result] = operand;
                else if (op.Kind == OpKind.ResolveGenericVirtual) state.genericVirtual[result] = (MethodRef)operand;
        return true;
    }

    /// <summary>分配对象或数组，分配的是哪个类还说不清。</summary>
    private static bool Allocates(Call call) => call is { Op: { Kind: OpKind.NewObject or OpKind.NewArray, Operand: null }, Arguments: [Use, ..] };

    /// <summary>
    /// 按条件选一个类再拿它分配（csel）：和几条路径各带一个类来合流一样。把选择写成分支，之后照合流拆开。受保护的块里不写：处理块要按整块看。
    /// </summary>
    private static bool BranchOnClasses(this IdiomState state, SplitLabels labels)
    {
        var function = state.function;
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        var phis = statements.OfType<Phi>().ToDictionary(p => p.Target);
        var (wanted, pending) = (new HashSet<Variable>(), new Stack<Variable>(statements.OfType<Call>().Where(Allocates).Select(c => ((Use)c.Arguments[0]).Variable)));
        while (pending.TryPop(out var variable))
            if (wanted.Add(variable))
                foreach (var source in phis.TryGetValue(variable, out var phi) ? phi.Sources : state.defs.Raw(variable) is Use copied ? [copied.Variable] : []) pending.Push(source);
        var changed = false;
        for (var i = 0; i < function.Blocks.Count; i++)
        {
            var block = function.Blocks[i];
            var at = block.Handler is not null ? -1 : block.Statements.FindIndex(s =>
                s is Define { Value: Select { True: Symbol { Kind: SymbolKind.Class }, False: Symbol { Kind: SymbolKind.Class } } } chosen && wanted.Contains(chosen.Target));
            if (at < 0) continue;
            MergeSplitting.BranchOnSelect(function, block, at, labels, state.Fresh);
            changed = true;
        }
        if (!changed) return false;
        function.Renumber();
        state.defs = new Defs(function, state.facts.RuntimeLayout);
        return true;
    }

    private sealed class Search
    {
        private readonly IdiomState state;
        private readonly RuntimeStructLayout layout;
        private readonly Dictionary<Variable, (Block Block, Phi Phi)> joins = [];
        private readonly List<(Block Block, Call Call)> calls = [];
        private readonly HashSet<Variable> data;
        private Dominators? dominators;

        public Search(IdiomState state)
        {
            (this.state, layout) = (state, state.facts.RuntimeLayout);
            foreach (var block in state.function.Blocks)
                foreach (var statement in block.Statements)
                    if (statement is Phi phi) joins[phi.Target] = (block, phi);
                    else if (statement is Call call) calls.Add((block, call));
            data = calls.Where(c => c.Call.Op?.Kind == OpKind.InterfaceInvokeData).SelectMany(c => c.Call.Defines).OfType<Variable>().ToHashSet();
        }

        public IEnumerable<MergeSplitting.Demand> Demands() => joins.Count == 0 ? [] : Lookups().Concat(Hits()).Concat(Resolutions()).Concat(Invokes()).Concat(Constructions());

        private Expr Full(Variable variable) => state.defs.Full(new Use(variable, variable.Width));
        private Load? Read(Expr value) => state.defs.Expand(value) is Load { Width: 64 } load ? load : null;
        private bool IsLookup(Call call) => call is { Op: null, Arguments.Length: >= 3 } && state.owner.HelperOf(call)?.Kind == HelperKind.InterfaceLookup;

        /// <summary>几次查找共用的慢路径：接收者、接口、槽号或之后还要用的值由合流选出，或者入边来自几次互不相干的扫描。</summary>
        private IEnumerable<MergeSplitting.Demand> Lookups()
        {
            foreach (var (block, call) in calls.Where(c => IsLookup(c.Call)))
            {
                var (silent, hits) = InterfaceLookups.Before(state, block, state.defs.Full(call.Arguments[0]), state.defs.Full(call.Arguments[1]));
                // 扫描里读出的值按表达式比较，之前读出的各是各的：两次读取之间可能写过。
                var defined = DefinedPass.Defined(silent);
                var inner = new Expansion(v => defined.Contains(v) || state.defs.Raw(v) is Const or Symbol ? state.defs.Raw(v) : null);
                var carried = block.Predecessors.Count < 3 ? [] : block.Statements.OfType<Phi>().Where(p => p.Sources.Distinct().Count() > 1 && state.Used(p.Target, passed: true)).Select(p => (block, p));
                foreach (var demand in Separate(call.Arguments.Take(3).SelectMany(Joins).Concat(carried), block, call, v => inner.Of(new Use(v, v.Width)))) yield return demand;
                if (Scans(block, [.. hits.Keys]) is { } scans) yield return new(block, scans, call);
            }
        }

        /// <summary>查找的各条入边分别来自哪一次扫描；只有一次或者分不清时为 null。一次扫描可以有几处比较，它们互相支配。</summary>
        private int[]? Scans(Block lookup, Block[] hits)
        {
            if (hits.Length < 2 || lookup.Predecessors.Count < 3 || Loops(lookup)) return null;
            bool Related(Block a, Block b) => dominators!.Dominates(a.Index, b.Index) || dominators.Dominates(b.Index, a.Index);
            var scan = hits.Select(h => Array.FindIndex(hits, other => Related(other, h))).ToArray();
            // 沿支配树向上，第一个支配某处比较的块决定这条入边属于哪一次扫描。
            var owners = lookup.Predecessors.Select(from =>
            {
                for (var at = from.Index; ; at = dominators!.Idom[at])
                {
                    var under = Enumerable.Range(0, hits.Length).Where(i => dominators!.Dominates(at, hits[i].Index)).Select(i => scan[i]).Distinct().ToArray();
                    if (under.Length > 0) return under is [var only] ? only : -1;
                    if (at == state.function.EntryBlock.Index) return -1;
                }
            }).ToArray();
            return owners.Contains(-1) || owners.Distinct().Count() < 2 ? null : owners;
        }

        /// <summary>与查找结果合流的虚表项地址，它的类或槽号由前面的合流选出：几次查找共用命中之后的计算。</summary>
        private IEnumerable<MergeSplitting.Demand> Hits()
        {
            var results = calls.Where(c => IsLookup(c.Call)).SelectMany(c => c.Call.Defines).OfType<Variable>().Concat(data).ToHashSet();
            if (results.Count == 0) yield break;
            foreach (var (block, phi) in joins.Values.Where(j => j.Phi.Target.Width == 64).ToArray())
            {
                var looked = phi.Sources.Select(s => InterfaceLookups.Linear(Full(s)).Terms.Keys.Any(t => t is Use use && results.Contains(use.Variable))).ToArray();
                if (!looked.Contains(true)) continue;
                foreach (var hit in phi.Sources.Where((_, edge) => !looked[edge]))
                    foreach (var demand in Separate(Joins(new Use(hit, 64)), block, null, Entry))
                        yield return demand;
            }
        }

        /// <summary>虚表项地址里能区分是哪一次查找的部分：类和槽号。扫描到的偏移随入边不同，不算；类是各次查找自己读出来的。</summary>
        private object Entry(Variable variable)
        {
            var (constant, terms) = InterfaceLookups.Linear(Full(variable));
            var parts = new List<string>();
            foreach (var (term, factor) in terms)
            {
                var part = term;
                while (part is Ir.Convert converted) part = converted.Operand;
                if (part is Binary { Op: BinOp.Add, Right: Const added } sum) (part, constant) = (sum.Left, constant + added.Value * factor);
                if (terms.Count == 1 && part is Load { Width: 64 }) return variable;
                parts.Add(part is Load { Width: 32 } ? $"{factor}·offset" : $"{factor}·{part}");
            }
            return $"{constant}+{string.Join('+', parts.Order(StringComparer.Ordinal))}";
        }

        /// <summary>几次泛型虚调用共用解析和调用：解析的是哪个方法实例、接口槽来自哪一次查找由合流选出，分开之后各条路径各解析各的。</summary>
        private IEnumerable<MergeSplitting.Demand> Resolutions()
        {
            static bool Generic(Expr value) => value is Symbol { Kind: SymbolKind.Method, Value: MethodRef { MethodArguments.Count: > 0 } };
            foreach (var (block, call) in calls)
            {
                if (call is not { Op: null, Arguments: [var slot, var method, ..] } || !(Generic(method) || method is Use use && Every(use.Variable, v => Generic(Full(v)))) || state.owner.HelperOf(call) is null) continue;
                var looked = Read(slot) is { } entry && SplitPass.Split(entry.Address).Item1 is Use found && Every(found.Variable, data.Contains) ? found : null;
                foreach (var demand in Separate(new Expr?[] { method, looked }.OfType<Use>().SelectMany(Joins), block, call, v => data.Contains(v) ? v : Full(v))) yield return demand;
            }
        }

        /// <summary>
        /// 没有定下方法的间接调用，目标由合流选出：各路径是接口查找的结果、虚表项或委托的 invoke_impl，或者先合流了查找的结果或类，再从同一个位置读目标。
        /// </summary>
        private IEnumerable<MergeSplitting.Demand> Invokes()
        {
            foreach (var (block, call) in calls)
            {
                if (call is not { Op: null or { Kind: OpKind.CallMethodPointer, Operand: null }, Kind: CallKind.Indirect or CallKind.TailIndirect }) continue;
                var chosen = call.Target is Use target && Every(target.Variable, Pointer) ? target
                    : Read(call.Target) is not { Address: var address } ? null
                    : address is Use found && Every(found.Variable, data.Contains) ? found
                    : VtableEntry(address) is Use klass && Every(klass.Variable, v => Read(new Use(v, 64)) is not null) ? klass : null;
                if (chosen is null) continue;
                foreach (var demand in Separate(Joins(chosen), block, call, v => v)) yield return demand;
            }
        }

        /// <summary>变量经逐层合流的每个来源都满足条件。</summary>
        private bool Every(Variable variable, Func<Variable, bool> test, HashSet<Variable>? visited = null) => joins.TryGetValue(variable, out var join)
            ? !(visited ??= []).Add(variable) || join.Phi.Sources.All(source => Every(source, test, visited)) : test(variable);

        private bool Pointer(Variable variable)
        {
            if (Read(new Use(variable, variable.Width)) is not { } load) return false;
            if (load.Address is Use address && data.Contains(address.Variable)) return true;
            var terms = TermsPass.Terms(load.Address);
            return VtableEntry(load.Address) is Load { Width: 64 }
                || terms.Count(e => e is not Const) == 1 && terms.OfType<Const>().Aggregate(0UL, (sum, c) => sum + c.Value) == (ulong)layout.DelegateInvokeImpl;
        }

        /// <summary>地址是一个类的虚表项时给出这个类。</summary>
        private Expr? VtableEntry(Expr address)
        {
            var terms = TermsPass.Terms(address);
            var offset = terms.OfType<Const>().Aggregate(0UL, (sum, c) => sum + c.Value);
            return offset >= (ulong)layout.ClassVtable && (offset - (ulong)layout.ClassVtable) % (ulong)layout.VirtualInvokeDataSize == 0
                && terms.Where(e => e is not Const).ToArray() is [var klass] ? klass : null;
        }

        /// <summary>各路径各分配一个对象，合流之后才构造。构造函数的机器码相同而折叠在一个入口时，每条路径调的是自己那一类的。</summary>
        private IEnumerable<MergeSplitting.Demand> Constructions()
        {
            // 先合流了类、再分配的，从分配那里分开。
            foreach (var (block, call) in calls)
                if (Allocates(call) && call.Arguments[0] is Use klass && Every(klass.Variable, v => Full(v) is Symbol { Kind: SymbolKind.Class }))
                    foreach (var demand in Separate(Joins(klass), block, call, Full)) yield return demand;
            var made = calls.Where(c => c.Call.Op?.Kind == OpKind.NewObject).Select(c => c.Call.Defines.FirstOrDefault()).OfType<Variable>().ToHashSet();
            // 合流之前已经交给别的调用的，构造完了。
            made.ExceptWith(calls.Where(c => c.Call.Op is null).SelectMany(c => ExprMap.Operands(c.Call)).SelectMany(ExprMap.Walk).OfType<Use>().Select(u => u.Variable));
            if (made.Count < 2) yield break;
            foreach (var (block, call) in calls)
                if (call is { Op: null, Arguments: [Use { Width: 64 } subject, ..] })
                    foreach (var demand in Separate(Joins(subject).Where(j => j.Phi.Sources.All(made.Contains)), block, call, v => v, loops: true)) yield return demand;
        }

        /// <summary>值经转抄、运算和逐层合流来自哪些 φ。</summary>
        private List<(Block Block, Phi Phi)> Joins(Expr value)
        {
            var found = new List<(Block Block, Phi Phi)>();
            var seen = new HashSet<Variable>();
            var pending = new Stack<Expr>([value]);
            while (pending.TryPop(out var part))
                if (part is Use use)
                {
                    if (!seen.Add(use.Variable)) continue;
                    if (joins.TryGetValue(use.Variable, out var join))
                    {
                        found.Add(join);
                        foreach (var source in join.Phi.Sources) pending.Push(new Use(source, source.Width));
                    }
                    else if (state.defs.Raw(use.Variable) is { } defined) pending.Push(defined);
                }
                else if (part is not (Load or Intrinsic or Unknown)) foreach (var child in ExprMap.Children(part)) pending.Push(child);
            return found;
        }

        /// <summary>能沿直线到达 to 的合流块，各入边在这些 φ 上的身份不全相同时要拆开。loops 表示循环头也拆：进循环前与循环体末尾各新建一个对象，循环头才构造。</summary>
        private IEnumerable<MergeSplitting.Demand> Separate(IEnumerable<(Block Block, Phi Phi)> found, Block to, Stmt? last, Func<Variable, object> identity, bool loops = false)
        {
            foreach (var group in found.GroupBy(j => j.Block, j => j.Phi))
                if (Leads(group.Key, to) && Demand(group.Key, [.. group], group.Key == to ? last : null, identity, loops) is { } demand) yield return demand;
        }

        private MergeSplitting.Demand? Demand(Block merge, Phi[] phis, Stmt? last, Func<Variable, object> identity, bool loops)
        {
            if (merge.Predecessors.Count < 2 || !loops && Loops(merge)) return null;
            var known = new Dictionary<object, int>();
            int Label(object value) => known.TryGetValue(value, out var label) ? label : known[value] = known.Count;
            var groups = Enumerable.Range(0, merge.Predecessors.Count).Select(edge => Label(string.Join(',', phis.Select(p => Label(identity(p.Sources[edge])))))).ToArray();
            return groups.Distinct().Count() > 1 ? new(merge, groups, last) : null;
        }

        private static bool Leads(Block from, Block to)
        {
            for (var (block, steps) = (from, 0); steps < 8; steps++)
            {
                if (block == to) return true;
                if (block.NormalSuccessors.ToArray() is not [var next]) return false;
                block = next;
            }
            return false;
        }

        /// <summary>循环头的合流是同一段代码的各次执行，不是几条路径合用一段。</summary>
        private bool Loops(Block merge) => merge.Predecessors.Any(p => (dominators ??= Dominators.Compute(state.function)).Dominates(merge.Index, p.Index));
    }
}

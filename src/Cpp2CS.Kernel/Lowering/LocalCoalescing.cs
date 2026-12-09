using Cpp2CS.Ir;
using Cpp2CS.Managed.Analysis;
using Cpp2CS.Kernel.Models.Effects;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>
/// 退出 SSA 时的复制合并。φ 在每条入边上由并行复制赋值；复制两端类型相同且不冲突时合成同一个局部，复制成为恒等后删去。
/// 冲突按活跃性判定：一个局部在另一个的定义点之后仍活跃即冲突。复制 t := s 本身不使两者冲突，
/// 但在并行复制中 s 同时也是被写的目标时，复制之后 s 已不是原值，仍算冲突。
/// 异常只在可能抛出的语句处发生，处理入口活跃的局部在这些语句之前活跃。
/// 地址只交给调用的局部（结构体枚举器的 MoveNext）在调用时读写，调用返回后地址不再存在，可以合并；地址有其他去处的局部、
/// 在入口处活跃的局部（读取依赖 IL 的零初始化）不参与合并。
/// finally 的处理体在 leave 和目标之间运行：它读的局部在 leave 时活跃，它定义的局部与各目标活跃的局部冲突。
/// </summary>
internal static class LocalCoalescing
{
    public static ManagedBody Run(ManagedBody body, IReadOnlyList<(LocalValue Target, LocalValue Source)>? accumulators = null)
    {
        // 完整单块内，读取字段后立即返回相同类型的快照：保留原读取次序，去掉没有其他读者的局部。
        if (accumulators is null && body is { Regions.Count: 0, Blocks: [{ Statements: [ManagedAssignment { ExceptionArrival: false, Target: var temp,
                Value: FieldValue { Accessor: null, Pending: null } field }, ManagedReturn { Value: LocalValue local } ret] } only] }
            && temp == local && field.Width == local.Width && TypeRefs.Representations.Equals(field.Type, local.Type))
            return body with { Blocks = [only with { Statements = [ret with { Value = field }] }] };
        var blocks = body.Blocks;
        if (blocks.Count == 0 || blocks.Any(b => b.Statements.Count == 0 || b.Statements.SkipLast(1).Any(s => ManagedValues.Edges(s).Count > 0))) return body;
        var index = new Dictionary<ulong, int>();
        for (var i = 0; i < blocks.Count; i++) index[blocks[i].Address] = i;
        var info = new Dictionary<Variable, LocalValue>();
        var addressed = new HashSet<Variable>();
        void Note(ManagedValue value)
        {
            foreach (var item in ManagedValues.Walk(value))
            {
                if (item is LocalValue local) info.TryAdd(local.Variable, local);
                if (item is AddressValue { Target: LocalValue target }) addressed.Add(target.Variable);
            }
        }
        foreach (var statement in blocks.SelectMany(b => b.Statements))
        {
            foreach (var value in ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)))
            {
                if (CallAddressed(statement, value)) Note(((AddressValue)value).Target);
                else Note(value);
            }
            foreach (var target in Definitions(statement).Concat(ManagedValues.Edges(statement).SelectMany(e => e.Copies).Select(c => c.Target)))
                info.TryAdd(target.Variable, target);
        }
        foreach (var region in body.Regions)
            if (region.Exception is { } exception) info.TryAdd(exception.Variable, exception);

        // 处理块：try 块内处处活跃的处理入口；catch 入口定义异常局部。
        var handlers = new List<int>[blocks.Count];
        for (var i = 0; i < blocks.Count; i++) handlers[i] = [];
        var caught = new Dictionary<int, Variable>();
        foreach (var region in body.Regions)
        {
            if (!index.TryGetValue(region.HandlerEntry, out var entry)) return body;
            foreach (var address in region.Try)
                if (index.TryGetValue(address, out var at)) handlers[at].Add(entry);
            if (region.Exception is { } exception) caught[entry] = exception.Variable;
        }

        // finally 的处理体定义的局部，与 leave 目标处活跃的局部冲突。
        var finallyTargets = new List<(int[] Handler, int[] Targets)>();
        // 离开 try 的边（块，目标）运行的 finally 入口。
        var leaving = new Dictionary<(int Block, int Target), List<int>>();
        foreach (var region in body.Regions.Where(r => r.Kind == ManagedRegionKind.Finally))
        {
            var inTry = region.Try.ToHashSet();
            foreach (var address in region.Try.Where(index.ContainsKey))
                foreach (var edge in blocks[index[address]].Statements.SelectMany(ManagedValues.Edges).Where(e => !inTry.Contains(e.Target) && index.ContainsKey(e.Target)))
                    (leaving.TryGetValue((index[address], index[edge.Target]), out var list) ? list : leaving[(index[address], index[edge.Target])] = []).Add(index[region.HandlerEntry]);
            var targets = region.Try.SelectMany(a => index.TryGetValue(a, out var at) ? blocks[at].Statements : []).SelectMany(ManagedValues.Edges)
                .Where(e => !inTry.Contains(e.Target)).Select(e => index.TryGetValue(e.Target, out var at) ? at : -1).Distinct().ToArray();
            if (targets.Contains(-1)) return body;
            finallyTargets.Add((region.Handler.Select(a => index[a]).ToArray(), targets));
        }

        var liveIn = new HashSet<Variable>[blocks.Count];
        for (var i = 0; i < blocks.Count; i++) liveIn[i] = [];
        /// <summary>边上的复制之后活跃的局部：目标处活跃的，加上这条边离开 try 时运行的 finally 读的。</summary>
        IEnumerable<Variable> After(int block, int target) =>
            leaving.TryGetValue((block, target), out var entries) ? liveIn[target].Concat(entries.SelectMany(e => liveIn[e])) : liveIn[target];
        HashSet<Variable>? Out(int block)
        {
            var live = new HashSet<Variable>();
            foreach (var edge in ManagedValues.Edges(blocks[block].Statements[^1]))
            {
                if (!index.TryGetValue(edge.Target, out var target)) return null;
                var written = edge.Copies.Select(c => c.Target.Variable).ToHashSet();
                live.UnionWith(After(block, target).Where(v => !written.Contains(v)));
                foreach (var copy in edge.Copies) live.UnionWith(Uses(copy.Value));
            }
            return live;
        }
        HashSet<Variable> Handling(int block) => handlers[block].SelectMany(h => liveIn[h]).ToHashSet();

        for (var changed = true; changed;)
        {
            changed = false;
            for (var i = blocks.Count - 1; i >= 0; i--)
            {
                if (Out(i) is not { } live) return body;
                var handling = Handling(i);
                foreach (var statement in blocks[i].Statements.Reverse())
                {
                    foreach (var defined in Definitions(statement)) live.Remove(defined.Variable);
                    live.UnionWith(StatementUses(statement));
                    if (ManagedEffects.Statement(statement).MayThrow) live.UnionWith(handling);
                }
                if (caught.TryGetValue(i, out var exception)) live.Remove(exception);
                if (!live.SetEquals(liveIn[i])) { liveIn[i] = live; changed = true; }
            }
        }

        var folded = new Dictionary<(int Block, int Position), ManagedValue?>();
        var neighbors = new Dictionary<Variable, HashSet<Variable>>();
        void Interfere(Variable a, Variable b)
        {
            if (a.Equals(b)) return;
            (neighbors.TryGetValue(a, out var x) ? x : neighbors[a] = []).Add(b);
            (neighbors.TryGetValue(b, out var y) ? y : neighbors[b] = []).Add(a);
        }
        foreach (var (handler, targets) in finallyTargets)
            foreach (var statement in handler.SelectMany(h => blocks[h].Statements))
                foreach (var defined in Definitions(statement).Select(d => d.Variable).Concat(Clobbered(statement)))
                    foreach (var other in targets.SelectMany(t => liveIn[t]))
                        Interfere(defined, other);
        for (var i = 0; i < blocks.Count; i++)
        {
            var statements = blocks[i].Statements;
            foreach (var edge in ManagedValues.Edges(statements[^1]))
            {
                var after = After(i, index[edge.Target]).ToHashSet();
                var written = edge.Copies.Select(c => c.Target.Variable).ToHashSet();
                foreach (var copy in edge.Copies)
                    foreach (var other in after)
                        if (!(copy.Value is LocalValue source && source.Variable.Equals(other) && !written.Contains(other)))
                            Interfere(copy.Target.Variable, other);
            }
            var live = Out(i)!;
            var handling = Handling(i);
            for (var position = statements.Count - 1; position >= 0; position--)
            {
                var statement = statements[position];
                // 紧邻的取址与整值读取没有中间观察点。该地址在其余正常、异常路径上均不得再被读取。
                if (accumulators is null && position > 0 && statement is ManagedAssignment { ExceptionArrival: false, Value: IndirectValue { Address: LocalValue pointer } read }
                    && statements[position - 1] is ManagedAssignment { ExceptionArrival: false, Value: AddressValue address } capture
                    && capture.Target.Equals(pointer) && !addressed.Contains(pointer.Variable) && !handling.Contains(pointer.Variable)
                    && !live.Contains(pointer.Variable) && read.DirectRead(address) is { } storage)
                {
                    folded[(i, position - 1)] = null;
                    folded[(i, position)] = storage;
                }
                foreach (var defined in Definitions(statement))
                    foreach (var other in live)
                        if (!(statement is ManagedAssignment { Value: LocalValue source } && source.Variable.Equals(other)))
                            Interfere(defined.Variable, other);
                foreach (var clobbered in Clobbered(statement))
                    foreach (var other in live)
                        Interfere(clobbered, other);
                foreach (var defined in Definitions(statement)) live.Remove(defined.Variable);
                live.UnionWith(StatementUses(statement));
                if (ManagedEffects.Statement(statement).MayThrow) live.UnionWith(handling);
            }
            if (caught.TryGetValue(i, out var exception))
                foreach (var other in live) Interfere(exception, other);
        }

        // 合并：沿复制按块序贪心，类之间以代表的邻接集判定冲突。
        var parent = new Dictionary<Variable, Variable>();
        Variable Find(Variable v)
        {
            while (parent.TryGetValue(v, out var p) && !p.Equals(v)) v = parent[v] = parent.TryGetValue(p, out var q) ? q : p;
            return v;
        }
        var fixedVariables = addressed.Concat(liveIn[0]).ToHashSet();
        var copies = blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Edges(s).SelectMany(e => e.Copies).Select(c => (c.Target, c.Value))
            .Concat(s is ManagedAssignment a ? [(a.Target, a.Value)] : []));
        var candidates = accumulators ?? copies.Where(c => c.Value is LocalValue).Select(c => (c.Target, (LocalValue)c.Value));
        var merged = false;
        foreach (var (target, source) in candidates)
        {
            if (!TypeRefs.Representations.Equals(target.Type, source.Type) || target.Width != source.Width) continue;
            if (fixedVariables.Contains(target.Variable) || fixedVariables.Contains(source.Variable)) continue;
            var (a, b) = (Find(target.Variable), Find(source.Variable));
            if (a.Equals(b) || neighbors.TryGetValue(a, out var adjacent) && adjacent.Contains(b)) continue;
            parent[b] = a;
            if (neighbors.Remove(b, out var moved))
            {
                var into = neighbors.TryGetValue(a, out var existing) ? existing : neighbors[a] = [];
                foreach (var n in moved)
                {
                    neighbors[n].Remove(b);
                    neighbors[n].Add(a);
                    into.Add(n);
                }
            }
            merged = true;
        }
        if (!merged && folded.Count == 0) return body;

        LocalValue Rename(LocalValue local) => Find(local.Variable) is var root && !root.Equals(local.Variable) ? info[root] : local;
        ManagedValue Value(ManagedValue value) => value is LocalValue local ? Rename(local) : ManagedValues.Map(value, Value);
        bool Identity(LocalValue target, ManagedValue value) => value is LocalValue source && source.Variable.Equals(target.Variable);
        ManagedEdge Edge(ManagedEdge edge) => edge with
        {
            Copies = edge.Copies.Select(c => new ManagedCopy(Rename(c.Target), Value(c.Value))).Where(c => !Identity(c.Target, c.Value)).ToArray(),
        };
        IEnumerable<ManagedStatement> Statement(ManagedStatement statement, int block, int position)
        {
            if (folded.TryGetValue((block, position), out var storage))
            {
                if (storage is null) yield break;
                statement = ((ManagedAssignment)statement) with { Value = storage };
            }
            var mapped = ManagedValues.MapEdges(ManagedValues.Map(statement, Value), Edge);
            mapped = mapped switch
            {
                ManagedAssignment a => a with { Target = Rename(a.Target) },
                ManagedCall { Result: { } result } c => c with { Result = Rename(result) },
                ManagedVolatileField { Result: { } result } m => m with { Result = Rename(result) },
                ManagedAwait { Result: { } result } w => w with { Result = Rename(result) },
                _ => mapped,
            };
            if (mapped is ManagedAssignment assignment && Identity(assignment.Target, assignment.Value)) yield break;
            yield return mapped;
        }
        return body with
        {
            Blocks = blocks.Select((b, i) => b with { Statements = b.Statements.SelectMany((s, j) => Statement(s, i, j)).ToArray() }).ToArray(),
            Regions = body.Regions.Select(r => r.Exception is { } exception ? r with { Exception = Rename(exception) } : r).ToArray(),
        };
    }

    /// <summary>局部的每条定义都复制同一个按值参数，且每次读取前都已初始化时，以参数本身替代局部。</summary>
    internal static ManagedBody FoldArguments(ManagedBody body)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements);
        var copies = new Dictionary<Variable, ArgumentValue>();
        foreach (var copy in statements.OfType<ManagedAssignment>())
            if (!copy.ExceptionArrival && copy.Value is ArgumentValue { Index: >= 0, Type: not (ByRefRef or PointerRef) } arg
                && arg.Index < body.Method.Method.Parameters.Count
                && TypeRefs.SameInstantiation(arg.Type, body.Method.Concrete(body.Method.Method.Parameters[arg.Index].Type))
                && copy.Target.Width == arg.Width && TypeRefs.SameInstantiation(copy.Target.Type, arg.Type))
                copies.TryAdd(copy.Target.Variable, arg);
        if (copies.Count == 0) return body;

        var mutableArguments = new HashSet<int>();
        void KeepStorage(ManagedValue location)
        {
            foreach (var part in ManagedValues.Walk(location))
                if (part is LocalValue local) copies.Remove(local.Variable);
                else if (part is ArgumentValue arg) mutableArguments.Add(arg.Index);
        }
        foreach (var region in body.Regions)
            if (region.Exception is { } exception) copies.Remove(exception.Variable);
        foreach (var statement in statements)
        {
            if (ManagedValues.Definition(statement) is { } target && copies.TryGetValue(target.Variable, out var arg)
                && (statement is not ManagedAssignment { ExceptionArrival: false, Value: ArgumentValue source }
                    || source.Index != arg.Index || target.Width != arg.Width || source.Width != arg.Width
                    || !TypeRefs.SameInstantiation(source.Type, arg.Type) || !TypeRefs.SameInstantiation(target.Type, arg.Type)))
                copies.Remove(target.Variable);
            foreach (var edge in ManagedValues.Edges(statement))
                foreach (var copy in edge.Copies) copies.Remove(copy.Target.Variable);

            foreach (var storage in ManagedValues.ExposedStorage(statement)) KeepStorage(storage);
            foreach (var value in ManagedValues.InputsAndCopies(statement).SelectMany(ManagedValues.Walk))
                if (value is LocalValue local && copies.TryGetValue(local.Variable, out var original)
                    && (local.Width != original.Width || !TypeRefs.SameInstantiation(local.Type, original.Type))) copies.Remove(local.Variable);
        }
        foreach (var mutable in copies.Where(p => mutableArguments.Contains(p.Value.Index)).Select(p => p.Key).ToArray()) copies.Remove(mutable);
        if (copies.Count == 0) return body;

        var tracked = copies.Keys.ToHashSet();
        IEnumerable<Variable> Under(ManagedValue value) => value is LocalValue local && tracked.Contains(local.Variable) ? [local.Variable] : [];
        foreach (var missing in DefiniteInitialization.Uninitialized(body, tracked, Under)) copies.Remove(missing);
        if (copies.Count == 0) return body;
        ManagedValue Read(ManagedValue value) => value is LocalValue local && copies.TryGetValue(local.Variable, out var arg)
            ? arg : ManagedValues.Map(value, Read);
        return body with { Blocks = body.Blocks.Select(b => b with
        {
            Statements = b.Statements.Where(s => s is not ManagedAssignment a || !copies.ContainsKey(a.Target.Variable))
                .Select(s => ManagedValues.Map(s, Read)).ToArray(),
        }).ToArray() };
    }

    /// <summary>值是这个调用的接收者或实参里某个局部的地址，并且调用不返回地址：地址在调用返回后不再存在。</summary>
    private static bool CallAddressed(ManagedStatement statement, ManagedValue value) =>
        value is AddressValue { Target: LocalValue } && statement is ManagedCall { Result: not { Type: ByRefRef or PointerRef } } call
        && (ReferenceEquals(call.Invocation.Receiver, value) || call.Invocation.Arguments.Any(a => ReferenceEquals(a, value)));

    /// <summary>调用经地址读写的局部。</summary>
    private static IEnumerable<Variable> Clobbered(ManagedStatement statement) =>
        ManagedValues.Of(statement).Where(v => CallAddressed(statement, v)).Select(v => ((LocalValue)((AddressValue)v).Target).Variable);

    private static IEnumerable<LocalValue> Definitions(ManagedStatement statement) =>
        ManagedValues.Definition(statement) is { } result ? [result] : [];

    private static IEnumerable<Variable> Uses(ManagedValue value) =>
        ManagedValues.Walk(value).OfType<LocalValue>().Select(l => l.Variable);

    /// <summary>语句读到的局部（不含赋值目标与边上的复制）。</summary>
    private static IEnumerable<Variable> StatementUses(ManagedStatement statement) =>
        ManagedValues.Inputs(statement).SelectMany(Uses);
}

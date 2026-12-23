using Cpp2CS.Recovery.Effects;

namespace Cpp2CS.Managed.Analysis;

/// <summary>入口取所有可达入边的交集。第一条到达的边给出上界，后续只会删去未必定义的局部。</summary>
internal static class LocalDefinitions
{
    private const int RefinementBudget = 4096;
    private sealed record Input(ulong Address, HashSet<Variable> Defined, LocalConditions Conditions);

    internal static string? Check(ManagedBody body)
    {
        var blocks = body.Blocks.ToDictionary(b => b.Address);
        foreach (var region in body.Regions)
            if (!blocks.ContainsKey(region.HandlerEntry)) return $"控制流一致性 缺少异常入口 0x{region.HandlerEntry:x}";
        // 嵌套的保护区由内到外排列。
        var handlers = body.Regions.OrderBy(r => r.Try.Count).SelectMany(r => r.Try.Select(b => (Block: b, Region: r))).ToLookup(p => p.Block, p => p.Region);
        var problem = Solve(LocalConditions.Unknown);
        if (problem is null) return null;
        // 多入口 try 和状态机的分派可能连续测试同一个局部，先合流会把不同入口的状态串在一起。
        foreach (var start in LocalConditions.For(body))
        {
            problem = Solve(start);
            if (problem is null) break;
        }
        return problem;

        string? Solve(LocalConditions start)
        {
            var inputs = new Dictionary<ulong, List<Input>>();
            var pending = new Queue<Input>();
            var refinements = 0;
            void Enter(ulong target, HashSet<Variable> defined, LocalConditions conditions)
            {
                if (!inputs.TryGetValue(target, out var alternatives)) inputs[target] = alternatives = [];
                foreach (var input in alternatives)
                    if (input.Conditions.Same(conditions))
                    {
                        var count = input.Defined.Count;
                        input.Defined.IntersectWith(defined);
                        if (input.Defined.Count < count) pending.Enqueue(input);
                        return;
                    }
                if (alternatives.Count != 0 && ++refinements > RefinementBudget) return;
                var next = new Input(target, [.. defined], conditions);
                alternatives.Add(next);
                pending.Enqueue(next);
            }

            Enter(body.Blocks[0].Address, [.. body.EntryDefaults], start);
            while (pending.TryDequeue(out var input))
            {
                var defined = new HashSet<Variable>(input.Defined);
                var conditions = input.Conditions;
                if (!blocks.TryGetValue(input.Address, out var block)) return $"控制流一致性 缺少目标块 0x{input.Address:x}";
                foreach (var statement in block.Statements)
                {
                    var values = statement is ManagedAssignment a ? [a.Value] : ManagedValues.Of(statement);
                    foreach (var value in values)
                        if (Missing(value, defined) is { } read) return Problem(read);

                    // 异常离开时还没有得到本语句的结果，catch 入口另有异常对象的定义。
                    if (handlers.Contains(block.Address) && Transfers(statement))
                        foreach (var region in handlers[block.Address])
                        {
                            var exceptional = new HashSet<Variable>(defined);
                            if (region.Exception is { } caught) exceptional.Add(caught.Variable);
                            Enter(region.HandlerEntry, exceptional, conditions);
                            // 不带类型的 catch 接住一切，异常到不了更外层的处理块。
                            if (region is { Kind: ManagedRegionKind.Catch, CatchType: null }) break;
                        }
                    if (Definition(statement) is { } local)
                    {
                        defined.Add(local.Variable);
                        conditions = conditions.Write(local, (statement as ManagedAssignment)?.Value);
                    }
                    var edges = ManagedValues.Edges(statement);
                    for (var i = 0; i < edges.Count; i++)
                    {
                        if (conditions.Along(statement, i) is not { } path) continue;
                        var edge = edges[i];
                        if (edge.Copies.Count == 0) { Enter(edge.Target, defined, path); continue; }
                        // 边赋值并行发生，任何源都不能读本次复制才写出的值。
                        var outgoing = new HashSet<Variable>(defined);
                        foreach (var copy in edge.Copies)
                        {
                            if (Missing(copy.Value, outgoing) is { } source) return Problem(source);
                            path = path.Write(copy.Target, copy.Value);
                        }
                        outgoing.UnionWith(edge.Copies.Select(c => c.Target.Variable));
                        Enter(edge.Target, outgoing, path);
                    }
                    string Problem(Variable variable)
                    {
                        var reason = $"控制流一致性 块 0x{block.Address:x} 在 0x{statement.Address:x} 读取的局部 {variable} 未在全部到达路径上定义";
                        var region = body.Regions.FirstOrDefault(r => r.Handler.Contains(block.Address) && r.ProtectedPrefix.HasValue);
                        return region?.ProtectedPrefix is { } site ? $"{reason}，保护段内的前缀 0x{site:x} 不能移出 try" : reason;
                    }
                }
            }
            return refinements > RefinementBudget ? "控制流一致性 局部条件分析超过预算" : null;
        }
    }

    /// <summary>语句可能抛出。读写自己的字段不会：this 不为空。</summary>
    internal static bool Transfers(ManagedStatement statement) =>
        ManagedEffects.Statement(statement, value => value is FieldValue { Accessor: null, Receiver: ArgumentValue { Index: -1 } } ? new(EffectKind.Read) : null).MayThrow;

    internal static LocalValue? Definition(ManagedStatement statement) => statement switch
    {
        ManagedAssignment a => a.Target,
        ManagedCall c => c.Result,
        ManagedAwait w => w.Result,
        _ => null,
    };

    private static Variable? Missing(ManagedValue value, HashSet<Variable> defined)
    {
        // ldloca 取得 InitLocals 已清零的存储，可传给 out、构造函数或逐字段写入。取址本身不读局部的值。
        if (value is AddressValue { Target: LocalValue cell })
        {
            defined.Add(cell.Variable);
            return null;
        }
        if (value is LocalValue local && !defined.Contains(local.Variable)) return local.Variable;
        foreach (var child in ManagedValues.Children(value))
            if (Missing(child, defined) is { } missing) return missing;
        return null;
    }
}

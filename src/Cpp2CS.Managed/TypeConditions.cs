namespace Cpp2CS.Managed;

/// <summary>随类型实参在编译期确定的条件：RuntimeHelpers.IsReferenceOrContainsReferences&lt;T&gt;()。</summary>
internal static class TypeConditions
{
    private const string Owner = "System.Runtime.CompilerServices.RuntimeHelpers";

    public static bool IsPredicate(MethodDef method) => method is { Name: "IsReferenceOrContainsReferences", IsStatic: true, Parameters.Count: 0, GenericParameters.Count: 1, Owner.FullName: Owner };

    public static MethodDef? Predicate(ManagedTypes types) => types.CorlibDefinition(Owner)?.Methods.SingleOrDefault(IsPredicate);

    /// <summary>条件的值；类型形参按绑定的原生布局判断，看不出时为 null。</summary>
    public static bool? Evaluate(TypeRef type, ManagedTypes types) => type switch
    {
        GenericParameterRef { NativeShared: true } => null,
        GenericParameterRef { IsReference: true } => true,
        GenericParameterRef { Binding.Layout: { } layout } => Evaluate(layout, types),
        GenericParameterRef => null,
        _ when ManagedTypes.IsReferenceType(type) => true,
        DefinitionRef structure when types.Kind(type) == TypeKind.Struct => types.Layouts.Of(structure)?.HasReferences,
        _ => types.Kind(type) is null ? null : false,
    };

    /// <summary>
    /// 按条件合成的定义体：T 是引用或含引用时执行 shared，否则执行 plain。两份原样保留，不挪动、不合并任何语句，
    /// 因此代入实参后（<see cref="Specialize"/>）得到的正是其中一份。
    /// </summary>
    public static ManagedBody? Merge(ManagedBody shared, ManagedBody plain, TypeRef parameter, ManagedTypes types)
    {
        if (Predicate(types) is not { } predicate || !ManagedAccess.Method(types, shared.Method.Method.Owner, new(predicate, [], [parameter]), null) || shared.Regions.Count + plain.Regions.Count > 0) return null;
        var taken = shared.Blocks.Select(b => b.Address).ToHashSet();
        ulong Fresh(ulong address)
        {
            for (var tag = 1UL << 59; ; tag >>= 1)
                if (taken.Add(address)) return address;
                else address |= tag;
        }
        var labels = plain.Blocks.ToDictionary(b => b.Address, b => Fresh(b.Address));
        var entry = Fresh(shared.Blocks[0].Address);
        var shift = Variables(shared).Select(v => v.Storage.Index + 1).DefaultIfEmpty(0).Max();
        var names = Variables(plain).Distinct().ToDictionary(v => v, v => v with { Storage = v.Storage with { Index = v.Storage.Index + shift } });
        LocalValue Local(LocalValue local) => local with { Variable = names[local.Variable] };
        ManagedValue Value(ManagedValue value) => value is LocalValue local ? Local(local) : ManagedValues.Map(value, Value);
        ManagedStatement Statement(ManagedStatement statement)
        {
            var mapped = ManagedValues.MapEdges(ManagedValues.Map(statement, Value),
                e => new(labels[e.Target], e.Copies.Select(c => c with { Target = Local(c.Target) }).ToArray()));
            return mapped switch
            {
                ManagedAssignment a => a with { Target = Local(a.Target) },
                ManagedCall { Result: { } result } c => c with { Result = Local(result) },
                _ => mapped,
            };
        }
        var condition = new StaticCallValue(new(predicate, [], [parameter]), types.Boolean, types.ValueWidth(types.Boolean), Inlined: false);
        ManagedBlock[] blocks = [new(entry, [new ManagedBranch(entry, condition, new(shared.Blocks[0].Address, []), new(labels[plain.Blocks[0].Address], []))]),
            .. shared.Blocks, .. plain.Blocks.Select(b => new ManagedBlock(labels[b.Address], b.Statements.Select(Statement).ToArray()))];
        return shared with { Blocks = blocks, EntryDefaults = [.. shared.EntryDefaults, .. plain.EntryDefaults.Select(v => names.GetValueOrDefault(v, v))] };
    }

    /// <summary>入口就按类型条件分成两份的方法体，条件已能确定时只留下执行的那一份；其余方法体原样返回。</summary>
    public static ManagedBody Specialize(ManagedBody body, ManagedTypes types)
    {
        if (body.Regions.Count > 0 || body.Blocks[0].Statements is not [ManagedBranch { Condition: StaticCallValue { Method: { MethodArguments: [var argument] } predicate }, Taken: { Copies.Count: 0 } yes, Fallthrough: { Copies.Count: 0 } no }]
            || !IsPredicate(predicate.Method) || Evaluate(argument, types) is not { } holds) return body;
        var blocks = body.Blocks.ToDictionary(b => b.Address);
        var reached = new HashSet<ulong>();
        var pending = new Stack<ulong>([(holds ? yes : no).Target]);
        while (pending.TryPop(out var address))
            if (reached.Add(address))
                foreach (var edge in blocks[address].Statements.SelectMany(ManagedValues.Edges)) pending.Push(edge.Target);
        return body with { Blocks = body.Blocks.Where(b => reached.Contains(b.Address)).ToArray() };
    }

    private static IEnumerable<Variable> Variables(ManagedBody body)
    {
        foreach (var statement in body.Blocks.SelectMany(b => b.Statements))
        {
            var values = ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).Concat(ManagedValues.Edges(statement).SelectMany(e => e.Copies).Select(c => c.Target));
            if (statement is ManagedCall { Result: { } result }) values = values.Append(result);
            foreach (var local in values.SelectMany(ManagedValues.Walk).OfType<LocalValue>()) yield return local.Variable;
        }
    }
}

namespace Cpp2CS.Managed;

/// <summary>源码里随类型实参在编译期确定的条件。</summary>
internal enum TypeConditionKind
{
    /// <summary>RuntimeHelpers.IsReferenceOrContainsReferences&lt;T&gt;()。</summary>
    ContainsReferences,
    /// <summary>default(T) == null：T 是引用类型或 Nullable。</summary>
    NullDefault,
}

/// <summary>随类型实参在编译期确定的条件（<see cref="TypeConditionKind"/>）：求值、按条件合成定义体、代入实参后只留执行的一份。</summary>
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
    /// 定义按 method 的实参代入得到的方法体。它须完整表示写出的代码，否则为 null：对类型形参的类型测试与转换写出时带一次拆箱，
    /// 代入值类型后拆箱会抛出或把零值当成不匹配，方法体里看不到。
    /// </summary>
    public static ManagedBody? Instance(ManagedBody definition, MethodRef method, ManagedTypes types)
    {
        var body = Specialize(ManagedTypeMap.Instantiate(definition, method, types), types);
        var values = body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)).Concat(s is ManagedStore store ? [store.Target] : Array.Empty<ManagedValue>()));
        return values.SelectMany(ManagedValues.Walk).Any(v => v is IsInstValue { BoxedType: null, Target: var tested } && !ManagedTypes.IsReferenceType(tested)
            || v is CheckedCastValue { Target: var cast } && !ManagedTypes.IsReferenceType(cast)) ? null : body;
    }

    public static bool? Evaluate(TypeConditionKind kind, TypeRef type, ManagedTypes types) => kind == TypeConditionKind.ContainsReferences ? Evaluate(type, types) : NullDefault(type, types);

    /// <summary>default(T) 装箱后是不是空引用。</summary>
    private static bool? NullDefault(TypeRef type, ManagedTypes types) => type switch
    {
        GenericParameterRef { NativeShared: true } => null,
        GenericParameterRef { IsReference: true } => true,
        GenericParameterRef { Binding.Layout: { } layout } => NullDefault(layout, types),
        GenericParameterRef => null,
        _ when ManagedTypes.IsReferenceType(type) => true,
        _ => types.Kind(type) is null ? null : type is DefinitionRef && !ManagedTypes.BoxesToObject(type),
    };

    /// <summary>条件写成的值；定义不能写它时为 null。</summary>
    private static ManagedValue? Condition(TypeConditionKind kind, MethodDef method, TypeRef parameter, ManagedTypes types)
    {
        if (kind == TypeConditionKind.NullDefault) return new ComparisonValue(Cond.Eq, new ComposedValue(parameter, []), new ConstantValue(0, types.Object, 64), types.Boolean);
        return Predicate(types) is { } predicate && ManagedAccess.Method(types, method.Owner, new(predicate, [], [parameter]), null)
            ? new StaticCallValue(new(predicate, [], [parameter]), types.Boolean, types.ValueWidth(types.Boolean), Inlined: false) : null;
    }

    /// <summary>入口分支的条件确定时的值；不是类型条件，或实参还不确定时为 null。</summary>
    private static bool? Holds(ManagedValue condition, ManagedTypes types) => condition switch
    {
        StaticCallValue { Method: { MethodArguments: [var argument] } predicate } when IsPredicate(predicate.Method) => Evaluate(argument, types),
        ComparisonValue { Condition: Cond.Eq, Left: BoxValue { Operand: ComposedValue { Leaves.Count: 0, StructType: var boxed } }, Right: ConstantValue { Bits: 0 } } => NullDefault(boxed, types),
        ComparisonValue { Condition: Cond.Eq, Left: ComposedValue { Leaves.Count: 0, StructType: var held }, Right: ConstantValue { Bits: 0 } } => NullDefault(held, types),
        _ => null,
    };

    /// <summary>
    /// 按条件合成的定义体：条件成立（默认是 T 为引用或含引用）时执行 shared，否则执行 plain。两份原样保留，不挪动、不合并任何语句，
    /// 因此代入实参后（<see cref="Specialize"/>）得到的正是其中一份。
    /// </summary>
    public static ManagedBody? Merge(ManagedBody shared, ManagedBody plain, TypeRef parameter, ManagedTypes types, TypeConditionKind kind = TypeConditionKind.ContainsReferences)
    {
        if (shared.Regions.Count + plain.Regions.Count > 0 || Condition(kind, shared.Method.Method, parameter, types) is not { } condition) return null;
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
        ManagedBlock[] blocks = [new(entry, [new ManagedBranch(entry, condition, new(shared.Blocks[0].Address, []), new(labels[plain.Blocks[0].Address], []))]),
            .. shared.Blocks, .. plain.Blocks.Select(b => new ManagedBlock(labels[b.Address], b.Statements.Select(Statement).ToArray()))];
        return shared with { Blocks = blocks, EntryDefaults = [.. shared.EntryDefaults, .. plain.EntryDefaults.Select(v => names.GetValueOrDefault(v, v))] };
    }

    /// <summary>入口就按类型条件分成两份的方法体，条件已能确定时只留下执行的那一份；其余方法体原样返回。</summary>
    public static ManagedBody Specialize(ManagedBody body, ManagedTypes types)
    {
        if (body.Regions.Count > 0 || body.Blocks[0].Statements is not [ManagedBranch { Condition: var condition, Taken: { Copies.Count: 0 } yes, Fallthrough: { Copies.Count: 0 } no }]
            || Holds(condition, types) is not { } holds) return body;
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

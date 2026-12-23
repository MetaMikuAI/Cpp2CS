using Cpp2CS.Ir;

namespace Cpp2CS.Recovery.Inlining;

/// <summary>
/// 折回的调用给出的引用，静态类型是方法声明的返回类型；原生代码内联了这个方法，承接它的局部却是分配处的类型。协程和迭代器的启动方法新建私有的状态机、
/// 声明返回 IEnumerator，承接的局部因此比返回类型更具体，直接赋值不合法。局部的每个使用处都接受返回类型时，把局部改成返回类型；
/// 有使用处要求更具体的类型时，原代码要写一次类型转换，原生代码里却没有，所以原来不是这次调用。
/// </summary>
internal static class ReturnedLocals
{
    /// <summary>改写后的方法体；没有要改的局部时原样返回，有使用处不接受返回类型时为 null。</summary>
    public static ManagedBody? Widen(ManagedBody body, MethodRef method, ManagedTypes types)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var results = statements.OfType<ManagedCall>().Where(c => c is { Inlined: true, Result: not null } && c.Invocation.Method.Equals(method))
            // 折回时合流块的语句可以抄进前驱，同一个结果局部因此出现不止一次，类型相同。
            .GroupBy(c => c.Result!.Variable).ToDictionary(g => g.Key, g => g.First().Result!.Type);
        var widened = new Dictionary<Variable, TypeRef>();
        var pending = new Stack<Variable>();
        foreach (var (target, value) in statements.SelectMany(Copies))
            if (value is LocalValue source && results.TryGetValue(source.Variable, out var returned) && Narrower(target.Type, returned, types) && widened.TryAdd(target.Variable, returned))
                pending.Push(target.Variable);
        if (pending.Count == 0) return body;
        while (pending.TryPop(out var variable))
            if (body.Regions.Any(r => r.Exception?.Variable.Equals(variable) == true) || !statements.All(s => Accepts(s, variable))) return null;
        LocalValue Typed(LocalValue local) => widened.TryGetValue(local.Variable, out var type) ? local with { Type = type } : local;
        ManagedValue Value(ManagedValue value) => value is LocalValue local ? Typed(local) : ManagedValues.Map(value, Value);
        return body with
        {
            Blocks = body.Blocks.Select(b => b with
            {
                Statements = b.Statements.Select(s => ManagedValues.MapEdges(ManagedValues.Map(s, Value), e => e with { Copies = e.Copies.Select(c => c with { Target = Typed(c.Target) }).ToArray() }) switch
                {
                    ManagedAssignment a => a with { Target = Typed(a.Target) },
                    ManagedCall { Result: { } result } call => call with { Result = Typed(result) },
                    var other => other,
                }).ToArray(),
            }).ToArray(),
        };

        // 语句里对 variable 的赋值与使用都接受它的新类型。直接赋给另一个更具体的局部时，那个局部也要改。
        bool Accepts(ManagedStatement statement, Variable variable)
        {
            var type = widened[variable];
            foreach (var (target, value) in Copies(statement))
            {
                if (target.Variable.Equals(variable) && !types.IsAssignable(TypeOf(value), type)) return false;
                if (value is LocalValue local && local.Variable.Equals(variable))
                {
                    var place = TypeOf(target);
                    if (types.IsAssignable(type, place)) continue;
                    if (!Narrower(place, type, types) || !widened.TryAdd(target.Variable, type)) return false;
                    pending.Push(target.Variable);
                }
                else if (!Uses(value, null)) return false;
            }
            return statement switch
            {
                ManagedAssignment => true,
                ManagedStore store => Uses(store.Target, null) && Uses(store.Value, store.Target.Type),
                ManagedCall call => (call.Result?.Variable.Equals(variable) != true || types.IsAssignable(call.Result.Type, type))
                    && Invocation(call.Invocation.Method, call.Invocation.Constraint is null ? call.Invocation.Receiver : null, call.Invocation.Arguments)
                    && (call.Invocation is not { Constraint: not null, Receiver: { } constrained } || !Mentions(constrained)),
                ManagedReturn { Value: { } returned } => Uses(returned, body.Method.Concrete(body.Method.Method.ReturnType)),
                ManagedBranch branch => Uses(branch.Condition, null),
                ManagedSwitch choice => Uses(choice.Index, null),
                ManagedCheck check => Uses(check.Condition, null),
                _ => !ManagedValues.Of(statement).Any(Mentions),
            };

            bool Mentions(ManagedValue value) => ManagedValues.Walk(value).Any(v => v is LocalValue local && local.Variable.Equals(variable));

            bool Invocation(MethodRef callee, ManagedValue? receiver, IReadOnlyList<ManagedValue> arguments) =>
                (receiver is null || Uses(receiver, callee.DeclaringType))
                && arguments.Select((a, i) => Uses(a, callee.Concrete(callee.Method.Parameters[i].Type))).All(accepted => accepted);

            // place 是承接处要求的类型，为空时不限（与空比较、类型测试）。没有列出的写法用到它时不判断。
            bool Uses(ManagedValue value, TypeRef? place) => value switch
            {
                LocalValue local => !local.Variable.Equals(variable) || place is null || types.IsAssignable(type, place),
                _ when !Mentions(value) => true,
                ComparisonValue comparison => Uses(comparison.Left, null) && Uses(comparison.Right, null),
                IsInstValue test => Uses(test.Operand, null),
                CheckedCastValue cast => Uses(cast.Operand, null),
                BooleanValue or NegatedValue => ManagedValues.Children(value).All(c => Uses(c, null)),
                ChoiceValue choice => Uses(choice.Condition, null) && Uses(choice.True, choice.Type) && Uses(choice.False, choice.Type),
                FieldValue field => Uses(field.Receiver, field.Field.DeclaringType),
                NewObjectValue created => Invocation(created.Constructor, null, created.Arguments),
                _ => false,
            };
        }

        TypeRef TypeOf(ManagedValue value) => value is LocalValue local ? widened.GetValueOrDefault(local.Variable, local.Type) : value.Type;
    }

    /// <summary>方法体返回它自己新建的对象。结构体值不算：同一个值有几种等价的取法（如几个 AsSpan 重载），取哪一个都一样。</summary>
    public static bool Creates(ManagedBody body)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        static bool New(ManagedValue? value) => value is NewObjectValue created && ManagedTypes.IsReferenceType(created.Type);
        var made = statements.OfType<ManagedAssignment>().Where(a => New(a.Value)).Select(a => a.Target.Variable).ToHashSet();
        return statements.OfType<ManagedReturn>().Any(r => New(r.Value) || r.Value is LocalValue local && made.Contains(local.Variable));
    }

    /// <summary>type 比 than 更具体：能当作 than 使用，反过来不能。</summary>
    private static bool Narrower(TypeRef type, TypeRef than, ManagedTypes types) =>
        ManagedTypes.IsReferenceType(type) && ManagedTypes.IsReferenceType(than) && types.IsAssignable(type, than) && !types.IsAssignable(than, type);

    /// <summary>语句对局部的赋值，含边上的复制；调用的结果除外。</summary>
    private static IEnumerable<(LocalValue Target, ManagedValue Value)> Copies(ManagedStatement statement) =>
        ManagedValues.Edges(statement).SelectMany(e => e.Copies).Select(c => (c.Target, c.Value))
            .Concat(statement is ManagedAssignment assignment ? [(assignment.Target, assignment.Value)] : []);
}

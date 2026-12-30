using System.Collections.Concurrent;
using Cpp2CS.Facts;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;

namespace Cpp2CS.Pipeline;

/// <summary>
/// 泛型定义只写一份方法体，取自一个原生实例；别的实例的原生代码里，按类型实参分开的写法已经折叠成另一支，写出的定义就少了那一支。
/// 这里拿定义按别的实例的实参代入，与那个实例自己的恢复体比：写出相同的指令，或内联证明的引擎证得整体相符。
/// 证不出时用两份见证合成带类型条件的定义体，合成之后要对条件另一边登记的每个实例成立，做不到就保持单见证。证不出不等于不符，对不对由对照器按实例判。
/// </summary>
/// <param name="instances">定义登记的全部实例；平时只看其中的代表，合成时条件另一边的都看。</param>
/// <param name="recover">恢复一个实例，整理成写出用的源码形态；open 为真时仍以类型形参表示。没有完整方法体时为 null。</param>
/// <param name="agrees">引擎证得实例的两份方法体整体相符；没有时只比写出的指令。</param>
internal sealed class ConditionalDefinitions(ManagedTypes types, Func<MethodDef, IReadOnlyList<NativeMethodEntry>> instances, Func<NativeMethodEntry, bool, ManagedBody?> recover,
    Func<NativeMethodEntry, ManagedBody, ManagedBody, bool>? agrees = null)
{
    /// <summary>每个定义最多看几个实例；每一类实参先各取一个，类别比上限多时有的类别看不到。</summary>
    private const int MaxInstances = 6;

    private readonly Dictionary<MethodDef, NativeMethodEntry[]> representatives = [];
    private readonly ConcurrentDictionary<(ManagedBody Definition, NativeMethodEntry Entry), bool> proved = [];
    private readonly HashSet<MethodDef> attempted = [];
    /// <summary>核对结果，按写出的方法体：same、unproved，或合成之后才相符的 merged。</summary>
    public Dictionary<ManagedBody, (NativeMethodEntry Entry, string Result)[]> Results { get; } = new(ReferenceEqualityComparer.Instance);

    /// <summary>每个线程一个恢复器；实例的方法体只恢复一次。</summary>
    public static ConditionalDefinitions For(MethodDecompiler recovery, Func<MethodDecompiler> create, MethodGuard? guard)
    {
        var workers = new ThreadLocal<MethodDecompiler>(create);
        var bodies = new ConcurrentDictionary<(NativeMethodEntry, bool), ManagedBody?>();
        return new(recovery.Types, recovery.Instances, (entry, open) => bodies.GetOrAdd((entry, open), _ =>
        {
            var worker = workers.Value!;
            MethodRecoveryResult Recover(MethodDecompiler w) => open ? new RecoveryTarget(entry.Instance, entry.Address).Recover(w) : w.SourceForm(w.Recover(entry.Instance, entry.Address));
            var body = Usable(guard is null ? Recover(worker) : guard.Run(entry.Instance, entry.Address, ref worker, Recover), open);
            workers.Value = worker;
            return body;
        }), (entry, left, right) => workers.Value!.Agrees(entry, left, right));
    }

    /// <summary>
    /// 一次恢复里能用的方法体。以类型形参表示的那一份要写进定义：里面有折叠候选分不开的调用时不用它，
    /// 分级按取得定义的那次恢复封顶，看不到另一份里的调用是按次序选的。
    /// </summary>
    internal static ManagedBody? Usable(MethodRecoveryResult result, bool open) => open && result.HasAmbiguousFoldedCall ? null : result.Body;

    /// <summary>逐个核对写出的泛型定义，能合成的换上；换过时为真。引擎的比较并行做，每个线程用自己的恢复器。</summary>
    public bool Run(MethodRecoveryResult[] results, BodyEmitter emitter, IReadOnlyDictionary<ManagedBody, EmissionProblem> problems, Dictionary<MethodDef, MethodRecoveryResult> recovered, int jobs)
    {
        var fresh = results.Where(r => r.Body is not null && !problems.ContainsKey(r.Body) && !Results.ContainsKey(r.Body) && Arguments(r.Method).Length > 0 && Others(r.Method.Method, r.Entry).Length > 0).ToArray();
        Parallel.ForEach(Partitioner.Create(fresh.SelectMany(r => Others(r.Method.Method, r.Entry).Select(e => (r.Body, Entry: e))), EnumerablePartitionerOptions.NoBuffering), new ParallelOptions { MaxDegreeOfParallelism = jobs },
            p => proved[(p.Body!, p.Entry)] = recover(p.Entry, false) is { } own && agrees?.Invoke(p.Entry, ElementSizes.Folded(own, types), Specialized(p.Body!, p.Entry)) == true);
        foreach (var result in fresh)
        {
            var (method, others) = (result.Method.Method, Others(result.Method.Method, result.Entry));
            var merged = Of(result.Body!, emitter);
            if (merged is not null) recovered[method] = result with { Body = merged };
            // 结果说的是写出的那一份：换过写法之后，原来相符的也要重新算。
            Results[merged ?? result.Body!] = others.Select(e => (e, !Holds(merged ?? result.Body!, e, emitter) ? "unproved" : merged is null || Holds(result.Body!, e, emitter) ? "same" : "merged")).ToArray();
        }
        return fresh.Any(r => recovered.TryGetValue(r.Method.Method, out var now) && !ReferenceEquals(now.Body, r.Body));
    }

    /// <summary>按条件合成的定义体。每个定义只试一次。</summary>
    public ManagedBody? Of(ManagedBody definition, BodyEmitter emitter)
    {
        var method = definition.Method.Method;
        var (parameters, witness) = (Arguments(MethodRef.Open(method)), Arguments(definition.Method));
        if (parameters.Length == 0 || !attempted.Add(method)) return null;
        var seen = Others(method, 0);
        var original = definition;
        if (ConstrainedReceivers.InPlace(definition) is var placed && !ReferenceEquals(placed, definition) && Confirmed(placed, definition, seen) && emitter.Check([placed], EmissionPolicy.Recovered).Count == 0) definition = placed;
        if (NullReturns(definition) is { } returned && seen.All(e => Holds(returned, e, emitter) || !Holds(definition, e, emitter)) && seen.Any(e => Holds(returned, e, emitter) && !Holds(definition, e, emitter)) && emitter.Check([returned], EmissionPolicy.Recovered).Count == 0) definition = returned;
        // 合成会改变条件另一边每个实例走哪一支，没看过的也一样：有候选时再看它们，原来对的不能换错。
        var rest = new Lazy<NativeMethodEntry[]>(() => instances(method).Where(e => seen.All(s => s.Address != e.Address)).DistinctBy(e => e.Address).ToArray());
        if (Sized(definition, seen, rest, emitter) is { } sized) definition = sized;
        var wrong = seen.Where(e => !Holds(definition, e, emitter)).ToArray();
        var candidates = new List<(int Parameter, int Proved, ManagedBody Body)>();
        for (var i = 0; i < parameters.Length; i++)
            foreach (var kind in Enum.GetValues<TypeConditionKind>())
            {
                bool? At(NativeMethodEntry e) => TypeConditions.Evaluate(kind, Arguments(e.Instance)[i], types);
                if (TypeConditions.Evaluate(kind, witness[i], types) is not { } holds) continue;
                // 条件的另一边取一个没有证出的实例，别的形参尽量是引用，两份见证才只差这一个条件。
                var other = i;
                if (wrong.Where(e => At(e) == !holds).OrderByDescending(e => Arguments(e.Instance).Where((_, k) => k != other).All(ManagedTypes.IsReferenceType)).FirstOrDefault() is not { } entry
                    || recover(entry, true) is not { } plain || !Fits(plain) && !Fits(plain = ManagedTypeMap.Generalize(plain, Arguments(entry.Instance)[i], parameters[i]))
                    || (holds ? TypeConditions.Merge(definition, plain, parameters[i], types, kind) : TypeConditions.Merge(plain, definition, parameters[i], types, kind)) is not { } merged
                    || emitter.Check([merged], EmissionPolicy.Recovered).Count > 0) continue;
                // 条件与取得定义的实例一样时，代入后执行的还是原来的定义。
                if (seen.Concat(rest.Value).All(e => At(e) == holds || Holds(merged, e, emitter))) candidates.Add((i, wrong.Count(e => At(e) == !holds) + rest.Value.Count(e => At(e) == !holds && !Holds(definition, e, emitter)), merged));
            }
        // 取说明得了最多实例的条件；换一个形参也一样说得通时，不知道源码判断的是哪一个。两种条件一样时没有实例能分开，按“含引用”写。
        var best = candidates.GroupBy(c => c.Proved).MaxBy(g => g.Key)?.ToArray() ?? [];
        return best.DistinctBy(c => c.Parameter).Count() == 1 ? best[0].Body : ReferenceEquals(definition, original) ? null : definition;
    }

    /// <summary>
    /// 把见证里 sizeof(T) 折成的常量写回来（<see cref="ElementSizes"/>）。取大小不同的两份见证，写成之后对登记的每个实例都要成立。
    /// 取得定义的那个实例大小是 1 时，乘法已经化掉，看不出哪里乘过：那时以另一个实例的一份为准。
    /// </summary>
    private ManagedBody? Sized(ManagedBody definition, NativeMethodEntry[] seen, Lazy<NativeMethodEntry[]> rest, BodyEmitter emitter)
    {
        var parameters = Arguments(MethodRef.Open(definition.Method.Method));
        if (seen.All(e => Holds(definition, e, emitter))) return null;
        (ManagedBody Body, TypeRef[] Arguments)[] witnesses = [(definition, Arguments(definition.Method)),
            .. seen.Select(e => (Body: recover(e, true), Arguments: Arguments(e.Instance))).Where(w => w.Body is { Regions.Count: 0 } body && Fits(body)).Select(w => (w.Body!, w.Arguments))];
        foreach (var (first, from) in witnesses)
            foreach (var (second, to) in witnesses)
                for (var i = 0; i < parameters.Length; i++)
                    if (ElementSizes.Bytes(from[i], types) is { } here && ElementSizes.Bytes(to[i], types) is { } there && here != there
                        && ElementSizes.Unify(first, second, (here, there), parameters[i], types, (a, b) => emitter.SameCode(a, b)) is { } sized
                        && emitter.Check([sized], EmissionPolicy.Recovered).Count == 0 && seen.Concat(rest.Value).All(e => Holds(sized, e, emitter))) return sized;
        return null;
    }

    /// <summary>T 的局部有一路是空、只作为引用返回时，那一路写成 return null，不是装箱的 default(T)；没有这样的局部时为 null。</summary>
    private ManagedBody? NullReturns(ManagedBody body)
    {
        if (body.Method.Method.ReturnType is GenericParameterRef || !ManagedTypes.IsReferenceType(body.Method.Method.ReturnType)) return null;
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var others = statements.Where(s => s is not ManagedReturn { Value: LocalValue }).SelectMany(Program.Uses).Concat(statements.OfType<ManagedCall>().SelectMany(Program.Definitions)).ToHashSet();
        var held = statements.SelectMany(ManagedValues.Edges).SelectMany(e => e.Copies).Where(c => c.Target.Type is GenericParameterRef && c.Value is ConstantValue { Bits: 0 } && !others.Contains(c.Target.Variable)).Select(c => c.Target.Variable).ToHashSet();
        if (held.Count == 0) return null;
        LocalValue Local(LocalValue l) => held.Contains(l.Variable) ? l with { Type = types.Object, Width = 64 } : l;
        ManagedValue Put(LocalValue target, ManagedValue value) => !held.Contains(target.Variable) ? value : value is ConstantValue { Bits: 0 } ? new ConstantValue(0, types.Object, 64) : new BoxValue(value, value.Type, types.Object);
        return body with
        {
            Blocks = body.Blocks.Select(b => b with
            {
                Statements = b.Statements.Select(s => ManagedValues.MapEdges(s switch { ManagedAssignment a => a with { Target = Local(a.Target), Value = Put(a.Target, a.Value) }, ManagedReturn { Value: LocalValue l } r => r with { Value = Local(l) }, _ => s },
                    e => e with { Copies = e.Copies.Select(c => new ManagedCopy(Local(c.Target), Put(c.Target, c.Value))).ToArray() })).ToArray()
            }).ToArray()
        };
    }

    /// <summary>值类型的实例自己的代码里，这几次调用也都在同样的位置上，没有先复制。同一个方法、同一个字段可以调用几次，次数也要一样：有一次是先复制再调用的，就不能一起换。</summary>
    private bool Confirmed(ManagedBody placed, ManagedBody definition, NativeMethodEntry[] seen)
    {
        static Dictionary<(MethodRef Method, FieldRef?), int> Calls(ManagedBody body) => body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Where(c => c.Invocation.Receiver is AddressValue { Target: FieldValue or ArrayElementValue })
            .GroupBy(c => (c.Invocation.Method, ((c.Invocation.Receiver as AddressValue)!.Target as FieldValue)?.Field)).ToDictionary(g => g.Key, g => g.Count());
        var checks = seen.Select(e => (Before: Calls(Specialized(definition, e)), After: Calls(Specialized(placed, e)), Own: recover(e, false)))
            .Select(c => (Added: c.After.Where(a => a.Value != c.Before.GetValueOrDefault(a.Key)).ToArray(), c.Own)).Where(c => c.Added.Length > 0 && c.Added.All(a => a.Key.Method.Method.Owner.IsValueType) && c.Own is not null).ToArray();
        return checks.Length > 0 && checks.All(c => Calls(c.Own!) is var own && c.Added.All(a => own.GetValueOrDefault(a.Key) == a.Value));
    }

    /// <summary>
    /// 取自值类型实例的一份里，T 的值没有当成见证的具体类型用，具体类型的值也没有当成 T 用。那样写不合法：T 在 CIL 里是单独的类型，
    /// 赋给具体类型的位置、参加运算都过不了 ILVerify，而写出检查把 T 当成任意类型，看不出来。
    /// 说明这一处的类型本来就是 T，或源码按具体类型分开写、中间有过转换。
    /// </summary>
    private static bool Fits(ManagedBody body)
    {
        static bool Open(TypeRef type) => type is GenericParameterRef { IsReference: false };
        static bool Clashes(TypeRef from, TypeRef to) => Open(from) != Open(to) && !ManagedTypes.IsReferenceType(from) && !ManagedTypes.IsReferenceType(to);
        // 零写进 T 的位置是 default(T)。
        static bool Mixed(ManagedValue value, TypeRef to) => Clashes(value.Type, to) && !(Open(to) && value is ConstantValue { Bits: 0 });
        static bool Passed(MethodRef callee, IReadOnlyList<ManagedValue> arguments) => arguments.Where((a, i) => i < callee.Method.Parameters.Count && Mixed(a, callee.Concrete(callee.Method.Parameters[i].Type))).Any();
        static bool Wrong(ManagedValue value) => value switch
        {
            BinaryValue v => Open(v.Left.Type) || Open(v.Right.Type),
            UnaryValue v => Open(v.Operand.Type),
            ConversionValue v => Open(v.Operand.Type) != Open(v.Type),
            // T 与 T、T 与零按值判等是合法的 CIL，大小与浮点的比较不是。
            ComparisonValue { Condition: not (Cpp2CS.Ir.Cond.Eq or Cpp2CS.Ir.Cond.Ne) } v => Open(v.Left.Type) || Open(v.Right.Type),
            ChoiceValue v => Mixed(v.True, v.Type) || Mixed(v.False, v.Type),
            NewObjectValue v => Passed(v.Constructor, v.Arguments),
            NewArrayValue v => Open(v.Length.Type),
            ArrayElementValue v => Open(v.Index.Type),
            FieldValue v => Open(v.Receiver.Type) || v.Receiver.Type is ByRefRef { Element: var element } && Open(element),
            _ => false,
        };
        return !body.Blocks.SelectMany(b => b.Statements).Any(s => (s switch
        {
            ManagedAssignment a => Mixed(a.Value, a.Target.Type),
            ManagedStore a => Mixed(a.Value, a.Target.Type),
            ManagedCall c => Passed(c.Invocation.Method, c.Invocation.Arguments) || c.Result is { } result && Clashes(c.Invocation.Method.Concrete(c.Invocation.Method.Method.ReturnType), result.Type),
            ManagedReturn { Value: { } returned } => Mixed(returned, body.Method.Concrete(body.Method.Method.ReturnType)),
            ManagedSwitch w => Open(w.Index.Type),
            _ => false,
        }) || ManagedValues.Edges(s).SelectMany(e => e.Copies).Any(c => Mixed(c.Value, c.Target.Type))
            || ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)).SelectMany(ManagedValues.Walk).Any(Wrong));
    }

    private bool Holds(ManagedBody definition, NativeMethodEntry entry, BodyEmitter emitter)
    {
        if (recover(entry, false) is not { } own) return false;
        if (!proved.TryGetValue((definition, entry), out var known)) proved[(definition, entry)] = known = agrees?.Invoke(entry, ElementSizes.Folded(own, types), Specialized(definition, entry)) == true;
        try { return known || emitter.SameCode(ElementSizes.Folded(InlinePublication.Direct(own), types), Specialized(definition, entry)); }
        // 代入后写不出来：没有证出。
        catch (NotSupportedException) { return false; }
    }

    /// <summary>代入实例的实参；转换成 object 不会失败，不留着。</summary>
    private ManagedBody Specialized(ManagedBody definition, NativeMethodEntry entry)
    {
        ManagedValue Value(ManagedValue value) => ManagedValues.Map(value, Value) is var mapped && mapped is UnboxValue { Target: var target } cast && target.Equals(types.Object) ? cast.Operand : mapped;
        return ElementSizes.Folded(InlinePublication.Direct(ManagedValues.Map(TypeConditions.Specialize(ManagedTypeMap.Instantiate(definition, entry.Instance, types), types), Value)), types);
    }

    private NativeMethodEntry[] Others(MethodDef method, ulong entry)
    {
        if (!representatives.TryGetValue(method, out var known)) representatives[method] = known = InstanceKinds.Representatives(instances(method).Where(e => e.Address != entry), types, MaxInstances);
        return known;
    }

    private static TypeRef[] Arguments(MethodRef method) => [.. method.TypeArguments, .. method.MethodArguments];
}

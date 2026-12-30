using System.Reflection;

namespace Cpp2CS.Recovery.Inlining;

/// <summary>
/// 内联逆的共同依据：字段权限、候选方法的来源与调用的合法性。访问器与多语句模板使用同一组候选和同一套合法性，
/// 各自只按自身形态筛选和证明；下降只查询可访问性，不做内联证明。
/// referenced 是归一之后仍被引用的方法实例，witnessed 是原生代码引用过、归一之后不一定还在的泛型实例。
/// </summary>
internal sealed class InlineEvidence(ManagedTypes types, MethodRef caller, Func<MethodRef, MethodRecoveryResult?> summaries,
    IReadOnlyList<MethodRef>? referenced = null, MemberReferrers? referrers = null, IReadOnlyList<MethodRef>? witnessed = null)
{
    private readonly Dictionary<DefinitionRef, MethodRef[]> parameterReaders = [];

    /// <summary>
    /// 一个方法的依据。反向引用与槽见证的候选只用于最外层的方法（outermost）：恢复模板时再展开它们会绕回正在恢复的方法，
    /// 读到递归截断的结果不能作模板，原来能用的模板反而丢了。
    /// </summary>
    public static InlineEvidence For(ProgramFacts facts, ManagedTypes types, MethodRef method, ulong entry, Func<MethodRef, MethodRecoveryResult?> summaries,
        IReadOnlyList<MethodRef> referenced, bool outermost) =>
        new(types, method, summaries, referenced, outermost ? MemberReferrers.For(facts) : null, outermost ? MemberReferrers.Witnesses(facts, entry).Concat(MemberReferrers.SharedWitnesses(facts, method)).Except(referenced).ToArray() : null)
        {
            // 编译器只内联短的方法。
            Opens = m => outermost && facts.Code.At(m.Method.Address) is { Size: <= 512 }, Brief = m => facts.Code.At(m.Method.Address) is { Size: <= 512 },
        };

    /// <summary>这个方法在有的地方内联、有的地方留作调用：候选和调用方的取舍可能不同，值得为它再看一层。和反向引用一样，恢复模板时不看。</summary>
    public Func<MethodRef, bool> Opens { get; init; } = _ => true;
    /// <summary>方法的原生代码很短。</summary>
    public Func<MethodRef, bool> Brief { get; init; } = _ => true;

    public ManagedTypes Types => types;
    public MethodRef Caller => caller;
    public MemberReferrers? Referrers => referrers;
    public MethodRecoveryResult? Summary(MethodRef method) => summaries(method);
    /// <summary>
    /// 只由元数据槽见证的候选。它们不进 <see cref="Candidates"/> 与 <see cref="CallCandidates(MethodRef, TypeRef?)"/>：
    /// 证明先试其他来源，都不成立时再试这些，原来能证的结果与步数不变。
    /// </summary>
    public IReadOnlyList<MethodRef> Witnessed => witnessed ?? [];

    public bool Accessible(FieldRef field, TypeRef? receiver) => ManagedAccess.Field(types, caller, field, receiver);

    /// <summary>
    /// 调用方以 receiver 调用 method 的 IL 合法，且不引入原生代码中没有的效果；不成立时为原因。
    /// initialized 是原生访问本身已触发初始化的类型（静态字段访问的所在类型）：方法体不含进入静态方法前的隐式类初始化，
    /// 因此不能额外触发其他类型的精确静态构造。
    /// </summary>
    public string? CallFailure(MethodRef method, TypeRef? receiver, TypeRef? initialized, IReadOnlySet<DefinitionRef>? initializedTypes = null)
    {
        var definition = method.Method;
        if (!ManagedAccess.Method(types, caller.Method.Owner, method, definition.IsStatic ? null : receiver))
            return $"{definition.Name} 对调用方不可访问";
        if (definition.IsStatic && !method.DeclaringType.Equals(initialized)
            && !(method.DeclaringType is DefinitionRef owner && initializedTypes?.Contains(owner) == true)
            && ClassInitialization.HasClassConstructor(definition.Owner) && !ClassInitialization.ConstructedAtStartup(definition.Owner))
            return $"{definition.Name} 会额外触发访问器所属类型的静态初始化";
        return null;
    }

    /// <summary>
    /// 值类型的实例方法在调用点触发初始化的类型；不触发时为 null。原生代码内联的若是这个调用，区域开始时应当有这次初始化；
    /// 没有时内联的是别的方法（如嵌套的包装类型直接读字段的那一个），写成这个调用会多出一次。
    /// </summary>
    public DefinitionRef? Initializes(MethodRef method) =>
        method.Method is { IsStatic: false, Owner.IsValueType: true } && ClassInitialization.TriggersOnCall(method, caller, types.Model.MetadataVersion) ? method.DeclaringType as DefinitionRef : null;

    /// <summary>
    /// 在 (block, index) 写成对 method 的调用时，它触发的类初始化原来就在这里：不触发，或到这里已经初始化，或接着的第一个有副作用的操作自己触发。
    /// </summary>
    public bool Settled(MethodRef method, Program program, EntryFacts facts, ulong block, int index)
    {
        if (Initializes(method) is not { } owner) return true;
        var already = facts.At(block, index).Initialized;
        return already.Contains(owner) || program.InitializesFirst(block, index, owner, already, types.Model.MetadataVersion);
    }

    /// <summary>
    /// 访问 field 的候选方法（已代入类型实参），依次来自：字段所在类型及其嵌套类型；接收者到所在类型的基类链上的类型及其嵌套类型
    /// （派生类可公开受保护成员）；同程序集中以所在引用类型为唯一参数的静态方法；调用点引用的方法元数据（保留内联时的泛型实参）。
    /// 构造与类构造不是候选；是否真的访问该字段由各证明以完整方法体判定。
    /// </summary>
    public IEnumerable<MethodRef> Candidates(FieldRef field, TypeRef? receiver)
    {
        var owner = (DefinitionRef)field.DeclaringType;
        var scopes = new List<DefinitionRef> { owner };
        for (TypeRef? current = receiver is ByRefRef byRef ? byRef.Element : receiver; current is DefinitionRef type && !type.Equals(owner);
            current = type.Definition.BaseType?.Substitute(type.Arguments, []))
            scopes.Add(type);
        var seen = new HashSet<MethodRef>();
        foreach (var scope in scopes)
        {
            var nested = new List<TypeDef> { scope.Definition };
            for (var i = 0; i < nested.Count && nested.Count < 64; i++) nested.AddRange(nested[i].NestedTypes);
            foreach (var definition in nested.SelectMany(t => t.Methods))
                if (definition.GenericParameters.Count == 0 && definition.Name is not (".ctor" or ".cctor")
                    && definition.Owner.GenericParameters.Count == scope.Arguments.Count
                    && new MethodRef(definition, scope.Arguments, []) is var method && seen.Add(method))
                    yield return method;
        }
        if ((field.Field.Attributes & FieldAttributes.Static) == 0 && ManagedTypes.IsReferenceType(owner))
            foreach (var method in ParameterReaders(owner))
                if (seen.Add(method)) yield return method;
        foreach (var method in referenced ?? [])
            if (method.Method.Name != ".cctor" && seen.Add(method))
                yield return method;
        if (referrers is not null)
        {
            foreach (var method in FieldReferrers(field, receiver, out _))
                if (seen.Add(method))
                    yield return method;
        }
    }

    private bool ReferrerCompatible(MethodRef candidate, TypeRef owner)
    {
        if (candidate.TypeArguments.Count + candidate.MethodArguments.Count == 0) return true;
        return candidate.DeclaringType.Equals(owner) && candidate.Method.GenericParameters.Count == 0;
    }

    public IEnumerable<MethodRef> FieldReferrers(FieldRef field, TypeRef? receiver, out int clipped)
    {
        if (referrers is null) { clipped = 0; return []; }
        return referrers.ForField(field.Field, caller.Method.Owner.Assembly, out clipped, m =>
            m.Method.Name != ".cctor"
            && (m.MethodArguments.Count == 0 || m.IsClosed)
            && ReferrerCompatible(m, field.DeclaringType)
            && (m.Method.Name == ".ctor" || ManagedAccess.Method(types, caller.Method.Owner, m, m.Method.IsStatic ? null : receiver)));
    }

    /// <summary>
    /// 可能把对 target 的私有/受保护调用包装成可访问调用的候选方法：target 的声明类型及其基类链、接收者类型及其基类链
    /// 以及这些类型的外层类型与嵌套类型中的非类构造方法；另补充元数据反向引用中调用或引用 target 的方法（含跨类、跨程序集与泛型实例）。
    /// 是否真的以 target 为模板由使用处按方法体筛选与证明。
    /// </summary>
    public IEnumerable<MethodRef> CallCandidates(MethodRef target, TypeRef? receiver) => CallCandidates(target, receiver, out _);

    public IEnumerable<MethodRef> CallCandidates(MethodRef target, TypeRef? receiver, out int clipped)
    {
        var list = new List<MethodRef>();
        var scopes = new List<DefinitionRef>();
        void Add(TypeRef? type)
        {
            if (type is ByRefRef byRef) type = byRef.Element;
            if (type is not DefinitionRef d || scopes.Any(s => s.Definition == d.Definition && s.Arguments.SequenceEqual(d.Arguments))) return;
            scopes.Add(d);
            for (var outer = d.Definition.DeclaringType; outer is not null; outer = outer.DeclaringType)
            {
                var outerArgs = outer.GenericParameters.Count == 0 ? Array.Empty<TypeRef>() : d.Arguments.Take(Math.Min(outer.GenericParameters.Count, d.Arguments.Count)).ToArray();
                if (outer.GenericParameters.Count > 0 && outerArgs.Length != outer.GenericParameters.Count) break;
                var outerRef = new DefinitionRef(outer, outerArgs);
                if (scopes.Any(s => s.Definition == outerRef.Definition && s.Arguments.SequenceEqual(outerRef.Arguments))) break;
                scopes.Add(outerRef);
            }
        }
        void Chain(TypeRef? type)
        {
            for (TypeRef? cur = type; cur is DefinitionRef definition; cur = definition.Definition.BaseType?.Substitute(definition.Arguments, []))
            {
                var before = scopes.Count;
                Add(definition);
                if (scopes.Count == before) break;
            }
        }
        Chain(target.DeclaringType);
        Chain(receiver);
        var seen = new HashSet<MethodRef>();
        foreach (var scope in scopes)
        {
            var nested = new List<TypeDef> { scope.Definition };
            for (var i = 0; i < nested.Count && nested.Count < 64; i++) nested.AddRange(nested[i].NestedTypes);
            foreach (var definition in nested.SelectMany(t => t.Methods))
                if (definition.GenericParameters.Count == 0 && definition.Name != ".cctor"
                    && definition.Owner.GenericParameters.Count == scope.Arguments.Count
                    && new MethodRef(definition, scope.Arguments, []) is var method && seen.Add(method))
                    list.Add(method);
        }
        foreach (var method in referenced ?? [])
            if (method.Method.Name != ".cctor" && seen.Add(method))
                list.Add(method);
        foreach (var method in CallReferrers(target, receiver, out clipped))
            if (seen.Add(method))
                list.Add(method);
        return list;
    }

    /// <summary>元数据反向引用中调用或引用 target、调用方访问得到的方法。</summary>
    public IReadOnlyList<MethodRef> CallReferrers(MethodRef target, TypeRef? receiver, out int clipped)
    {
        if (referrers is null) { clipped = 0; return []; }
        return referrers.ForMethod(target.Method, caller.Method.Owner.Assembly, out clipped, m =>
            m.Method != target.Method
            && m.Method != caller.Method
            && m.Method.Name != ".cctor"
            && (m.MethodArguments.Count == 0 || m.IsClosed)
            && ReferrerCompatible(m, target.DeclaringType)
            && ManagedAccess.Method(types, caller.Method.Owner, m, m.Method.IsStatic ? null : (receiver ?? m.DeclaringType)));
    }

    // 转发方法只从接收者的静态类型取。泛型方法需要调用点留下的实例，不能猜测类型实参。
    public IEnumerable<MethodRef> Forwarders(DefinitionRef receiver, MethodRef target)
    {
        var methods = receiver.Definition.Methods.Where(m => m.GenericParameters.Count == 0)
            .Select(m => new MethodRef(m, receiver.Arguments, []))
            .Concat((referenced ?? []).Where(m => m.DeclaringType.Equals(receiver) && m.MethodArguments.Count == m.Method.GenericParameters.Count));
        foreach (var method in methods.Distinct())
        {
            var definition = method.Method;
            if (definition.IsStatic || definition.IsVirtual || definition.IsReferenceConstructor
                || definition.Parameters.Count != target.Method.Parameters.Count
                || !method.Concrete(definition.ReturnType).Equals(target.Concrete(target.Method.ReturnType))
                || !definition.Parameters.Select(p => method.Concrete(p.Type)).SequenceEqual(target.Method.Parameters.Select(p => target.Concrete(p.Type)))
                || CallFailure(method, receiver, null) is not null) continue;
            yield return method;
        }
    }

    /// <summary>同程序集中只有一个参数且其类型恰为 owner 的非泛型静态方法。</summary>
    private MethodRef[] ParameterReaders(DefinitionRef owner)
    {
        if (parameterReaders.TryGetValue(owner, out var known)) return known;
        return parameterReaders[owner] = types.Model.Types.Where(t => t.Assembly == owner.Definition.Assembly && t.GenericParameters.Count == 0)
            .SelectMany(t => t.Methods).Where(m => m.IsStatic && m.GenericParameters.Count == 0 && m.Parameters.Count == 1 && m.Parameters[0].Type.Equals(owner))
            .Select(m => new MethodRef(m, [], [])).ToArray();
    }
}

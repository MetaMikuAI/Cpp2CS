
using Cpp2CS.Facts;

namespace Cpp2CS.Facts;

public sealed partial class UnregisteredMethods
{
    internal sealed record CachedType(
        string Kind,
        string? Name = null,
        int Index = 0,
        CachedType[]? Args = null,
        CachedType? Element = null,
        int Rank = 0,
        bool IsVector = false,
        bool IsMethodParam = false,
        int Position = 0,
        int ParamOwner = -1,
        bool ParamOwnerIsMethod = false,
        int? BindingKind = null,
        CachedType? BindingLayout = null,
        ulong BindingEntry = 0);
    internal sealed record CachedMethodRef(int Method, CachedType[] TypeArgs, CachedType[] MethodArgs);
    internal sealed record CachedWitness(ulong Caller, ulong Site, int Method, CachedMethodRef? Spec = null);
    internal sealed record CachedMethod(ulong Address, int Definition, string Abi, CachedWitness[] Witnesses, ulong[] Matches, int[] Adjustors);
    internal sealed record Snapshot(CachedMethod[] Methods, OwnerDecision[] Decisions, FactCheck[] Checks);

    internal Snapshot Capture(BaseFacts facts)
    {
        var specs = new Dictionary<MethodRef, int>();
        for (var i = 0; i < facts.Model.MethodSpecs.Count; i++) specs.TryAdd(facts.Model.MethodSpecs[i], i);
        var entries = new Dictionary<CodeEntry, int>(ReferenceEqualityComparer.Instance);
        for (var i = 0; i < facts.Registrations.Entries.Count; i++) entries.Add(facts.Registrations.Entries[i], i);
        Dictionary<GenericParameterDef, (int Owner, int Position, bool IsMethod)>? paramOwners = null;
        Dictionary<GenericParameterDef, (int Owner, int Position, bool IsMethod)> ParamOwners()
        {
            if (paramOwners is not null) return paramOwners;
            paramOwners = new(ReferenceEqualityComparer.Instance);
            for (var i = 0; i < facts.Model.Types.Count; i++)
                foreach (var p in facts.Model.Types[i].GenericParameters)
                    paramOwners.TryAdd(p, (i, p.Position, false));
            for (var i = 0; i < facts.Model.Methods.Count; i++)
                foreach (var p in facts.Model.Methods[i].GenericParameters)
                    paramOwners.TryAdd(p, (i, p.Position, true));
            return paramOwners;
        }
        CachedWitness Witness(MethodWitness witness)
        {
            var method = witness.Instance;
            if (method.TypeArguments.Count == 0 && method.MethodArguments.Count == 0)
                return new(witness.Caller, witness.Site, ~method.Method.Index);
            if (specs.TryGetValue(method, out var index))
                return new(witness.Caller, witness.Site, index);
            // 经 RGCTX 代入生成的开放泛型实例不在 MethodSpecs 表中，按结构编码以保留参数约束与布局绑定。
            return new(witness.Caller, witness.Site, 0, EncodeMethod(method, ParamOwners()));
        }
        return new(All.Select(m => new CachedMethod(m.Address, m.Definition.Index, Shape(m.Abi),
            m.Witnesses.Select(Witness).ToArray(),
            m.ShapeMatches.ToArray(), m.Adjustors.Select(e => entries[e]).ToArray())).ToArray(),
            decisions.ToArray(), facts.Checks.All.Where(c => c.Name.StartsWith("unregistered.", StringComparison.Ordinal)).ToArray());
    }

    internal static UnregisteredMethods Restore(Snapshot snapshot, BaseFacts facts)
    {
        var result = new UnregisteredMethods();
        var abi = facts.Abi;
        MethodRef Method(CachedWitness witness) => witness.Spec is { } spec
            ? DecodeMethod(spec, facts.Model)
            : witness.Method < 0 ? new(facts.Model.Methods[~witness.Method], [], []) : facts.Model.MethodSpecs[witness.Method];
        foreach (var item in snapshot.Methods)
        {
            var definition = facts.Model.Methods[item.Definition];
            var witnesses = item.Witnesses.Select(w => new MethodWitness(w.Caller, w.Site, Method(w))).ToArray();
            // Build 使用第一个完整见证的 ABI；重新分类使类型引用归属本次模型。没有见证的是非泛型方法的副本。
            var signature = ClassifyInstance(witnesses.Length > 0 ? witnesses[0].Instance : new(definition, [], []), abi);
            if (signature is null || Shape(signature) != item.Abi || witnesses.Any(w => w.Instance.Method != definition))
                throw new InvalidDataException($"未注册事实缓存的 ABI/定义不一致：0x{item.Address:x}");
            result.accepted.Add(item.Address, new(item.Address, definition, signature, witnesses, item.Matches,
                item.Adjustors.Select(i => facts.Registrations.Entries[i]).ToArray()));
        }
        result.decisions.AddRange(snapshot.Decisions);
        foreach (var check in snapshot.Checks) facts.Checks.Add(check);
        return result;
    }

    internal static CachedMethodRef EncodeMethod(
        MethodRef method,
        IReadOnlyDictionary<GenericParameterDef, (int Owner, int Position, bool IsMethod)> paramOwners) =>
        new(method.Method.Index,
            method.TypeArguments.Select(t => EncodeType(t, paramOwners)).ToArray(),
            method.MethodArguments.Select(t => EncodeType(t, paramOwners)).ToArray());

    internal static MethodRef DecodeMethod(CachedMethodRef spec, ProgramModel model) =>
        new(model.Methods[spec.Method],
            spec.TypeArgs.Select(t => DecodeType(t, model)).ToArray(),
            spec.MethodArgs.Select(t => DecodeType(t, model)).ToArray());

    private static CachedType EncodeType(
        TypeRef type,
        IReadOnlyDictionary<GenericParameterDef, (int Owner, int Position, bool IsMethod)> paramOwners) => type switch
    {
        PrimitiveRef p => new("prim", Name: p.Name),
        DefinitionRef d => new("def", Index: d.Definition.Index, Args: d.Arguments.Select(a => EncodeType(a, paramOwners)).ToArray()),
        ArrayRef a => new("arr", Element: EncodeType(a.Element, paramOwners), Rank: a.Rank, IsVector: a.IsVector),
        PointerRef p => new("ptr", Element: EncodeType(p.Element, paramOwners)),
        ByRefRef r => new("byref", Element: EncodeType(r.Element, paramOwners)),
        GenericParameterRef g => EncodeGenericParameter(g, paramOwners),
        _ => throw new InvalidDataException($"无法序列化未注册事实缓存中的类型引用：{type.GetType().Name}"),
    };

    private static CachedType EncodeGenericParameter(
        GenericParameterRef g,
        IReadOnlyDictionary<GenericParameterDef, (int Owner, int Position, bool IsMethod)> paramOwners)
    {
        var ownerIndex = -1;
        var ownerIsMethod = false;
        if (g.Parameter is not null && paramOwners.TryGetValue(g.Parameter, out var owner))
        {
            ownerIndex = owner.Owner;
            ownerIsMethod = owner.IsMethod;
        }
        return new("gen", Name: g.Name, IsMethodParam: g.IsMethod, Position: g.Position,
            ParamOwner: ownerIndex, ParamOwnerIsMethod: ownerIsMethod,
            BindingKind: g.Binding is { } b ? (int)b.Kind : null,
            BindingLayout: g.Binding?.Layout is { } layout ? EncodeType(layout, paramOwners) : null,
            BindingEntry: g.Binding?.Entry ?? 0);
    }

    private static TypeRef DecodeType(CachedType cached, ProgramModel model) => cached.Kind switch
    {
        "prim" => new PrimitiveRef(cached.Name ?? throw new InvalidDataException("缓存基元类型缺少名称")),
        "def" => new DefinitionRef(model.Types[cached.Index], (cached.Args ?? []).Select(a => DecodeType(a, model)).ToArray()),
        "arr" => new ArrayRef(DecodeType(cached.Element ?? throw new InvalidDataException("缓存数组缺少元素类型"), model), cached.Rank)
        {
            IsVector = cached.IsVector,
        },
        "ptr" => new PointerRef(DecodeType(cached.Element ?? throw new InvalidDataException("缓存指针缺少元素类型"), model)),
        "byref" => new ByRefRef(DecodeType(cached.Element ?? throw new InvalidDataException("缓存按引用缺少元素类型"), model)),
        "gen" => new GenericParameterRef(cached.Name ?? "", cached.IsMethodParam, cached.Position)
        {
            Parameter = cached.ParamOwner >= 0
                ? (cached.ParamOwnerIsMethod ? model.Methods[cached.ParamOwner].GenericParameters : model.Types[cached.ParamOwner].GenericParameters)
                    .FirstOrDefault(p => p.Position == cached.Position)
                : null,
            Binding = cached.BindingKind is { } kind
                ? new NativeBinding((NativeBindingKind)kind, cached.BindingLayout is { } layout ? DecodeType(layout, model) : null, cached.BindingEntry)
                : null,
        },
        _ => throw new InvalidDataException($"无法反序列化未注册事实缓存中的类型引用：{cached.Kind}"),
    };
}

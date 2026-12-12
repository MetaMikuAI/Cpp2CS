namespace Cpp2CS.Facts;

public sealed record NativeMethodEntry(MethodRef Instance, ulong Address);

/// <summary>
/// 方法实例到原生入口的索引：非泛型方法取元数据中的地址，泛型实例取注册表中的入口；
/// 实例自身没有入口时取共享实现（引用类型的实参换成 System.Object，枚举换成同底层类型的共享枚举，IL2CPP 的共享规则）。
/// </summary>
public sealed class MethodEntries
{
    private readonly ManagedTypes types;
    private readonly Dictionary<MethodRef, ulong> addresses = new(NativeBindings.MethodInstances);
    private readonly Dictionary<MethodDef, NativeMethodEntry> definitions;

    public MethodEntries(ProgramFacts facts, ManagedTypes types)
    {
        this.types = types;
        foreach (var method in facts.Model.Methods.Where(m => m.Address != 0)) Add(new MethodRef(method, [], []), method.Address);
        // 模块普通表中的主指针已按定义加入。泛型实例另由 MethodSpec 登记。
        foreach (var entry in facts.Registrations.Entries)
            if (entry is { Kind: EntryKind.GenericMethod, Body: { } instance }) Add(instance, entry.Address);
        definitions = RegisteredDefinitions(facts.Model).ToDictionary(e => e.Instance.Method);
    }

    private void Add(MethodRef method, ulong address)
    {
        if (!addresses.TryGetValue(method, out var previous) || address < previous) addresses[method] = address;
    }

    /// <summary>写出定义的固定见证。与调用方顺序、请求范围无关；显式方法清单可另行指定入口。</summary>
    public NativeMethodEntry? ForDefinition(MethodDef method) => definitions.GetValueOrDefault(method);

    public IEnumerable<NativeMethodEntry> Definitions => definitions.Values.OrderBy(e => e.Instance.Method.Index);

    /// <summary>按方法定义选择普通入口或共享实现见证。所有者来自注册的本体指针，不含调整桩与调用器。</summary>
    public static IEnumerable<NativeMethodEntry> RegisteredDefinitions(ProgramModel model) =>
        model.Code.SelectMany(pair => pair.Value.Where(owner => !owner.IsInstance || owner.Method.Method.Address == 0)
            .Select(owner => new NativeMethodEntry(owner.Method, pair.Key)))
            .GroupBy(e => e.Instance.Method).Select(SelectDefinition).OrderBy(e => e.Instance.Method.Index);

    /// <summary>
    /// 泛型实例是否属于引用类型共用的共享实现（全部类型实参均为非完全共享的引用类型，即 object 那一份）。
    /// 完全共享占位类型不算引用共享见证；含任一值类型实参的实例仅为该值类型特化。
    /// </summary>
    public static bool IsReferenceSharedWitness(MethodRef instance)
    {
        var hasArguments = false;
        foreach (var argument in instance.TypeArguments)
        {
            hasArguments = true;
            if (!ManagedTypes.IsReferenceType(argument) || FieldLayouts.IsFullyShared(argument)) return false;
        }
        foreach (var argument in instance.MethodArguments)
        {
            hasArguments = true;
            if (!ManagedTypes.IsReferenceType(argument) || FieldLayouts.IsFullyShared(argument)) return false;
        }
        return hasArguments;
    }

    public static NativeMethodEntry SelectDefinition(IEnumerable<NativeMethodEntry> candidates) => candidates
        .OrderBy(e => !IsReferenceSharedWitness(e.Instance))
        .ThenBy(e => e.Address).ThenBy(e => NativeBindings.Key(e.Instance), StringComparer.Ordinal).First();

    /// <summary>方法实例的原生入口；没有时为 0。</summary>
    public ulong Of(MethodRef method) => Lookup(method) is var address and not 0 ? address : Witnessed(method) is { } witnessed ? Lookup(witnessed) : 0;

    private ulong Lookup(MethodRef method) =>
        addresses.TryGetValue(method, out var address)
        || Shared(method) is { } shared && addresses.TryGetValue(shared, out address) ? address : 0;

    /// <summary>
    /// 实参里绑定了原生布局的泛型参数换成布局类型：调用方由某个实例的原生代码恢复时，内联进来的被调方法也是这个实例的代码。
    /// 只用于查入口；恢复仍按带绑定的托管身份进行。
    /// </summary>
    private static MethodRef? Witnessed(MethodRef method)
    {
        var witnessed = method with { TypeArguments = method.TypeArguments.Select(Layout).ToArray(), MethodArguments = method.MethodArguments.Select(Layout).ToArray() };
        return NativeBindings.MethodInstances.Equals(witnessed, method) ? null : witnessed;
        static TypeRef Layout(TypeRef type) => type switch
        {
            GenericParameterRef { Binding.Layout: { } layout } => layout,
            DefinitionRef { Arguments.Count: > 0 } generic => generic with { Arguments = generic.Arguments.Select(Layout).ToArray() },
            ArrayRef array => array with { Element = Layout(array.Element) },
            _ => type,
        };
    }

    private MethodRef? Shared(MethodRef method)
    {
        var shared = method with { TypeArguments = method.TypeArguments.Select(types.SharedGenericArgument).ToArray(), MethodArguments = method.MethodArguments.Select(types.SharedGenericArgument).ToArray() };
        return shared.Equals(method) ? null : shared;
    }
}

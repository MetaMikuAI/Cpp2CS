namespace Cpp2CS.Facts;

public sealed record NativeMethodEntry(MethodRef Instance, ulong Address);

/// <summary>
/// 方法实例到原生入口的索引：非泛型方法取元数据中的地址，泛型实例取注册表中的入口；
/// 实例自身没有入口时取共享实现（引用类型的实参换成 System.Object，枚举换成同底层类型的共享枚举，IL2CPP 的共享规则）。
/// </summary>
public sealed class MethodEntries
{
    private readonly ManagedTypes types;
    private readonly Registrations registrations;
    private readonly Dictionary<(MethodRef Method, string Binding), ulong> addresses = [];
    private readonly Dictionary<MethodDef, NativeMethodEntry> definitions;

    public MethodEntries(ProgramFacts facts, ManagedTypes types)
    {
        this.types = types;
        registrations = facts.Registrations;
        foreach (var method in facts.Model.Methods.Where(m => m.Address != 0)) Add(new MethodRef(method, [], []), method.Address);
        // 调整桩、调用器和反向包装具有不同 ABI，不能用作方法本体的恢复入口。
        var implementations = facts.Registrations.Entries.Where(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod
            && e.Method is not null && e.Address != 0).ToArray();
        foreach (var entry in implementations) Add(entry.Method!, entry.Address);
        var ordinary = facts.Model.Methods.Where(m => m.Address != 0).Select(m => new NativeMethodEntry(new(m, [], []), m.Address));
        var shared = implementations.Where(e => e.Kind == EntryKind.GenericMethod && e.Method!.Method.Address == 0)
            .Select(e => new NativeMethodEntry(e.Method!, e.Address));
        definitions = ordinary.Concat(shared).GroupBy(e => e.Instance.Method).ToDictionary(g => g.Key, SelectDefinition);
    }

    private void Add(MethodRef method, ulong address)
    {
        var key = (method, NativeBindings.Key(method));
        if (!addresses.TryGetValue(key, out var previous) || address < previous) addresses[key] = address;
    }

    /// <summary>写出定义的固定见证。与调用方顺序、请求范围无关；显式方法清单可另行指定入口。</summary>
    public NativeMethodEntry? ForDefinition(MethodDef method) => definitions.GetValueOrDefault(method);

    public IEnumerable<NativeMethodEntry> Definitions => definitions.Values.OrderBy(e => e.Instance.Method.Index);

    internal static NativeMethodEntry SelectDefinition(IEnumerable<NativeMethodEntry> candidates) => candidates
        .OrderBy(e => e.Instance.TypeArguments.Concat(e.Instance.MethodArguments)
            .Any(a => !ManagedTypes.IsReferenceType(a) || FieldLayouts.IsFullyShared(a)))
        .ThenBy(e => e.Address).ThenBy(e => NativeBindings.Key(e.Instance), StringComparer.Ordinal).First();

    /// <summary>泛型定义登记的全部实例，按入口排列。完全共享的入口不是哪个实例的代码，不在其中。</summary>
    public IReadOnlyList<NativeMethodEntry> Instances(MethodDef method) => (instances ??= registrations.Entries
        .Where(e => e.Kind == EntryKind.GenericMethod && e.Address != 0 && e.Method is { } instance
            && !instance.TypeArguments.Concat(instance.MethodArguments).Any(FieldLayouts.IsFullyShared))
        .Select(e => new NativeMethodEntry(e.Method!, e.Address)).Distinct().ToLookup(e => e.Instance.Method))[method]
        .OrderBy(e => e.Address).ThenBy(e => NativeBindings.Key(e.Instance), StringComparer.Ordinal).ToArray();

    private ILookup<MethodDef, NativeMethodEntry>? instances;

    /// <summary>方法实例的原生入口；没有时为 0。</summary>
    public ulong Of(MethodRef method) => Lookup(method) is var address and not 0 ? address : Witnessed(method) is { } witnessed ? Lookup(witnessed) : 0;

    private ulong Lookup(MethodRef method) =>
        addresses.TryGetValue((method, NativeBindings.Key(method)), out var address)
        || Shared(method, types) is { } shared && addresses.TryGetValue((shared, NativeBindings.Key(shared)), out address) ? address : 0;

    /// <summary>调用可以指向任一登记入口，不能只与恢复定义时选中的见证地址比较。</summary>
    internal static bool IsRegisteredTarget(MethodRef method, ulong target, ManagedTypes types,
        Registrations registrations, Func<ulong, ulong?> jump)
    {
        var instance = method.IsClosed ? method : Witnessed(method) ?? method;
        var shared = Shared(instance, types);
        HashSet<ulong>? visited = null;
        while (target != 0)
        {
            if (instance.TypeArguments.Count == 0 && instance.MethodArguments.Count == 0 && instance.Method.Address == target)
                return true;
            foreach (var entry in registrations.At(target))
                if (entry.Kind is EntryKind.Method or EntryKind.GenericMethod && entry.Method is { } candidate
                    && (candidate.Equals(instance) || candidate.Equals(shared))) return true;
            if (jump(target) is not { } next || !(visited ??= []).Add(target)) break;
            target = next;
        }
        return false;
    }

    /// <summary>
    /// 实参里绑定了原生布局的泛型参数换成布局类型：调用方由某个实例的原生代码恢复时，内联进来的被调方法也是这个实例的代码。
    /// 只用于查入口；恢复仍按带绑定的托管身份进行。
    /// </summary>
    private static MethodRef? Witnessed(MethodRef method)
    {
        var witnessed = method with { TypeArguments = method.TypeArguments.Select(Layout).ToArray(), MethodArguments = method.MethodArguments.Select(Layout).ToArray() };
        return NativeBindings.Key(witnessed) == NativeBindings.Key(method) ? null : witnessed;
        static TypeRef Layout(TypeRef type) => type switch
        {
            GenericParameterRef { Binding.Layout: { } layout } => layout,
            DefinitionRef { Arguments.Count: > 0 } generic => generic with { Arguments = generic.Arguments.Select(Layout).ToArray() },
            ArrayRef array => array with { Element = Layout(array.Element) },
            _ => type,
        };
    }

    private static MethodRef? Shared(MethodRef method, ManagedTypes types)
    {
        var shared = method with { TypeArguments = method.TypeArguments.Select(types.SharedGenericArgument).ToArray(), MethodArguments = method.MethodArguments.Select(types.SharedGenericArgument).ToArray() };
        return shared.Equals(method) ? null : shared;
    }
}

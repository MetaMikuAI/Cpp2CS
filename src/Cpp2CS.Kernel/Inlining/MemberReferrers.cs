using System.Runtime.CompilerServices;

namespace Cpp2CS.Recovery.Inlining;

/// <summary>
/// 从代码扫描与运行时元数据槽位构建的反向引用索引：给定被访问的成员，
/// 确定性地列出其他类、其他程序集或泛型实例中引用了它（直接调用、方法槽、字段槽或所属类型槽）的候选方法。
/// 只取决于输入程序与元数据，与恢复线程和次序无关。
/// </summary>
internal sealed class MemberReferrers
{
    /// <summary>单个成员额外提供的最大候选数。</summary>
    public const int MaxPerMember = 32;

    /// <summary>按方法或字段引用补充候选时，只考虑原生体不超过此字节数的短方法，避免为高频成员触发大方法递归恢复。</summary>
    private const int MaxMemberReferrerBytes = 1024;

    /// <summary>按类型槽补充字段候选时，只考虑原生体不超过此字节数的短方法，避免为高频类型触发无关大方法恢复。</summary>
    private const int MaxTypeReferrerBytes = 512;

    private static readonly ConditionalWeakTable<ProgramFacts, Lazy<MemberReferrers>> Cache = [];

    private readonly Dictionary<MethodDef, MethodRef[]> methodReferrers;
    private readonly Dictionary<FieldDef, MethodRef[]> fieldReferrers;
    private readonly Dictionary<TypeDef, MethodRef[]> typeReferrers;
    private readonly Dictionary<MethodRef, int> ranks;

    private MemberReferrers(
        Dictionary<MethodRef, int> ranks,
        Dictionary<MethodDef, MethodRef[]> methodReferrers,
        Dictionary<FieldDef, MethodRef[]> fieldReferrers,
        Dictionary<TypeDef, MethodRef[]> typeReferrers)
    {
        this.ranks = ranks;
        this.methodReferrers = methodReferrers;
        this.fieldReferrers = fieldReferrers;
        this.typeReferrers = typeReferrers;
    }

    public static MemberReferrers For(ProgramFacts facts) =>
        RecoveryBudget.Shared(() => Cache.GetValue(facts, static f => new Lazy<MemberReferrers>(() => Build(f))).Value);

    /// <summary>供单元测试构造确定性反向引用索引。</summary>
    internal static MemberReferrers FromMaps(
        ICodeMap code,
        Dictionary<MethodDef, MethodRef[]>? methods = null,
        Dictionary<FieldDef, MethodRef[]>? fields = null,
        Dictionary<TypeDef, MethodRef[]>? types = null)
    {
        (methods, fields, types) = (methods ?? [], fields ?? [], types ?? []);
        var ranks = Rank(methods.Values.Concat(fields.Values).Concat(types.Values).SelectMany(m => m), [], code);
        Dictionary<TKey, MethodRef[]> FreezeMap<TKey>(Dictionary<TKey, MethodRef[]> raw) where TKey : notnull =>
            raw.ToDictionary(p => p.Key, p => p.Value.Distinct().OrderBy(m => ranks[m]).ToArray());
        return new MemberReferrers(ranks, FreezeMap(methods), FreezeMap(fields), FreezeMap(types));
    }

    public IReadOnlyList<MethodRef> ForMethod(MethodDef method, string preferredAssembly, out int clipped, Func<MethodRef, bool>? filter = null)
    {
        if (!methodReferrers.TryGetValue(method, out var found) || found.Length == 0)
        {
            clipped = 0;
            return [];
        }
        return Select(found, preferredAssembly, filter, out clipped);
    }

    public IReadOnlyList<MethodRef> ForField(FieldDef field, string preferredAssembly, out int clipped, Func<MethodRef, bool>? filter = null)
    {
        var direct = fieldReferrers.TryGetValue(field, out var f) ? f : [];
        var byType = typeReferrers.TryGetValue(field.Owner, out var t) ? t : [];
        if (direct.Length == 0 && byType.Length == 0)
        {
            clipped = 0;
            return [];
        }
        var directClipped = 0;
        var directSelected = direct.Length == 0 ? [] : Select(direct, preferredAssembly, filter, out directClipped);
        if (directSelected.Count >= MaxPerMember || byType.Length == 0)
        {
            clipped = directClipped;
            return directSelected;
        }
        var combined = direct.Concat(byType).Distinct();
        return Select(combined, preferredAssembly, filter, out clipped);
    }

    private IReadOnlyList<MethodRef> Select(IEnumerable<MethodRef> candidates, string preferredAssembly, Func<MethodRef, bool>? filter, out int clipped)
    {
        var filtered = filter is null ? candidates : candidates.Where(filter);
        var ordered = Sort(filtered, preferredAssembly);
        if (ordered.Length > MaxPerMember)
        {
            clipped = ordered.Length - MaxPerMember;
            return ordered[..MaxPerMember];
        }
        clipped = 0;
        return ordered;
    }

    private MethodRef[] Sort(IEnumerable<MethodRef> methods, string preferredAssembly) => methods
        .OrderBy(m => m.Method.Owner.Assembly == preferredAssembly ? 0 : 1)
        .ThenBy(m => ranks[m])
        .ToArray();

    /// <summary>
    /// 引用者的固定次序：非泛型在前，然后按函数大小、名称、序号与完整写法。完整程序有几十万条引用关系而引用者只有几万个，
    /// 统一排一次名次，各张表只比较名次。写法完全相同的引用者并列，保持各表原来的先后。
    /// </summary>
    private static Dictionary<MethodRef, int> Rank(IEnumerable<MethodRef> methods, Dictionary<MethodRef, ulong> sizes, ICodeMap? code)
    {
        var names = new Dictionary<TypeDef, string>();
        string Name(TypeDef type) => names.TryGetValue(type, out var known) ? known : names[type] = type.FullName;
        var keys = methods.Distinct().Select(m => (Method: m, Generic: m.TypeArguments.Count + m.MethodArguments.Count > 0,
            Size: sizes.TryGetValue(m, out var size) ? size : code?.At(m.Method.Address)?.Size ?? ulong.MaxValue, Owner: Name(m.Method.Owner))).ToArray();
        var texts = new Dictionary<MethodRef, string>();
        string Text(MethodRef method) => texts.TryGetValue(method, out var known) ? known : texts[method] = method.ToString();
        int Compare((MethodRef Method, bool Generic, ulong Size, string Owner) x, (MethodRef Method, bool Generic, ulong Size, string Owner) y)
        {
            var order = x.Generic.CompareTo(y.Generic);
            if (order == 0) order = x.Size.CompareTo(y.Size);
            if (order == 0) order = string.CompareOrdinal(x.Owner, y.Owner);
            if (order == 0) order = string.CompareOrdinal(x.Method.Method.Name, y.Method.Method.Name);
            if (order == 0) order = x.Method.Method.Index.CompareTo(y.Method.Method.Index);
            return order != 0 || x.Method.Equals(y.Method) ? order : string.CompareOrdinal(Text(x.Method), Text(y.Method));
        }
        Array.Sort(keys, Compare);
        var ranks = new Dictionary<MethodRef, int>(keys.Length);
        for (var (k, rank) = (0, 0); k < keys.Length; k++)
        {
            if (k > 0 && Compare(keys[k - 1], keys[k]) != 0) rank++;
            ranks[keys[k].Method] = rank;
        }
        return ranks;
    }

    /// <summary>代码引用指向的运行时元数据槽：经 GOT 读出槽地址，或直接读写、取址这个槽。</summary>
    private static Func<CodeRef, ulong?> Slots(ImageDocument image, UsageSlots usages)
    {
        var writable = image.Sections.Where(s => (s.Flags & 1) != 0 && !s.Executable && s.Type != 8).ToArray();
        var got = image.Section(".got");
        return r =>
        {
            if (r.Kind == RefKind.Load && r.Size == 8 && got is not null && got.Contains(r.Target))
                return image.RelocatedPointer(r.Target) is { } pointee && usages.At(pointee) is not null ? pointee : null;
            if (r.Kind is RefKind.Load or RefKind.Address && r.Target % 8 == 0 && writable.Any(s => s.Contains(r.Target)) && usages.At(r.Target) is not null)
                return r.Target;
            return null;
        };
    }

    /// <summary>
    /// 函数引用过的封闭泛型方法实例，按槽地址排列。方法被内联之后，它的 MethodInfo 往往没有人读，归一时随初始化守卫一起消去，
    /// 而原生代码仍要初始化这个槽：槽里的实例说明源码在这里引用过它。只说明引用过，是否真的内联了由证明判定。
    /// </summary>
    public static MethodRef[] Witnesses(ProgramFacts facts, ulong entry)
    {
        if (facts.Model?.Image is not { } image || facts.Code is not { } code || facts.Scan is not { } scan || facts.Usages is not { } usages) return [];
        var function = code.EntryIndex(entry);
        if (function < 0) return [];
        var slotOf = Slots(image, usages);
        var slots = new SortedSet<ulong>();
        foreach (var reference in scan.Of(function))
            if (slotOf(reference) is { } slot) slots.Add(slot);
        return slots.Select(s => usages.At(s)!.Usage.Value).OfType<MethodRef>()
            .Where(m => m.IsClosed && m.TypeArguments.Count + m.MethodArguments.Count > 0 && m.Method.Name != ".cctor").Distinct().ToArray();
    }

    /// <summary>
    /// 各个 T 共用的代码不经元数据槽取方法实例，而经泛型上下文表：表里的条目以调用方自己的类型参数写出，内联之后同样没有人读。
    /// 类型的表由它的全部方法共用，所以只说明这个类型引用过，是否真的内联了由证明判定。
    /// </summary>
    public static MethodRef[] SharedWitnesses(ProgramFacts facts, MethodRef caller)
    {
        if (caller.IsClosed || facts.Registrations is not { } registrations) return [];
        TypeRef Own(TypeRef type) => type.Substitute(caller.TypeArguments, caller.MethodArguments);
        IEnumerable<MethodRef> Entries(uint token) => registrations.Rgctx.TryGetValue((caller.Method.Owner.Assembly, token), out var entries)
            ? entries.Select(e => e.Value).OfType<MethodRef>() : [];
        return Entries(caller.Method.Token).Concat(Entries(caller.Method.Owner.Token))
            .Where(m => m.TypeArguments.Count + m.MethodArguments.Count > 0 && m.MethodArguments.Count == m.Method.GenericParameters.Count && m.Method.Name != ".cctor")
            .Select(m => m with { TypeArguments = m.TypeArguments.Select(Own).ToArray(), MethodArguments = m.MethodArguments.Select(Own).ToArray() }).Distinct().ToArray();
    }

    private static MemberReferrers Build(ProgramFacts facts)
    {
        var model = facts.Model;
        var image = model?.Image;
        var map = facts.Code;
        var scan = facts.Scan;
        var usages = facts.Usages;
        var registrations = facts.Registrations;
        if (image is null || map is null || scan is null || usages is null || registrations is null)
            return new MemberReferrers([], [], [], []);
        var slotOf = Slots(image, usages);

        var methodSets = new Dictionary<MethodDef, HashSet<MethodRef>>();
        var fieldSets = new Dictionary<FieldDef, HashSet<MethodRef>>();
        var typeSets = new Dictionary<TypeDef, HashSet<MethodRef>>();

        static void Add<TKey>(Dictionary<TKey, HashSet<MethodRef>> table, TKey key, MethodRef owner) where TKey : notnull
        {
            if (!table.TryGetValue(key, out var set)) table[key] = set = [];
            set.Add(owner);
        }

        var sizes = new Dictionary<MethodRef, ulong>();
        for (var i = 0; i < map.Functions.Count; i++)
        {
            var fn = map.Functions[i];
            if (fn.Region != CodeRegion.Managed) continue;
            var owners = registrations.At(fn.Start)
                .Where(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod && e.Method is { IsClosed: true } m && m.Method.Name != ".cctor")
                .Select(e => e.Method!)
                .Distinct()
                .ToArray();
            if (owners.Length == 0) continue;
            var fnSize = fn.Size;
            foreach (var owner in owners)
                if (!sizes.TryGetValue(owner, out var prev) || fnSize < prev) sizes[owner] = fnSize;

            var refs = scan.Of(i);
            for (var k = 0; k < refs.Length; k++)
            {
                var r = refs[k];
                if (r.Kind is RefKind.Call or RefKind.TailCall)
                {
                    if (fnSize <= MaxMemberReferrerBytes)
                        foreach (var target in registrations.At(r.Target))
                            if (target.Kind is EntryKind.Method or EntryKind.GenericMethod && target.Method is { } callee)
                                foreach (var owner in owners)
                                    Add(methodSets, callee.Method, owner);
                    continue;
                }
                if (r.Kind is not (RefKind.Load or RefKind.Address)) continue;
                if (slotOf(r) is not { } slot || usages.At(slot)?.Usage is not { } usage) continue;
                switch (usage.Kind)
                {
                    case UsageKind.MethodDef or UsageKind.MethodRef when usage.Value is MethodRef mr && fnSize <= MaxMemberReferrerBytes:
                        foreach (var owner in owners) Add(methodSets, mr.Method, owner);
                        break;
                    case UsageKind.FieldInfo when usage.Value is FieldRef fr && fnSize <= MaxMemberReferrerBytes:
                        foreach (var owner in owners) Add(fieldSets, fr.Field, owner);
                        break;
                    case UsageKind.TypeInfo or UsageKind.Il2CppType when usage.Value is DefinitionRef dr && fnSize <= MaxTypeReferrerBytes:
                        foreach (var owner in owners) Add(typeSets, dr.Definition, owner);
                        break;
                }
            }
        }

        var ranks = Rank(sizes.Keys, sizes, map);
        Dictionary<TKey, MethodRef[]> Freeze<TKey>(Dictionary<TKey, HashSet<MethodRef>> sets)
            where TKey : notnull
        {
            var kept = new Dictionary<TKey, MethodRef[]>(sets.Count);
            foreach (var (key, set) in sets)
                kept[key] = set.Where(m => m.IsClosed && m.Method.Name != ".cctor").OrderBy(m => ranks[m]).ToArray();
            return kept;
        }

        return new MemberReferrers(ranks, Freeze(methodSets), Freeze(fieldSets), Freeze(typeSets));
    }
}

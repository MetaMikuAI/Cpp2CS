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
    private readonly Dictionary<MethodDef, int> methodClipped;
    private readonly Dictionary<FieldDef, int> fieldClipped;
    private readonly Dictionary<TypeDef, int> typeClipped;
    private readonly ICodeMap? code;

    private MemberReferrers(
        ICodeMap? code,
        Dictionary<MethodDef, MethodRef[]> methodReferrers,
        Dictionary<FieldDef, MethodRef[]> fieldReferrers,
        Dictionary<TypeDef, MethodRef[]> typeReferrers,
        Dictionary<MethodDef, int> methodClipped,
        Dictionary<FieldDef, int> fieldClipped,
        Dictionary<TypeDef, int> typeClipped)
    {
        this.code = code;
        this.methodReferrers = methodReferrers;
        this.fieldReferrers = fieldReferrers;
        this.typeReferrers = typeReferrers;
        this.methodClipped = methodClipped;
        this.fieldClipped = fieldClipped;
        this.typeClipped = typeClipped;
    }

    public static MemberReferrers For(ProgramFacts facts) =>
        Cache.GetValue(facts, static f => new Lazy<MemberReferrers>(() => Build(f))).Value;

    /// <summary>供单元测试构造确定性反向引用索引。</summary>
    internal static MemberReferrers FromMaps(
        ICodeMap code,
        Dictionary<MethodDef, MethodRef[]>? methods = null,
        Dictionary<FieldDef, MethodRef[]>? fields = null,
        Dictionary<TypeDef, MethodRef[]>? types = null)
    {
        var (mMap, mClip) = CapAll(methods ?? []);
        var (fMap, fClip) = CapAll(fields ?? []);
        var (tMap, tClip) = CapAll(types ?? []);
        return new MemberReferrers(code, mMap, fMap, tMap, mClip, fClip, tClip);
    }

    private static (Dictionary<TKey, MethodRef[]> Kept, Dictionary<TKey, int> Clipped) CapAll<TKey>(Dictionary<TKey, MethodRef[]> raw)
        where TKey : notnull
    {
        var kept = new Dictionary<TKey, MethodRef[]>();
        var clipped = new Dictionary<TKey, int>();
        foreach (var (key, values) in raw)
        {
            var sorted = values.Distinct()
                .OrderBy(m => m.TypeArguments.Count + m.MethodArguments.Count > 0)
                .ThenBy(m => m.Method.Owner.FullName, StringComparer.Ordinal)
                .ThenBy(m => m.Method.Name, StringComparer.Ordinal)
                .ThenBy(m => m.Method.Index)
                .ThenBy(m => m.ToString(), StringComparer.Ordinal)
                .ToArray();
            if (sorted.Length > MaxPerMember)
            {
                kept[key] = sorted[..MaxPerMember];
                clipped[key] = sorted.Length - MaxPerMember;
            }
            else kept[key] = sorted;
        }
        return (kept, clipped);
    }

    public IReadOnlyList<MethodRef> ForMethod(MethodDef method, string preferredAssembly, out int clipped)
    {
        if (!methodReferrers.TryGetValue(method, out var found) || found.Length == 0)
        {
            clipped = 0;
            return [];
        }
        clipped = methodClipped.GetValueOrDefault(method);
        return OrderFor(found, preferredAssembly);
    }

    public IReadOnlyList<MethodRef> ForField(FieldDef field, string preferredAssembly, out int clipped)
    {
        var direct = fieldReferrers.TryGetValue(field, out var f) ? f : [];
        var directClipped = fieldClipped.GetValueOrDefault(field);
        if (direct.Length >= MaxPerMember || !typeReferrers.TryGetValue(field.Owner, out var byType) || byType.Length == 0)
        {
            clipped = directClipped;
            return direct.Length == 0 ? [] : OrderFor(direct, preferredAssembly);
        }
        var combined = direct.Concat(byType).Distinct().ToArray();
        var ordered = OrderFor(combined, preferredAssembly);
        if (ordered.Length > MaxPerMember)
        {
            clipped = directClipped + typeClipped.GetValueOrDefault(field.Owner) + (ordered.Length - MaxPerMember);
            return ordered[..MaxPerMember];
        }
        clipped = directClipped + typeClipped.GetValueOrDefault(field.Owner);
        return ordered;
    }

    private MethodRef[] OrderFor(MethodRef[] methods, string preferredAssembly) => methods
        .OrderBy(m => m.Method.Owner.Assembly == preferredAssembly ? 0 : 1)
        .ThenBy(m => m.TypeArguments.Count + m.MethodArguments.Count > 0 ? 1 : 0)
        .ThenBy(m => code?.At(m.Method.Address)?.Size ?? int.MaxValue)
        .ThenBy(m => m.Method.Owner.FullName, StringComparer.Ordinal)
        .ThenBy(m => m.Method.Name, StringComparer.Ordinal)
        .ThenBy(m => m.Method.Index)
        .ThenBy(m => m.ToString(), StringComparer.Ordinal)
        .ToArray();

    private static MemberReferrers Build(ProgramFacts facts)
    {
        var model = facts.Model;
        var image = model?.Image;
        var map = facts.Code;
        var scan = facts.Scan;
        var usages = facts.Usages;
        var registrations = facts.Registrations;
        if (image is null || map is null || scan is null || usages is null || registrations is null)
            return new MemberReferrers(map, [], [], [], [], [], []);
        var writable = image.Sections.Where(s => (s.Flags & 1) != 0 && !s.Executable && s.Type != 8).ToArray();
        var got = image.Section(".got");

        ulong? SlotOf(CodeRef r)
        {
            if (r.Kind == RefKind.Load && r.Size == 8 && got is not null && got.Contains(r.Target))
                return image.RelocatedPointer(r.Target) is { } pointee && usages.At(pointee) is not null ? pointee : null;
            if (r.Kind is RefKind.Load or RefKind.Address && r.Target % 8 == 0 && writable.Any(s => s.Contains(r.Target)) && usages.At(r.Target) is not null)
                return r.Target;
            return null;
        }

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
                if (SlotOf(r) is not { } slot || usages.At(slot)?.Usage is not { } usage) continue;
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

        (Dictionary<TKey, MethodRef[]> Kept, Dictionary<TKey, int> Clipped) Freeze<TKey>(Dictionary<TKey, HashSet<MethodRef>> sets)
            where TKey : notnull
        {
            var kept = new Dictionary<TKey, MethodRef[]>(sets.Count);
            var clipped = new Dictionary<TKey, int>();
            foreach (var (key, set) in sets)
            {
                var sorted = set
                    .OrderBy(m => m.TypeArguments.Count + m.MethodArguments.Count > 0 ? 1 : 0)
                    .ThenBy(m => sizes.GetValueOrDefault(m, ulong.MaxValue))
                    .ThenBy(m => m.Method.Owner.FullName, StringComparer.Ordinal)
                    .ThenBy(m => m.Method.Name, StringComparer.Ordinal)
                    .ThenBy(m => m.Method.Index)
                    .ThenBy(m => m.ToString(), StringComparer.Ordinal)
                    .ToArray();
                if (sorted.Length > MaxPerMember)
                {
                    kept[key] = sorted[..MaxPerMember];
                    clipped[key] = sorted.Length - MaxPerMember;
                }
                else kept[key] = sorted;
            }
            return (kept, clipped);
        }

        var (mKept, mClip) = Freeze(methodSets);
        var (fKept, fClip) = Freeze(fieldSets);
        var (tKept, tClip) = Freeze(typeSets);
        return new MemberReferrers(map, mKept, fKept, tKept, mClip, fClip, tClip);
    }
}

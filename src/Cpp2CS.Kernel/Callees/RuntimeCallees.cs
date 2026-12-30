using System.Collections.Concurrent;
using Cpp2CS.Facts;

namespace Cpp2CS.Kernel.Callees;

/// <summary>
/// 函数经没有身份的运行时小函数（如静态链接的取整、拆分小数）间接到达的一切。同一份源码的两份编译结果里，这种小函数可以一处留作调用、
/// 一处展开在体内，直接调用的集合因此不同；展开到底之后剩下的有身份的调用与元数据槽仍然相同。
/// 小的托管方法也一样：生成代码把它们写成内联函数，各个翻译单元自己决定展不展开。
/// </summary>
internal sealed class RuntimeCallees(BaseFacts facts)
{
    /// <summary>展开的函数大小上限，字节。</summary>
    internal const int MaxSize = 1024;

    private readonly ConcurrentDictionary<ulong, bool> expandable = [];

    public bool Expandable(ulong target)
    {
        if (expandable.TryGetValue(target, out var known)) return known;
        return expandable[target] = facts.Code.RegionOf(target) == CodeRegion.Runtime && (facts.Helpers.At(target)?.Kind ?? HelperKind.Unknown) == HelperKind.Unknown
            && Small(target, MaxSize);
    }

    private bool Small(ulong target, ulong size) => facts.Code.At(target) is { } range && range.Size <= size && range.Start == target && !facts.Exceptions.HasExceptions(range);

    private readonly ConcurrentDictionary<ulong, bool> inlinable = [];

    /// <summary>可以在别的翻译单元里展开的函数：没有身份的运行时小函数，或登记过的小的托管方法。有异常区的不展开。</summary>
    private bool Inlinable(ulong target) => inlinable.GetOrAdd(target, at => Expandable(at)
        || facts.EntriesAt(at).Length > 0 && Small(at, MaxInlined));

    /// <summary>展开的托管方法大小上限，字节；展开的层数上限。</summary>
    private const ulong MaxInlined = 256;
    private const int MaxDepth = 3;

    /// <summary>从 entry 起，隔着可展开的函数能到达的可展开函数。</summary>
    public HashSet<ulong> Inlined(ulong entry)
    {
        var reached = new HashSet<ulong>();
        var level = new List<ulong> { entry };
        for (var depth = 0; depth < MaxDepth && level.Count > 0; depth++)
            level = [.. level.SelectMany(at => Direct(at).Calls).Where(call => Inlinable(call) && reached.Add(call))];
        return reached;
    }

    private const int MaxReferrers = 64;
    private Dictionary<ulong, List<ulong>>? referrers;

    /// <summary>建立反查表：每个调用目标与元数据槽被哪些登记过的方法、可展开的函数直接引用。</summary>
    public void IndexReferrers()
    {
        referrers = [];
        foreach (var function in facts.Code.Functions.Where(f => facts.EntriesAt(f.Start).Length > 0 || Expandable(f.Start)))
        {
            var (calls, slots) = Direct(function.Start);
            foreach (var target in calls.Concat(slots))
                if (!referrers.TryGetValue(target, out var known)) referrers[target] = [function.Start];
                else known.Add(function.Start);
        }
    }

    /// <summary>
    /// 可能与 entry 是同一份源码的登记方法：entry 引用的、不会被展开掉的目标和槽里，取引用者最少的一个，直接引用它或隔着可展开的函数引用它的登记方法都算。
    /// 同一份源码的两份编译结果都引用它，所以真正的原方法一定在内；引用者太多时说不清，为空。
    /// </summary>
    public IReadOnlyList<ulong> Relatives(ulong entry)
    {
        var (calls, slots) = Direct(entry);
        var rarest = calls.Where(c => !Inlinable(c)).Concat(slots).Select(t => referrers!.GetValueOrDefault(t) ?? []).MinBy(r => r.Count);
        if (rarest is null || rarest.Count > MaxReferrers) return [];
        var found = new HashSet<ulong>(rarest);
        var level = rarest;
        for (var depth = 0; depth < MaxDepth; depth++)
        {
            level = [.. level.Where(Inlinable).SelectMany(at => referrers!.GetValueOrDefault(at) ?? []).Where(found.Add)];
            if (found.Count > MaxReferrers) return [];
        }
        return [.. found.Where(at => at != entry && facts.EntriesAt(at).Any(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod)).Order()];
    }

    /// <summary>从 entry 起能到达的可展开函数，以及途中引用的其余调用目标与元数据槽。</summary>
    public (HashSet<ulong> Expandable, string References) Reach(ulong entry)
    {
        var reached = new HashSet<ulong>();
        var named = new SortedSet<ulong>();
        var pending = new Stack<ulong>([entry]);
        while (pending.TryPop(out var current))
        {
            var (calls, slots) = Direct(current);
            named.UnionWith(slots);
            foreach (var call in calls)
                if (!Expandable(call)) named.Add(call);
                else if (reached.Add(call)) pending.Push(call);
        }
        return (reached, string.Join(',', named));
    }

    /// <summary>函数的直接调用目标与引用的元数据槽。</summary>
    public (SortedSet<ulong> Calls, SortedSet<ulong> Slots) Direct(ulong entry)
    {
        var calls = new SortedSet<ulong>();
        var slots = new SortedSet<ulong>();
        foreach (var reference in facts.Scan.Of(facts.Code.EntryIndex(entry)))
            if (reference.Kind is RefKind.Call or RefKind.TailCall) { if (reference.Target != entry) calls.Add(reference.Target); }
            else if (facts.Usages.At(reference.Target) is not null) slots.Add(reference.Target);
            else if (reference.Kind == RefKind.Load && facts.Model.Image.RelocatedPointer(reference.Target) is { } pointee && facts.Usages.At(pointee) is not null) slots.Add(pointee);
        return (calls, slots);
    }
}

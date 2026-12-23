using System.Collections.Concurrent;
using Cpp2CS.Facts;

namespace Cpp2CS.Kernel.Callees;

/// <summary>
/// 函数经没有身份的运行时小函数（如静态链接的取整、拆分小数）间接到达的一切。同一份源码的两份编译结果里，这种小函数可以一处留作调用、
/// 一处展开在体内，直接调用的集合因此不同；展开到底之后剩下的有身份的调用与元数据槽仍然相同。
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
            && facts.Code.At(target) is { Size: <= MaxSize } range && range.Start == target && !facts.Exceptions.HasExceptions(range);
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

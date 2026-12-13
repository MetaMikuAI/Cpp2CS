namespace Cpp2CS.Kernel.Lowering;

/// <summary>
/// 一个托管方法体的异常域（改写自旧版 Recovery/Control/ManagedRegionScopes.cs）。
/// 两个块同域，须在每个异常条目的同一侧，包括所有外层区域。
/// </summary>
internal sealed class ManagedRegionScopes
{
    private readonly record struct Section(int Region, bool Handler);

    private readonly Dictionary<ulong, List<Section>> sections = [];
    public IReadOnlySet<ulong> Entries { get; }

    public ManagedRegionScopes(ManagedBody body)
    {
        var entries = new HashSet<ulong> { body.Blocks[0].Address };
        for (var i = 0; i < body.Regions.Count; i++)
        {
            var region = body.Regions[i];
            entries.Add(region.HandlerEntry);
            Add(region.Try, new(i, false));
            Add(region.Handler, new(i, true));
        }
        Entries = entries;
    }

    private void Add(IReadOnlyList<ulong> members, Section section)
    {
        foreach (var address in members)
        {
            if (!sections.TryGetValue(address, out var list)) sections[address] = list = [];
            if (list.Count == 0 || list[^1] != section) list.Add(section);
        }
    }

    // 经仅含 return 的块退出，不能因此跳过进入该块时才开始的异常区域。
    public bool CanReturnThrough(ulong from, ulong target) => !sections.TryGetValue(target, out var through)
        || sections.TryGetValue(from, out var source) && through.All(source.Contains);

    public bool Same(ulong left, ulong right)
    {
        if (!sections.TryGetValue(left, out var a)) return !sections.ContainsKey(right);
        return sections.TryGetValue(right, out var b) && a.SequenceEqual(b);
    }
}

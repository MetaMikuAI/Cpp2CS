namespace Cpp2CS.Facts;

/// <summary>编译器局部守卫的归属来自匹配的局部对象声明。普查与重定位可提供反例；原位读与置位另从实际 CFG 核对。</summary>
public sealed class MethodGuardOwners
{
    private readonly ICodeScan scan;
    private readonly TargetDataLayout layout;
    private readonly Dictionary<ulong, List<CodeRef>> candidates = [];
    private readonly HashSet<ulong> relocated = [];

    public MethodGuardOwners(ICodeScan scan, TargetDataLayout layout)
    {
        this.scan = scan;
        this.layout = layout;
        var image = scan.Functions.Image;
        if (image.MethodGuardSymbols.Count == 0) return;
        foreach (var target in image.RelocatedPointerTargets())
            if (image.MethodGuardSymbols.ContainsKey(target)) relocated.Add(target);
        foreach (var reference in scan.All)
        {
            for (var offset = 0; offset < Math.Max(1, (int)reference.Size); offset++)
            {
                var address = reference.Target + (ulong)offset;
                if (!image.MethodGuardSymbols.ContainsKey(address)) continue;
                if (!candidates.TryGetValue(address, out var refs)) candidates[address] = refs = [];
                refs.Add(reference);
            }
        }
    }

    // 当前方法的独占读写已从 CFG 核对。符号归属还需排除其他方法和重定位持有该地址。
    public string? DeclaredOwner(ulong entry, ulong flag, ulong read, ulong set)
    {
        var image = scan.Functions.Image;
        if (!image.MethodGuardSymbols.TryGetValue(flag, out var declaration) || declaration.Entry != entry
            || scan.Functions.At(entry) is not { Region: CodeRegion.Managed } range || range.Start != entry || range.Size != declaration.Size
            || relocated.Contains(flag)) return null;
        var expectedRead = new CodeRef(read, flag, RefKind.Load, 1);
        var expectedSet = new CodeRef(set, flag, RefKind.Store, 1);
        var flagByte = MemoryRange.ImageBytes(layout, flag, 1);
        if (candidates.TryGetValue(flag, out var fast))
            foreach (var candidate in fast)
            {
                if (candidate == expectedRead || candidate == expectedSet) continue;
                // 线性配对可能来自另一臂。仅当这条指令在所有来路都访问另一地址时，才能排除该冲突。
                if (scan.Functions.At(candidate.Site) is not { } containing) return null;
                var proved = scan.FixedDataReferences(containing.Start)
                    .Where(r => r.Site == candidate.Site && r.Kind == candidate.Kind && r.Size == candidate.Size).ToArray();
                if (proved.Length != 1 || Overlaps(proved[0])) return null;
            }
        return declaration.Source;

        bool Overlaps(CodeRef r) => !MemoryRange.ImageBytes(layout, r.Target, Math.Max(1, (int)r.Size)).Disjoint(flagByte);
    }
}

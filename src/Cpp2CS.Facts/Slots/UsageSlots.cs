
namespace Cpp2CS.Facts;

/// <summary>一个运行时元数据槽位（v27+ 全局变量，初值为编码令牌，运行时替换为指针）。</summary>
/// <summary>LoadingFunctions：直接读取槽位内容的函数数；AddressingFunctions：取得槽位地址（经只读重定位指针槽或取址引用）的函数数。</summary>
public sealed record UsageSlot(ulong Address, Usage Usage, int LoadingFunctions, int AddressingFunctions)
{
    public bool HasDirectWrite { get; init; }

    // 登记描述的是初值。直接写者可改变槽内容，按文本驻留则可能合并两个实际的字符串对象。
    public bool CanRepresentValue(ProgramModel model) => !HasDirectWrite && model.PreservesLiteralIdentity(Usage);
}

/// <summary>
/// 元数据槽位表。以托管代码对槽位的引用为锚：被引用且初值能按 ((kind&lt;&lt;29)|(index&lt;&lt;1))+1 解码的位置即槽位。
/// PIC 映像可经只读重定位指针槽读出槽位地址，再把槽位地址交给初始化 helper 或从中读取运行时指针；
/// 因此引用分为直接访问槽位与经只读重定位指针槽间接取址两类。
/// 另对可写数据节逐字扫描可解码的值，用于核对（只被扫描到而无代码引用的，单独列出，不并入槽位表）。
/// </summary>
public sealed class UsageSlots
{
    public required IReadOnlyDictionary<ulong, UsageSlot> Slots { get; init; }
    /// <summary>可写数据中可解码、但没有托管代码引用的位置。</summary>
    public required IReadOnlyDictionary<ulong, Usage> UnreferencedDecodable { get; init; }
    /// <summary>调用目标 → 调用前确实将槽地址放入首个参数寄存器的调用点数（含经只读重定位指针槽）。</summary>
    public required IReadOnlyDictionary<ulong, int> SlotAddressBeforeCall { get; init; }

    public UsageSlot? At(ulong address) => Slots.GetValueOrDefault(address);

    public static UsageSlots Build(ProgramModel model, IFunctionDirectory map, ICodeScan scan)
    {
        var image = model.Image;
        var layout = model.DataLayout;
        var size = (ulong)layout.PointerSize;
        var candidates = new Dictionary<ulong, Usage>();
        var fileData = image.Ranges.Where(r => r.Writable && !r.Executable && r.FileSize >= size).ToArray();
        foreach (var section in image.Sections.Where(s => s.Size >= size && s.Type != 8 && !s.Executable && (s.Flags & 1) != 0))
        {
            // 在可写文件映射中扫描每个完整的指针字。候选表只保留能解码的条目，零填充没有磁盘令牌。
            foreach (var range in fileData)
            {
                var start = Math.Max(section.Address, range.Address);
                var end = Math.Min(checked(section.Address + section.Size), checked(range.Address + range.FileSize));
                if (start >= end || end - start < size) continue;
                var padding = (size - start % size) % size;
                for (var offset = padding; offset <= end - start - size; offset += size)
                {
                    var address = start + offset;
                    if (model.WritableUsageAt(address) is { } usage)
                        candidates[address] = usage;
                }
            }
        }

        ulong? SlotOf(CodeRef reference)
        {
            if (reference.Kind is not (RefKind.Load or RefKind.Address)) return null;
            var target = reference.Target;
            if (reference.Kind == RefKind.Load && reference.Size == size && image.IsReadOnlyRelocatedPointerSlot(target))
            {
                if (reference.LoadedPointer(image) is not { } pointer) return null;
                target = pointer;
            }
            return candidates.ContainsKey(target) ? target : null;
        }

        var loads = new Dictionary<ulong, HashSet<int>>();
        var addresses = new Dictionary<ulong, HashSet<int>>();
        var beforeCall = new Dictionary<ulong, int>();
        for (var i = 0; i < map.Functions.Count; i++)
        {
            if (map.Functions[i].Region != CodeRegion.Managed) continue;
            var refs = scan.Of(i);
            for (var k = 0; k < refs.Length; k++)
            {
                var r = refs[k];
                if (r.Kind == RefKind.Call)
                {
                    for (var j = k - 1; j >= 0 && j >= k - 4; j--)
                    {
                        if (refs[j].Kind is RefKind.Call or RefKind.TailCall) break;
                        if (SlotOf(refs[j]) is { } slotArgument && scan.PassesAddressAsFirstArgument(refs[j], slotArgument, r.Site, map.Functions[i]))
                        {
                            beforeCall[r.Target] = beforeCall.GetValueOrDefault(r.Target) + 1;
                            break;
                        }
                    }
                    continue;
                }
                if (SlotOf(r) is not { } slot) continue;
                // 经只读重定位指针槽或取址引用得到的是槽位地址；直接读槽位得到的是槽位内容。
                var bucket = r.Kind == RefKind.Load && slot == r.Target ? loads : addresses;
                if (!bucket.TryGetValue(slot, out var set)) bucket[slot] = set = [];
                set.Add(i);
            }
        }

        // 注册实体可以被动态解析器写入；机器扫描中出现针对槽字节的定址 store 则是另外一个实际写者。
        var written = new HashSet<ulong>();
        foreach (var reference in scan.All)
            if (reference.Kind == RefKind.Store)
                for (ulong offset = 0; offset < reference.Size; )
                {
                    var at = reference.Target + offset;
                    var aligned = layout.PointerSlotStart(at);
                    if (candidates.ContainsKey(aligned)) written.Add(aligned);
                    offset += size - (at - aligned);
                }
        var slots = new Dictionary<ulong, UsageSlot>();
        foreach (var target in loads.Keys.Concat(addresses.Keys).Distinct())
            slots[target] = new(target, candidates[target], loads.GetValueOrDefault(target)?.Count ?? 0, addresses.GetValueOrDefault(target)?.Count ?? 0) { HasDirectWrite = written.Contains(target) };

        var unreferenced = candidates.Where(p => !slots.ContainsKey(p.Key) && image.RelocatedPointer(p.Key) is null)
            .ToDictionary();
        return new UsageSlots { Slots = slots, UnreferencedDecodable = unreferenced, SlotAddressBeforeCall = beforeCall };
    }

    public void Check(FactChecks checks, Registrations registrations)
    {
        checks.Info("usage.slots", Slots.Count, "被托管代码引用的元数据槽位，按种类：" + string.Join("，",
            Slots.Values.GroupBy(s => s.Usage.Kind).OrderBy(g => g.Key).Select(g => $"{g.Key}={g.Count()}")) +
            $"；只取地址（含经只读重定位指针槽）的 {Slots.Values.Count(s => s.LoadingFunctions == 0)} 个，有直接读取的 {Slots.Values.Count(s => s.LoadingFunctions > 0)} 个");
        checks.Add("usage.unreferenced-decodable", "Warning", Slots.Count + UnreferencedDecodable.Count,
            UnreferencedDecodable.OrderBy(p => p.Key).Select(p => $"0x{p.Key:x} {p.Value}").ToArray(),
            "可写数据中能解码为令牌、但托管代码不引用的位置（死槽位或偶然值）：" + string.Join("，",
                UnreferencedDecodable.Values.GroupBy(u => u.Kind).OrderBy(g => g.Key).Select(g => $"{g.Key}={g.Count()}")));
        if (registrations.MetadataUsageSlots.Count > 0)
        {
            var listed = registrations.MetadataUsageSlots.ToHashSet();
            checks.Add("usage.registration-list", "Error", listed.Count,
                Slots.Keys.Where(k => !listed.Contains(k)).Select(k => $"0x{k:x}").ToArray(), "代码引用的槽位都在 metadataUsages 表中");
        }
        else checks.Info("usage.registration-list", 0, "metadataRegistration.metadataUsages 为空（v27+ 槽位只以编码初值存在）");
    }
}

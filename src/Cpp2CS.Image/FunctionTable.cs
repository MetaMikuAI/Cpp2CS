using System.Buffers.Binary;
using System.Text;

namespace Cpp2CS.Image;

/// <summary>展开记录未解析。End 为可单独核实的半开终点；缺少终点时只标记 Start。</summary>
public sealed record SkippedUnwindEntry(ulong Start, ulong? End, string Reason)
{
    internal ulong Last => End is { } end ? end - 1 : Start;
}

/// <summary>
/// 全量函数边界表。一次构建，之后按地址查询。
/// 只接受展开表（FDE / RUNTIME_FUNCTION）给出的边界；符号候选不作为已核实边界。
/// </summary>
public sealed class FunctionTable
{
    private readonly FunctionRange[] ranges;
    private readonly Lazy<(FunctionRange Range, FunctionRange Root)[]> parts;
    private readonly ulong[] skippedStarts;
    private readonly SkippedUnwindEntry[] skippedCovering;

    private FunctionTable(FunctionRange[] ranges, string source, IReadOnlyList<SkippedUnwindEntry>? skippedEntries = null)
    {
        this.ranges = ranges;
        Source = source;
        parts = new(() => ranges.SelectMany(root => root.Fragments.Prepend(root).Select(range => (Range: range, Root: root)))
            .OrderBy(p => p.Range.Start).ToArray());
        SkippedEntries = skippedEntries ?? [];
        // 忽略记录可能与其他忽略记录重叠；每个起点保存此前能覆盖最远地址的那条记录。
        var ordered = SkippedEntries.GroupBy(e => e.Start).OrderBy(g => g.Key).Select(g => g.MaxBy(e => e.Last)!).ToArray();
        skippedStarts = ordered.Select(e => e.Start).ToArray();
        skippedCovering = new SkippedUnwindEntry[ordered.Length];
        for (var i = 0; i < ordered.Length; i++)
            skippedCovering[i] = i != 0 && skippedCovering[i - 1].Last > ordered[i].Last ? skippedCovering[i - 1] : ordered[i];
    }

    public string Source { get; }

    public IReadOnlyList<FunctionRange> Ranges => ranges;

    /// <summary>按物理地址排序的展开表区间，每个片段关联其所属的主展开条目。</summary>
    public IReadOnlyList<(FunctionRange Range, FunctionRange Root)> Parts => parts.Value;

    /// <summary>构建过程中跳过的 FDE/RUNTIME_FUNCTION 条目数及其原因，用于报告边界覆盖缺口。</summary>
    public IReadOnlyList<string> Skipped { get; private init; } = [];
    public IReadOnlyList<SkippedUnwindEntry> SkippedEntries { get; }

    public SkippedUnwindEntry? SkippedAt(ulong address)
    {
        var i = Array.BinarySearch(skippedStarts, address);
        if (i < 0) i = ~i - 1;
        return i >= 0 && address <= skippedCovering[i].Last ? skippedCovering[i] : null;
    }

    public static FunctionTable Build(ImageDocument image)
    {
        if (image.Format == BinaryFormat.Elf64) return Elf(image);
        return Pe(image);
    }

    /// <summary>返回命中区间的主展开条目，区间之间的空隙返回 null。</summary>
    public FunctionRange? At(ulong address) => Locate(address)?.Root;

    /// <summary>同时返回实际命中的半开区间及其主条目。</summary>
    public (FunctionRange Range, FunctionRange Root)? Locate(ulong address)
    {
        var index = parts.Value;
        var low = 0;
        var high = index.Length - 1;
        while (low <= high)
        {
            var middle = low + (high - low) / 2;
            var range = index[middle].Range;
            if (address < range.Start) { high = middle - 1; continue; }
            if (address >= range.End) { low = middle + 1; continue; }
            return index[middle];
        }
        return null;
    }

    /// <summary>取地址之后的下一个主展开条目。</summary>
    public FunctionRange? Next(ulong address)
    {
        var low = 0;
        var high = ranges.Length - 1;
        var found = -1;
        while (low <= high)
        {
            var middle = low + (high - low) / 2;
            if (ranges[middle].Start > address) { found = middle; high = middle - 1; }
            else low = middle + 1;
        }
        return found < 0 ? null : ranges[found];
    }

    private static FunctionTable Elf(ImageDocument image)
    {
        if (image.EhFrameHeader is not { } header)
            throw new InvalidDataException("ELF 没有 PT_GNU_EH_FRAME；无法核实函数边界");
        var prefix = image.Read(header, 12);
        if (!prefix[..4].SequenceEqual(new byte[] { 1, 0x1b, 0x03, 0x3b }))
            throw new NotSupportedException($"未支持的 .eh_frame_hdr 编码：{Convert.ToHexString(prefix[..4])}");
        var count = BinaryPrimitives.ReadUInt32LittleEndian(prefix[8..]);
        var entries = image.Read(header + 12, checked((int)count * 8));
        var ranges = new List<FunctionRange>(checked((int)count));
        var skipped = new List<string>();
        var rejected = new List<SkippedUnwindEntry>();
        ulong? previousStart = null;
        for (var i = 0; i < count; i++)
        {
            var entry = header + 12 + (ulong)i * 8;
            var start = PcRelative(image, entry, header);
            var fde = PcRelative(image, entry + 4, header);
            if (previousStart is { } lower && start < lower)
                throw new InvalidDataException($".eh_frame_hdr 二分表未按 PC 升序：0x{start:x} < 0x{lower:x}");
            previousStart = start;
            ParseFde(image, start, fde, ranges, skipped, rejected);
        }
        var ordered = ranges.OrderBy(r => r.Start).ToArray();
        for (var i = 1; i < ordered.Length; i++)
            if (ordered[i].Start < ordered[i - 1].End)
                throw new InvalidDataException($"FDE 范围重叠：{ordered[i - 1].Describe()} 与 {ordered[i].Describe()}");
        return new(ordered, ".eh_frame_hdr", rejected) { Skipped = skipped };
    }

    // 单个 FDE：只接受 [start, start+range) 与 CIE 增强信息均已核实的条目。
    private static void ParseFde(ImageDocument image, ulong start, ulong fde, List<FunctionRange> ranges,
        List<string> skipped, List<SkippedUnwindEntry> rejected)
    {
        void Skip(string reason, ulong? end = null, ulong? conflictingStart = null)
        {
            skipped.Add(reason);
            rejected.Add(new(start, end, reason));
            if (conflictingStart is { } other) rejected.Add(new(other, null, reason));
        }

        var head = image.Read(fde, 12);
        var length = BinaryPrimitives.ReadUInt32LittleEndian(head);
        if (length is 0 or 0xffffffff) { Skip($"0x{fde:x}: 不支持的 FDE 长度 {length}"); return; }
        var ciePointer = BinaryPrimitives.ReadUInt32LittleEndian(head[4..]);
        var cie = checked(fde + 4 - ciePointer);
        var cieLength = BinaryPrimitives.ReadUInt32LittleEndian(image.Read(cie, 4));
        if (cieLength is 0 or > 4096) { Skip($"0x{fde:x}: CIE 长度 {cieLength} 不可用"); return; }
        var cieData = image.Read(cie, checked((int)cieLength + 4));
        if (BinaryPrimitives.ReadUInt32LittleEndian(cieData[4..]) != 0 || cieData[8] != 1)
        {
            Skip($"0x{fde:x}: 不支持的 CIE 版本 {BinaryPrimitives.ReadUInt32LittleEndian(cieData[4..])}/{cieData[8]}");
            return;
        }
        var cieEnd = Array.IndexOf(cieData.ToArray(), (byte)0, 9);
        if (cieEnd < 0) { Skip($"0x{fde:x}: CIE 增强字符串未终止"); return; }
        var augmentation = Encoding.ASCII.GetString(cieData[9..cieEnd]);
        if (augmentation is not ("zR" or "zPLR"))
        {
            Skip($"0x{fde:x}: CIE 增强 {augmentation} 含有未解析的异常信息");
            return;
        }
        var offset = cieEnd + 1;
        SkipLeb(cieData, ref offset);
        SkipLeb(cieData, ref offset);
        SkipLeb(cieData, ref offset);
        var augmentationSize = cieData[offset++];
        byte lsdaEncoding = 0xff;
        if (augmentation == "zPLR")
        {
            var personalityEncoding = cieData[offset];
            int personalitySize = personalityEncoding switch { 0x9b => 4, 0x9c => 8, _ => 0 };
            if (personalitySize == 0 || augmentationSize != 1 + personalitySize + 2)
            {
                Skip($"0x{fde:x}: 不支持的 personality 编码 0x{personalityEncoding:x2}/{augmentationSize}");
                return;
            }
            offset += 1 + personalitySize;
            lsdaEncoding = cieData[offset++];
            if (lsdaEncoding is not (0x1b or 0x1c)) { Skip($"0x{fde:x}: 不支持的 LSDA 编码 0x{lsdaEncoding:x2}"); return; }
        }
        else if (augmentationSize != 1) { Skip($"0x{fde:x}: 不支持的 CIE 增强长度 {augmentationSize}"); return; }
        if (cieData[offset] != 0x1b) { Skip($"0x{fde:x}: 不支持的 FDE 指针编码 0x{cieData[offset]:x2}"); return; }
        var declaredStart = checked((ulong)((long)fde + 8 + image.ReadI32(fde + 8)));
        var range = BinaryPrimitives.ReadUInt32LittleEndian(image.Read(fde + 12, 4));
        if (declaredStart != start)
        {
            Skip($"0x{fde:x}: FDE 起点 0x{declaredStart:x} 与二分表 0x{start:x} 不一致",
                conflictingStart: length >= 8 ? declaredStart : null);
            return;
        }
        if (range == 0) { Skip($"0x{fde:x}: FDE 范围为零"); return; }
        if (!image.IsExecutable(start))
        {
            Skip($"0x{fde:x}: 起点 0x{start:x} 不在可执行映射内");
            return;
        }
        if (lsdaEncoding == 0xff)
        {
            ranges.Add(new(start, checked(start + range), BoundaryEvidence.EhFrame, null) { ElfFrameDescription = fde });
            return;
        }
        var lsdaSize = lsdaEncoding == 0x1b ? 4 : 8;
        var augmentationBytes = image.Read(fde + 16, 1 + lsdaSize);
        if (augmentationBytes[0] != lsdaSize)
        {
            var mapping = image.Resolve(start);
            ulong? end = length >= 12 && mapping.Kind == AddressKind.FileBacked && range <= mapping.AvailableBytes
                ? checked(start + range) : null;
            Skip($"0x{fde:x}: 不支持的 FDE LSDA 增强长度 {augmentationBytes[0]}", end);
            return;
        }
        long lsdaRel = lsdaSize == 4
            ? BinaryPrimitives.ReadInt32LittleEndian(augmentationBytes[1..])
            : BinaryPrimitives.ReadInt64LittleEndian(augmentationBytes[1..]);
        var lsda = checked((ulong)((long)fde + 17 + lsdaRel));
        var regions = ExceptionTable.Read(image, lsda, start, checked(start + range));
        ranges.Add(new(start, checked(start + range), BoundaryEvidence.EhFrame, null) { ExceptionRegions = regions, ElfFrameDescription = fde });
    }

    private static void SkipLeb(ReadOnlySpan<byte> data, ref int offset)
    {
        var count = 0;
        while (offset < data.Length && (data[offset++] & 0x80) != 0)
            if (++count > 9)
                throw new InvalidDataException("CIE 中的 LEB128 超出范围");
    }

    private static ulong PcRelative(ImageDocument image, ulong at, ulong origin) =>
        checked((ulong)((long)origin + image.ReadI32(at)));

    private sealed record PdataEntry(ulong Start, ulong End, ulong Unwind);

    private static FunctionTable Pe(ImageDocument image)
    {
        if (image.ExceptionDirectory is not { } directory)
            return new([], ".pdata") { Skipped = ["PE 没有异常目录，未取得展开区间"] };
        if (directory.Size % 12 != 0) throw new InvalidDataException($"PE 异常目录长度 {directory.Size} 不是 12 的倍数");
        var count = checked((int)(directory.Size / 12));
        var raw = image.Read(directory.Address, checked(count * 12));
        var entries = new List<PdataEntry>(count);
        var skipped = new List<string>();
        var rejected = new List<SkippedUnwindEntry>();
        void Skip(PdataEntry row, string reason, bool mapped = false)
        {
            skipped.Add(reason);
            rejected.Add(new(row.Start, mapped ? row.End : null, reason));
        }
        for (var i = 0; i < count; i++)
        {
            var entry = Entry(image, raw.Slice(i * 12, 12));
            if (entries.Count > 0 && entry.Start < entries[^1].Start)
                throw new InvalidDataException($".pdata 未按入口升序：0x{entry.Start:x} < 0x{entries[^1].Start:x}");
            if (entry.End <= entry.Start) { Skip(entry, $"0x{entry.Start:x}: 范围终点 0x{entry.End:x} 非正向"); continue; }
            var mapping = image.Resolve(entry.Start);
            if (mapping is not { Kind: AddressKind.FileBacked, Range.Executable: true }
                || entry.End - entry.Start > mapping.AvailableBytes)
            {
                Skip(entry, $"0x{entry.Start:x}..0x{entry.End:x}: 区间未完整落在可执行的文件映射内");
                continue;
            }
            if ((entry.Unwind & 1) != 0) { Skip(entry, $"0x{entry.Start:x}: 间接 UNWIND_INFO 未支持", mapped: true); continue; }
            if (image.Resolve(entry.Unwind).Kind != AddressKind.FileBacked)
            {
                Skip(entry, $"0x{entry.Start:x}: UNWIND_INFO 0x{entry.Unwind:x} 未映射", mapped: true);
                continue;
            }
            entries.Add(entry);
        }
        for (var i = 1; i < entries.Count; i++)
            if (entries[i].Start < entries[i - 1].End)
                throw new InvalidDataException($".pdata 范围重叠：0x{entries[i - 1].Start:x}..0x{entries[i - 1].End:x} 与 0x{entries[i].Start:x}");

        // UNWIND_INFO 第 0 字节：低 3 位版本，高 5 位标志（1 EHANDLER，2 UHANDLER，4 CHAININFO）。
        // 展开码数组按偶数个槽位对齐，其后是处理例程 RVA，或者（CHAININFO 时）上级 RUNTIME_FUNCTION。
        // 链式条目是同一函数的后续片段，不能当作独立函数入口。
        var byStart = entries.ToDictionary(e => e.Start);
        var roots = new List<PdataEntry>();
        var fragments = new Dictionary<ulong, List<FunctionRange>>();
        foreach (var entry in entries)
        {
            var root = entry;
            for (var depth = 0; (Flags(image, root.Unwind) & 4) != 0; depth++)
            {
                if (depth > 32) throw new InvalidDataException($"0x{entry.Start:x}: UNWIND_INFO 链过深或成环");
                var parent = Entry(image, image.Read(Trailer(image, root.Unwind), 12));
                if (!byStart.TryGetValue(parent.Start, out var listed) || listed != parent)
                    throw new InvalidDataException($"0x{root.Start:x}: 链式 UNWIND_INFO 指向的 0x{parent.Start:x} 不是 .pdata 条目");
                root = listed;
            }
            if (root == entry) { roots.Add(entry); continue; }
            if (!fragments.TryGetValue(root.Start, out var list)) fragments[root.Start] = list = [];
            list.Add(new(entry.Start, entry.End, BoundaryEvidence.Pdata, "chained") { WindowsUnwindInfo = entry.Unwind });
        }

        var ranges = new FunctionRange[roots.Count];
        for (var i = 0; i < roots.Count; i++)
        {
            var root = roots[i];
            ulong? handler = null;
            ulong? data = null;
            if ((Flags(image, root.Unwind) & 3) != 0)
            {
                var trailer = Trailer(image, root.Unwind);
                handler = checked(image.PreferredBase + image.ReadU32(trailer));
                data = trailer + 4;
                if (!image.IsExecutable(handler.Value))
                    throw new InvalidDataException($"0x{root.Start:x}: 异常处理例程 0x{handler:x} 不在可执行映射内");
            }
            ranges[i] = new(root.Start, root.End, BoundaryEvidence.Pdata, null)
            {
                Fragments = fragments.TryGetValue(root.Start, out var list) ? list.ToArray() : [],
                Handler = handler,
                HandlerData = data,
                WindowsUnwindInfo = root.Unwind,
            };
        }
        return new(ranges, ".pdata", rejected) { Skipped = skipped };
    }

    private static PdataEntry Entry(ImageDocument image, ReadOnlySpan<byte> raw) => new(
        checked(image.PreferredBase + BinaryPrimitives.ReadUInt32LittleEndian(raw)),
        checked(image.PreferredBase + BinaryPrimitives.ReadUInt32LittleEndian(raw[4..])),
        checked(image.PreferredBase + BinaryPrimitives.ReadUInt32LittleEndian(raw[8..])));

    private static int Flags(ImageDocument image, ulong unwind)
    {
        var header = image.Read(unwind, 4);
        if ((header[0] & 7) is not (1 or 2)) throw new NotSupportedException($"UNWIND_INFO 0x{unwind:x} 版本 {header[0] & 7} 未支持");
        var flags = header[0] >> 3;
        if ((flags & ~7) != 0 || (flags & 4) != 0 && (flags & 3) != 0)
            throw new InvalidDataException($"UNWIND_INFO 0x{unwind:x} 标志 0x{flags:x} 无法解析");
        var trailerBytes = (flags & 4) != 0 ? 12 : (flags & 3) != 0 ? 4 : 0;
        image.Read(unwind, checked((int)(Trailer(image, unwind) - unwind) + trailerBytes));
        return flags;
    }

    private static ulong Trailer(ImageDocument image, ulong unwind) =>
        checked(unwind + 4 + (ulong)((image.Read(unwind, 4)[2] + 1) & ~1) * 2);
}

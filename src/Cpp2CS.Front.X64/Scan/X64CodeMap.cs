using Iced.Intel;

namespace Cpp2CS.Front.X64;

using IcedOpKind = Iced.Intel.OpKind;

/// <summary>
/// x86_64 全量代码地图：由展开信息（ELF .eh_frame FDE 或 PE .pdata RUNTIME_FUNCTION）建立函数边界，
/// 合并连续链式片段，补充 ELF PLT / PE IAT 导入桩、无展开信息但被引用的入口（如 Win64 叶函数），以及可执行节空隙归类。
/// </summary>
public sealed class X64CodeMap : ICodeMap
{
    private static readonly IReadOnlyDictionary<ulong, ErratumPatch> EmptyPatches = new Dictionary<ulong, ErratumPatch>();
    private readonly (ImageSection Section, ReadOnlyMemory<byte> Bytes)[] code;
    private readonly CodeFunction[] functions;
    private readonly ulong[] starts;
    private readonly (ulong Start, ulong End, int FunctionIndex)[] nonContiguousFragments;

    public ImageDocument Image { get; }
    public IReadOnlyList<CodeFunction> Functions => functions;
    public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => code;
    public IReadOnlyDictionary<ulong, ErratumPatch> Patches => EmptyPatches;
    public IReadOnlyList<CodeGap> Gaps { get; }
    public IReadOnlyList<string> UnwindSkipped { get; }
    public IReadOnlyList<string> FdeSkipped => UnwindSkipped;
    /// <summary>没有展开信息但被引用的入口：入口地址 → 引用来源。</summary>
    public IReadOnlyDictionary<ulong, string> ReferencedWithoutUnwind { get; }
    public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => ReferencedWithoutUnwind;
    /// <summary>Win64 PE ABI 允许不修改栈指针的叶函数不生成 .pdata 展开条目。</summary>
    public bool AllowsLeafFunctionsWithoutUnwind => Image.Format == BinaryFormat.Pe64;

    public uint? Word(ulong pc) => null;

    private X64CodeMap(
        ImageDocument image,
        (ImageSection Section, ReadOnlyMemory<byte> Bytes)[] code,
        CodeFunction[] functions,
        CodeGap[] gaps,
        IReadOnlyList<string> skipped,
        Dictionary<ulong, string> referenced)
    {
        Image = image;
        this.code = code;
        this.functions = functions;
        starts = functions.Select(f => f.Start).ToArray();
        var frags = new List<(ulong Start, ulong End, int FunctionIndex)>();
        for (var i = 0; i < functions.Length; i++)
            foreach (var frag in functions[i].Fragments)
                frags.Add((frag.Start, frag.End, i));
        frags.Sort((a, b) => a.Start.CompareTo(b.Start));
        nonContiguousFragments = frags.ToArray();
        Gaps = gaps;
        UnwindSkipped = skipped;
        ReferencedWithoutUnwind = referenced;
    }

    public int IndexOf(ulong address)
    {
        var i = Array.BinarySearch(starts, address);
        if (i < 0) i = ~i - 1;
        if (i >= 0 && address >= functions[i].Start && address < functions[i].End) return i;
        if (nonContiguousFragments.Length > 0)
        {
            var lo = 0;
            var hi = nonContiguousFragments.Length - 1;
            while (lo <= hi)
            {
                var mid = lo + (hi - lo) / 2;
                var f = nonContiguousFragments[mid];
                if (address < f.Start) hi = mid - 1;
                else if (address >= f.End) lo = mid + 1;
                else return f.FunctionIndex;
            }
        }
        return -1;
    }

    public CodeFunction? At(ulong address) => IndexOf(address) is var i and >= 0 ? functions[i] : null;

    public bool IsEntry(ulong address) => Array.BinarySearch(starts, address) >= 0;

    public int EntryIndex(ulong address) => Array.BinarySearch(starts, address) is var i and >= 0 ? i : -1;

    public CodeRegion RegionOf(ulong address) => Region(Image.SectionAt(address));

    public static CodeRegion Region(ImageSection? section) => section?.Name switch
    {
        "il2cpp" => CodeRegion.Managed,
        ".text" => CodeRegion.Runtime,
        ".plt" or ".plt.got" or ".plt.sec" => CodeRegion.Plt,
        _ => CodeRegion.Other,
    };

    /// <summary>读取指定可执行区间的原始字节；不在任何可执行节内时返回空。</summary>
    public ReadOnlySpan<byte> Slice(ulong start, ulong end)
    {
        if (end <= start) return [];
        foreach (var (section, bytes) in code)
            if (section.Contains(start) && end - section.Address <= section.Size)
                return bytes.Span.Slice(checked((int)(start - section.Address)), checked((int)(end - start)));
        return [];
    }

    public static X64CodeMap Build(ImageDocument image)
    {
        if (image.Architecture != Cpp2CS.Model.Architecture.X64)
            throw new NotSupportedException($"x64 前端仅支持 x86-64 映像；当前映像为 {image.Architecture}。");
        var code = image.Sections.Where(s => s.Executable).Select(s =>
        {
            var resolved = image.Resolve(s.Address);
            if (resolved.Kind != AddressKind.FileBacked || resolved.AvailableBytes < s.Size)
                throw new InvalidDataException($"可执行节 {s.Name} 未完整映射到文件");
            return (Section: s, Bytes: image.Bytes.Slice(checked((int)resolved.FileOffset!.Value), checked((int)s.Size)));
        }).ToArray();
        if (code.Length == 0) throw new InvalidDataException("没有可执行节");

        var table = FunctionTable.Build(image);
        var list = new List<CodeFunction>(table.Ranges.Count + 1024);
        foreach (var range in table.Ranges)
        {
            // PE UNW_FLAG_CHAININFO 产生的收缩包裹连续片段并入主区间终点，仅保留非连续碎片。
            var end = range.End;
            List<FunctionRange>? remainingFragments = null;
            if (range.Fragments.Length > 0)
            {
                foreach (var frag in range.Fragments.OrderBy(f => f.Start))
                {
                    if (frag.Start == end) end = frag.End;
                    else (remainingFragments ??= []).Add(frag);
                }
            }
            list.Add(new(range.Start, end, Region(image.SectionAt(range.Start)), range.Evidence)
            {
                ExceptionRegions = range.ExceptionRegions,
                PushedArguments = range.PushedArguments,
                ExceptionHandler = range.Handler,
                Fragments = remainingFragments?.ToArray() ?? [],
            });
        }

        ReadOnlySpan<byte> SectionSlice(ulong start, ulong end)
        {
            if (end <= start) return [];
            foreach (var (section, bytes) in code)
                if (section.Contains(start) && end - section.Address <= section.Size)
                    return bytes.Span.Slice(checked((int)(start - section.Address)), checked((int)(end - start)));
            return [];
        }

        // ELF x86_64 PLT：PLT0 占 16 字节（push [got+8]; jmp [got+16]; nop），其后每项 16 字节：
        // [endbr64;] jmp qword ptr [rip + got_slot]; push reloc_index; jmp PLT0
        ulong pltHeaderStart = 0, pltHeaderEnd = 0;
        if (image.Section(".plt") is { } plt)
        {
            pltHeaderStart = plt.Address;
            pltHeaderEnd = Math.Min(plt.Address + 16, plt.Address + plt.Size);
            for (var stub = plt.Address + 16; stub + 16 <= plt.Address + plt.Size; stub += 16)
            {
                var slice = SectionSlice(stub, stub + 16);
                if (!TryDecodePltSlot(stub, slice, out var slot))
                    throw new InvalidDataException($"x86_64 PLT 项 0x{stub:x} 不是标准间接跳转桩");
                var name = image.Imports.GetValueOrDefault(slot) ?? image.SymbolSlots.GetValueOrDefault(slot);
                list.Add(new(stub, stub + 16, CodeRegion.Plt, BoundaryEvidence.PltStub) { Import = name });
            }
        }
        // 兼容 .plt.got / .plt.sec（每项 8 或 16 字节，均为 [endbr64;] jmp qword ptr [rip + slot]）
        foreach (var extraName in new[] { ".plt.got", ".plt.sec" })
        {
            if (image.Section(extraName) is not { } extra) continue;
            var stride = extraName == ".plt.got" ? 8UL : 16UL;
            for (var stub = extra.Address; stub + stride <= extra.Address + extra.Size; stub += stride)
            {
                var slice = SectionSlice(stub, stub + stride);
                if (!TryDecodePltSlot(stub, slice, out var slot)) continue;
                var name = image.Imports.GetValueOrDefault(slot) ?? image.SymbolSlots.GetValueOrDefault(slot);
                list.Add(new(stub, stub + stride, CodeRegion.Plt, BoundaryEvidence.PltStub) { Import = name });
            }
        }
        list.Sort((a, b) => a.Start.CompareTo(b.Start));

        // 收集没有展开信息但被直接调用、尾调用、取址、重定位或导出引用的可执行入口。
        var coveredSpans = list
            .SelectMany(f => f.Fragments.Select(frag => (frag.Start, frag.End)).Prepend((f.Start, f.End)))
            .OrderBy(s => s.Start)
            .ToArray();
        var coveredStarts = coveredSpans.Select(s => s.Start).ToArray();
        bool Covered(ulong a)
        {
            var i = Array.BinarySearch(coveredStarts, a);
            if (i < 0) i = ~i - 1;
            return i >= 0 && a < coveredSpans[i].End;
        }
        bool InCode(ulong a) => code.Any(c => c.Section.Contains(a));

        var referenced = new Dictionary<ulong, string>();
        void Candidate(ulong target, string how)
        {
            if (Covered(target) || !InCode(target)) return;
            if (target >= pltHeaderStart && target < pltHeaderEnd) return;
            referenced.TryAdd(target, how);
        }

        // 仅解码已证实函数体内的指令，避免在变长指令空隙字节或 PE 内嵌跳转表数据上失步误报。
        void ScanSegment(ulong segStart, ulong segEnd, CodeFunction owner)
        {
            var bytes = SectionSlice(segStart, segEnd);
            if (bytes.IsEmpty) return;
            var reader = new ByteArrayCodeReader(bytes.ToArray());
            var decoder = Decoder.Create(64, reader, segStart);
            var end = segStart + (ulong)bytes.Length;
            var isPe = image.Format == BinaryFormat.Pe64;
            var sawImageBase = false;
            while (decoder.IP < end)
            {
                decoder.Decode(out var ins);
                if (ins.IsInvalid || ins.Length == 0) break;
                if (isPe)
                {
                    if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand && ins.IPRelativeMemoryAddress == image.PreferredBase)
                        sawImageBase = true;
                    else if (sawImageBase && ins.MemoryBase != Register.None && ins.MemoryIndex != Register.None && ins.MemoryDisplSize >= 4)
                    {
                        var tableAddr = unchecked(image.PreferredBase + ins.MemoryDisplacement32);
                        if (tableAddr > ins.NextIP && tableAddr < end) end = tableAddr;
                    }
                }
                if (ins.Mnemonic == Mnemonic.Call && ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                    Candidate(ins.NearBranchTarget, "call");
                else if (ins.Mnemonic == Mnemonic.Jmp && ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                {
                    if (!owner.Contains(ins.NearBranchTarget)) Candidate(ins.NearBranchTarget, "jmp");
                }
                else if (ins.IsJccShortOrNear || ins.Mnemonic is Mnemonic.Jrcxz or Mnemonic.Jecxz)
                {
                    if (!owner.Contains(ins.NearBranchTarget)) Candidate(ins.NearBranchTarget, "jcc");
                }
                else if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand)
                {
                    if (!owner.Contains(ins.IPRelativeMemoryAddress)) Candidate(ins.IPRelativeMemoryAddress, "lea");
                }
            }
        }

        void ScanRange(CodeFunction fn)
        {
            if (fn.Region == CodeRegion.Plt) return;
            ScanSegment(fn.Start, fn.End, fn);
            foreach (var frag in fn.Fragments) ScanSegment(frag.Start, frag.End, fn);
        }

        foreach (var fn in list) ScanRange(fn);
        foreach (var target in image.RelocatedPointerTargets()) Candidate(target, "reloc");
        if (image.Format == BinaryFormat.Pe64)
            foreach (var exportAddr in image.Exports.Values) Candidate(exportAddr, "export");

        // 递归补扫新发现的无展开函数，直到不动点（防止链式无展开桩/叶函数漏网）。
        var scannedRef = new HashSet<ulong>();
        while (true)
        {
            var pending = referenced.Keys.Where(k => !scannedRef.Contains(k)).Order().ToArray();
            if (pending.Length == 0) break;
            var allStarts = coveredStarts.Concat(referenced.Keys).Order().ToArray();
            foreach (var entry in pending)
            {
                scannedRef.Add(entry);
                var idx = Array.BinarySearch(allStarts, entry);
                var next = idx + 1 < allStarts.Length ? allStarts[idx + 1] : ulong.MaxValue;
                var section = code.First(c => c.Section.Contains(entry)).Section;
                var end = Math.Min(next, section.Address + section.Size);
                ScanRange(new(entry, end, Region(section), BoundaryEvidence.Reference));
            }
        }

        if (referenced.Count > 0)
        {
            var allStarts = coveredStarts.Concat(referenced.Keys).Order().ToArray();
            var promotedToPlt = new List<ulong>();
            foreach (var (entry, _) in referenced.OrderBy(p => p.Key))
            {
                var idx = Array.BinarySearch(allStarts, entry);
                var next = idx + 1 < allStarts.Length ? allStarts[idx + 1] : ulong.MaxValue;
                var section = code.First(c => c.Section.Contains(entry)).Section;
                var end = Math.Min(next, section.Address + section.Size);
                if (image.Format == BinaryFormat.Pe64)
                {
                    var slice = SectionSlice(entry, end);
                    if (TryDecodePeImportThunk(entry, slice, image.Imports, out var importName, out var thunkLength))
                    {
                        list.Add(new(entry, entry + (ulong)thunkLength, CodeRegion.Plt, BoundaryEvidence.PltStub) { Import = importName });
                        promotedToPlt.Add(entry);
                        continue;
                    }
                    end = TrimTrailingPadding(entry, slice);
                }
                list.Add(new(entry, end, Region(section), BoundaryEvidence.Reference));
            }
            foreach (var pltEntry in promotedToPlt) referenced.Remove(pltEntry);
            list.Sort((a, b) => a.Start.CompareTo(b.Start));
        }

        for (var i = 1; i < list.Count; i++)
            if (list[i].Start < list[i - 1].End)
                throw new InvalidDataException($"函数范围重叠：0x{list[i - 1].Start:x}..0x{list[i - 1].End:x} 与 0x{list[i].Start:x}");

        var gaps = new List<CodeGap>();
        foreach (var (start, end) in Uncovered(code, list))
        {
            string kind;
            if (start == pltHeaderStart && end == pltHeaderEnd)
                kind = "plt-header";
            else if (IsPadding(start, SectionSlice(start, end)))
                kind = "padding";
            else
                kind = "unexplained";
            gaps.Add(new(start, end, kind));
        }

        return new(image, code, list.ToArray(), gaps.ToArray(), table.Skipped, referenced);
    }

    private static bool TryDecodePltSlot(ulong stubAddress, ReadOnlySpan<byte> bytes, out ulong slot)
    {
        slot = 0;
        if (bytes.IsEmpty) return false;
        var reader = new ByteArrayCodeReader(bytes.ToArray());
        var decoder = Decoder.Create(64, reader, stubAddress);
        var limit = stubAddress + (ulong)bytes.Length;
        while (decoder.IP < limit)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) return false;
            if (ins.Mnemonic is Mnemonic.Endbr64 or Mnemonic.Nop) continue;
            if (ins.Code == Code.Jmp_rm64 && ins.IsIPRelativeMemoryOperand)
            {
                slot = ins.IPRelativeMemoryAddress;
                return true;
            }
            return false;
        }
        return false;
    }

    /// <summary>识别 PE 6 字节 IAT 间接跳转桩（jmp qword ptr [rip + iat_slot]，其后全为对齐填充）。</summary>
    private static bool TryDecodePeImportThunk(ulong entry, ReadOnlySpan<byte> bytes, IReadOnlyDictionary<ulong, string> imports,
        out string? importName, out int length)
    {
        importName = null;
        length = 0;
        if (bytes.IsEmpty) return false;
        var reader = new ByteArrayCodeReader(bytes.ToArray());
        var decoder = Decoder.Create(64, reader, entry);
        decoder.Decode(out var ins);
        if (ins.IsInvalid || ins.Length == 0 || ins.Code != Code.Jmp_rm64 || !ins.IsIPRelativeMemoryOperand)
            return false;
        if (!imports.TryGetValue(ins.IPRelativeMemoryAddress, out importName))
            return false;
        if (ins.Length < bytes.Length && !IsPadding(entry + (ulong)ins.Length, bytes[ins.Length..]))
            return false;
        length = ins.Length;
        return true;
    }

    /// <summary>裁剪 PE 无展开叶函数尾部的对齐填充（int3/nop），但保留紧随 call 之后的单条 int3 陷阱。</summary>
    private static ulong TrimTrailingPadding(ulong start, ReadOnlySpan<byte> bytes)
    {
        if (bytes.IsEmpty) return start;
        var reader = new ByteArrayCodeReader(bytes.ToArray());
        var decoder = Decoder.Create(64, reader, start);
        var limit = start + (ulong)bytes.Length;
        var lastRealEnd = start;
        var lastWasCall = false;
        while (decoder.IP < limit)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) return limit;
            if (ins.Mnemonic is Mnemonic.Nop or Mnemonic.Int3)
            {
                if (lastWasCall && ins.Mnemonic == Mnemonic.Int3)
                {
                    lastRealEnd = ins.NextIP;
                    lastWasCall = false;
                }
                continue;
            }
            lastRealEnd = ins.NextIP;
            lastWasCall = ins.Mnemonic == Mnemonic.Call;
        }
        return lastRealEnd > start ? lastRealEnd : limit;
    }

    private static bool IsPadding(ulong start, ReadOnlySpan<byte> bytes)
    {
        if (bytes.IsEmpty) return true;
        var reader = new ByteArrayCodeReader(bytes.ToArray());
        var decoder = Decoder.Create(64, reader, start);
        var limit = start + (ulong)bytes.Length;
        while (decoder.IP < limit)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) return false;
            if (ins.Mnemonic is not (Mnemonic.Nop or Mnemonic.Int3 or Mnemonic.Ud2)) return false;
        }
        return decoder.IP == limit;
    }

    private static List<(ulong Start, ulong End)> Uncovered((ImageSection Section, ReadOnlyMemory<byte> Bytes)[] code, List<CodeFunction> sorted)
    {
        var allSpans = sorted
            .SelectMany(f => f.Fragments.Select(frag => (frag.Start, frag.End)).Prepend((f.Start, f.End)))
            .OrderBy(s => s.Start)
            .ToArray();
        var result = new List<(ulong, ulong)>();
        foreach (var (section, _) in code)
        {
            var cursor = section.Address;
            var end = section.Address + section.Size;
            foreach (var f in allSpans)
            {
                if (f.End <= section.Address || f.Start >= end) continue;
                if (f.Start > cursor) result.Add((cursor, f.Start));
                cursor = Math.Max(cursor, f.End);
            }
            if (cursor < end) result.Add((cursor, end));
        }
        return result;
    }
}

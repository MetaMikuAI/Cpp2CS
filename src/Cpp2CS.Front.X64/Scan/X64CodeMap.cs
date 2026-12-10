using Iced.Intel;

namespace Cpp2CS.Front.X64;

using IcedOpKind = Iced.Intel.OpKind;

/// <summary>
/// x86_64 全量代码地图（W2 实现）：由展开信息（.eh_frame FDE）建立函数边界，
/// 补充 ELF PLT 导入桩、无展开信息但被引用的入口，以及可执行节空隙归类。
/// </summary>
public sealed class X64CodeMap : IFunctionDirectory
{
    private readonly (ImageSection Section, ReadOnlyMemory<byte> Bytes)[] code;
    private readonly CodeFunction[] functions;
    private readonly ulong[] starts;

    public ImageDocument Image { get; }
    public IReadOnlyList<CodeFunction> Functions => functions;
    public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => code;
    public IReadOnlyList<CodeGap> Gaps { get; }
    public IReadOnlyList<string> UnwindSkipped { get; }
    /// <summary>没有展开信息但被引用的入口：入口地址 → 引用来源。</summary>
    public IReadOnlyDictionary<ulong, string> ReferencedWithoutUnwind { get; }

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
        Gaps = gaps;
        UnwindSkipped = skipped;
        ReferencedWithoutUnwind = referenced;
    }

    public int IndexOf(ulong address)
    {
        var i = Array.BinarySearch(starts, address);
        if (i < 0) i = ~i - 1;
        return i >= 0 && functions[i].Contains(address) ? i : -1;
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
        if (image.Machine != ImageMachine.X64)
            throw new NotSupportedException($"x64 前端仅支持 x86-64 映像；当前映像为 {image.Machine}。");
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
            list.Add(new(range.Start, range.End, Region(image.SectionAt(range.Start)), range.Evidence)
            {
                ExceptionRegions = range.ExceptionRegions,
                Fragments = range.Fragments,
            });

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

        // 收集没有 FDE 但被直接调用、尾调用、取址或重定位引用的可执行入口。
        var sortedStarts = list.Select(f => f.Start).ToArray();
        int Owner(ulong a)
        {
            var i = Array.BinarySearch(sortedStarts, a);
            if (i < 0) i = ~i - 1;
            return i >= 0 && list[i].Contains(a) ? i : -1;
        }
        bool Covered(ulong a) => Owner(a) >= 0;
        bool InCode(ulong a) => code.Any(c => c.Section.Contains(a));

        var referenced = new Dictionary<ulong, string>();
        void Candidate(ulong target, string how)
        {
            if (Covered(target) || !InCode(target)) return;
            if (target >= pltHeaderStart && target < pltHeaderEnd) return;
            referenced.TryAdd(target, how);
        }

        // 仅解码已证实函数体内的指令，避免在变长指令空隙字节上失步误报。
        void ScanRange(CodeFunction fn)
        {
            if (fn.Region == CodeRegion.Plt) return;
            var bytes = SectionSlice(fn.Start, fn.End);
            if (bytes.IsEmpty) return;
            var reader = new ByteArrayCodeReader(bytes.ToArray());
            var decoder = Decoder.Create(64, reader, fn.Start);
            var end = fn.Start + (ulong)bytes.Length;
            while (decoder.IP < end)
            {
                decoder.Decode(out var ins);
                if (ins.IsInvalid || ins.Length == 0) break;
                if (ins.Mnemonic == Mnemonic.Call && ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                    Candidate(ins.NearBranchTarget, "call");
                else if (ins.Mnemonic == Mnemonic.Jmp && ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                {
                    if (!fn.Contains(ins.NearBranchTarget)) Candidate(ins.NearBranchTarget, "jmp");
                }
                else if (ins.IsJccShortOrNear || ins.Mnemonic is Mnemonic.Jrcxz or Mnemonic.Jecxz)
                {
                    if (!fn.Contains(ins.NearBranchTarget)) Candidate(ins.NearBranchTarget, "jcc");
                }
                else if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand)
                {
                    if (!fn.Contains(ins.IPRelativeMemoryAddress)) Candidate(ins.IPRelativeMemoryAddress, "lea");
                }
            }
        }

        foreach (var fn in list) ScanRange(fn);
        foreach (var target in image.RelocatedPointerTargets()) Candidate(target, "reloc");

        // 递归补扫新发现的无展开函数，直到不动点（防止链式无 FDE 桩漏网）。
        var scannedRef = new HashSet<ulong>();
        while (true)
        {
            var pending = referenced.Keys.Where(k => !scannedRef.Contains(k)).Order().ToArray();
            if (pending.Length == 0) break;
            var allStarts = sortedStarts.Concat(referenced.Keys).Order().ToArray();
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
            var allStarts = sortedStarts.Concat(referenced.Keys).Order().ToArray();
            foreach (var (entry, _) in referenced.OrderBy(p => p.Key))
            {
                var idx = Array.BinarySearch(allStarts, entry);
                var next = idx + 1 < allStarts.Length ? allStarts[idx + 1] : ulong.MaxValue;
                var section = code.First(c => c.Section.Contains(entry)).Section;
                var end = Math.Min(next, section.Address + section.Size);
                list.Add(new(entry, end, Region(section), BoundaryEvidence.Reference));
            }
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
        var result = new List<(ulong, ulong)>();
        foreach (var (section, _) in code)
        {
            var cursor = section.Address;
            var end = section.Address + section.Size;
            foreach (var f in sorted)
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

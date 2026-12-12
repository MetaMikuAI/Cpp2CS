using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;

namespace Cpp2CS.Image;

public sealed record ImageRange(string Name, ulong Address, long FileOffset, ulong FileSize, ulong MemorySize, bool Executable)
{
    public bool Writable { get; init; }
    public bool RetainsReadablePages { get; init; } = true;
}
public enum AddressKind { FileBacked, ZeroFill, Unmapped }
public sealed record AddressResolution(AddressKind Kind, ImageRange? Range, long? FileOffset, ulong AvailableBytes);
public sealed record CodeRelocation(ulong Address, int Size, string Kind, long RecordFileOffset);
/// <summary>节头表中的一节。Flags 为 ELF sh_flags（2 SHF_ALLOC，4 SHF_EXECINSTR）；PE 节以映射、可写和可执行权限换算。</summary>
public sealed record ImageSection(string Name, ulong Address, ulong Size, uint Type, ulong Flags)
{
    public bool Executable => (Flags & 4) != 0;
    public bool Writable => (Flags & 1) != 0;
    public bool Contains(ulong address) => address >= Address && address - Address < Size;
}
public sealed record RelocationTableSummary(string Name, string Format, long FileOffset, ulong Size, long Records, long Fixups, IReadOnlyDictionary<string, long> Kinds);

public sealed class ImageDocument
{
    private readonly byte[] bytes;
    private readonly Lazy<Version?> runtimeSeries;
    public Version? RuntimeSeries => runtimeSeries.Value;
    public ReadOnlyMemory<byte> Bytes => bytes;
    public string Sha256 { get; }
    public BinaryFormat Format { get; }
    public ImageMachine Machine { get; }
    public int PointerSize { get; }
    public ulong PreferredBase { get; }
    public IReadOnlyList<ImageRange> Ranges { get; }
    public IReadOnlyList<ImageRange> ExecutableRanges { get; }
    public IReadOnlyList<RelocationTableSummary> RelocationTables { get; }
    public IReadOnlyList<CodeRelocation> CodeRelocations { get; }
    private readonly int maximumRelocationSize;
    private (ulong Start, ulong End)[] startupWrites = [];
    private ImageSection? readOnlyRelocatedPointerSection;

    /// <summary>ELF PT_GNU_EH_FRAME 指向的 .eh_frame_hdr 虚拟地址。</summary>
    public ulong? EhFrameHeader { get; private init; }

    /// <summary>PE 异常目录（.pdata）的虚拟地址与长度。</summary>
    public (ulong Address, ulong Size)? ExceptionDirectory { get; private init; }

    /// <summary>PE 的导入地址槽与 Load Config 指定的 GuardCF 调度槽。</summary>
    public WindowsLoaderBindings? WindowsLoader { get; private set; }

    private IReadOnlyDictionary<ulong, ulong> pointerFixups = new Dictionary<ulong, ulong>();

    /// <summary>加载器重定位记录明确指定的指针；不把文件中的任意整数当作地址。</summary>
    public ulong? RelocatedPointer(ulong address) => pointerFixups.TryGetValue(address, out var target) ? target : null;

    /// <summary>重定位记录给出的全部指针值（可能重复）。</summary>
    public IEnumerable<ulong> RelocatedPointerTargets() => pointerFixups.Values;

    /// <summary>重定位指针：(指针所在地址, 指针值)。</summary>
    public IEnumerable<KeyValuePair<ulong, ulong>> RelocatedPointers => pointerFixups;

    /// <summary>引用外部动态符号的指针位置（GOT、JUMP_SLOT、PE IAT）。PE 的序号或已绑定槽保留所声明的 DLL。</summary>
    public IReadOnlyDictionary<ulong, string> Imports { get; private set; } = new Dictionary<ulong, string>();

    /// <summary>ELF DT_NEEDED 中声明的动态库名，不从导入符号名推测库名。</summary>
    public IReadOnlyList<string> NeededLibraries { get; private init; } = [];

    /// <summary>按符号重定位的指针位置及符号名，含已定义符号（如静态链接并导出的 libc++abi 经 PLT 引用）。</summary>
    public IReadOnlyDictionary<ulong, string> SymbolSlots { get; private init; } = new Dictionary<ulong, string>();

    /// <summary>有地址的节（ELF SHF_ALLOC 节、PE 节），按地址升序。</summary>
    public IReadOnlyList<ImageSection> Sections { get; private init; } = [];

    public ImageSection? Section(string name) => Sections.FirstOrDefault(s => s.Name == name);

    public ImageSection? SectionAt(ulong address) => Sections.FirstOrDefault(s => s.Contains(address));

    // 区间来自 ELF/PE 重定位、导入地址和 PE 启动绑定。只知道目标槽里的文件字节，不能推算加载器写入的值。
    public bool HasStartupWrite(ulong address, int size)
    {
        if (size <= 0) throw new ArgumentOutOfRangeException(nameof(size));
        var low = 0;
        var high = startupWrites.Length;
        while (low < high)
        {
            var middle = low + (high - low) / 2;
            if (startupWrites[middle].End <= address) low = middle + 1;
            else high = middle;
        }
        return low < startupWrites.Length && (startupWrites[low].Start <= address || startupWrites[low].Start - address < (ulong)size);
    }

    private bool ReadOnlyData(ulong address, int size, bool relocatedPointer)
    {
        var mapping = Resolve(address);
        if (size <= 0 || mapping.Kind != AddressKind.FileBacked || mapping.Range is not { RetainsReadablePages: true } range
            || mapping.AvailableBytes < (ulong)size
            || SectionAt(address) is not { Executable: false } section || section.Size - (address - section.Address) < (ulong)size
            || !relocatedPointer && (section.Writable || section.Name is ".got" or ".got.plt")) return false;
        return !range.Writable && !section.Writable || RelroRanges.Any(r => address >= r.Address
            && address - r.Address < r.Size && (ulong)size <= r.Size - (address - r.Address));
    }

    public string? ReadAsciiZ(ulong address, int limit, bool requireConstant = false)
    {
        var bytes = ReadUpTo(address, limit);
        var end = bytes.IndexOf((byte)0);
        return end > 0 && !bytes[..end].ContainsAnyExceptInRange((byte)0x20, (byte)0x7e)
            && (!requireConstant || IsConstantData(address, end + 1)) ? Encoding.ASCII.GetString(bytes[..end]) : null;
    }

    public bool IsConstantData(ulong address, int size) => WindowsLoader?.ImportProblem is null
        && ReadOnlyData(address, size, relocatedPointer: false) && !HasStartupWrite(address, size);

    public ulong? ReadConstantBits(ulong address, int width) =>
        width is 8 or 16 or 32 or 64 && IsConstantData(address, width / 8) ? ReadUnsigned(address, width) : null;

    public ulong? FixedReadOnlyPointer(ulong address) => address % (ulong)PointerSize == 0
        && RelocatedPointer(address) is { } pointer && !SymbolSlots.ContainsKey(address) && !Imports.ContainsKey(address)
        && ReadOnlyData(address, PointerSize, relocatedPointer: true) ? pointer : null;

    /// <summary>该地址是否为只经加载器重定位写入、初始化后只读的间接指针槽（如 ELF .got 中的 RELRO 重定位项）。</summary>
    public bool IsReadOnlyRelocatedPointerSlot(ulong address) =>
        readOnlyRelocatedPointerSection is { } section && section.Contains(address) && FixedReadOnlyPointer(address) is not null;

    public bool IsWritableMetadataStorage(ulong address, int size)
    {
        if (size <= 0 || Resolve(address).Range is not { Writable: true, Executable: false } range
            || range.MemorySize - (address - range.Address) < (ulong)size
            || SectionAt(address) is not { Executable: false } section || !section.Writable
            || section.Name is ".got" or ".got.plt" || section.Size - (address - section.Address) < (ulong)size) return false;
        return !HasStartupWrite(address, size) && !RelroRanges.Any(r => r.Size > 0 && (address >= r.Address
            ? address - r.Address < r.Size : r.Address - address < (ulong)size));
    }

    /// <summary>生成代码的方法初始化标志是可写数据中的零初值字节。加载器指针的组成字节不能充当标志。</summary>
    public bool IsZeroInitializedGuardByte(ulong address)
    {
        if (!IsWritableMetadataStorage(address, 1)) return false;
        var mapping = Resolve(address);
        return mapping.Kind == AddressKind.ZeroFill || mapping.FileOffset is long at && bytes[checked((int)at)] == 0;
    }

    /// <summary>ELF 加载器完成重定位后保护为只读的范围。</summary>
    public IReadOnlyList<(ulong Address, ulong Size)> RelroRanges { get; private init; } = [];

    /// <summary>导出符号：ELF 动态符号表中已定义的函数，PE 导出表中的名称导出。</summary>
    public IReadOnlyDictionary<string, ulong> Exports { get; private init; } = new Dictionary<string, ulong>();

    private ImageDocument(byte[] bytes, BinaryFormat format, ImageMachine machine, int pointerSize, ulong preferredBase, List<ImageRange> ranges,
        List<RelocationTableSummary> tables, List<CodeRelocation> codeRelocations)
    {
        this.bytes = bytes;
        runtimeSeries = new(() => UnityRuntimeVersion.Read(this));
        Sha256 = Convert.ToHexString(SHA256.HashData(bytes));
        Format = format;
        Machine = machine;
        PointerSize = pointerSize;
        PreferredBase = preferredBase;
        Ranges = ranges.OrderBy(r => r.Address).ToArray();
        ExecutableRanges = Ranges.Where(r => r.Executable).ToArray();
        RelocationTables = tables.ToArray();
        CodeRelocations = codeRelocations.OrderBy(r => r.Address).ToArray();
        maximumRelocationSize = codeRelocations.Count == 0 ? 0 : CodeRelocations.Max(r => r.Size);
    }

    public string? MethodGuardSymbolSource => MethodGuardSymbols.Values.FirstOrDefault()?.Source;
    public IReadOnlyDictionary<ulong, MethodGuardSymbol> MethodGuardSymbols { get; private set; } = ElfMethodGuardSymbols.Empty;
    public string? DebugSymbolSource { get; private set; }
    public string? DebugSymbolSha256 { get; private set; }
    public IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> DebugFunctionSymbols { get; private set; } = ElfMethodGuardSymbols.EmptyFunctions;

    public static ImageDocument Load(string path, string? symbolsPath = null) => Parse(File.ReadAllBytes(path), path, symbolsPath);

    public static ImageDocument Parse(byte[] bytes) => Parse(bytes, null, null);

    private static ImageDocument Parse(byte[] bytes, string? path, string? symbolsPath)
    {
        var reader = new ImageReader(bytes);
        if (reader.U32(0) == 0x464c457f) return LoadElf(reader, path, symbolsPath);
        if (reader.U16(0) == 0x5a4d) return LoadPe(reader, symbolsPath);
        throw new InvalidDataException("需要 ELF64 (AArch64/x86-64) 或 PE32+ AMD64 文件");
    }

    public AddressResolution Resolve(ulong address)
    {
        var low = 0;
        var high = Ranges.Count - 1;
        while (low <= high)
        {
            var middle = low + (high - low) / 2;
            var range = Ranges[middle];
            if (address < range.Address) { high = middle - 1; continue; }
            var delta = address - range.Address;
            if (delta >= range.MemorySize) { low = middle + 1; continue; }
            if (delta < range.FileSize)
                return new(AddressKind.FileBacked, range, checked(range.FileOffset + (long)delta), range.FileSize - delta);
            return new(AddressKind.ZeroFill, range, null, range.MemorySize - delta);
        }
        return new(AddressKind.Unmapped, null, null, 0);
    }

    public bool IsExecutable(ulong address)
    {
        var mapping = Resolve(address);
        return mapping.Kind == AddressKind.FileBacked && mapping.Range!.Executable;
    }

    /// <summary>读取文件中实际存在的字节；未映射或越过文件内容时抛出。</summary>
    public ReadOnlySpan<byte> Read(ulong address, int size)
    {
        var mapping = Resolve(address);
        if (mapping.Kind != AddressKind.FileBacked || (ulong)size > mapping.AvailableBytes)
            throw new InvalidDataException($"地址未完整映射到文件：0x{address:X}+{size}");
        return bytes.AsSpan(checked((int)mapping.FileOffset!.Value), size);
    }

    /// <summary>读取至多 size 个文件字节；遇到映射末尾时截短，未映射时为空。</summary>
    public ReadOnlySpan<byte> ReadUpTo(ulong address, int size)
    {
        var mapping = Resolve(address);
        if (mapping.Kind != AddressKind.FileBacked) return [];
        var available = (int)Math.Min((ulong)size, mapping.AvailableBytes);
        return bytes.AsSpan(checked((int)mapping.FileOffset!.Value), available);
    }

    /// <summary>按首选基址读取一个完整的目标指针。已解析的重定位给出最终值，其他加载器写入返回 null。</summary>
    public ulong? ReadPointer(ulong address) => ReadPointer(address, null);

    public ulong? ReadPointer(ulong address, AddressResolution? mapping)
    {
        if (pointerFixups.TryGetValue(address, out var value)) return value;
        mapping ??= Resolve(address);
        var size = PointerSize;
        if (mapping.Range is not { } range || range.MemorySize - (address - range.Address) < (ulong)size)
            throw new InvalidDataException($"指针未完整映射：0x{address:X}+{size}");
        if (HasStartupWrite(address, size)) return null;
        if (mapping.Kind == AddressKind.ZeroFill) return 0;
        var count = (int)Math.Min(mapping.AvailableBytes, (ulong)size);
        var file = bytes.AsSpan(checked((int)mapping.FileOffset!.Value), count);
        if (count == size) return Word(file);

        // 同一加载段内，文件末尾之后的字节由加载器清零。
        Span<byte> word = stackalloc byte[size];
        word.Clear();
        file.CopyTo(word);
        return Word(word);

        static ulong Word(ReadOnlySpan<byte> data) => data.Length switch
        {
            sizeof(uint) => BinaryPrimitives.ReadUInt32LittleEndian(data),
            sizeof(ulong) => BinaryPrimitives.ReadUInt64LittleEndian(data),
            _ => throw new InvalidDataException($"不支持的指针大小：{data.Length}"),
        };
    }

    public ulong ReadUnsigned(ulong address, int width) => width switch
    {
        8 => Read(address, 1)[0],
        16 => BinaryPrimitives.ReadUInt16LittleEndian(Read(address, 2)),
        32 => ReadU32(address),
        64 => ReadU64(address),
        _ => throw new ArgumentOutOfRangeException(nameof(width)),
    };

    public uint ReadU32(ulong address) => BinaryPrimitives.ReadUInt32LittleEndian(Read(address, 4));
    public ulong ReadU64(ulong address) => BinaryPrimitives.ReadUInt64LittleEndian(Read(address, 8));
    public int ReadI32(ulong address) => BinaryPrimitives.ReadInt32LittleEndian(Read(address, 4));

    public bool HasCodeRelocation(ulong address, int size)
    {
        if (size <= 0) throw new ArgumentOutOfRangeException(nameof(size));
        var end = checked(address + (ulong)size);
        var earliest = address >= (ulong)maximumRelocationSize ? address - (ulong)maximumRelocationSize : 0;
        var low = 0;
        var high = CodeRelocations.Count;
        while (low < high)
        {
            var middle = low + (high - low) / 2;
            if (CodeRelocations[middle].Address < earliest) low = middle + 1;
            else high = middle;
        }
        for (var i = low; i < CodeRelocations.Count && CodeRelocations[i].Address < end; i++)
            if (checked(CodeRelocations[i].Address + (ulong)CodeRelocations[i].Size) > address) return true;
        return false;
    }

    private static void ValidateRanges(ImageReader reader, List<ImageRange> ranges)
    {
        ImageRange? previous = null;
        foreach (var range in ranges.OrderBy(r => r.Address))
        {
            if (range.MemorySize == 0) throw new InvalidDataException("空映射不得进入地址表");
            if (range.FileSize > range.MemorySize) throw new InvalidDataException("文件映射超过内存范围");
            _ = checked(range.Address + range.MemorySize);
            reader.Require(range.FileOffset, range.FileSize);
            if (previous is not null && previous.Address + previous.MemorySize > range.Address)
                throw new InvalidDataException("虚拟地址映射重叠");
            previous = range;
        }
    }

    private static long MapFile(List<ImageRange> ranges, ulong address, ulong size)
    {
        if (size == 0) throw new InvalidDataException("映射查询长度不能为零");
        _ = checked(address + size);
        foreach (var range in ranges)
            if (address >= range.Address && address - range.Address < range.FileSize && size <= range.FileSize - (address - range.Address))
                return checked(range.FileOffset + (long)(address - range.Address));
        throw new InvalidDataException($"范围未完整映射到文件：0x{address:X}+0x{size:X}");
    }

    private static ImageDocument LoadElf(ImageReader reader, string? path, string? symbolsPath)
    {
        var elf = new ElfTables(reader);
        var phoff = reader.Offset(reader.U64(32));
        var phsize = reader.U16(54);
        var phcount = elf.ProgramCount;
        if (phsize != 56 || phcount == 0) throw new InvalidDataException("ELF program header 不完整");
        reader.Require(phoff, checked((ulong)phcount * 56));
        var ranges = new List<ImageRange>();
        var dynamicRanges = new List<(long Offset, ulong Size)>();
        var relroRanges = new List<(ulong Address, ulong Size)>();
        ulong? ehFrameHeader = null;
        for (uint i = 0; i < phcount; i++)
        {
            var p = checked(phoff + i * 56L);
            var type = reader.U32(p);
            var offset = reader.Offset(reader.U64(p + 8));
            var address = reader.U64(p + 16);
            var fileSize = reader.U64(p + 32);
            var memorySize = reader.U64(p + 40);
            if (type == 1 && fileSize > memorySize) throw new InvalidDataException("ELF LOAD 文件长度超过内存长度");
            if (type == 1 && memorySize != 0)
            {
                var alignment = reader.U64(p + 48);
                if (alignment > 1 && ((alignment & (alignment - 1)) != 0 || address % alignment != (ulong)offset % alignment))
                    throw new InvalidDataException("ELF LOAD 对齐不一致");
                var flags = reader.U32(p + 4);
                ranges.Add(new($"LOAD[{i}]", address, offset, fileSize, memorySize, (flags & 1) != 0) { Writable = (flags & 2) != 0, RetainsReadablePages = (flags & 4) != 0 });
            }
            if (type == 2 && fileSize != 0) dynamicRanges.Add((offset, fileSize));
            if (type == 0x6474e552 && memorySize != 0) relroRanges.Add((address, memorySize));
            if (type == 0x6474e550 && memorySize != 0)
            {
                if (ehFrameHeader is not null) throw new InvalidDataException("ELF 有多个 PT_GNU_EH_FRAME");
                ehFrameHeader = address;
            }
        }
        if (ranges.Count == 0) throw new InvalidDataException("ELF 没有 LOAD 映射");
        ValidateRanges(reader, ranges);
        var collector = new RelocationCollector(reader, ranges);
        var exports = new Dictionary<string, ulong>(StringComparer.Ordinal);
        var symbols = new List<ElfSymbol>();
        var sections = new List<ImageSection>();
        for (var i = 0; i < elf.Sections.Length; i++)
        {
            var s = elf.Sections[i];
            if ((s.Flags & 2) != 0 && s.Size != 0 && s.Name is not null)
                sections.Add(new(s.Name, s.VA, s.Size, s.Type, s.Flags));
            if (s.Type == 11)
            {
                if (symbols.Count != 0) throw new InvalidDataException("ELF 有多个动态符号表");
                symbols.AddRange(elf.Symbols(s));
                foreach (var symbol in symbols)
                    if ((symbol.Info & 15) == 2 && symbol.Section != 0 && symbol.VA != 0
                        && !exports.TryAdd(symbol.Name, symbol.VA) && exports[symbol.Name] != symbol.VA)
                        throw new InvalidDataException($"ELF 导出符号 {symbol.Name} 地址冲突");
            }
            if (s.Type is 0x60000001 or 0x60000002) throw new NotSupportedException("暂不支持 Android packed relocation section");
            if (s.Type is not (4 or 9 or 19)) continue;
            var name = s.Name ?? $"section[{i}]";
            var format = s.Type == 4 ? "RELA" : s.Type == 9 ? "REL" : "RELR";
            var stride = s.Type == 4 ? 24UL : s.Type == 9 ? 16UL : 8UL;
            if (s.Stride != stride) throw new InvalidDataException($"{name} relocation entry 大小错误");
            collector.Add(name, format, s.Offset, s.Size, stride);
        }
        var neededLibraries = new List<string>();
        foreach (var (offset, size) in dynamicRanges)
        {
            reader.Require(offset, size);
            if (size % 16 != 0) throw new InvalidDataException("ELF dynamic table 长度错误");
            var tags = new Dictionary<long, ulong>();
            var needed = new List<ulong>();
            var terminated = false;
            for (ulong i = 0; i < size; i += 16)
            {
                var p = checked(offset + (long)i);
                var tag = reader.I64(p);
                if (tag == 0) { terminated = true; break; }
                if (tag == 1) needed.Add(reader.U64(p + 8));
                if (tag is 2 or 5 or 7 or 8 or 9 or 10 or 17 or 18 or 19 or 20 or 23 or 35 or 36 or 37 or 0x6000000f or 0x60000011 or 0x6fffe000 or 0x6fffe001 or 0x6fffe003)
                {
                    var value = reader.U64(p + 8);
                    if (!tags.TryAdd(tag, value) && tags[tag] != value) throw new InvalidDataException("重复 ELF dynamic relocation tag 不一致");
                }
            }
            if (!terminated) throw new InvalidDataException("ELF dynamic table 缺少 DT_NULL");
            if (needed.Count > 0)
            {
                if (!tags.TryGetValue(5, out var stringAddress) || !tags.TryGetValue(10, out var stringSize))
                    throw new InvalidDataException("ELF DT_NEEDED 缺少动态字符串表");
                var stringOffset = MapFile(ranges, stringAddress, stringSize);
                neededLibraries.AddRange(needed.Select(n => reader.String(stringOffset, stringSize, checked((uint)n))));
            }
            if (tags.ContainsKey(0x6000000f) || tags.ContainsKey(0x60000011)) throw new NotSupportedException("暂不支持 Android packed REL/RELA，不能确认代码重定位覆盖");
            AddDynamicTable(collector, ranges, tags, "DT_RELA", 7, 8, 9, "RELA", 24);
            AddDynamicTable(collector, ranges, tags, "DT_REL", 17, 18, 19, "REL", 16);
            AddDynamicTable(collector, ranges, tags, "DT_RELR", 36, 35, 37, "RELR", 8);
            AddDynamicTable(collector, ranges, tags, "DT_ANDROID_RELR", 0x6fffe000, 0x6fffe001, 0x6fffe003, "RELR", 8);
            if (tags.TryGetValue(23, out var plt))
            {
                if (!tags.TryGetValue(2, out var pltSize) || !tags.TryGetValue(20, out var kind) || kind is not (7 or 17))
                    throw new InvalidDataException("ELF PLT relocation tags 不完整");
                if (pltSize != 0) collector.Add("DT_JMPREL", kind == 7 ? "RELA" : "REL", MapFile(ranges, plt, pltSize), pltSize, kind == 7 ? 24UL : 16UL);
            }
            else if (tags.GetValueOrDefault(2) != 0) throw new InvalidDataException("缺少 DT_JMPREL");
        }
        collector.ScanElf(elf.MachineKind);
        var fixups = collector.Pointers;
        var imports = new Dictionary<ulong, string>();
        var slots = new Dictionary<ulong, string>();
        foreach (var (address, (symbol, addend)) in collector.SymbolPointers)
        {
            if (symbol >= symbols.Count) throw new InvalidDataException($"重定位符号索引越界：{symbol}");
            var entry = symbols[(int)symbol];
            if (entry.Name.Length > 0) slots[address] = entry.Name;
            if (entry.Section != 0) fixups[address] = unchecked(entry.VA + (ulong)addend);
            else imports[address] = entry.Name;
        }
        var image = new ImageDocument(reader.Bytes, BinaryFormat.Elf64, elf.MachineKind, sizeof(ulong), ranges.Min(r => r.Address), ranges, collector.Summaries, collector.CodeRelocations)
        {
            EhFrameHeader = ehFrameHeader,
            RelroRanges = relroRanges,
            Sections = sections.OrderBy(x => x.Address).ToArray(),
            readOnlyRelocatedPointerSection = sections.FirstOrDefault(s => s.Name == ".got"),
            Exports = exports,
            Imports = imports,
            NeededLibraries = neededLibraries.Distinct(StringComparer.Ordinal).ToArray(),
            SymbolSlots = slots,
            pointerFixups = fixups,
            startupWrites = collector.StartupWrites(imports.Keys, sizeof(ulong)),
        };
        var (guards, funcSymbols, debugSource, debugSha256) = ElfMethodGuardSymbols.ReadAll(path, elf, image, symbolsPath);
        image.MethodGuardSymbols = guards;
        image.DebugFunctionSymbols = funcSymbols;
        image.DebugSymbolSource = debugSource;
        image.DebugSymbolSha256 = debugSha256;
        return image;
    }

    private static void AddDynamicTable(RelocationCollector collector, List<ImageRange> ranges, Dictionary<long, ulong> tags,
        string name, long addressTag, long sizeTag, long entryTag, string format, ulong stride)
    {
        if (!tags.TryGetValue(addressTag, out var address))
        {
            if (tags.GetValueOrDefault(sizeTag) != 0) throw new InvalidDataException($"缺少 {name} 地址");
            return;
        }
        if (!tags.TryGetValue(sizeTag, out var size) || !tags.TryGetValue(entryTag, out var entrySize) || entrySize != stride)
            throw new InvalidDataException($"{name} 长度或 entry 大小错误");
        if (size != 0) collector.Add(name, format, MapFile(ranges, address, size), size, stride);
    }

    private static ImageDocument LoadPe(ImageReader reader, string? symbolsPath)
    {
        reader.Require(0, 64);
        var pe = (long)reader.U32(60);
        reader.Require(pe, 24);
        if (pe < 64 || reader.U32(pe) != 0x4550 || reader.U16(pe + 4) != 0x8664) throw new InvalidDataException("需要 PE AMD64 文件");
        var count = reader.U16(pe + 6);
        var optionalSize = reader.U16(pe + 20);
        var optional = checked(pe + 24);
        reader.Require(optional, optionalSize);
        if (optionalSize < 112 || reader.U16(optional) != 0x20b || count == 0) throw new InvalidDataException("需要 PE32+ optional header");
        var imageBase = reader.U64(optional + 24);
        var imageSize = reader.U32(optional + 56);
        var headersSize = reader.U32(optional + 60);
        var sectionAlignment = reader.U32(optional + 32);
        var fileAlignment = reader.U32(optional + 36);
        if (imageSize == 0 || headersSize == 0 || headersSize > imageSize ||
            sectionAlignment == 0 || (sectionAlignment & (sectionAlignment - 1)) != 0 ||
            fileAlignment == 0 || (fileAlignment & (fileAlignment - 1)) != 0 || sectionAlignment < fileAlignment)
            throw new InvalidDataException("PE 映像大小或对齐错误");
        _ = checked(imageBase + imageSize);
        var ranges = new List<ImageRange> { new("Headers", imageBase, 0, headersSize, headersSize, false) };
        var sectionTable = checked(optional + optionalSize);
        reader.Require(sectionTable, checked((ulong)count * 40));
        if ((ulong)(sectionTable + count * 40L) > headersSize) throw new InvalidDataException("PE section table 超过 SizeOfHeaders");
        var sections = new List<ImageSection>(count);
        for (var i = 0; i < count; i++)
        {
            var s = checked(sectionTable + i * 40L);
            var name = Encoding.ASCII.GetString(reader.Span(s, 8)).TrimEnd('\0');
            var virtualSize = reader.U32(s + 8);
            var rva = reader.U32(s + 12);
            var rawSize = reader.U32(s + 16);
            var rawOffset = reader.U32(s + 20);
            var memorySize = virtualSize == 0 ? rawSize : virtualSize;
            reader.Require(rawOffset, rawSize);
            if (memorySize == 0) continue;
            if (rva % sectionAlignment != 0 || (rawSize != 0 && rawOffset % fileAlignment != 0) || (ulong)rva + memorySize > imageSize)
                throw new InvalidDataException($"PE section {name} 范围或对齐错误");
            var characteristics = reader.U32(s + 36);
            var executable = (characteristics & 0x20000000) != 0;
            var writable = (characteristics & 0x80000000) != 0;
            var address = checked(imageBase + rva);
            // 亚页对齐的节可能与相邻节共享保护属性。读常量还需 MEM_READ 且没有 MEM_DISCARDABLE。
            ranges.Add(new(name, address, rawOffset, Math.Min(rawSize, memorySize), memorySize, executable)
            {
                Writable = writable,
                RetainsReadablePages = sectionAlignment >= 4096 && (characteristics & 0x42000000) == 0x40000000,
            });
            sections.Add(new(name, address, memorySize, 0, 2UL | (writable ? 1UL : 0) | (executable ? 4UL : 0)));
        }
        ValidateRanges(reader, ranges);
        var directoryCount = reader.U32(optional + 108);
        if ((ulong)optionalSize < 112UL + directoryCount * 8UL) throw new InvalidDataException("PE data directory 越界");
        var collector = new RelocationCollector(reader, ranges);
        if (directoryCount > 5)
        {
            var rva = reader.U32(optional + 112 + 5 * 8);
            var size = reader.U32(optional + 116 + 5 * 8);
            if ((rva == 0) != (size == 0)) throw new InvalidDataException("PE base relocation 地址/长度不一致");
            if (size != 0) collector.ScanPe(MapFile(ranges, checked(imageBase + rva), size), size, imageBase);
        }
        (ulong, ulong)? exceptionDirectory = null;
        if (directoryCount > 3 && reader.U32(optional + 112 + 3 * 8) is var exceptionRva and not 0)
            exceptionDirectory = (checked(imageBase + exceptionRva), reader.U32(optional + 116 + 3 * 8));
        var exports = new Dictionary<string, ulong>(StringComparer.Ordinal);
        if (directoryCount > 0 && reader.U32(optional + 112) is var exportRva and not 0)
            ReadPeExports(reader, ranges, imageBase, exportRva, exports);
        var image = new ImageDocument(reader.Bytes, BinaryFormat.Pe64, ImageMachine.X64, sizeof(ulong), imageBase, ranges, collector.Summaries, collector.CodeRelocations)
        {
            ExceptionDirectory = exceptionDirectory,
            Sections = sections,
            Exports = exports,
        };
        (uint Rva, uint Size) Directory(int index) => directoryCount > index
            ? (reader.U32(optional + 112 + index * 8), reader.U32(optional + 116 + index * 8)) : default;
        image.WindowsLoader = WindowsLoaderBindings.Read(image, Directory(1), Directory(10));
        image.Imports = image.WindowsLoader.Imports.ToDictionary(p => p.Key, p => p.Value.Name ?? p.Value.ToString());
        image.pointerFixups = collector.InternalPePointers(image);
        image.startupWrites = collector.StartupWrites(image.WindowsLoader.StartupSlots, image.PointerSize);
        if (!string.IsNullOrWhiteSpace(symbolsPath))
        {
            var (funcSymbols, debugSource, debugSha256) = PeFunctionSymbols.ReadExplicit(symbolsPath, image);
            image.DebugFunctionSymbols = funcSymbols;
            image.DebugSymbolSource = debugSource;
            image.DebugSymbolSha256 = debugSha256;
        }
        return image;
    }

    private static void ReadPeExports(ImageReader reader, List<ImageRange> ranges, ulong imageBase, uint rva, Dictionary<string, ulong> exports)
    {
        long Map(ulong r, ulong size) => MapFile(ranges, checked(imageBase + r), size);
        var directory = Map(rva, 40);
        var functionCount = reader.U32(directory + 20);
        var nameCount = reader.U32(directory + 24);
        if (nameCount == 0) return;
        var functions = Map(reader.U32(directory + 28), checked(functionCount * 4UL));
        var names = Map(reader.U32(directory + 32), checked(nameCount * 4UL));
        var ordinals = Map(reader.U32(directory + 36), checked(nameCount * 2UL));
        for (uint i = 0; i < nameCount; i++)
        {
            var ordinal = reader.U16(ordinals + i * 2L);
            if (ordinal >= functionCount) throw new InvalidDataException("PE 导出序号越界");
            var nameOffset = Map(reader.U32(names + i * 4L), 1);
            var end = Array.IndexOf(reader.Bytes, (byte)0, checked((int)nameOffset));
            if (end < 0) throw new InvalidDataException("PE 导出名称未终止");
            var name = Encoding.ASCII.GetString(reader.Bytes, (int)nameOffset, end - (int)nameOffset);
            var target = reader.U32(functions + ordinal * 4L);
            if (target == 0) continue;
            if (!exports.TryAdd(name, checked(imageBase + target)))
                throw new InvalidDataException($"PE 导出名称 {name} 重复");
        }
    }
}

internal sealed class ImageReader(byte[] bytes)
{
    public byte[] Bytes { get; } = bytes;
    public void Require(long offset, ulong size)
    {
        if (offset < 0 || (ulong)offset > (ulong)Bytes.LongLength || size > (ulong)Bytes.LongLength - (ulong)offset)
            throw new InvalidDataException($"文件范围越界：0x{offset:X}+0x{size:X}");
    }
    public long Offset(ulong value) => value <= long.MaxValue ? (long)value : throw new InvalidDataException("文件偏移溢出");
    public ReadOnlySpan<byte> Span(long offset, int size) { Require(offset, checked((ulong)size)); return Bytes.AsSpan(checked((int)offset), size); }
    public byte Byte(long offset) => Span(offset, 1)[0];
    public ushort U16(long offset) => BinaryPrimitives.ReadUInt16LittleEndian(Span(offset, 2));
    public uint U32(long offset) => BinaryPrimitives.ReadUInt32LittleEndian(Span(offset, 4));
    public ulong U64(long offset) => BinaryPrimitives.ReadUInt64LittleEndian(Span(offset, 8));
    public long I64(long offset) => BinaryPrimitives.ReadInt64LittleEndian(Span(offset, 8));
    public string String(long offset, ulong size, uint index)
    {
        if (index >= size) throw new InvalidDataException("ELF section 名称越界");
        var data = Span(checked(offset + index), checked((int)(size - index)));
        var end = data.IndexOf((byte)0);
        if (end < 0) throw new InvalidDataException("ELF section 名称未终止");
        return Encoding.UTF8.GetString(data[..end]);
    }
}

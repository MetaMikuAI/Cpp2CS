using System.Globalization;
using System.Security.Cryptography;

namespace Cpp2CS.Image;

public sealed record MethodGuardSymbol(ulong Entry, ulong Size, string Owner, string Source);

/// <summary>来自旁侧符号文件的函数符号记录（已剥离平台编译器修饰得到规范限定名与参数摘要）。</summary>
public sealed record DebugFunctionSymbol(ulong Address, ulong Size, string RawName, string QualifiedName, int? ParameterCount, string? FirstParameterType);

/// <summary>把经 GNU debuglink 检查的旁侧符号文件解析为局部静态守卫归属与函数符号表；旁侧符号缺失时原生代码仍可独立加载。</summary>
internal static class ElfMethodGuardSymbols
{
    internal static readonly IReadOnlyDictionary<ulong, MethodGuardSymbol> Empty = new Dictionary<ulong, MethodGuardSymbol>();
    internal static readonly IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> EmptyFunctions = new Dictionary<ulong, DebugFunctionSymbol[]>();

    internal static (IReadOnlyDictionary<ulong, MethodGuardSymbol> Guards, IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> Functions, string? Source, string? Sha256)
        ReadAll(string? path, ElfTables main, ImageDocument image, string? explicitSymbolsPath = null)
    {
        if (!string.IsNullOrWhiteSpace(explicitSymbolsPath))
            return ReadExplicit(explicitSymbolsPath, main, image);

        if (path is not null)
        {
            var debugLink = ReadDebugLink(path, main, image);
            if (debugLink.Source is not null)
                return debugLink;
        }

        // ELF 自身包含 .symtab（未剥离）时，直接读取自带符号并记录来源与主映像 SHA256。
        if (main.Sections.Any(s => s.Type == 2))
        {
            var hash = image.Sha256.ToLowerInvariant();
            const string source = "elf-embedded:.symtab";
            return (Guards(main, image, source), FunctionSymbols(main, image), source, hash);
        }

        // 无 .gnu_debuglink 且无 .symtab，但 ELF 仍带动态符号表（.dynsym）时记录来源。
        if (image.Exports.Count > 0 || image.Imports.Count > 0)
            return (Empty, EmptyFunctions, "elf-embedded:.dynsym", image.Sha256.ToLowerInvariant());

        return (Empty, EmptyFunctions, null, null);
    }

    private static (IReadOnlyDictionary<ulong, MethodGuardSymbol> Guards, IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> Functions, string? Source, string? Sha256)
        ReadExplicit(string symbolsPath, ElfTables main, ImageDocument image)
    {
        var fullPath = Path.GetFullPath(symbolsPath);
        if (!File.Exists(fullPath))
            throw new InvalidDataException($"找不到符号表文件：{symbolsPath}");
        var bytes = File.ReadAllBytes(fullPath);
        if (bytes.Length >= 4 && bytes[0] == 0x7f && bytes[1] == (byte)'E' && bytes[2] == (byte)'L' && bytes[3] == (byte)'F')
        {
            var reader = new ImageReader(bytes);
            var debug = new ElfTables(reader);
            if (reader.U16(16) != main.Reader.U16(16) || debug.Machine != main.Machine)
                throw new InvalidDataException($"显式 ELF 符号文件与目标映像不匹配：{symbolsPath}");
            var mainBuildId = BuildId(main);
            var debugBuildId = BuildId(debug);
            if (mainBuildId is not null && debugBuildId is not null && mainBuildId != debugBuildId)
                throw new InvalidDataException($"显式 ELF 符号文件 BuildID 不匹配：{symbolsPath}");
            var hash = Convert.ToHexStringLower(SHA256.HashData(bytes));
            var source = $"explicit-elf:{Path.GetFileName(fullPath)}" + (debugBuildId is null ? "" : $" BuildID={debugBuildId}");
            return (Guards(debug, image, source), FunctionSymbols(debug, image), source, hash);
        }
        var (funcs, tsvSource, tsvHash) = PeFunctionSymbols.ReadExplicit(symbolsPath, image);
        return (Empty, funcs, tsvSource, tsvHash);
    }

    private static (IReadOnlyDictionary<ulong, MethodGuardSymbol> Guards, IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> Functions, string? Source, string? Sha256)
        ReadDebugLink(string path, ElfTables main, ImageDocument image)
    {
        try
        {
            if (main.Sections.Where(s => s.Name == ".gnu_debuglink" && s.Type == 1).ToArray() is not [var link]) return (Empty, EmptyFunctions, null, null);
            var filename = main.Reader.String(link.Offset, link.Size, 0);
            if (filename is "" or "." or ".." || !filename.All(c => char.IsAsciiLetterOrDigit(c) || c is '-' or '_' or '.')) return (Empty, EmptyFunctions, null, null);
            var crcOffset = (filename.Length + 4) & ~3;
            if ((ulong)crcOffset + 4 != link.Size || BuildId(main) is not { } buildId) return (Empty, EmptyFunctions, null, null);
            var crc = main.Reader.U32(link.Offset + crcOffset);
            var file = new FileInfo(Path.Combine(Path.GetDirectoryName(path) ?? "", filename));
            if (!file.Exists || (file.Attributes & (FileAttributes.ReparsePoint | FileAttributes.Directory)) != 0 || file.Length < 64) return (Empty, EmptyFunctions, null, null);
            var reader = new ImageReader(File.ReadAllBytes(file.FullName));
            if (Crc32(reader.Bytes) != crc) return (Empty, EmptyFunctions, null, null);
            var debug = new ElfTables(reader);
            if (reader.U16(16) != main.Reader.U16(16) || debug.Machine != main.Machine || BuildId(debug) != buildId) return (Empty, EmptyFunctions, null, null);
            var hash = Convert.ToHexStringLower(SHA256.HashData(reader.Bytes));
            var source = $"GNU debuglink={filename} CRC32={crc:x8} BuildID={buildId}";
            return (Guards(debug, image, $"{source} SHA256={hash}"), FunctionSymbols(debug, image), source, hash);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or InvalidDataException or OverflowException)
        {
            return (Empty, EmptyFunctions, null, null);
        }
    }

    private static IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> FunctionSymbols(ElfTables elf, ImageDocument image)
    {
        if (elf.Sections.Where(s => s.Type == 2).ToArray() is not [var table]) return EmptyFunctions;
        var matchesImage = elf.Sections.Select(s => image.Sections.Any(m => m.Name == s.Name && m.Address == s.VA
            && m.Size == s.Size && m.Flags == s.Flags)).ToArray();
        var grouped = new Dictionary<ulong, List<DebugFunctionSymbol>>();
        foreach (var symbol in elf.Symbols(table))
        {
            var (name, info, index, address, size) = symbol;
            if (string.IsNullOrEmpty(name) || index == 0 || index >= elf.Sections.Length || !matchesImage[index]) continue;
            var kind = info & 15;
            if (kind is not (2 or 10)) continue; // STT_FUNC / STT_GNU_IFUNC
            var section = elf.Sections[index];
            if ((section.Flags & 4) == 0) continue;
            if (address < section.VA || address - section.VA >= section.Size) continue;
            var (qualified, paramCount, firstParam) = ParseItaniumSymbol(name);
            if (!grouped.TryGetValue(address, out var list)) grouped[address] = list = [];
            if (!list.Any(existing => existing.RawName == name))
                list.Add(new(address, size, name, qualified, paramCount, firstParam));
        }
        return grouped.ToDictionary(p => p.Key, p => p.Value.ToArray());
    }

    /// <summary>
    /// 轻量解析 Itanium C++ 修饰名，提取规范限定名（如 il2cpp::vm::ClassInlines::InitFromCodegenSlow）、
    /// 简单参数个数与首个结构体指针参数名（供重载区分）。无法解析的模板/复杂参数保留完整限定名，参数摘要为 null。
    /// </summary>
    internal static (string QualifiedName, int? ParameterCount, string? FirstParameterType) ParseItaniumSymbol(string raw)
    {
        if (!raw.StartsWith("_Z", StringComparison.Ordinal) || raw.Length < 4)
            return (raw, null, null);
        var i = 2;
        string qualified;
        if (raw[i] == 'N')
        {
            i++;
            // 可选 cv/ref 限定符（K/V/r）
            while (i < raw.Length && raw[i] is 'K' or 'V' or 'r') i++;
            var parts = new List<string>();
            while (i < raw.Length && raw[i] != 'E')
            {
                if (raw[i] == 'L') { i++; continue; }
                if (!TryReadLengthPrefixed(raw, ref i, out var part))
                    return (raw, null, null);
                parts.Add(part);
                // 含模板实参（I...E）的符号不拆开，避免混淆模板实例名
                if (i < raw.Length && raw[i] == 'I')
                    return (raw, null, null);
            }
            if (i >= raw.Length || raw[i] != 'E' || parts.Count == 0)
                return (raw, null, null);
            i++; // consume 'E'
            qualified = string.Join("::", parts);
        }
        else
        {
            if (raw[i] == 'L') i++;
            if (!TryReadLengthPrefixed(raw, ref i, out var name))
                return (raw, null, null);
            if (i < raw.Length && raw[i] == 'I')
                return (raw, null, null);
            qualified = name;
        }

        if (i >= raw.Length) return (qualified, null, null);
        if (i == raw.Length - 1 && raw[i] == 'v') return (qualified, 0, null);

        var count = 0;
        string? firstParam = null;
        while (i < raw.Length)
        {
            if (!TrySkipSimpleType(raw, ref i, out var typeName))
                return (qualified, null, firstParam);
            if (count == 0) firstParam = typeName;
            count++;
        }
        return (qualified, count, firstParam);
    }

    private static bool TryReadLengthPrefixed(string s, ref int i, out string name)
    {
        name = "";
        if (i >= s.Length || !char.IsAsciiDigit(s[i]) || s[i] == '0') return false;
        var start = i;
        while (i < s.Length && char.IsAsciiDigit(s[i])) i++;
        if (!int.TryParse(s.AsSpan(start, i - start), NumberStyles.None, CultureInfo.InvariantCulture, out var len))
            return false;
        if (len <= 0 || i + len > s.Length) return false;
        name = s.Substring(i, len);
        i += len;
        return true;
    }

    private static bool TrySkipSimpleType(string s, ref int i, out string? named)
    {
        named = null;
        while (i < s.Length && s[i] is 'P' or 'R' or 'K' or 'V' or 'r') i++;
        if (i >= s.Length) return false;
        if (char.IsAsciiDigit(s[i]))
            return TryReadLengthPrefixed(s, ref i, out named);
        if (s[i] == 'S')
        {
            i++;
            if (i < s.Length && s[i] == '_') { i++; return true; }
            while (i < s.Length && char.IsAsciiLetterOrDigit(s[i])) i++;
            if (i < s.Length && s[i] == '_') { i++; return true; }
            return false;
        }
        if (s[i] == 'D' && i + 1 < s.Length && s[i + 1] is 's' or 'i' or 'n')
        {
            i += 2;
            return true;
        }
        // 基本内置类型编码（v/b/c/a/h/s/t/i/j/l/m/x/y/f/d/e/w）
        if ("vbchstijlmxyfedwa".Contains(s[i]))
        {
            i++;
            return true;
        }
        return false;
    }

    private static string? BuildId(ElfTables elf)
    {
        var reader = elf.Reader;
        if (elf.Sections.Where(s => s.Name == ".note.gnu.build-id" && s.Type == 7).ToArray() is not [var note] || note.Size < 16) return null;
        reader.Require(note.Offset, note.Size);
        var bytes = reader.U32(note.Offset + 4);
        return reader.U32(note.Offset) == 4 && reader.U32(note.Offset + 8) == 3 && reader.U32(note.Offset + 12) == 0x00554e47
            && bytes > 0 && 16UL + (((ulong)bytes + 3) & ~3UL) == note.Size
            ? Convert.ToHexStringLower(reader.Span(note.Offset + 16, checked((int)bytes))) : null;
    }

    private static IReadOnlyDictionary<ulong, MethodGuardSymbol> Guards(ElfTables elf, ImageDocument image, string source)
    {
        if (elf.Sections.Where(s => s.Type == 2).ToArray() is not [var table]) return Empty;
        var matchesImage = elf.Sections.Select(s => image.Sections.Any(m => m.Name == s.Name && m.Address == s.VA
            && m.Size == s.Size && m.Flags == s.Flags)).ToArray();
        var records = new List<ElfSymbol>();
        foreach (var symbol in elf.Symbols(table))
        {
            var (name, info, index, address, size) = symbol;
            var kind = info & 15;
            if (index == 0 || index >= elf.Sections.Length || !matchesImage[index] || kind is not (0 or 1 or 2 or 10)) continue;
            // AArch64 映射符号只标注指令/数据界线，不是共享同址的对象或函数。
            if (kind == 0 && (name is "$x" or "$d" || name.StartsWith("$x.", StringComparison.Ordinal) || name.StartsWith("$d.", StringComparison.Ordinal))) continue;
            var section = elf.Sections[index];
            if (size == 0 && address >= section.VA && address - section.VA == section.Size) continue;
            if (address < section.VA || address - section.VA >= section.Size || size > section.Size - (address - section.VA)) return Empty;
            records.Add(symbol);
        }

        // 相同名字在不同翻译单元可以指向不同函数；同址折叠、重叠对象和零长别名也不签发唯一归属。
        var unique = records.Where(s => (s.Info & 15) == 2 && s.Size > 0 && GeneratedMethod(s.Name))
            .GroupBy(s => s.Name).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        var isolated = new HashSet<ElfSymbol>();
        var ordered = records.OrderBy(s => s.VA).ToArray();
        ulong end = 0;
        for (var i = 0; i < ordered.Length; i++)
        {
            var symbol = ordered[i];
            var next = checked(symbol.VA + Math.Max(symbol.Size, 1));
            if (symbol.VA >= end && (i + 1 == ordered.Length || ordered[i + 1].VA >= next)) isolated.Add(symbol);
            end = Math.Max(end, next);
        }
        var guards = new Dictionary<ulong, MethodGuardSymbol>();
        var objects = records.Where(s => s.Info == 1 && s.Size == 1).GroupBy(s => s.Name);
        foreach (var group in objects)
        {
            if (GuardOwner(group.Key) is not { } owner || group.Count() != 1 || !unique.TryGetValue(owner, out var method)) continue;
            var obj = group.Single();
            if (!isolated.Contains(obj) || !isolated.Contains(method) || (elf.Sections[method.Section].Flags & 4) == 0 || !image.IsZeroInitializedGuardByte(obj.VA) || !image.IsExecutable(method.VA)
                || !image.IsExecutable(method.VA + method.Size - 1)) continue;
            guards.Add(obj.VA, new(method.VA, method.Size, owner, source));
        }
        return guards;
    }

    private static string? GuardOwner(string name)
    {
        const string suffix = "E25s_Il2CppMethodInitialized";
        if (!name.StartsWith("_ZZ", StringComparison.Ordinal) || !name.EndsWith(suffix, StringComparison.Ordinal)) return null;
        var p = 3;
        while (p < name.Length && char.IsAsciiDigit(name[p])) p++;
        var length = name.Length - suffix.Length - p;
        return length > 0 && name[3] != '0' && int.TryParse(name.AsSpan(3, p - 3), NumberStyles.None, CultureInfo.InvariantCulture, out var parsed)
            && parsed == length ? name.Substring(p, length) : null;
    }

    private static bool GeneratedMethod(string name)
    {
        var value = name.AsSpan();
        if (value.EndsWith("_gshared", StringComparison.Ordinal)) value = value[..^8];
        return value.Length > 42 && value[^42..^40].SequenceEqual("_m") && value[^40..].IndexOfAnyExcept("0123456789ABCDEF") < 0
            && name.All(c => char.IsAsciiLetterOrDigit(c) || c == '_');
    }

    private static uint Crc32(byte[] bytes)
    {
        Span<uint> table = stackalloc uint[256];
        for (uint i = 0; i < table.Length; i++)
        {
            var value = i;
            for (var bit = 0; bit < 8; bit++) value = (value >> 1) ^ ((value & 1) != 0 ? 0xedb88320u : 0);
            table[(int)i] = value;
        }
        var crc = uint.MaxValue;
        foreach (var b in bytes) crc = table[(byte)(crc ^ b)] ^ (crc >> 8);
        return ~crc;
    }
}

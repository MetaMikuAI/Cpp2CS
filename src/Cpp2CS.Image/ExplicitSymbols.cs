using System.Globalization;

namespace Cpp2CS.Image;

/// <summary>来自旁侧符号文件的函数符号记录（已剥离平台编译器修饰得到规范限定名与参数摘要）。</summary>
public sealed record DebugFunctionSymbol(ulong Address, ulong Size, string RawName, string QualifiedName, int? ParameterCount, string? FirstParameterType);

/// <summary>仅在显式提供符号文件时读取函数符号；不自动查找旁侧文件，也不读取映像自带符号表。</summary>
internal static class ExplicitSymbols
{
    internal static readonly IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> EmptyFunctions = new Dictionary<ulong, DebugFunctionSymbol[]>();

    internal static (IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> Functions, string Source) ReadExplicit(string symbolsPath, ImageDocument image)
    {
        var fullPath = Path.GetFullPath(symbolsPath);
        if (!File.Exists(fullPath))
            throw new InvalidDataException($"找不到符号表文件：{symbolsPath}");
        var bytes = File.ReadAllBytes(fullPath);
        if (bytes.Length >= 4 && bytes[0] == 0x7f && bytes[1] == (byte)'E' && bytes[2] == (byte)'L' && bytes[3] == (byte)'F')
        {
            if (image.Format != BinaryFormat.Elf64)
                throw new InvalidDataException($"显式 ELF 符号文件与目标映像不匹配：{symbolsPath}");
            var debug = new ElfTables(new ImageReader(bytes));
            var main = new ElfTables(new ImageReader(image.RawBytes));
            if (debug.Reader.U16(16) != main.Reader.U16(16) || debug.Machine != main.Machine)
                throw new InvalidDataException($"显式 ELF 符号文件与目标映像不匹配：{symbolsPath}");
            var mainBuildId = BuildId(main);
            var debugBuildId = BuildId(debug);
            if (mainBuildId is not null && debugBuildId is not null && mainBuildId != debugBuildId)
                throw new InvalidDataException($"显式 ELF 符号文件 BuildID 不匹配：{symbolsPath}");
            var source = $"explicit-elf:{Path.GetFileName(fullPath)}" + (debugBuildId is null ? "" : $" BuildID={debugBuildId}");
            return (FunctionSymbols(debug, image), source);
        }
        var (functions, tsvSource, _) = PeFunctionSymbols.ReadExplicit(symbolsPath, image);
        return (functions, tsvSource);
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
}

using System.Globalization;
using System.Security.Cryptography;

namespace Cpp2CS.Image;

public sealed record MethodGuardSymbol(ulong Entry, ulong Size, string Owner, string Source);

/// <summary>把经 GNU debuglink 检查的局部静态对象绑定到定义它的函数；旁侧符号缺失时原生代码仍可独立加载。</summary>
internal static class ElfMethodGuardSymbols
{
    internal static readonly IReadOnlyDictionary<ulong, MethodGuardSymbol> Empty = new Dictionary<ulong, MethodGuardSymbol>();

    internal static IReadOnlyDictionary<ulong, MethodGuardSymbol> Read(string path, ElfTables main, ImageDocument image)
    {
        try
        {
            if (main.Sections.Where(s => s.Name == ".gnu_debuglink" && s.Type == 1).ToArray() is not [var link]) return Empty;
            var filename = main.Reader.String(link.Offset, link.Size, 0);
            if (filename is "" or "." or ".." || !filename.All(c => char.IsAsciiLetterOrDigit(c) || c is '-' or '_' or '.')) return Empty;
            var crcOffset = (filename.Length + 4) & ~3;
            if ((ulong)crcOffset + 4 != link.Size || BuildId(main) is not { } buildId) return Empty;
            var crc = main.Reader.U32(link.Offset + crcOffset);
            var file = new FileInfo(Path.Combine(Path.GetDirectoryName(path) ?? "", filename));
            if (!file.Exists || (file.Attributes & (FileAttributes.ReparsePoint | FileAttributes.Directory)) != 0 || file.Length < 64) return Empty;
            var reader = new ImageReader(File.ReadAllBytes(file.FullName));
            if (Crc32(reader.Bytes) != crc) return Empty;
            var debug = new ElfTables(reader);
            if (reader.U16(16) != main.Reader.U16(16) || debug.Machine != main.Machine || BuildId(debug) != buildId) return Empty;
            var hash = Convert.ToHexStringLower(SHA256.HashData(reader.Bytes));
            return Guards(debug, image, $"GNU debuglink={filename} CRC32={crc:x8} BuildID={buildId} SHA256={hash}");
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or InvalidDataException or OverflowException)
        {
            return Empty;
        }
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

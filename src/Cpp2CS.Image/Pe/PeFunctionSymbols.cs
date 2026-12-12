using System.Globalization;
using System.Security.Cryptography;

namespace Cpp2CS.Image;

/// <summary>
/// 读取 PE 映像旁侧由 PDB 导出的函数符号表（<c>&lt;name&gt;-functions.tsv</c> 或 <c>win64-functions.tsv</c>）。
/// 仅填充 <see cref="ImageDocument.DebugFunctionSymbols"/> 供 helper 符号提供者使用；缺失或校验不通过时返回空表。
/// </summary>
internal static class PeFunctionSymbols
{
    internal static (IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> Functions, string? Source) ReadAll(string path, ImageDocument image)
    {
        try
        {
            var candidate = FindSidecar(path, image);
            if (candidate is null) return (ElfMethodGuardSymbols.EmptyFunctions, null);
            var parsed = Parse(candidate, image);
            if (parsed is null) return (ElfMethodGuardSymbols.EmptyFunctions, null);
            var hash = Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(candidate)));
            return (parsed, $"PE sidecar={Path.GetFileName(candidate)} SHA256={hash}");
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or InvalidDataException or OverflowException)
        {
            return (ElfMethodGuardSymbols.EmptyFunctions, null);
        }
    }

    private static string? FindSidecar(string binaryPath, ImageDocument image)
    {
        var full = Path.GetFullPath(binaryPath);
        var dir = Path.GetDirectoryName(full);
        if (string.IsNullOrEmpty(dir)) return null;
        var stem = Path.GetFileNameWithoutExtension(full);
        string[] names = [$"{stem}-functions.tsv", "win64-functions.tsv"];

        var current = new DirectoryInfo(dir);
        for (var depth = 0; depth <= 2 && current is not null; depth++, current = current.Parent)
        {
            foreach (var name in names)
            {
                var file = new FileInfo(Path.Combine(current.FullName, name));
                if (!file.Exists || (file.Attributes & (FileAttributes.ReparsePoint | FileAttributes.Directory)) != 0 || file.Length < 16)
                    continue;
                if (LooksCompatible(file.FullName, image))
                    return file.FullName;
            }
        }
        return null;
    }

    private static bool LooksCompatible(string filePath, ImageDocument image)
    {
        var checkedRows = 0;
        var validRows = 0;
        foreach (var line in File.ReadLines(filePath))
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            if (!TryParseRow(line, out var rva, out _, out _)) continue;
            checkedRows++;
            var va = unchecked(image.PreferredBase + rva);
            if (image.IsExecutable(va)) validRows++;
            if (checkedRows >= 64) break;
        }
        return checkedRows > 0 && validRows * 100 >= checkedRows * 95;
    }

    private static IReadOnlyDictionary<ulong, DebugFunctionSymbol[]>? Parse(string filePath, ImageDocument image)
    {
        var grouped = new Dictionary<ulong, List<DebugFunctionSymbol>>();
        long total = 0, valid = 0;
        foreach (var line in File.ReadLines(filePath))
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            if (!TryParseRow(line, out var rva, out var size, out var name)) continue;
            total++;
            var address = checked(image.PreferredBase + rva);
            if (!image.IsExecutable(address)) continue;
            valid++;
            if (!grouped.TryGetValue(address, out var list)) grouped[address] = list = [];
            if (!list.Any(existing => existing.RawName == name))
                list.Add(new(address, size, name, name, null, null));
        }
        if (total == 0 || valid * 100 < total * 95) return null;
        return grouped.ToDictionary(p => p.Key, p => p.Value.ToArray());
    }

    private static bool TryParseRow(string line, out ulong rva, out ulong size, out string name)
    {
        rva = 0;
        size = 0;
        name = "";
        var t1 = line.IndexOf('\t');
        if (t1 <= 0) return false;
        var t2 = line.IndexOf('\t', t1 + 1);
        if (t2 <= t1 + 1) return false;
        var t3 = line.IndexOf('\t', t2 + 1);
        if (t3 <= t2 + 1 || t3 + 1 >= line.Length) return false;

        var rvaSpan = line.AsSpan(0, t1).Trim();
        if (rvaSpan.StartsWith("0x", StringComparison.OrdinalIgnoreCase)) rvaSpan = rvaSpan[2..];
        if (!ulong.TryParse(rvaSpan, NumberStyles.HexNumber, CultureInfo.InvariantCulture, out rva)) return false;
        if (!ulong.TryParse(line.AsSpan(t1 + 1, t2 - t1 - 1).Trim(), NumberStyles.Integer, CultureInfo.InvariantCulture, out size)) return false;
        name = line[(t3 + 1)..].Trim();
        return name.Length > 0;
    }
}

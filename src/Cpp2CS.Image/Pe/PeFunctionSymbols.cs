using System.Globalization;
using System.Security.Cryptography;

namespace Cpp2CS.Image;

/// <summary>
/// 读取显式指定的 PE 旁侧函数符号表（TSV：RVA、长度、作用域、名字）。
/// 仅填充 <see cref="ImageDocument.DebugFunctionSymbols"/> 供 helper 符号提供者使用；
/// 不再按文件名在目录树中隐式查找，未显式提供时返回空表。
/// </summary>
internal static class PeFunctionSymbols
{
    internal static (IReadOnlyDictionary<ulong, DebugFunctionSymbol[]> Functions, string Source, string Sha256)
        ReadExplicit(string symbolsPath, ImageDocument image)
    {
        var fullPath = Path.GetFullPath(symbolsPath);
        if (!File.Exists(fullPath))
            throw new InvalidDataException($"找不到符号表文件：{symbolsPath}");
        var fileBytes = File.ReadAllBytes(fullPath);
        var hash = Convert.ToHexStringLower(SHA256.HashData(fileBytes));
        var parsed = Parse(fileBytes, image, out var valid, out var total);
        if (parsed is null)
            throw new InvalidDataException($"符号表格式无效或与当前映像不匹配：{symbolsPath}（有效可执行地址 {valid}/{total}）");
        return (parsed, $"explicit-tsv:{Path.GetFileName(fullPath)}", hash);
    }

    private static IReadOnlyDictionary<ulong, DebugFunctionSymbol[]>? Parse(
        byte[] fileBytes, ImageDocument image, out long valid, out long total)
    {
        var grouped = new Dictionary<ulong, List<DebugFunctionSymbol>>();
        total = 0;
        valid = 0;
        using var stream = new MemoryStream(fileBytes, writable: false);
        using var reader = new StreamReader(stream);
        while (reader.ReadLine() is { } line)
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

namespace Cpp2CS.Front.Arm64;

/// <summary>ARM64 专属的代码不变式核对（Cortex-A53 勘误 843419 补丁）。</summary>
public static class Arm64CodeChecks
{
    public static void Run(FactChecks checks, CodeMap map)
    {
        static string Hex(ulong a) => $"0x{a:x}";
        checks.Add("code.erratum843419", "Error", map.Patches.Count,
            map.Patches.Values.Where(p => p.AdrpPageOffset is null).Select(p => $"{Hex(p.Site)} → {Hex(p.Stub)}").ToArray(),
            "每个补丁位置之前 1–4 条内有 ADRP；ADRP 页内偏移分布：" + string.Join("，", map.Patches.Values
                .GroupBy(p => p.AdrpPageOffset).OrderByDescending(g => g.Count()).Select(g => $"{(g.Key is { } o ? $"0x{o:x3}" : "无")}={g.Count()}")));
    }
}

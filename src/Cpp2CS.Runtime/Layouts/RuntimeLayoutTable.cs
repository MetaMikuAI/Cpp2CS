using Cpp2CS.Model;

namespace Cpp2CS.Runtime;

/// <summary>按“版本系列、目标 ABI”索引的运行时结构布局表。</summary>
public static class RuntimeLayoutTable
{
    private static readonly Dictionary<RuntimeLayoutKey, RuntimeStructLayout> Entries = new()
    {
        [new("2022.3", TargetAbi.Itanium)] = Layout2022_3Itanium.Instance,
        [new("2022.3", TargetAbi.Msvc)] = Layout2022_3Msvc.Instance,
    };

    public static RuntimeStructLayout? TryGet(string versionSeries, TargetAbi targetAbi) =>
        Entries.GetValueOrDefault(new(versionSeries, targetAbi));

    public static RuntimeStructLayout Get(string versionSeries, TargetAbi targetAbi) =>
        TryGet(versionSeries, targetAbi)
        ?? throw new NotSupportedException($"尚未登记运行时结构布局：({versionSeries}, {targetAbi})");

    public static RuntimeStructLayout Get(TargetAbi targetAbi, string versionSeries = "2022.3") =>
        Get(versionSeries, targetAbi);

    public static RuntimeStructLayout Get(TargetDataLayout dataLayout, string versionSeries = "2022.3") =>
        Get(versionSeries, dataLayout.TargetAbi);
}

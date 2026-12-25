using Cpp2CS.Model;

namespace Cpp2CS.Runtime;

/// <summary>按“版本系列、目标 ABI”索引的运行时结构布局表。</summary>
public static class RuntimeLayoutTable
{
    private static readonly Dictionary<RuntimeLayoutKey, RuntimeStructLayout> Entries = new()
    {
        [new("2021.3", TargetAbi.Itanium)] = Layout2021_3Itanium.Instance,
        [new("2021.3", TargetAbi.Msvc)] = Layout2021_3Msvc.Instance,
        [new("2022.3", TargetAbi.Itanium)] = Layout2022_3Itanium.Instance,
        [new("2022.3", TargetAbi.Msvc)] = Layout2022_3Msvc.Instance,
    };

    /// <summary>
    /// 按注册表版本选候选布局。2022.1 以及 2023.1 起的版本，注册表与 2022.2、2022.3 相同而布局不同，
    /// 从版本分不开；候选是否适用由 ClassLayoutEvidence 按代码核对。
    /// </summary>
    public static string VersionSeriesFor(double il2CppVersion) => il2CppVersion < 29.1 ? "2021.3" : "2022.3";

    public static RuntimeStructLayout ForVersion(TargetAbi targetAbi, double il2CppVersion) =>
        Get(VersionSeriesFor(il2CppVersion), targetAbi);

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

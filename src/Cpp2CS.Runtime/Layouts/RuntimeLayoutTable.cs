using Cpp2CS.Model;

namespace Cpp2CS.Runtime;

/// <summary>按 Unity 版本与目标 ABI 取运行时结构布局。</summary>
public static class RuntimeLayoutTable
{
    /// <summary>版本写到次版本即可（“2022.3”），这时取这个次版本最后一段的布局。</summary>
    public static RuntimeStructLayout? TryGet(string version, TargetAbi targetAbi)
    {
        if (UnityVersion.TryParse(version, out var exact)) return Il2CppFormats.ForUnity(exact)?.Layout(targetAbi);
        return UnityVersion.TryParse(version + ".0", out var series)
            ? Il2CppFormats.All.LastOrDefault(f => f.CoversSeries(series.Major, series.Minor))?.Layout(targetAbi) : null;
    }

    public static RuntimeStructLayout Get(string version, TargetAbi targetAbi) =>
        TryGet(version, targetAbi)
        ?? throw new NotSupportedException($"尚未登记运行时结构布局：({version}, {targetAbi})");

    public static RuntimeStructLayout Get(TargetAbi targetAbi, string version = "2022.3") =>
        Get(version, targetAbi);

    public static RuntimeStructLayout Get(TargetDataLayout dataLayout, string version = "2022.3") =>
        Get(version, dataLayout.TargetAbi);
}

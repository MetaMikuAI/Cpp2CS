using System.Globalization;
using System.Reflection;
using Cpp2CS.Model;

namespace Cpp2CS.Runtime;

/// <summary>
/// 一段 Unity 版本共用的二进制格式：运行时结构、注册表、元数据文件三部分的字段。数据由 scripts/formats 从 libil2cpp 头文件生成，
/// 代码里只写用哪个字段，不写版本号。
/// </summary>
public sealed class Il2CppFormat
{
    private readonly Dictionary<string, string> cells;
    private readonly (UnityVersion First, UnityVersion Last)[] ranges;
    private readonly Dictionary<TargetAbi, RuntimeStructLayout> layouts = [];

    internal Il2CppFormat(string name, string versions, Dictionary<string, string> cells)
    {
        Name = name;
        this.cells = cells;
        ranges = versions.Split(',').Select(r => r.Split("..")).Select(r => (UnityVersion.Parse(r[0]), UnityVersion.Parse(r[^1]))).ToArray();
        Versions = versions.Replace("..", "–").Replace(",", "、");
        foreach (var abi in new[] { TargetAbi.Itanium, TargetAbi.Msvc }) layouts[abi] = CreateLayout(abi);
    }

    /// <summary>用其中最早的正式版命名。</summary>
    public string Name { get; }
    public string Versions { get; }
    public int MetadataVersion => Offset("Header.version");

    /// <summary>
    /// 生成代码一侧的版本。元数据文件头的 29 和 31 都横跨 2021 与 2022 两代生成器，用注册表里有没有分开的未解析调用表区分：没有的写作 29，有的从 29.1 起。
    /// </summary>
    public double GeneratorVersion => Has("CodeUnresolvedInstance") ? Math.Max(29.1, MetadataVersion) : Math.Min(29, MetadataVersion);

    public bool Has(string name) => cells.ContainsKey(name);

    /// <summary>字段的偏移或数值；这个版本没有这一项时为 -1。</summary>
    public int Offset(string name) => cells.TryGetValue(name, out var cell) ? int.Parse(cell, CultureInfo.InvariantCulture) : -1;

    public string? Cell(string name) => cells.GetValueOrDefault(name);

    /// <summary>以 prefix 开头的各项，按结构里的次序。</summary>
    public IEnumerable<(string Name, string Cell)> Fields(string prefix) =>
        cells.Where(c => c.Key.StartsWith(prefix, StringComparison.Ordinal)).Select(c => (c.Key[prefix.Length..], c.Value));

    public bool Covers(UnityVersion version) => ranges.Any(r => version >= r.First && version <= r.Last);

    internal bool CoversSeries(int major, int minor) => ranges.Any(r => (r.First.Major, r.First.Minor).CompareTo((major, minor)) <= 0 && (r.Last.Major, r.Last.Minor).CompareTo((major, minor)) >= 0);

    public RuntimeStructLayout Layout(TargetAbi abi) => layouts[abi];

    /// <summary>两种格式的运行时结构是否相同；相同时不必再区分。</summary>
    public bool SameLayout(Il2CppFormat other, TargetAbi abi) =>
        Layout(abi) == other.Layout(abi) with { ReferenceVersion = Name };

    public override string ToString() => $"Unity {Versions}";

    private RuntimeStructLayout CreateLayout(TargetAbi abi)
    {
        var layout = Activator.CreateInstance<RuntimeStructLayout>();
        foreach (var property in typeof(RuntimeStructLayout).GetProperties(BindingFlags.Public | BindingFlags.Instance))
            if (property.PropertyType == typeof(int) && property.CanWrite) property.SetValue(layout, Value(property.Name));
        return layout with { ReferenceVersion = Name, TargetAbi = abi };

        int Value(string name)
        {
            if (abi == TargetAbi.Msvc && cells.TryGetValue("msvc." + name, out var own)) return own == Il2CppFormats.Absent ? -1 : int.Parse(own, CultureInfo.InvariantCulture);
            return Offset(name);
        }
    }
}

/// <summary>Unity 正式版的版本号。</summary>
public readonly record struct UnityVersion(int Major, int Minor, int Patch, int Build) : IComparable<UnityVersion>
{
    public static UnityVersion Parse(string text) => TryParse(text, out var version) ? version : throw new FormatException($"不是 Unity 正式版版本号：{text}");

    /// <summary>读 2022.3.62f2 这样的写法；末尾的 f 及其后可以省略，这时当作 f1。</summary>
    public static bool TryParse(string text, out UnityVersion version)
    {
        version = default;
        var parts = text.Split('.');
        if (parts.Length != 3) return false;
        var tail = parts[2].Split('f');
        if (tail.Length > 2 || !int.TryParse(parts[0], NumberStyles.None, CultureInfo.InvariantCulture, out var major)
            || !int.TryParse(parts[1], NumberStyles.None, CultureInfo.InvariantCulture, out var minor)
            || !int.TryParse(tail[0], NumberStyles.None, CultureInfo.InvariantCulture, out var patch)) return false;
        var build = 1;
        if (tail.Length == 2 && !int.TryParse(tail[1].TakeWhile(char.IsAsciiDigit).ToArray(), NumberStyles.None, CultureInfo.InvariantCulture, out build)) return false;
        version = new(major, minor, patch, build);
        return true;
    }

    public int CompareTo(UnityVersion other) => (Major, Minor, Patch, Build).CompareTo((other.Major, other.Minor, other.Patch, other.Build));
    public static bool operator <(UnityVersion a, UnityVersion b) => a.CompareTo(b) < 0;
    public static bool operator >(UnityVersion a, UnityVersion b) => a.CompareTo(b) > 0;
    public static bool operator <=(UnityVersion a, UnityVersion b) => a.CompareTo(b) <= 0;
    public static bool operator >=(UnityVersion a, UnityVersion b) => a.CompareTo(b) >= 0;
    public override string ToString() => $"{Major}.{Minor}.{Patch}f{Build}";
}

/// <summary>已收录的全部格式。</summary>
public static class Il2CppFormats
{
    internal const string Absent = "-";

    public static IReadOnlyList<Il2CppFormat> All { get; } = Read();

    public static string Supported => string.Join("、", All.Select(f => f.MetadataVersion).Distinct().Order());

    public static IReadOnlyList<Il2CppFormat> ForMetadata(int version) => All.Where(f => f.MetadataVersion == version).ToArray();

    public static Il2CppFormat? ForUnity(UnityVersion version) => All.FirstOrDefault(f => f.Covers(version));

    private static Il2CppFormat[] Read()
    {
        using var stream = typeof(Il2CppFormats).Assembly.GetManifestResourceStream("il2cpp-formats") ?? throw new InvalidOperationException("缺少嵌入的格式表");
        using var reader = new StreamReader(stream);
        var rows = reader.ReadToEnd().Split('\n', StringSplitOptions.RemoveEmptyEntries).Where(l => l[0] != '#').Select(l => l.Split('\t')).ToArray();
        var formats = new Il2CppFormat[rows[0].Length - 1];
        for (var column = 1; column <= formats.Length; column++)
            formats[column - 1] = new(rows[0][column], rows[1][column],
                rows.Skip(2).Where(r => r[column] != Absent || r[0].StartsWith("msvc.", StringComparison.Ordinal)).ToDictionary(r => r[0], r => r[column]));
        return formats;
    }
}

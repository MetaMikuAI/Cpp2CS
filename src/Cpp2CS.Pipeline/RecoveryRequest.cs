
namespace Cpp2CS.Pipeline;

/// <summary>一次恢复的显式输入、范围和输出策略。</summary>
public sealed record RecoveryRequest(string Binary, string Metadata, string Output)
{
    public Cpp2CS.Options.RecoveryOptions Options { get; init; } = new();
    public string Profile { get; init; } = "core";
    public bool All { get; init; }
    public string[] Namespaces { get; init; } = [];
    public string[]? Assemblies { get; init; }
    public string? Methods { get; init; }
    /// <summary>顶层类型全名清单（每行一个，取制表符前的第一列）；选择这些类型及其嵌套类型的全部方法。</summary>
    public string? Types { get; init; }
    public int Limit { get; init; } = int.MaxValue;
    public int Jobs { get; init; } = 1;
    public bool NoSource { get; init; }
    /// <summary>只导出桩：不恢复方法体，每个方法都是占位体。类型、成员和签名与正常导出相同。</summary>
    public bool StubsOnly { get; init; }
    /// <summary>
    /// 单个方法崩溃不中断整轮：崩溃记为洞，所有没有方法体的方法写成 Unrecovered 标记。
    /// 用来得到结构完整的工程；排查问题时不要开，崩溃的堆栈只留下第一行。
    /// </summary>
    public bool KeepGoing { get; init; }
    /// <summary>
    /// 托管堆的水位（GB），只能和 <see cref="KeepGoing"/> 一起用；没有给出时不看堆。
    /// 超过后放弃已经运行较久的方法，结果因此取决于机器和并行度，不要用来做前后对比。
    /// </summary>
    public int? HeapLimit { get; init; }
    /// <summary>已知与原生不一致的方法清单（每行首列为十六进制地址）；这些方法按洞发布，原因“对照不一致”。</summary>
    public string? KnownMismatch { get; init; }
    public string SourceLayout { get; init; } = "flat";

    public bool HasScope => (All ? 1 : 0) + (Namespaces.Length > 0 ? 1 : 0)
        + (Assemblies is { Length: > 0 } ? 1 : 0) + (!string.IsNullOrWhiteSpace(Methods) ? 1 : 0) + (!string.IsNullOrWhiteSpace(Types) ? 1 : 0) == 1;

    public void Validate()
    {
        if (Profile != "core") throw new ArgumentException("--profile 只支持 core");
        if (!HasScope) throw new ArgumentException("必须且只能指定一种恢复范围");
        if (Jobs < 1) throw new ArgumentException("--jobs 必须大于零");
        if (Limit < 1) throw new ArgumentException("--limit 必须大于零");
        if (HeapLimit < 1) throw new ArgumentException("--heap-limit 必须大于零");
        if (!KeepGoing && HeapLimit is not null) throw new ArgumentException("--heap-limit 只能和 --keep-going 一起用");
        if (Options.WithoutRules?.Except(Cpp2CS.Idioms.IdiomRewriter.Rules).ToArray() is { Length: > 0 } unknown)
            throw new ArgumentException($"--without 没有规则 {string.Join("、", unknown)}；可用：{string.Join(" ", Cpp2CS.Idioms.IdiomRewriter.Rules.Order(StringComparer.Ordinal))}");
        if (SourceLayout is not ("flat" or "project")) throw new ArgumentException("--source-layout 必须是 flat 或 project");
    }

    public static RecoveryRequest Parse(string binary, string metadata, string output, string[] options)
    {
        var request = new RecoveryRequest(binary, metadata, output) { Options = RecoveryEnvironment.Read() };
        var scopes = 0;
        for (var i = 0; i < options.Length; i++)
        {
            var option = options[i];
            if (option == "--all") { request = request with { All = true }; scopes++; continue; }
            if (option == "--no-source") { request = request with { NoSource = true }; continue; }
            if (option == "--stubs-only") { request = request with { StubsOnly = true }; continue; }
            if (option == "--keep-going") { request = request with { KeepGoing = true }; continue; }
            if (option == "--pass-hits")
            {
                var settings = request.Options;
                request = request with { Options = settings with { Diagnostics = settings.Diagnostics with { PassHits = true } } };
                continue;
            }
            if (++i == options.Length) throw new ArgumentException($"{option} 缺少参数");
            var value = options[i];
            if (option is "--namespaces" or "--assemblies" or "--methods" or "--types") scopes++;
            request = option switch
            {
                "--profile" => request with { Profile = value },
                "--fact-cache-file" => request with { Options = request.Options with { FactCacheFile = Path.GetFullPath(value) } },
                "--symbols" => request with { Options = request.Options with { SymbolsFile = Path.GetFullPath(value) } },
                "--unity-version" => request with { Options = request.Options with { UnityVersion = Cpp2CS.Runtime.UnityVersion.Parse(value) } },
                "--namespaces" => request with { Namespaces = Split(value) },
                "--assemblies" => request with { Assemblies = Split(value) },
                "--methods" => request with { Methods = value },
                "--types" => request with { Types = value },
                "--limit" => request with { Limit = int.Parse(value) },
                "--jobs" => request with { Jobs = int.Parse(value) },
                "--heap-limit" => request with { HeapLimit = int.Parse(value) },
                "--source-layout" => request with { SourceLayout = value },
                "--without" => request with { Options = request.Options with { WithoutRules = Split(value).ToHashSet(StringComparer.Ordinal) } },
                "--known-mismatch" => request with { KnownMismatch = value },
                _ => throw new ArgumentException($"未知参数 {option}"),
            };
        }
        if (scopes != 1) return request with { All = false, Namespaces = [], Assemblies = null, Methods = null, Types = null };
        return request;
    }

    /// <summary>类型清单中的顶层类型全名。</summary>
    public HashSet<string>? TypeNames() => Types is null ? null
        : File.ReadLines(Types).Where(l => l.Length > 0 && !l.StartsWith('#')).Select(l => l.Split('\t')[0].Trim()).ToHashSet(StringComparer.Ordinal);

    private static string[] Split(string value) => value.Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries);
}

/// <summary>写出统计不代表编译或执行验证；报告保留各阶段失败。</summary>
public sealed record RecoveryRunResult(string Output, string Report, int SelectedMethods, int EmittedMethods, int EmitFailures, int PartialMethods);

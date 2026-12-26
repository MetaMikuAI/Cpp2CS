namespace Cpp2CS.Managed;

/// <summary>折叠调用选定目标的把握，依次递减。</summary>
public static class FoldTier
{
    /// <summary>调用现场只容得下这一个候选。</summary>
    public const string Unique = "唯一";
    /// <summary>剩下的候选行为相同，只是名字不同。</summary>
    public const string Alias = "纯别名";
    /// <summary>剩下几个，选中的对其余每一个都有证据：形参更贴合、内容独占，或是正在恢复的方法所重写的那一个。</summary>
    public const string Settled = "证据定下";
    /// <summary>证据分不开，按固定次序选；所在方法最高只到 unverified。</summary>
    public const string Ambiguous = "封顶";

    /// <summary>写进分级与恢复报告的说明：方法里有封顶的调用。</summary>
    public const string AmbiguousNote = "折叠候选不唯一";
    /// <summary>写进分级与恢复报告的说明：方法里没有封顶的调用，但有证据定下的。</summary>
    public const string SettledNote = "折叠候选按证据定下";
}

/// <summary>入口候选来自注册表，调用点只保存筛选结果和各原因的计数。</summary>
public sealed record CallResolution(ulong Site, ulong? NativeEntry, IReadOnlyList<MethodRef> EntryCandidates,
    MethodRef? Selected, string Status, int Remaining, IReadOnlyDictionary<string, int> Rejections)
{
    public IReadOnlyList<int>? SurvivingIndices { get; init; }
    /// <summary>折叠调用的判定档位，见 <see cref="FoldTier"/>。</summary>
    public string? Tier { get; init; }
    /// <summary>第一层各条规矩淘汰的入口候选下标。</summary>
    public IReadOnlyDictionary<string, int[]>? Layer1Eliminated { get; init; }
    /// <summary>第一层因会把候选排光而未生效的规矩。</summary>
    public IReadOnlyList<string>? Layer1Fallbacks { get; init; }
    /// <summary>第二层实际区分出选中候选的排序依据。</summary>
    public string? Layer2Rule { get; init; }
}

/// <summary>当前类型解中一次调用可采用的托管身份，以及决定它的证据或缺口。</summary>
public sealed record CallBinding(MethodRef? Method, string Reason)
{
    /// <summary>进入候选之前就筛掉的，不在入口候选里。</summary>
    public const string OutOfReach = "调用方引用不到它的程序集";

    /// <summary>第一层排除后、决胜前的实例（已按第二层排序）。</summary>
    public IReadOnlyList<MethodRef>? SurvivingCandidates { get; init; }
    /// <summary>按第二层顺序排列的入口下标，指向泛型代入前的候选。</summary>
    public IReadOnlyList<int>? SurvivingIndices { get; init; }
    public IReadOnlyDictionary<string, int> Rejections { get; init; } = System.Collections.ObjectModel.ReadOnlyDictionary<string, int>.Empty;

    /// <summary>祖先构造只提供待证事件，不是可绑定的目标，也不参加折叠决胜。</summary>
    internal IReadOnlyList<MethodRef> ConstructorInputs { get; init; } = [];

    /// <summary>排在最前的候选比其余的多一条证据；决胜时先定这样的调用，它们再给别的调用作证。</summary>
    internal bool Leads { get; init; }

    /// <summary>折叠调用需封顶在 unverified，档位为 <see cref="FoldTier.Ambiguous"/>。</summary>
    public bool FoldedAmbiguous { get; init; }

    /// <summary>折叠调用的判定档位，见 <see cref="FoldTier"/>。</summary>
    public string? Tier { get; init; }

    /// <summary>第一层各条规矩淘汰的入口候选下标。</summary>
    public IReadOnlyDictionary<string, int[]>? Layer1Eliminated { get; init; }

    /// <summary>第一层因会把候选排光而未生效的规矩。</summary>
    public IReadOnlyList<string>? Layer1Fallbacks { get; init; }

    /// <summary>第二层实际区分出选中候选的排序依据。</summary>
    public string? Layer2Rule { get; init; }

    public CallResolution At(ulong site, ulong? nativeEntry, IReadOnlyList<MethodRef> candidates, string? targetProblem = null)
    {
        var rejected = Rejections;
        // 已经解析的直接调用可能没有经过逐个候选核对。
        if (rejected.Count == 0 && SurvivingCandidates is null && ConstructorInputs.Count == 0)
            rejected = new Dictionary<string, int> { [Method is null ? Reason : "调用目标已确定"] = candidates.Count - (Method is null ? 0 : 1) };
        var remaining = candidates.Count - rejected.Where(r => r.Key != OutOfReach).Sum(r => r.Value);
        if (ConstructorInputs.Count > 0)
            return new(site, nativeEntry, candidates, null, "proof-input", remaining, rejected)
            {
                Layer1Eliminated = Layer1Eliminated is { Count: > 0 } ? Layer1Eliminated : null,
                Layer1Fallbacks = Layer1Fallbacks is { Count: > 0 } ? Layer1Fallbacks : null,
            };
        var selected = Method is not null && targetProblem is null;
        return new(site, nativeEntry, candidates, Method, selected ? "selected" : "blocked", remaining, rejected)
        {
            SurvivingIndices = selected && remaining > 1 ? SurvivingIndices : null,
            Tier = selected ? Tier : null,
            Layer1Eliminated = Layer1Eliminated is { Count: > 0 } ? Layer1Eliminated : null,
            Layer1Fallbacks = Layer1Fallbacks is { Count: > 0 } ? Layer1Fallbacks : null,
            Layer2Rule = selected ? Layer2Rule : null,
        };
    }
}

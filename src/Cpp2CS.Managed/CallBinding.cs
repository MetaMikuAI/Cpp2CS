namespace Cpp2CS.Managed;

/// <summary>入口候选来自注册表，调用点只保存筛选结果和各原因的计数。</summary>
public sealed record CallResolution(ulong Site, ulong? NativeEntry, IReadOnlyList<MethodRef> EntryCandidates,
    MethodRef? Selected, string Status, int Remaining, IReadOnlyDictionary<string, int> Rejections)
{
    public IReadOnlyList<int>? SurvivingIndices { get; init; }
    /// <summary>折叠调用的判定档位：唯一、纯别名、封顶。</summary>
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
    /// <summary>第一层排除后、决胜前的实例（已按第二层排序）。</summary>
    public IReadOnlyList<MethodRef>? SurvivingCandidates { get; init; }
    /// <summary>按第二层顺序排列的入口下标，指向泛型代入前的候选。</summary>
    public IReadOnlyList<int>? SurvivingIndices { get; init; }
    public IReadOnlyDictionary<string, int> Rejections { get; init; } = System.Collections.ObjectModel.ReadOnlyDictionary<string, int>.Empty;

    /// <summary>祖先构造只提供待证事件，不是可绑定的目标，也不参加折叠决胜。</summary>
    internal IReadOnlyList<MethodRef> ConstructorInputs { get; init; } = [];

    /// <summary>排在最前的候选比其余的多一条证据；决胜时先定这样的调用，它们再给别的调用作证。</summary>
    internal bool Leads { get; init; }

    /// <summary>折叠调用需封顶在 unverified（第一层后剩多个且非纯别名）。</summary>
    public bool FoldedAmbiguous { get; init; }

    /// <summary>折叠调用的判定档位：唯一、纯别名、封顶。</summary>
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
        var remaining = candidates.Count - rejected.Values.Sum();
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

namespace Cpp2CS.Managed;

public sealed record CallCandidate(MethodRef Method, string Evidence, string? Rejection = null);

public sealed record CallResolution(ulong Site, ulong? NativeEntry, int TypeVersion, IReadOnlyList<CallCandidate> Candidates,
    MethodRef? Selected, string Status)
{
    public string? Reason { get; init; }
    public int? Block { get; init; }
}

/// <summary>当前类型解中一次调用可采用的托管身份，以及决定它的证据或缺口。</summary>
public sealed record CallBinding(MethodRef? Method, string Reason)
{
    /// <summary>代码折叠多候选经调用现场核对后剩余的候选（多于 1 个时记录）。</summary>
    public IReadOnlyList<MethodRef>? SurvivingCandidates { get; init; }

    /// <summary>祖先构造只提供待证事件，不是可绑定的目标，也不参加折叠决胜。</summary>
    internal IReadOnlyList<MethodRef> ConstructorInputs { get; init; } = [];

    /// <summary>该调用通过代码折叠多候选按（程序集名，token）升序消歧选中，方法需标"折叠候选不唯一"。</summary>
    public bool FoldedAmbiguous { get; init; }

    public CallResolution At(ulong site, ulong? nativeEntry, int typeVersion, int block, IReadOnlyList<MethodRef> candidates,
        string origin, string? targetProblem = null)
    {
        if (ConstructorInputs.Count > 0)
            return new(site, nativeEntry, typeVersion, ConstructorInputs.Select(m => new CallCandidate(m, Reason)).ToArray(),
                null, "proof-input") { Block = block, Reason = Reason };
        if (SurvivingCandidates is { Count: > 1 } surviving)
        {
            var resolved = Method is not null && targetProblem is null;
            var list = surviving.Select(m => new CallCandidate(
                m,
                resolved && NativeBindings.MethodInstances.Equals(m, Method!)
                    ? "折叠候选-按程序集与token升序选中"
                    : "折叠候选-通过现场核对")).ToArray();
            return new(site, nativeEntry, typeVersion, list, Method, resolved ? "selected" : "blocked")
            {
                Block = block,
                Reason = targetProblem ?? (FoldedAmbiguous ? "折叠候选不唯一" : Reason),
            };
        }
        return new(site, nativeEntry, typeVersion,
            candidates.Select(m => new CallCandidate(m, origin)).ToArray(), Method, Method is not null && targetProblem is null ? "selected" : "blocked")
        {
            Block = block,
            Reason = targetProblem ?? Reason,
        };
    }
}

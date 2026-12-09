
namespace Cpp2CS.Managed;

public sealed record CallCandidate(MethodRef Method, string Evidence, string? Rejection = null);
public sealed record CallResolution(ulong Site, ulong? NativeEntry, int TypeVersion, IReadOnlyList<CallCandidate> Candidates,
    MethodRef? Selected, string Status)
{
    public string? Reason { get; init; }
    public int? Block { get; init; }
}

/// <summary>当前类型解中一次调用可采用的托管身份，以及决定它的证据或缺口。</summary>
internal sealed record CallBinding(MethodRef? Method, string Reason)
{
    // 调用身份与后续实参、帧、返回值的降级分开记录；拒绝身份时也保留入口的真实候选。
    internal CallResolution At(ulong site, ulong? nativeEntry, int typeVersion, int block, IReadOnlyList<MethodRef> candidates,
        string origin, string? targetProblem = null) => new(site, nativeEntry, typeVersion,
            candidates.Select(m => new CallCandidate(m, origin)).ToArray(), Method, Method is not null && targetProblem is null ? "selected" : "blocked")
        { Block = block, Reason = targetProblem ?? Reason };
}

namespace Cpp2CS.Managed;

/// <summary>未恢复之处：编号与来源独立于可读说明，派生诊断保留根因编号。</summary>
public sealed record RecoveryHole(ulong Address, string Reason, bool Derived = false)
{
    public string Code { get; init; } = "recovery.unsupported";
    public string Category => RecoveryCategories.Of(Code);
    public int Id { get; init; }
    public int? CauseId { get; init; }
}
public enum RuntimeDeclarationKind { Delegate, PlatformInvoke, InternalCall }
public sealed record MethodRecoveryResult(MethodRef Method, ulong Entry, ManagedBody? Body, IReadOnlyList<RecoveryHole> Holes)
{
    public IReadOnlyList<PassStep> Passes { get; init; } = [];
    /// <summary>提升之后、规则之前，腰上不变量的违例。只计数，不影响恢复。</summary>
    public IReadOnlyList<Cpp2CS.Diagnostics.WaistViolation> Waist { get; init; } = [];
    public IReadOnlyList<Cpp2CS.Diagnostics.AnalysisStep> Analyses { get; init; } = [];
    public IReadOnlyList<Cpp2CS.Diagnostics.RuleTrace> Rules { get; init; } = [];
    public IReadOnlyList<Cpp2CS.Managed.CallResolution> Calls { get; init; } = [];
    /// <summary>源码形态重组前的调用点。语句合并或移动后，语句地址不再标识全部原生调用。</summary>
    internal IReadOnlyList<(ulong Site, MethodRef Method)>? CallsBeforeSourceForm { get; init; }
    /// <summary>方法中至少有一处可达调用的折叠候选分不开，按固定次序选中。</summary>
    public bool HasAmbiguousFoldedCall { get; init; }
    /// <summary>方法里折叠调用的说明，按把握最低的一处；都是唯一或纯别名时为 null。</summary>
    public string? FoldedCallNote => HasAmbiguousFoldedCall ? FoldTier.AmbiguousNote : Calls.Any(c => c.Tier == FoldTier.Settled) ? FoldTier.SettledNote : null;
    /// <summary>L2 的拒绝记录与未消化的运行时痕迹，用于归因方法的洞。</summary>
    public IReadOnlyList<Cpp2CS.Diagnostics.RuleRejection> Rejections { get; init; } = [];
    /// <summary>已核验的运行时声明；没有恢复原生方法体，不计入方法体及字节覆盖率。</summary>
    public RuntimeDeclarationKind? Declaration { get; init; }
    public NativeImport? PlatformImport { get; init; }
    /// <summary>有洞时已恢复部分组成的方法体：洞写成 <see cref="ManagedHole"/>/<see cref="HoleValue"/>，只供阅读，不进执行对照与指标。</summary>
    public ManagedBody? Partial { get; init; }
}

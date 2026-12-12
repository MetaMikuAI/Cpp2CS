namespace Cpp2CS.Managed;

public sealed record ClassTableSlot(DefinitionRef Owner, long Offset, MethodRef Method)
{
    public bool Equals(ClassTableSlot? other) => other is not null && Offset == other.Offset && TypeRefs.Representations.Equals(Owner, other.Owner)
        && NativeBindings.MethodInstances.Equals(Method, other.Method);
    public override int GetHashCode() => HashCode.Combine(Owner, Offset, Method);
}

public sealed record ConditionalInlineTemplate(ManagedBody Body, ClassTableSlot Slot, ulong Entry, ulong Read);

/// <summary>未恢复之处：编号与来源独立于可读说明，派生诊断保留根因编号。</summary>
public sealed record RecoveryHole(ulong Address, string Reason, bool Derived = false)
{
    public const string Unclassified = "recovery.unsupported";
    public string Code { get; init; } = Unclassified;
    public string Category => RecoveryCategories.Of(this);
    public int Id { get; init; }
    public int? CauseId { get; init; }
    public ConstructionBlocker? ConstructionBlocker { get; init; }

    public MetadataCacheAccess? MetadataCache { get; init; }
    public ulong? GuardBranch { get; init; }

    // 方法内的生产者身份。只有缺失值的生产者也保留在最终诊断中，消费者才有可公布的根因。
    public HoleProducer? MissingValue { get; init; }
    public HoleProducer? RequiredValue { get; init; }

    public static RecoveryHole[] Collect(IEnumerable<RecoveryHole> reports)
    {
        var holes = reports.DistinctBy(h => (h.Address, h.Code, h.Reason, h.MissingValue, h.RequiredValue, h.MetadataCache, h.GuardBranch))
            .Select((h, i) => h with { Id = i + 1, Derived = false, CauseId = null }).ToArray();
        if (!holes.Any(h => h.RequiredValue.HasValue || h.GuardBranch.HasValue)) return holes;
        var guards = holes.Where(h => h.GuardBranch.HasValue && h.MetadataCache?.Action == MetadataCacheAction.ReadGuard)
            .GroupBy(h => h.GuardBranch!.Value).Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.First().Id);
        var roots = holes.Where(h => h.MissingValue.HasValue && !h.RequiredValue.HasValue)
            .GroupBy(h => h.MissingValue!.Value).Where(g => g.Count() == 1)
            .ToDictionary(g => g.Key, g => g.First().Id);
        for (var i = 0; i < holes.Length; i++)
            if (holes[i].GuardBranch is { } branch && guards.TryGetValue(branch, out var guard) && holes[i].Id != guard)
                holes[i] = holes[i] with { Derived = true, CauseId = guard };
            else if (holes[i].RequiredValue is { } required && roots.TryGetValue(required, out var root))
                holes[i] = holes[i] with { Derived = true, CauseId = root };
        return holes;
    }
}

// 只带方法内的读取编号或调用点身份，诊断结果无需持有原生语句和 SSA 图。
public readonly record struct HoleProducer(int ReadId, Cpp2CS.Ir.CallSite? Call = null)
{
    public HoleProducer(Cpp2CS.Ir.CallSite call) : this(0, call) { }
}

public enum MetadataCacheAction { ReadGuard, SetGuard, ResolveSlot }
public readonly record struct MetadataCacheAccess(MetadataCacheAction Action, ulong Storage);

public enum RuntimeDeclarationKind { Delegate, PlatformInvoke }
public sealed record VerifiedNativeRange(ulong Start, ulong End, string Evidence);
public sealed record MethodRecoveryResult(MethodRef Method, ulong Entry, ManagedBody? Body, IReadOnlyList<RecoveryHole> Holes)
{
    /// <summary>同一开放声明的 this 字段和返回类型均由登记表及原生字段数据流核实，不依赖具体实参的固定宽度。</summary>
    public ManagedBody? OpenBody { get; internal init; }
    // 带前置条件的独立原生模板，不具有可发布定义体的含义。
    internal ConditionalInlineTemplate? ConditionalTemplate { get; init; }
    // 构造方法的每条正常返回都经过其中一次本类 RGCTX 表的实际读取。异常出口不提供此事实。
    public IReadOnlyList<ulong> NormalReturnClassTableWitnesses { get; init; } = [];

    /// <summary>完整解码的无展开表叶函数长度。只证明原生区间，可与含洞的恢复结果并存。</summary>
    public long? DecodedLeafBytes { get; init; }
    public IReadOnlyList<VerifiedNativeRange> VerifiedNativeRanges { get; init; } = [];
    public IReadOnlyList<PassStep> Passes { get; init; } = [];
    public IReadOnlyList<Cpp2CS.Diagnostics.AnalysisStep> Analyses { get; init; } = [];
    public IReadOnlyList<Cpp2CS.Diagnostics.RuleTrace> Rules { get; init; } = [];
    public IReadOnlyList<Cpp2CS.Managed.CallResolution> Calls { get; init; } = [];
    /// <summary>L2 的拒绝记录与未消化的运行时痕迹，用于归因方法的洞。</summary>
    public IReadOnlyList<Cpp2CS.Diagnostics.RuleRejection> Rejections { get; init; } = [];
    /// <summary>已核验的运行时声明；没有恢复原生方法体，不计入方法体及字节覆盖率。</summary>
    public RuntimeDeclarationKind? Declaration { get; init; }
    public NativeImport? PlatformImport { get; init; }
    /// <summary>有洞时已恢复部分组成的方法体：洞写成 <see cref="ManagedHole"/>/<see cref="HoleValue"/>，只供阅读，不进执行对照与指标。</summary>
    public ManagedBody? Partial { get; init; }
    /// <summary>K11：泛型定义其余不同入口的注册实例总数。</summary>
    public int CheckedOtherInstances { get; init; }
    /// <summary>K11：泛型定义其余不同入口的注册实例中未能恢复/核对的个数（大于 0 时标为"实例未全部核对"，不进硬数字）。</summary>
    public int UncheckedInstances { get; init; }
    /// <summary>图纸 5.4：方法中至少有一处可达调用经代码折叠多候选按（程序集名，token）升序选中，标为"折叠候选不唯一"。</summary>
    public bool HasAmbiguousFoldedCall { get; init; }
}

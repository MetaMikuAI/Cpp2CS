using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Kernel.Vocabulary;

/// <summary>调用点的控制流形式。</summary>
public enum CallForm : byte
{
    Direct,
    Indirect,
    TailDirect,
    TailIndirect,
}

/// <summary>GC 写屏障 helper 的参数位置契约（不含平台寄存器编号）。</summary>
public sealed record WriteBarrierInfo(
    int DestinationParameter,
    int? StoredValueParameter,
    IReadOnlyList<int> ActiveParameterIndices)
{
    public bool IsPureNotification => StoredValueParameter is null;
}

/// <summary>运行时 helper 调用的识别信息（对应词汇的 Helper 查询）。</summary>
public sealed record HelperCallInfo(
    HelperKind Kind,
    bool ReturnsInitializedMetadata,
    HelperPrototype? Prototype,
    TypeRef? ExceptionType = null,
    WriteBarrierInfo? WriteBarrier = null);

/// <summary>按指定托管方法的机器签名从调用点提取的接收者与隐藏 MethodInfo 操作数（不含物理寄存器编号）。</summary>
public sealed record ManagedCallOperands(
    ValueId? Receiver,
    ValueId? HiddenMethodInfo);

/// <summary>
/// 调用点的只读视图。
/// ResolvedOp 与 ResolvedMethod 只暴露本轮之前已经确立的正向事实，供下游识别器单调依赖。
/// </summary>
public sealed record CallInfo(
    CallSiteId Id,
    BlockId Block,
    CallForm Form,
    IReadOnlyList<MethodRef> DirectCandidates,
    bool IsInvokerEntry,
    ValueId? HiddenMethodInfo,
    IReadOnlyList<ValueId> Results,
    bool DoesNotReturn,
    RuntimeOp? ResolvedOp,
    MethodRef? ResolvedMethod)
{
    public bool IsDirect => Form is CallForm.Direct or CallForm.TailDirect;
    public bool IsIndirect => Form is CallForm.Indirect or CallForm.TailIndirect;
    public bool IsTail => Form is CallForm.TailDirect or CallForm.TailIndirect;
}

/// <summary>条件分支站点的只读视图。</summary>
public sealed record BranchInfo(
    BranchSiteId Id,
    BlockId Block,
    EdgeId TrueEdge,
    EdgeId FalseEdge,
    ValueId ConditionValue,
    ConditionPredicate Predicate,
    ValueId? FalseConditionValue = null)
{
    /// <summary>返回沿指定出边成立时的分支谓词（FalseEdge 自动翻转极性；非本分支出边或无法精确翻转时返回 null）。</summary>
    public ConditionPredicate? ConditionForEdge(EdgeId edge) =>
        edge == TrueEdge ? Predicate : edge == FalseEdge ? Predicate.TryInvert() : null;

    /// <summary>返回沿指定出边成立时的布尔条件值（FalseEdge 自动取反；非本分支出边时返回 null）。</summary>
    public ValueId? ConditionValueForEdge(EdgeId edge) =>
        edge == TrueEdge ? ConditionValue : edge == FalseEdge ? FalseConditionValue : null;
}

/// <summary>守卫分支抛出侧的异常分类。</summary>
public enum GuardThrowKind : byte
{
    NullReference,
    IndexOutOfRange,
    InvalidCast,
    ArrayTypeMismatch,
    Overflow,
    DivideByZero,
    ManagedThrow,
    Other,
}

/// <summary>
/// 守卫分支查询结果（对应词汇的 Guard 查询）：分支有一侧的所有路径都只通向抛出异常，没有正常返回出口。
/// 覆盖私有抛出块、多分支共享抛出块与被合并检查。
/// </summary>
public sealed record GuardInfo(
    BranchSiteId Branch,
    EdgeId ThrowEdge,
    EdgeId SurvivingEdge,
    GuardThrowKind ThrowKind,
    TypeRef? ExceptionType,
    CallSiteId? ThrowCall,
    ValueId? ThrownExceptionValue,
    RegionId ThrowRegion,
    bool IsSharedThrowBlock,
    BlockId? ExceptionExit);

/// <summary>以条件分支为入口的单入口区域的一条分支臂。</summary>
public sealed record RegionArm(
    EdgeId EntryEdge,
    RegionId ArmRegion,
    bool GoesDirectlyToExit,
    BlockId? DirectExitBlock,
    bool OnlyThrows);

/// <summary>
/// 单入口控制流区域的只读描述（对应词汇的 Region 查询）。
/// InteriorBlocks 是严格由区域入口支配、无外部前驱的独占内部块；
/// SharedTerminalBlocks 是由区域经内部/入口边进入、但同时存在外部前驱的无正常出口终结块（例如共享抛出桩）。
/// Exits/ExitEdges 为正常出口；ExceptionExits/ExceptionEdges 为异常落地出口。
/// </summary>
public sealed record RegionInfo(
    RegionId Id,
    SiteRef Entry,
    BlockId EntryBlock,
    IReadOnlyList<BlockId> InteriorBlocks,
    IReadOnlyList<BlockId> SharedTerminalBlocks,
    IReadOnlyList<RegionArm> Arms,
    IReadOnlyList<BlockId> Exits,
    IReadOnlyList<EdgeId> ExitEdges,
    IReadOnlyList<BlockId> ExceptionExits,
    IReadOnlyList<EdgeId> ExceptionEdges,
    IReadOnlyList<ValueId> ExitPhis,
    IReadOnlyList<ValueId> EscapingValues)
{
    public BranchSiteId? EntryBranch => Entry.AsBranch;
}

/// <summary>区域内可观察效果的分类（供 Effects 查询与应用器逐项核对）。</summary>
public enum EffectKind : byte
{
    /// <summary>函数或运行时 helper 调用。</summary>
    Call,
    /// <summary>普通内存写入。</summary>
    MemoryWrite,
    /// <summary>有序/原子访存或内存屏障。</summary>
    OrderedAccess,
    /// <summary>未建模或不可安全归约的效果（如 Opaque、Trap 等）；应用器对其所在区域一律拒绝。</summary>
    Unmodeled,
}

/// <summary>有序访存的具体形态。</summary>
public enum OrderedAccessKind : byte
{
    None,
    Load,
    Store,
    ReadModifyWrite,
    Fence,
}

/// <summary>区域内的一条可观察效果（按控制流可达顺序给出）。</summary>
public sealed record RegionEffect(
    EffectId Id,
    EffectKind Kind,
    SiteRef Site,
    BlockId Block,
    CallSiteId? Call = null,
    AccessSiteId? Access = null,
    OrderedAccessKind OrderedKind = OrderedAccessKind.None,
    bool MayThrow = false,
    bool DoesNotReturn = false);

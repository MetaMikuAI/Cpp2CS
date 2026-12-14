using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Kernel.Vocabulary;

/// <summary>
/// 每条事实携带的凭据：记录来源目录项（或内建识别器）编号、锚定站点、所有涉及站点与已核对条件，
/// 供冲突仲裁、审计与 rules.jsonl 输出使用。
/// </summary>
public sealed record FactCredential(
    string CatalogId,
    SiteRef PrimarySite,
    IReadOnlyList<SiteRef> InvolvedSites,
    IReadOnlyList<string> CheckedConditions);

/// <summary>
/// 内核事实的共同基类。系统严格只有三种事实：
/// <see cref="CallFact"/>（调用事实）、<see cref="RegionFact"/>（区域事实）、<see cref="SplitFact"/>（拆分事实）。
/// </summary>
public abstract record Fact(SiteRef Target, FactCredential Credential)
{
    /// <summary>
    /// 判断两条事实是否在语义内容上等价（忽略 <see cref="Credential"/>）。
    /// 用于求精循环去重及同站点冲突仲裁：语义等价的事实相容，语义不同的同站点事实冲突并报洞。
    /// </summary>
    public abstract bool SemanticEquals(Fact other);
}

// =========================================================================
// 1. 调用事实 (CallFact)
// =========================================================================

/// <summary>托管调用的分派形式。</summary>
public enum ManagedDispatchKind : byte
{
    Direct,
    Virtual,
    Interface,
    Delegate,
    MethodPointer,
    ConstrainedDirect,
    GenericVirtual,
    Invoker,
    VirtualInvoker,
    ConstrainedInvoker,
}

/// <summary>外部原生符号调用的类别。</summary>
public enum ExternalCallKind : byte
{
    Import,
    Export,
}

/// <summary>调用点的语义身份。</summary>
public abstract record CallIdentity;

/// <summary>托管方法调用身份（含直接、虚、接口、委托、受约束、泛型虚方法及调用器）。</summary>
public sealed record ManagedCallIdentity(
    MethodRef Method,
    ManagedDispatchKind Dispatch,
    TypeRef? Constraint = null,
    int? VtableSlot = null,
    TypeRef? InterfaceType = null,
    ValueId? DelegateReceiver = null) : CallIdentity
{
    public bool Equals(ManagedCallIdentity? other) => other is not null
        && Dispatch == other.Dispatch
        && VtableSlot == other.VtableSlot
        && DelegateReceiver == other.DelegateReceiver
        && NativeBindings.MethodInstances.Equals(Method, other.Method)
        && (Constraint is null ? other.Constraint is null : other.Constraint is not null && TypeRefs.Representations.Equals(Constraint, other.Constraint))
        && (InterfaceType is null ? other.InterfaceType is null : other.InterfaceType is not null && TypeRefs.Representations.Equals(InterfaceType, other.InterfaceType));

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Dispatch);
        hash.Add(VtableSlot);
        hash.Add(DelegateReceiver);
        hash.Add(Method, NativeBindings.MethodInstances);
        if (Constraint is not null) hash.Add(Constraint, TypeRefs.Representations);
        if (InterfaceType is not null) hash.Add(InterfaceType, TypeRefs.Representations);
        return hash.ToHashCode();
    }
}

/// <summary>运行时操作调用身份；ExplicitArguments 非空时提供逻辑操作数，由应用器核对在调用点前可用。</summary>
public sealed record RuntimeOpCallIdentity(
    RuntimeOp Operation,
    IReadOnlyList<ValueId>? ExplicitArguments = null) : CallIdentity
{
    public bool Equals(RuntimeOpCallIdentity? other) => other is not null
        && Equals(Operation, other.Operation)
        && (ExplicitArguments is null
            ? other.ExplicitArguments is null
            : other.ExplicitArguments is not null && ExplicitArguments.SequenceEqual(other.ExplicitArguments));

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Operation);
        if (ExplicitArguments is not null)
            foreach (var arg in ExplicitArguments) hash.Add(arg);
        return hash.ToHashCode();
    }
}

/// <summary>外部导入或运行时导出函数身份。</summary>
public sealed record ExternalCallIdentity(
    ExternalCallKind Kind,
    string SymbolName,
    RuntimeOp? Operation = null) : CallIdentity;

/// <summary>托管方法调用所对应的机器签名分类方式（由应用器经腰 W5 换算为物理存储，不暴露存储编号）。</summary>
public enum ManagedSignatureForm : byte
{
    Standard,
    Constrained,
    Invoker,
    ConstrainedInvoker,
}

/// <summary>C 原型实参或返回值的类别（由应用器经腰 W4 换算为物理存储）。</summary>
public enum CValueKind : byte
{
    IntegerOrPointer,
    Float32,
    Float64,
}

/// <summary>平台无关的调用签名规格；应用器据此经 W4/W5 换算机器签名、核对相容性并收窄实参与结果。</summary>
public abstract record CallSignatureSpec;

/// <summary>按托管方法元数据签名确定物理实参与结果。</summary>
public sealed record ManagedSignatureSpec(
    MethodRef Method,
    ManagedSignatureForm Form = ManagedSignatureForm.Standard,
    TypeRef? Constraint = null) : CallSignatureSpec
{
    public bool Equals(ManagedSignatureSpec? other) => other is not null
        && Form == other.Form
        && NativeBindings.MethodInstances.Equals(Method, other.Method)
        && (Constraint is null ? other.Constraint is null : other.Constraint is not null && TypeRefs.Representations.Equals(Constraint, other.Constraint));

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Form);
        hash.Add(Method, NativeBindings.MethodInstances);
        if (Constraint is not null) hash.Add(Constraint, TypeRefs.Representations);
        return hash.ToHashCode();
    }
}

/// <summary>
/// 按 C 原型位置确定物理实参与结果。
/// ActiveParameterIndices 非空时仅捕获列出的实参位置（例如忽略首个 klass 参数的写屏障变体），其余位置按未观察裁剪。
/// </summary>
public sealed record CPrototypeSignatureSpec(
    IReadOnlyList<CValueKind> Parameters,
    CValueKind? Return,
    IReadOnlyList<int>? ActiveParameterIndices = null) : CallSignatureSpec
{
    public static CPrototypeSignatureSpec FromHelperPrototype(HelperPrototype prototype) => new(
        Enumerable.Repeat(CValueKind.IntegerOrPointer, prototype.ParameterCount).ToArray(),
        prototype.ReturnsValue ? CValueKind.IntegerOrPointer : null);

    public bool Equals(CPrototypeSignatureSpec? other) => other is not null
        && Return == other.Return
        && Parameters.SequenceEqual(other.Parameters)
        && (ActiveParameterIndices is null
            ? other.ActiveParameterIndices is null
            : other.ActiveParameterIndices is not null && ActiveParameterIndices.SequenceEqual(other.ActiveParameterIndices));

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Return);
        foreach (var p in Parameters) hash.Add(p);
        if (ActiveParameterIndices is not null)
            foreach (var i in ActiveParameterIndices) hash.Add(i);
        return hash.ToHashCode();
    }
}

/// <summary>
/// 调用事实：声明一个调用点的托管/运行时/外部身份、平台无关签名规格与是否不返回。
/// 应用器在图 G 上核对签名与调用点实际读写相容后，填入 Op 或 Resolved 并收窄实参与结果。
/// </summary>
public sealed record CallFact(
    CallSiteId Call,
    CallIdentity Identity,
    CallSignatureSpec Signature,
    bool DoesNotReturn,
    FactCredential Credential) : Fact(SiteRef.From(Call), Credential)
{
    public override bool SemanticEquals(Fact other) => other is CallFact c
        && Call == c.Call
        && DoesNotReturn == c.DoesNotReturn
        && Equals(Identity, c.Identity)
        && Equals(Signature, c.Signature);
}

// =========================================================================
// 2. 区域事实 (RegionFact)
// =========================================================================

/// <summary>区域被替换后的目标形态：一条运行时操作，或 K3 记账消除（什么都没有）。</summary>
public abstract record RegionReplacement;

/// <summary>K3 记账消除：将区域整体移除（仅用于元数据守卫等不进入托管语义的记账区域）。</summary>
public sealed record EliminateRegion() : RegionReplacement;

/// <summary>
/// 替换为单条运行时操作（如 NullCheck、BoundsCheck、RunClassConstructor、InterfaceInvokeData、TypeCheck）。
/// Arguments 必须全部在区域入口之前可用；ResultCount 声明操作产生的结果数（与 ExitValues 中 ReplacementResultSource 的序号对应）；
/// ExceptionSource 可选保留原生抛出调用点供语句级异常处理表追溯。
/// </summary>
public sealed record OperationRegion(
    RuntimeOp Operation,
    IReadOnlyList<ValueId> Arguments,
    int ResultCount = 0,
    CallSiteId? ExceptionSource = null) : RegionReplacement
{
    public bool Equals(OperationRegion? other) => other is not null
        && Equals(Operation, other.Operation)
        && ResultCount == other.ResultCount
        && ExceptionSource == other.ExceptionSource
        && Arguments.SequenceEqual(other.Arguments);

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Operation);
        hash.Add(ResultCount);
        hash.Add(ExceptionSource);
        foreach (var arg in Arguments) hash.Add(arg);
        return hash.ToHashCode();
    }
}

/// <summary>区域内已声明效果的处置方式。</summary>
public enum EffectDisposition : byte
{
    /// <summary>效果的语义已被替换后的运行时操作吸收（仅用于 <see cref="OperationRegion"/>）。</summary>
    AbsorbedByReplacement,
    /// <summary>属于 K3 记账操作，随区域一并消除（仅用于元数据槽初始化与守卫标志置位）。</summary>
    EliminatedBookkeeping,
}

/// <summary>
/// 区域事实声明的一条效果项。
/// 应用器会独立计算区域在图 G 上的完整效果摘要（调用、内存写入、有序访存、未建模效果），
/// 要求与 DeclaredEffects 逐项一一对应，多出或遗漏任何一项均拒绝该区域事实。
/// </summary>
public sealed record DeclaredEffect(
    EffectId Effect,
    EffectKind Kind,
    SiteRef Site,
    EffectDisposition Disposition);

/// <summary>区域替换后保留的正常控制流出口形态。</summary>
public abstract record RegionExitPlan;

/// <summary>无正常出口（例如无条件抛出异常的区域，如 ThrowManaged）。</summary>
public sealed record NoNormalExit() : RegionExitPlan;

/// <summary>保留单一正常出口（替换后无条件跳转到 Target，如判空、越界、类初始化、元数据守卫、接口分派）。</summary>
public sealed record SingleExit(BlockId Target) : RegionExitPlan;

/// <summary>保留双出口条件分支（替换操作产生布尔结果 0，非零走 TrueTarget、零走 FalseTarget，如内联 TypeCheck）。</summary>
public sealed record BranchExit(BlockId TrueTarget, BlockId FalseTarget) : RegionExitPlan;

/// <summary>两臂各自的托管分支相同时，保留指定臂的原分支；条件不来自替换操作的结果。</summary>
public sealed record RepeatedBranchExit(EdgeId Arm) : RegionExitPlan;

/// <summary>区域出口处某活跃值或出口 φ 的替代来源。</summary>
public abstract record ExitValueSource;

/// <summary>来自替换操作 <see cref="OperationRegion"/> 的第 ResultIndex 个结果。</summary>
public sealed record ReplacementResultSource(int ResultIndex) : ExitValueSource;

/// <summary>
/// 来自区域入口之前已经可用的既有值。
/// 应用器独立核对两点：该值支配区域入口，且所有折叠到该出口的入边携带的值均与之等价。
/// </summary>
public sealed record PreRegionValueSource(ValueId Value) : ExitValueSource;

/// <summary>
/// 来自确定常量值（例如所有折叠入边在该出口上均携带同一常量）。
/// 应用器独立核对所有折叠到该出口的入边均携带该常量值。
/// </summary>
public sealed record ConstantExitSource(ConstantValue Value) : ExitValueSource;

/// <summary>
/// 区域出口处的值对应关系：
/// - ExitBlock 非空时，表示出口块上的 φ 值 OutgoingValue 在 CoveredExitEdges 折叠后的新入边值由 Source 给出；
/// - ExitBlock 为 null 时，表示区域内部定义且逃逸到区域外的值 OutgoingValue 的全部外部使用替换为 Source。
/// </summary>
public sealed record ExitValueMapping(
    ValueId OutgoingValue,
    BlockId? ExitBlock,
    ExitValueSource Source);

/// <summary>
/// 区域事实：声明一个单入口区域等价于一条运行时操作或为空（K3）。
/// 入口规则：
/// - Entry 为分支点时，区域包含该分支及其后的 InteriorBlocks（以及通往 SharedTerminalBlocks 的边），入口块中分支之前的语句保持不动；
/// - Entry 为语句站点（调用/访存）时，区域从该语句起至入口块末尾及 InteriorBlocks，入口块中该语句之前的语句保持不动。
/// 应用器独立核对五项不变量：单入口结构、效果清单完整一一对应、正常与异常出口与声明一致、全部逃逸定义与受影响出口 φ 均有合法值对应、改写后 SSA 合法。
/// </summary>
public sealed record RegionFact(
    RegionId Region,
    SiteRef Entry,
    IReadOnlyList<BlockId> InteriorBlocks,
    IReadOnlyList<BlockId> SharedTerminalBlocks,
    RegionReplacement Replacement,
    IReadOnlyList<DeclaredEffect> DeclaredEffects,
    RegionExitPlan Exits,
    IReadOnlyList<EdgeId> CoveredExitEdges,
    BlockId? RetainedExceptionExit,
    IReadOnlyList<ExitValueMapping> ExitValues,
    FactCredential Credential) : Fact(Entry, Credential)
{
    public override bool SemanticEquals(Fact other) => other is RegionFact r
        && Region == r.Region
        && Entry == r.Entry
        && Equals(Replacement, r.Replacement)
        && Equals(Exits, r.Exits)
        && RetainedExceptionExit == r.RetainedExceptionExit
        && InteriorBlocks.Count == r.InteriorBlocks.Count && InteriorBlocks.ToHashSet().SetEquals(r.InteriorBlocks)
        && SharedTerminalBlocks.Count == r.SharedTerminalBlocks.Count && SharedTerminalBlocks.ToHashSet().SetEquals(r.SharedTerminalBlocks)
        && CoveredExitEdges.Count == r.CoveredExitEdges.Count && CoveredExitEdges.ToHashSet().SetEquals(r.CoveredExitEdges)
        && DeclaredEffects.Count == r.DeclaredEffects.Count && DeclaredEffects.ToHashSet().SetEquals(r.DeclaredEffects)
        && ExitValues.Count == r.ExitValues.Count && ExitValues.ToHashSet().SetEquals(r.ExitValues);
}

// =========================================================================
// 3. 拆分事实 (SplitFact)
// =========================================================================

/// <summary>
/// 拆分事实：将合流块 JoinBlock 按入边分组复制，φ 随之下移。
/// - EdgeGroups 为空时，按 JoinBlock 的每条入边各复制一份；
/// - EdgeGroups 非空时，须为 JoinBlock 全部入边的严格划分（至少 2 组、组内非空、两两不交、完整覆盖全部入边）；
/// - SplitThrough 非空时，仅复制到该站点为止，后续语句切分到单一续接块以防无谓膨胀。
/// </summary>
public sealed record SplitFact(
    BlockId JoinBlock,
    IReadOnlyList<IReadOnlyList<EdgeId>> EdgeGroups,
    SiteRef? SplitThrough,
    FactCredential Credential) : Fact(SiteRef.From(JoinBlock), Credential)
{
    public override bool SemanticEquals(Fact other)
    {
        if (other is not SplitFact s || JoinBlock != s.JoinBlock || SplitThrough != s.SplitThrough
            || EdgeGroups.Count != s.EdgeGroups.Count) return false;
        if (EdgeGroups.Count == 0) return true;
        var left = EdgeGroups.Select(g => g.ToHashSet()).ToList();
        var right = s.EdgeGroups.Select(g => g.ToHashSet()).ToList();
        return EdgeGroups.Zip(left).All(p => p.First.Count == p.Second.Count)
            && s.EdgeGroups.Zip(right).All(p => p.First.Count == p.Second.Count)
            && left.All(lg => right.Any(rg => lg.SetEquals(rg)))
            && right.All(rg => left.Any(lg => rg.SetEquals(lg)));
    }
}

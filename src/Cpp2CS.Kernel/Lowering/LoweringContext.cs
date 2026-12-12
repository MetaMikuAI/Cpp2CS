using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>
/// 异常区域计划的最小契约（P5.2 接入完整 Itanium 异常区域与 finally 前，
/// 不含异常区域的方法返回空区域集合 + 逆后序，含异常区域的方法明确报洞）。
/// </summary>
internal sealed record ExceptionRegionPlan(
    Block Pad,
    HashSet<Block> Try,
    HashSet<Block> Handler,
    Call? BeginCatch,
    bool IsCatch);

internal sealed record ExceptionPlan(IReadOnlyList<ExceptionRegionPlan> Regions, IReadOnlyList<Block> Order);

internal static class ExceptionRegions
{
    public static RecoveryResult<ExceptionPlan> Build(MachineFunction function)
    {
        if (function.Range.HasExceptionRegions || function.Range.ExceptionHandler is not null || function.Blocks.Any(b => b.Handler is not null || b.IsLandingPad))
            return RecoveryDiagnostics.Fail(function.Entry, "异常区域尚未接入（待 P5.2/P6.2 实现）", rule: "ExceptionRegions");
        return new ExceptionPlan([], MachineFunction.ReversePostorder(function.EntryBlock, out _));
    }
}

/// <summary>
/// 下降阶段的成员访问权限查询（对应 P5.1 完整内联逆之前的无内联访问边界）。
/// 只查托管可见性与 String.Length 投影，不做任何内联证明。
/// </summary>
internal sealed class InlineEvidence(ManagedTypes types, MethodRef caller)
{
    public ManagedTypes Types => types;
    public MethodRef Caller => caller;

    public bool Accessible(FieldRef field, TypeRef? receiver, bool write = false) =>
        ManagedAccess.Field(types, caller, field, receiver, write);

    public bool CanComposeField(FieldRef field) => ManagedAccess.CanComposeField(types, caller, field);

    public ManagedValue? StringLength(ManagedValue text, bool write = false) =>
        ManagedProjections.StringLength(types, caller, text, write);
}

/// <summary>已证明的值类型内联构造计划（P5.1 接入完整内联逆后由模板证明产出）。</summary>
internal sealed record ValueConstructionProof(MethodRef Constructor, IReadOnlyList<ManagedValue> Arguments);

/// <summary>
/// 内联模板证明接口（P5.1 接入完整内联逆之前为只读空实现，所有需要内联证明的结构体构造与访问器返回未证明）。
/// </summary>
internal interface IInlineProof
{
    bool CanConstructValue(DefinitionRef structure);
    ValueConstructionProof? ProveValueConstruction(DefinitionRef structure, IReadOnlyList<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves);
    MethodRef? Accessor(FieldRef field, TypeRef type, bool write, TypeRef? receiver);
}

internal sealed class NullInlineProof : IInlineProof
{
    public static NullInlineProof Instance { get; } = new();
    public bool CanConstructValue(DefinitionRef structure) => false;
    public ValueConstructionProof? ProveValueConstruction(DefinitionRef structure, IReadOnlyList<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves) => null;
    public MethodRef? Accessor(FieldRef field, TypeRef type, bool write, TypeRef? receiver) => null;
}

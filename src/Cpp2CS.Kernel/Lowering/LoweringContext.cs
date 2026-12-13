using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models;

namespace Cpp2CS.Kernel.Lowering;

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

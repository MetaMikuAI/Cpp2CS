namespace Cpp2CS.Kernel.Models.Effects;

/// <summary>托管 IR 的效果。附加证明只处理调用方自己的证据值，不根据名称假定调用为纯。</summary>
public static class ManagedEffects
{
    /// <summary>重复引用同一已求值表达式时，不重新观察存储、不调用用户代码，也不增加异常。</summary>
    public static bool CanRepeat(ManagedValue value) => Value(value).CanDuplicate;

    // 标量运算先求操作数，实例字段先求接收者。条件的选中臂在判断之后才执行。
    // 取址、调用和其他有自己求值协议的节点作为整体返回，不把内部字段冒充一次读取。
    internal static ManagedValue? FirstObservation(ManagedValue value)
    {
        switch (value)
        {
            case FieldValue or BinaryValue or ComparisonValue or UnaryValue or ConversionValue or NegatedValue:
                foreach (var child in ManagedValues.Children(value))
                    if (FirstObservation(child) is { } first) return first;
                return OwnEffect(value).CanDuplicate ? null : value;
            case ChoiceValue choice:
                return FirstObservation(choice.Condition) ?? (CanRepeat(choice.True) && CanRepeat(choice.False) ? null : choice);
            case BooleanValue logical:
                return FirstObservation(logical.Left) ?? (CanRepeat(logical.Right) ? null : logical);
            default:
                return CanRepeat(value) ? null : value;
        }
    }

    // 待证的是字段如何写成托管操作。原始读写位置已知，权限缺口仍可能抛出，不能据此消去或提前求值。
    private static EffectSummary AccessProof(ManagedValue value) =>
        PendingAccess.Of(value) is null ? EffectSummary.None : new(EffectKind.None, ExceptionEffect.Any);

    public static EffectSummary Value(ManagedValue value, Func<ManagedValue, EffectSummary?>? evidence = null)
    {
        if (evidence?.Invoke(value) is { } proven) return proven | AccessProof(value);
        if (value is AddressValue address) return Address(address.Target, evidence);
        if (value is IndirectValue indirect && indirect.DirectRead(indirect.Address) is { } storage) return Value(storage, evidence);
        var effect = OwnEffect(value);
        foreach (var child in ManagedValues.Children(value)) effect |= Value(child, evidence);
        return effect;
    }

    private static EffectSummary OwnEffect(ManagedValue value)
    {
        EffectSummary Read(MemoryKind kind) => EffectSummary.Access(kind);
        var own = value switch
        {
            LocalValue or ArgumentValue or ConstantValue or StringValue or TypeHandleValue or SizeOfValue or FieldHandleValue or MethodHandleValue => EffectSummary.None,
            StaticCallValue => EffectSummary.Unknown,
            // 按值取得的结构体投影只继承来源的效果。访问器实际发出调用，经托管引用的字段仍观察存储。
            FieldValue { Accessor: null, Receiver.Type: DefinitionRef { Definition.IsValueType: true } } => EffectSummary.None,
            FieldValue { Accessor: { } accessor } when ClassInitialization.TriggersOnCall(accessor.Method.Method) => EffectSummary.Initialization | Read(MemoryKind.Local),
            FieldValue f => Read(FieldStorage(f.Receiver)),
            StaticFieldValue => Read(MemoryKind.Static),
            ArrayLengthValue or StringLengthValue => Read(MemoryKind.Instance),
            ArrayElementValue or MultiArrayElementValue => Read(MemoryKind.Element),
            ArrayBoundValue => Read(MemoryKind.Instance),
            IndirectValue => Read(MemoryKind.Reference),
            NewObjectValue => EffectSummary.Unknown,
            NewArrayValue or NewMultiArrayValue or BoxValue or DelegateValue => new(EffectKind.Allocate, ExceptionEffect.Any),
            IsInstValue { Operand.Type: GenericParameterRef { IsReferenceConstrained: false } } => new(EffectKind.Allocate, ExceptionEffect.Any),
            IsInstValue { BoxedType: null, Target: GenericParameterRef { IsReferenceConstrained: false } }
                or CheckedCastValue or UnboxAddressValue or UnboxValue => new(EffectKind.None, ExceptionEffect.Any),
            BinaryValue binary => EffectSummary.Binary(binary.Op),
            UnaryValue or ConversionValue or ComparisonValue or BooleanValue or NegatedValue
                or ChoiceValue or ComposedValue or IsInstValue or PointerOffsetValue => EffectSummary.None,
            _ => EffectSummary.Unknown,
        };
        return own | AccessProof(value);
    }

    private static MemoryKind FieldStorage(ManagedValue receiver) => receiver switch
    {
        { Type: DefinitionRef { Definition.IsValueType: true } } or AddressValue { Target: LocalValue or ArgumentValue { Index: >= 0 }, Type: ByRefRef { Element: DefinitionRef { Definition.IsValueType: true } } } => MemoryKind.Local,
        { Type: ByRefRef } => MemoryKind.Reference,
        _ => MemoryKind.Instance,
    };

    private static EffectSummary Address(ManagedValue target, Func<ManagedValue, EffectSummary?>? evidence)
    {
        EffectSummary Access(MemoryKind kind) => EffectSummary.Access(kind) with { Kinds =
            kind == MemoryKind.Static ? EffectKind.Initialize : EffectKind.None };
        return AccessProof(target) | (target switch
        {
            LocalValue or ArgumentValue { Index: >= 0 } => EffectSummary.None,
            FieldValue { Accessor: not null } or StaticFieldValue { Accessor: not null } => EffectSummary.Unknown,
            FieldValue { Receiver.Type: DefinitionRef { Definition.IsValueType: true } } f => Address(f.Receiver, evidence),
            FieldValue f => Value(f.Receiver, evidence) | Access(FieldStorage(f.Receiver)),
            StaticFieldValue => Access(MemoryKind.Static),
            ArrayElementValue a => Value(a.Array, evidence) | Value(a.Index, evidence) | Access(MemoryKind.Element),
            MultiArrayElementValue a => a.Indices.Aggregate(Value(a.Array, evidence), (sum, index) => sum | Value(index, evidence)) | Access(MemoryKind.Element),
            IndirectValue i => Value(i.Address, evidence),
            _ => EffectSummary.Unknown,
        });
    }

    public static EffectSummary Invocation(ManagedInvocation invocation) => EffectSummary.Unknown;

    public static EffectSummary Statement(ManagedStatement statement, Func<ManagedValue, EffectSummary?>? evidence = null)
    {
        var effect = statement switch
        {
            ManagedCall c => Invocation(c.Invocation),
            ManagedStore => new EffectSummary(EffectKind.Write),
            ManagedVolatileField m => new(EffectKind.Atomic | (m.Stored is null ? EffectKind.Read | EffectKind.Acquire : EffectKind.Write | EffectKind.Release), ExceptionEffect.NullReference),
            ManagedThrow or ManagedRethrow or ManagedCheck => new(EffectKind.None, ExceptionEffect.Any),
            ManagedAssignment or ManagedReturn or ManagedJump or ManagedBranch or ManagedSwitch or ManagedEndFault => EffectSummary.None,
            _ => EffectSummary.Unknown,
        };
        foreach (var value in ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement))) effect |= Value(value, evidence);
        return effect;
    }
}

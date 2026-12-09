using Cpp2CS.Model;

namespace Cpp2CS.Kernel.Vocabulary;

/// <summary>符号值的种类（对应词汇的 Kind 查询）。</summary>
public enum ValueKind : byte
{
    Constant,
    Parameter,
    MetadataEntity,
    CallResult,
    Load,
    Operation,
    Phi,
    /// <summary>指向某个已知 <see cref="MemoryLocation"/> 的地址（如字段地址、局部地址、元数据槽地址）。</summary>
    Address,
    Unknown,
}

/// <summary>元数据实体的种类。</summary>
public enum MetadataEntityKind : byte
{
    /// <summary>Il2CppClass*（Type 携带 TypeRef）。</summary>
    Class,
    /// <summary>const Il2CppType*（Type 携带 TypeRef）。</summary>
    Type,
    /// <summary>const MethodInfo*（Method 携带 MethodRef）。</summary>
    Method,
    /// <summary>FieldInfo*（Field 携带 FieldRef）。</summary>
    Field,
    /// <summary>Il2CppString* 字符串字面量（StringLiteral 携带内容）。</summary>
    String,
    /// <summary>类型的静态字段块 Il2CppClass.static_fields（Type 携带 TypeRef）。</summary>
    StaticFields,
    /// <summary>当前线程的静态字段块（Type 携带 TypeRef）。</summary>
    ThreadStaticFields,
    /// <summary>RGCTX 中的受约束调用条目（Type 为约束类型，Method 为方法）。</summary>
    Constrained,
    /// <summary>已核实的可执行方法入口指针（Method 携带 MethodRef）。</summary>
    MethodPointer,
}

/// <summary>
/// 符号值所代表的托管元数据实体。
/// IsSlotAddress 为 true 表示值本身是元数据槽位的地址（如传给 InitMetadata 的 &amp;slot），
/// 为 false 表示值是槽位或 RGCTX 解析后的实体指针本身。
/// </summary>
public sealed record MetadataEntity
{
    public required MetadataEntityKind Kind { get; init; }
    public TypeRef? Type { get; init; }
    public MethodRef? Method { get; init; }
    public FieldRef? Field { get; init; }
    public string? StringLiteral { get; init; }
    public MetadataSlotId? Slot { get; init; }
    public bool IsSlotAddress { get; init; }

    public static MetadataEntity Class(TypeRef type, MetadataSlotId? slot = null, bool isSlotAddress = false) =>
        new() { Kind = MetadataEntityKind.Class, Type = type, Slot = slot, IsSlotAddress = isSlotAddress };

    public static MetadataEntity RuntimeType(TypeRef type, MetadataSlotId? slot = null, bool isSlotAddress = false) =>
        new() { Kind = MetadataEntityKind.Type, Type = type, Slot = slot, IsSlotAddress = isSlotAddress };

    public static MetadataEntity MethodInfo(MethodRef method, MetadataSlotId? slot = null, bool isSlotAddress = false) =>
        new() { Kind = MetadataEntityKind.Method, Method = method, Slot = slot, IsSlotAddress = isSlotAddress };

    public static MetadataEntity FieldInfo(FieldRef field, MetadataSlotId? slot = null, bool isSlotAddress = false) =>
        new() { Kind = MetadataEntityKind.Field, Field = field, Slot = slot, IsSlotAddress = isSlotAddress };

    public static MetadataEntity String(string literal, MetadataSlotId? slot = null, bool isSlotAddress = false) =>
        new() { Kind = MetadataEntityKind.String, StringLiteral = literal, Slot = slot, IsSlotAddress = isSlotAddress };

    public static MetadataEntity StaticFields(TypeRef type) =>
        new() { Kind = MetadataEntityKind.StaticFields, Type = type };

    public static MetadataEntity ThreadStaticFields(TypeRef type) =>
        new() { Kind = MetadataEntityKind.ThreadStaticFields, Type = type };

    public static MetadataEntity Constrained(TypeRef constraint, MethodRef method) =>
        new() { Kind = MetadataEntityKind.Constrained, Type = constraint, Method = method };

    public static MetadataEntity MethodPointer(MethodRef method) =>
        new() { Kind = MetadataEntityKind.MethodPointer, Method = method };

    // 按原生实例表示比较泛型实参与绑定，避免不同原生布局的开放参数被误判为同一实体。
    public bool Equals(MetadataEntity? other) => ReferenceEquals(this, other) || other is not null
        && Kind == other.Kind
        && IsSlotAddress == other.IsSlotAddress
        && Slot == other.Slot
        && StringLiteral == other.StringLiteral
        && (Type is null ? other.Type is null : other.Type is not null && TypeRefs.Representations.Equals(Type, other.Type))
        && (Method is null ? other.Method is null : other.Method is not null && NativeBindings.MethodInstances.Equals(Method, other.Method))
        && (Field is null ? other.Field is null : other.Field is not null && FieldRef.Representations.Equals(Field, other.Field));

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Kind);
        hash.Add(IsSlotAddress);
        hash.Add(Slot);
        hash.Add(StringLiteral);
        if (Type is not null) hash.Add(Type, TypeRefs.Representations);
        if (Method is not null) hash.Add(Method, NativeBindings.MethodInstances);
        if (Field is not null) hash.Add(Field, FieldRef.Representations);
        return hash.ToHashCode();
    }

    public override string ToString()
    {
        var core = Kind switch
        {
            MetadataEntityKind.String => $"\"{StringLiteral}\"",
            MetadataEntityKind.Constrained => $"Constrained<{Type}, {Method}>",
            MetadataEntityKind.Method or MetadataEntityKind.MethodPointer => $"{Kind}<{Method}>",
            MetadataEntityKind.Field => $"Field<{Field}>",
            _ => $"{Kind}<{Type}>",
        };
        return IsSlotAddress ? $"&slot({core})" : core;
    }
}

/// <summary>常量值的语义分类。</summary>
public enum ConstantKind : byte
{
    Integer,
    Float32,
    Float64,
    Boolean,
    Null,
}

/// <summary>常量值的只读表示；RawBits 保存规范化后的低位位型。</summary>
public readonly record struct ConstantValue(ConstantKind Kind, ulong RawBits, int BitWidth)
{
    public bool IsZero => RawBits == 0;
    public bool IsNonZero => RawBits != 0;

    public long SignedValue => BitWidth >= 64
        ? unchecked((long)RawBits)
        : (long)(RawBits << (64 - BitWidth)) >> (64 - BitWidth);

    public float Float32Value => BitConverter.UInt32BitsToSingle(unchecked((uint)RawBits));
    public double Float64Value => BitConverter.UInt64BitsToDouble(RawBits);

    public bool IsPositiveInfinity => Kind switch
    {
        ConstantKind.Float32 => float.IsPositiveInfinity(Float32Value),
        ConstantKind.Float64 => double.IsPositiveInfinity(Float64Value),
        _ => false,
    };

    public bool IsNegativeInfinity => Kind switch
    {
        ConstantKind.Float32 => float.IsNegativeInfinity(Float32Value),
        ConstantKind.Float64 => double.IsNegativeInfinity(Float64Value),
        _ => false,
    };

    public bool IsNaN => Kind switch
    {
        ConstantKind.Float32 => float.IsNaN(Float32Value),
        ConstantKind.Float64 => double.IsNaN(Float64Value),
        _ => false,
    };
}

/// <summary>方法参数值的信息。Index：-1 为 this，0.. 为显式参数；隐藏的 MethodInfo 参数由 IsHiddenMethodInfo 标识。</summary>
public sealed record ParameterInfo(int Index, bool IsHiddenMethodInfo, TypeRef? Type)
{
    public bool IsThis => Index == -1 && !IsHiddenMethodInfo;
}

/// <summary>某次调用或运行时操作产生的结果值。</summary>
public sealed record CallResultInfo(CallSiteId Call, int ResultIndex, bool IsWriteBack = false);

/// <summary>规范化后的平台无关运算种类（不暴露具体机器指令或 IR 枚举）。</summary>
public enum ValueOpKind : byte
{
    // 算术与位运算
    Add,
    Subtract,
    Multiply,
    MultiplyOverflowSigned,
    MultiplyOverflowUnsigned,
    DivideSigned,
    DivideUnsigned,
    RemainderSigned,
    RemainderUnsigned,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    Negate,
    ShiftLeft,
    ShiftRightLogical,
    ShiftRightArithmetic,

    // 比较与位测试
    Equal,
    NotEqual,
    SignedLess,
    SignedLessOrEqual,
    SignedGreater,
    SignedGreaterOrEqual,
    UnsignedLess,
    UnsignedLessOrEqual,
    UnsignedGreater,
    UnsignedGreaterOrEqual,
    FloatEqual,
    FloatNotEqual,
    FloatLess,
    FloatLessOrEqual,
    FloatGreater,
    FloatGreaterOrEqual,
    FloatUnordered,
    FloatOrdered,
    /// <summary>测试操作数第 BitIndex 位是否为 1（归并位测试指令与掩码判非零）。</summary>
    BitTest,

    // 类型/位宽转换
    ZeroExtend,
    SignExtend,
    Truncate,
    IntToFloat,
    FloatToIntSigned,
    FloatToIntUnsigned,
    FloatToFloat,
    BitCast,

    // 布尔与条件选择
    LogicalNot,
    LogicalAnd,
    LogicalOr,
    Select,

    /// <summary>其他未单独归类的有效运算。</summary>
    Other,
}

/// <summary>规范化运算节点视图。</summary>
public sealed record ValueOperation(
    ValueOpKind Op,
    IReadOnlyList<ValueId> Operands,
    int BitWidth,
    int? BitIndex = null)
{
    public bool Equals(ValueOperation? other) => other is not null
        && Op == other.Op
        && BitWidth == other.BitWidth
        && BitIndex == other.BitIndex
        && Operands.SequenceEqual(other.Operands);

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Op);
        hash.Add(BitWidth);
        hash.Add(BitIndex);
        foreach (var operand in Operands) hash.Add(operand);
        return hash.ToHashCode();
    }
}

/// <summary>条件分支谓词的规范化种类（屏蔽不同架构的条件码与正反极性）。</summary>
public enum ConditionKind : byte
{
    EqualZero,
    NotEqualZero,
    BitZero,
    BitNonZero,
    Equal,
    NotEqual,
    SignedLess,
    SignedLessOrEqual,
    SignedGreater,
    SignedGreaterOrEqual,
    UnsignedLess,
    UnsignedLessOrEqual,
    UnsignedGreater,
    UnsignedGreaterOrEqual,
    FloatEqual,
    FloatNotEqual,
    FloatLess,
    FloatLessOrEqual,
    FloatGreater,
    FloatGreaterOrEqual,
    FloatUnordered,
    FloatOrdered,
    Opaque,
}

/// <summary>
/// 分支条件的语义谓词；支持按边翻转极性，使识别器不受不同编译器/架构反转分支方向的影响。
/// </summary>
public sealed record ConditionPredicate(
    ConditionKind Kind,
    ValueId Left,
    ValueId? Right = null,
    int? BitIndex = null)
{
    /// <summary>返回否定后的等价谓词；浮点比较的否定需注意无序语义，未知/浮点比较无法精确翻转时返回 null。</summary>
    public ConditionPredicate? TryInvert() => Kind switch
    {
        ConditionKind.EqualZero => this with { Kind = ConditionKind.NotEqualZero },
        ConditionKind.NotEqualZero => this with { Kind = ConditionKind.EqualZero },
        ConditionKind.BitZero => this with { Kind = ConditionKind.BitNonZero },
        ConditionKind.BitNonZero => this with { Kind = ConditionKind.BitZero },
        ConditionKind.Equal => this with { Kind = ConditionKind.NotEqual },
        ConditionKind.NotEqual => this with { Kind = ConditionKind.Equal },
        ConditionKind.SignedLess => this with { Kind = ConditionKind.SignedGreaterOrEqual },
        ConditionKind.SignedGreaterOrEqual => this with { Kind = ConditionKind.SignedLess },
        ConditionKind.SignedLessOrEqual => this with { Kind = ConditionKind.SignedGreater },
        ConditionKind.SignedGreater => this with { Kind = ConditionKind.SignedLessOrEqual },
        ConditionKind.UnsignedLess => this with { Kind = ConditionKind.UnsignedGreaterOrEqual },
        ConditionKind.UnsignedGreaterOrEqual => this with { Kind = ConditionKind.UnsignedLess },
        ConditionKind.UnsignedLessOrEqual => this with { Kind = ConditionKind.UnsignedGreater },
        ConditionKind.UnsignedGreater => this with { Kind = ConditionKind.UnsignedLessOrEqual },
        ConditionKind.FloatOrdered => this with { Kind = ConditionKind.FloatUnordered },
        ConditionKind.FloatUnordered => this with { Kind = ConditionKind.FloatOrdered },
        _ => null,
    };
}


namespace Cpp2CS.Ir;

public enum BinOp : byte
{
    Add, Sub, Mul, SDiv, UDiv, SRem, URem, And, Or, Xor, Shl, LShr, AShr, Rol, Ror,
    MulHighS, MulHighU,
    FAdd, FSub, FMul, FDiv, FMin, FMax,
    /// <summary>单侧 quiet NaN 时取数值；signaling NaN 仍优先传播。</summary>
    FMinNumber, FMaxNumber,
}

public enum UnOp : byte
{
    Neg, Not, Clz, Ctz, Cls, Rbit, PopCount,
    /// <summary>整个操作数的字节序反转。</summary>
    Bswap,
    /// <summary>每 16 位/32 位内部的字节序反转（ARM64 rev16/rev32）。</summary>
    Bswap16, Bswap32,
    FNeg, FAbs, FSqrt,
    /// <summary>浮点取整（结果仍为浮点）。</summary>
    FFloor, FCeil, FTrunc, FRoundEven, FRoundAway, FRoundCurrent,
}

/// <summary>比较条件。整数比较区分有符号/无符号；浮点比较的 Unordered 情况单独列出。</summary>
public enum Cond : byte
{
    Eq, Ne, Slt, Sle, Sgt, Sge, Ult, Ule, Ugt, Uge,
    FEq, FNe, FLt, FLe, FGt, FGe, FUnordered, FOrdered,
    // 无序或比较：ARM64 FCMP 之后的 b.lt/b.le/b.hi 等条件在 NaN 时为真
    FUlt, FUle, FUgt, FUge, FUeq, FUne,
    Neg, NotNeg, Overflow, NoOverflow,
}

public enum ConvKind : byte
{
    ZeroExtend, SignExtend, Truncate,
    SIntToFloat, UIntToFloat, FloatToSInt, FloatToUInt, FloatToFloat,
    /// <summary>同宽度位重解释（整数寄存器与浮点寄存器之间的 fmov/movq）。</summary>
    Bitcast,
}

/// <summary>惰性标志位的来源运算。</summary>
public enum FlagKind : byte
{
    /// <summary>L - R（减法比较，C 表示无借位 L &gt;= R）。</summary>
    Sub,
    /// <summary>L + R（加法比较，C 表示进位）。</summary>
    Add,
    /// <summary>L + R（加法比较，C 表示反极性进位 !carryOut，与借位极性统一）。</summary>
    AddInvertedCarry,
    /// <summary>逻辑结果与 0 比较（C=0, V=0）；R 为参与 and 的另一个操作数，或者为 null 表示 L 本身。</summary>
    Logic,
    /// <summary>逻辑结果与 0 比较（C=1 即无借位, V=0）；R 为参与 and 的另一个操作数，或者为 null 表示 L 本身。</summary>
    LogicSetCarry,
    /// <summary>浮点比较（无序时 C=1, V=1）。</summary>
    FloatCompare,
    /// <summary>浮点比较（无序时 Z=1, C=0, P=1；相等时 Z=1, C=1, P=0；小于时 Z=0, C=0, P=0；大于时 Z=0, C=1, P=0）。</summary>
    FloatUnorderedCompare,
}

/// <summary>浮点转整数越界或 NaN 时的语义模式。</summary>
public enum FloatOverflowMode : byte
{
    /// <summary>饱和到目标整数范围（NaN 得 0）。</summary>
    Saturate,
    /// <summary>返回固定整数未定值（目标位宽最小有符号值，如 0x80000000）。</summary>
    Indefinite,
}

/// <summary>统一 5 位标志掩码（bit4=P, bit3=N, bit2=Z, bit1=C, bit0=V）。</summary>
public static class FlagBits
{
    public const byte V = 1;
    public const byte C = 2;
    public const byte Z = 4;
    public const byte N = 8;
    public const byte P = 16;
    public const byte All = P | N | Z | C | V;
}

/// <summary>
/// 表达式。宽度以位为单位；条件表达式宽度为 1。
/// Unknown 是一等值：无法恢复的部分在这里显式保留，绝不被当作 0。
/// </summary>
public abstract record Expr(int Width)
{
    public static Const C(ulong value, int width) => new(width == 64 ? value : value & Mask(width), width);

    public static ulong Mask(int width) => width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
}

public sealed record Const(ulong Value, int Width) : Expr(Width)
{
    // Const 的有效载荷是低 64 位；更宽常量的高位为零。调用方先验证切片处于操作数范围内。
    public static ulong SliceBits(ulong value, int low, int width) => low >= 64 ? 0 : (value >> low) & Mask(width);
    public Const Slice(int low, int width) => new(SliceBits(Value, low, width), width);
    public long Signed => Width >= 64 ? unchecked((long)Value) : (long)(Value << (64 - Width)) >> (64 - Width);
    public override string ToString() => Width == 1 ? (Value != 0 ? "true" : "false") : $"0x{Value:x}";
}

/// <summary>读取机器存储单元（SSA 之前）。Width 小于存储宽度时为低位截取。</summary>
public sealed record Read(Storage Storage, int Width) : Expr(Width)
{
    public override string ToString() => Width == Storage.Width ? Storage.ToString() : $"{Storage}.{Width}";
}

/// <summary>读取 SSA 变量（SSA 之后）。Width 小于变量宽度时为低位截取。</summary>
public sealed record Use(Variable Variable, int Width) : Expr(Width)
{
    // 通用定义代入只能提供实际存在的低位。宽读所需的高位由写寄存器指令的语义给出。
    public Expr? FromDefinition(Expr? value) => value is not null && (Width == value.Width || Width > 0 && Width < value.Width) && Width <= Variable.Width
        ? Fold.Convert(ConvKind.Truncate, value, Width) : null;

    public override string ToString() => Width == Variable.Width ? Variable.ToString() : $"{Variable}.{Width}";
}

public sealed record Load(Expr Address, int Width) : Expr(Width)
{
    public override string ToString() => $"[{Address}]:{Width}";
}

public sealed record Binary(BinOp Op, Expr Left, Expr Right, int Width) : Expr(Width)
{
    public override string ToString() => $"({Left} {Op} {Right})";
}

public sealed record Unary(UnOp Op, Expr Operand, int Width) : Expr(Width)
{
    public override string ToString() => $"{Op}({Operand})";
}

public sealed record Compare(Cond Cond, Expr Left, Expr Right) : Expr(1)
{
    public override string ToString() => $"({Left} {Cond} {Right})";
}

public sealed record Convert(ConvKind Kind, Expr Operand, int Width) : Expr(Width)
{
    /// <summary>浮点转整数越界/NaN 行为：默认饱和；返回固定未定值的指令集由提升器设为 Indefinite。</summary>
    public FloatOverflowMode FloatOverflow { get; init; } = FloatOverflowMode.Saturate;
    /// <summary>浮点转整数是否按最近偶数舍入（默认向零截断）。</summary>
    public bool RoundToEven { get; init; }
    public override string ToString() => $"{Kind}{Width}({Operand})";
}

public sealed record Select(Expr Condition, Expr True, Expr False, int Width) : Expr(Width)
{
    public override string ToString() => $"({Condition} ? {True} : {False})";
}

/// <summary>布尔连接（ccmp 链等）。宽度为 1。</summary>
public sealed record Logical(bool IsAnd, Expr Left, Expr Right) : Expr(1)
{
    public override string ToString() => $"({Left} {(IsAnd ? "&&" : "||")} {Right})";
}

public sealed record Not(Expr Operand) : Expr(1)
{
    public override string ToString() => $"!{Operand}";
}

/// <summary>位段提取：Operand 的 [Low, Low+Width) 位。</summary>
public sealed record Extract(Expr Operand, int Low, int Width) : Expr(Width)
{
    public static bool Fits(int sourceWidth, ulong low, int width) =>
        width > 0 && width <= sourceWidth && low <= (ulong)(sourceWidth - width);
    public bool InBounds => Low >= 0 && Fits(Operand.Width, (ulong)Low, Width);
    public override string ToString() => $"{Operand}[{Low}:{Width}]";
}

/// <summary>位段插入：把 Value 写入 Base 的 [Low, Low+Value.Width) 位，其余位保持不变。</summary>
public sealed record Insert(Expr Base, Expr Value, int Low) : Expr(Base.Width)
{
    public override string ToString() => $"insert({Base}, {Value}@{Low})";
}

/// <summary>惰性标志位：由某次比较/运算产生，由条件分支等消费者按条件码解释。</summary>
public sealed record Flags(FlagKind Kind, Expr Left, Expr? Right, int OperandWidth) : Expr(0)
{
    public override string ToString() => $"flags.{Kind}({Left}, {Right})";
}

/// <summary>按条件码解释标志位。Code 的含义由架构决定，见 FlagCondition。</summary>
public sealed record TestFlags(Expr FlagsValue, FlagCondition Code) : Expr(1)
{
    public override string ToString() => $"{Code}({FlagsValue})";
}

/// <summary>条件标志更新：条件成立时取 Taken 的标志，否则取立即数 NZCV。</summary>
public sealed record ConditionalFlags(Expr Condition, Expr Taken, byte Nzcv) : Expr(0)
{
    public override string ToString() => $"ccmp({Condition}, {Taken}, #{Nzcv})";
}

/// <summary>部分标志更新：PreserveMask 中的位沿用 BaseFlags，其余位取自 NewFlags（如保留进位位的自增/自减）。</summary>
public sealed record MergeFlags(Expr BaseFlags, Expr NewFlags, byte PreserveMask) : Expr(0)
{
    public override string ToString() => $"mergeflags({BaseFlags}, {NewFlags}, 0x{PreserveMask:x})";
}

/// <summary>显式逐位标志值（各操作数均为 1 位布尔表达式，对应 N、Z、C、V、P）。</summary>
public sealed record ExplicitFlags(Expr Neg, Expr Zero, Expr Carry, Expr Overflow, Expr Parity) : Expr(0)
{
    public override string ToString() => $"flags({Neg}, {Zero}, {Carry}, {Overflow}, {Parity})";
}

/// <summary>相对入口 SP 的栈地址（帧分析之后出现）。</summary>
public sealed record FrameAddress(long Offset) : Expr(64)
{
    public override string ToString() => Offset < 0 ? $"&frame_m{-Offset:x}" : $"&frame_{Offset:x}";
}

/// <summary>函数入口时某存储单元的值（参数寄存器、callee-saved 寄存器、入口 SP 等）。</summary>
public sealed record Entry(Storage Storage) : Expr(Storage.Width)
{
    public override string ToString() => $"in_{Storage}";
}

/// <summary>没有通用表达式形式的机器操作（系统寄存器、向量运算等），按名称保留。</summary>
public sealed record Intrinsic(string Name, Expr[] Arguments, int Width) : Expr(Width)
{
    public override string ToString() => $"{Name}({string.Join(", ", Arguments.Select(a => a.ToString()))})";
    public bool Equals(Intrinsic? other) => other is not null && Name == other.Name && Width == other.Width && Arguments.AsSpan().SequenceEqual(other.Arguments);
    public override int GetHashCode() => HashCode.Combine(Name, Width, Arguments.Length);
}

/// <summary>已识别实体的种类。</summary>
public enum SymbolKind : byte
{
    /// <summary>Il2CppClass*（TypeInfo 槽位的值）。Value 为 TypeRef。</summary>
    Class,
    /// <summary>const Il2CppType*。Value 为 TypeRef。</summary>
    Type,
    /// <summary>const MethodInfo*。Value 为 MethodRef。</summary>
    Method,
    /// <summary>FieldInfo*。Value 为 FieldRef。</summary>
    Field,
    /// <summary>Il2CppString*（字符串字面量）。Value 为 string。</summary>
    String,
    /// <summary>类型的静态字段块（Il2CppClass.static_fields）。Value 为 TypeRef。</summary>
    StaticFields,
    /// <summary>RGCTX 中的 constrained 调用条目。Value 为 (TypeRef, MethodRef)。</summary>
    Constrained,
    /// <summary>当前线程的静态字段块。Value 为 TypeRef。</summary>
    ThreadStaticFields,
    /// <summary>已核实的可执行方法入口。Value 为 MethodRef。</summary>
    MethodPointer,
}

/// <summary>登记槽所指实体相同的两次观察，是否来自同一物理读取。</summary>
public interface ISlotObservation
{
    bool SameRead(ISlotObservation other);
}

/// <summary>
/// 已识别的程序实体：值在运行时确定，但它指向的托管实体由事实层唯一确定（如元数据槽位初始化之后的值）。
/// 作为叶子参与表达式；求值器不能求值。
/// </summary>
public sealed record Symbol(SymbolKind Kind, object Value) : Expr(64)
{
    // 只用于选择等值来源；实体相等和散列继续按下方的原生身份。
    public ISlotObservation? SlotObservation { get; init; }

    public bool SameObservation(Symbol other) => ReferenceEquals(SlotObservation, other.SlotObservation)
        || SlotObservation is { } observed && other.SlotObservation is { } next && observed.SameRead(next);

    // 机器 SSA 与恢复层驻留的是原生实体。开放参数的托管名称相同，仍可能属于不同声明或不同入口布局。
    public bool Equals(Symbol? other) => ReferenceEquals(this, other) || other is not null && Kind == other.Kind && (Value, other.Value) switch
    {
        (TypeRef a, TypeRef b) => TypeRefs.Representations.Equals(a, b),
        (MethodRef a, MethodRef b) => NativeBindings.MethodInstances.Equals(a, b),
        (FieldRef a, FieldRef b) => FieldRef.Representations.Equals(a, b),
        (ValueTuple<TypeRef, MethodRef> a, ValueTuple<TypeRef, MethodRef> b) =>
            TypeRefs.Representations.Equals(a.Item1, b.Item1) && NativeBindings.MethodInstances.Equals(a.Item2, b.Item2),
        _ => Equals(Value, other.Value),
    };

    public override int GetHashCode() => HashCode.Combine(Kind, Value);

    public static Symbol FromUsage(Model.Usage usage, ISlotObservation? observation = null) => new(MetadataKind(usage.Kind), usage.Value) { SlotObservation = observation };

    public static SymbolKind MetadataKind(Model.UsageKind kind) => kind switch
    {
        Model.UsageKind.TypeInfo => SymbolKind.Class,
        Model.UsageKind.Il2CppType => SymbolKind.Type,
        Model.UsageKind.MethodDef or Model.UsageKind.MethodRef => SymbolKind.Method,
        Model.UsageKind.FieldInfo => SymbolKind.Field,
        Model.UsageKind.StringLiteral => SymbolKind.String,
        _ => throw new ArgumentOutOfRangeException(nameof(kind)),
    };

    public override string ToString() => Kind == SymbolKind.String ? $"\"{Value}\"" : $"{Kind}<{Value}>";
}

/// <summary>运行时类元数据的只读属性：完全共享泛型的代码经它取得 T 的大小与种类。</summary>
public enum ClassPropertyKind : byte { StackSlotSize, IsValueType }

public sealed record ClassProperty(Model.TypeRef Type, ClassPropertyKind Kind, int Width) : Expr(Width)
{
    public bool Equals(ClassProperty? other) => other is not null && Width == other.Width && Kind == other.Kind
        && TypeRefs.Representations.Equals(Type, other.Type);
    public override int GetHashCode() => HashCode.Combine(Kind, Width, Type);

    public override string ToString() => $"{Kind}<{Type}>";
}

/// <summary>向下的动态栈分配，大小为 stackslot_size(Element)：类型为 Element 的局部。Site 区分分配点。</summary>
public sealed record StackAllocation(ulong Site, Model.TypeRef Element) : Expr(64)
{
    public override string ToString() => $"alloca<{Element}>@{Site:x}";
}

public sealed record Unknown(string Reason, int Width) : Expr(Width)
{
    public Use? Source { get; init; }
    public override string ToString() => $"unknown<{Reason}>";
}

/// <summary>
/// 统一的条件码（ARM64 的 cond 字段语义）。x64 的 jcc/setcc/cmovcc 在提升时映射到这里。
/// </summary>
public enum FlagCondition : byte
{
    Eq, Ne, Hs, Lo, Mi, Pl, Vs, Vc, Hi, Ls, Ge, Lt, Gt, Le, Al, Nv,
    /// <summary>x64 PF=1（浮点比较的无序结果）。</summary>
    Parity,
    /// <summary>x64 PF=0。</summary>
    NoParity,
}

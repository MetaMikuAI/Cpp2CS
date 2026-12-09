using Cpp2CS.Model;

namespace Cpp2CS.Kernel.Vocabulary;

/// <summary>IL2CPP 运行时内部结构的种类；偏移由类型模型查 Cpp2CS.Runtime 布局表统一解码。</summary>
public enum RuntimeStructKind : byte
{
    Object,
    Array,
    ArrayBounds,
    String,
    Class,
    TypeHierarchy,
    VirtualInvokeData,
    InterfaceOffsetPair,
    MethodInfo,
    FieldInfo,
    Image,
    Delegate,
    ExceptionWrapper,
    RgctxTable,
}

/// <summary>IL2CPP 运行时结构的字段标识；识别器只按语义字段名查询，不接触字节偏移。</summary>
public enum RuntimeFieldKind : byte
{
    // Il2CppObject
    ObjectKlass,
    ObjectMonitor,

    // Il2CppArray / Il2CppArrayBounds
    ArrayBounds,
    ArrayMaxLength,
    ArrayBoundLength,
    ArrayBoundLowerBound,

    // Il2CppString
    StringLength,
    StringChars,

    // Il2CppClass
    ClassImage,
    ClassByvalArg,
    ClassElementClass,
    ClassCastClass,
    ClassDeclaringType,
    ClassParent,
    ClassGenericClass,
    ClassFields,
    ClassInterfaceOffsets,
    ClassStaticFields,
    ClassRgctxData,
    ClassTypeHierarchy,
    ClassCctorStarted,
    ClassCctorFinishedOrNoCctor,
    ClassInstanceSize,
    ClassStackSlotSize,
    ClassActualSize,
    ClassElementSize,
    ClassThreadStaticFieldsOffset,
    ClassVtableCount,
    ClassInterfaceOffsetsCount,
    ClassTypeHierarchyDepth,
    ClassRank,
    ClassBitflags1,
    ClassBitflags2,
    /// <summary>vtable[slot] 的整个 VirtualInvokeData 条目（常用于取条目地址）。</summary>
    ClassVtableEntry,
    /// <summary>vtable[slot].methodPtr。</summary>
    ClassVtableMethodPointer,
    /// <summary>vtable[slot].method（MethodInfo*）。</summary>
    ClassVtableMethodInfo,

    // Il2CppClass.typeHierarchy[]
    TypeHierarchyEntry,

    // VirtualInvokeData
    VirtualInvokeDataMethodPointer,
    VirtualInvokeDataMethodInfo,

    // Il2CppRuntimeInterfaceOffsetPair
    InterfaceOffsetPairInterfaceType,
    InterfaceOffsetPairOffset,

    // MethodInfo
    MethodPointer,
    MethodVirtualPointer,
    MethodInvoker,
    MethodKlass,
    MethodRgctxData,
    MethodGenericMethod,
    MethodSlot,
    MethodBitflags,

    // FieldInfo
    FieldType,
    FieldParent,
    FieldOffset,

    // Il2CppImage
    ImageAssembly,

    // Il2CppDelegate
    DelegateMethodPtr,
    DelegateInvokeImpl,
    DelegateTarget,
    DelegateMethod,
    DelegateMethodCode,

    // Il2CppExceptionWrapper
    ExceptionWrapperException,

    // Il2CppRGCTXData[]
    RgctxEntry,
}

/// <summary>
/// 统一内存位置模型：每次内存访问或取址统一归类为以下之一：
/// 帧单元、托管字段、数组元素或长度、静态字段、运行时结构字段、元数据槽、守卫标志、未知。
/// </summary>
public abstract record MemoryLocation;

/// <summary>帧内存单元位置；ByteOffset 相对该单元起点（而非物理栈指针）。</summary>
public sealed record FrameCellLocation(FrameCellId Cell, int ByteOffset, int ByteSize) : MemoryLocation
{
    public override string ToString() => ByteOffset == 0 ? $"{Cell}({ByteSize}B)" : $"{Cell}+0x{ByteOffset:x}({ByteSize}B)";
}

/// <summary>托管实例字段位置；FieldPath 支持嵌套值类型字段路径。</summary>
public sealed record ManagedFieldLocation(ValueId Base, IReadOnlyList<FieldRef> FieldPath, TypeRef FieldType) : MemoryLocation
{
    public bool Equals(ManagedFieldLocation? other) => other is not null
        && Base == other.Base
        && TypeRefs.Representations.Equals(FieldType, other.FieldType)
        && FieldPath.Count == other.FieldPath.Count
        && FieldPath.Zip(other.FieldPath).All(p => FieldRef.Representations.Equals(p.First, p.Second));

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Base);
        hash.Add(FieldType, TypeRefs.Representations);
        foreach (var field in FieldPath) hash.Add(field, FieldRef.Representations);
        return hash.ToHashCode();
    }

    public override string ToString() => $"{Base}.{string.Join(".", FieldPath.Select(f => f.Field.Name))}";
}

/// <summary>数组元素位置；一维数组 Indices 长度为 1，多维数组按维度顺序给出各下标。</summary>
public sealed record ArrayElementLocation(ValueId Array, TypeRef ElementType, IReadOnlyList<ValueId> Indices) : MemoryLocation
{
    public bool Equals(ArrayElementLocation? other) => other is not null
        && Array == other.Array
        && TypeRefs.Representations.Equals(ElementType, other.ElementType)
        && Indices.SequenceEqual(other.Indices);

    public override int GetHashCode()
    {
        var hash = new HashCode();
        hash.Add(Array);
        hash.Add(ElementType, TypeRefs.Representations);
        foreach (var index in Indices) hash.Add(index);
        return hash.ToHashCode();
    }

    public override string ToString() => $"{Array}[{string.Join(", ", Indices)}]";
}

/// <summary>数组长度位置；Dimension 为 null 表示一维数组总长（max_length），非空表示多维数组指定维度的长度。</summary>
public sealed record ArrayLengthLocation(ValueId Array, int? Dimension = null) : MemoryLocation
{
    public override string ToString() => Dimension is { } dim ? $"{Array}.GetLength({dim})" : $"{Array}.Length";
}

/// <summary>托管静态字段或线程静态字段位置。</summary>
public sealed record StaticFieldLocation(TypeRef OwnerType, FieldRef Field, bool IsThreadStatic) : MemoryLocation
{
    public bool Equals(StaticFieldLocation? other) => other is not null
        && IsThreadStatic == other.IsThreadStatic
        && TypeRefs.Representations.Equals(OwnerType, other.OwnerType)
        && FieldRef.Representations.Equals(Field, other.Field);

    public override int GetHashCode() => HashCode.Combine(
        TypeRefs.Representations.GetHashCode(OwnerType),
        FieldRef.Representations.GetHashCode(Field),
        IsThreadStatic);

    public override string ToString() => IsThreadStatic ? $"[ThreadStatic]{OwnerType}.{Field.Field.Name}" : $"{OwnerType}.{Field.Field.Name}";
}

/// <summary>
/// 运行时结构字段位置（如 Il2CppObject.klass、Il2CppClass.cctor_finished_or_no_cctor、Il2CppClass.vtable[slot].methodPtr）。
/// 带索引的数组型成员（vtable、interfaceOffsets、typeHierarchy、rgctx_data、bounds）由 ConstantIndex 或 DynamicIndex 给出下标。
/// </summary>
public sealed record RuntimeFieldLocation(
    ValueId Base,
    RuntimeStructKind Struct,
    RuntimeFieldKind Field,
    int? ConstantIndex = null,
    ValueId? DynamicIndex = null) : MemoryLocation
{
    public override string ToString()
    {
        var index = ConstantIndex is { } c ? $"[{c}]" : DynamicIndex is { } d ? $"[{d}]" : "";
        return $"{Struct}({Base}).{Field}{index}";
    }
}

/// <summary>已登记的元数据槽位位置；读其内容得运行时实体指针，取其地址用于初始化槽位。</summary>
public sealed record MetadataSlotLocation(MetadataSlotId Slot, MetadataEntity Entity) : MemoryLocation
{
    public override string ToString() => $"{Slot}<{Entity}>";
}

/// <summary>
/// 方法级初始化守卫标志位（如 s_Il2CppMethodInitialized）。
/// IsZeroInitializedWritableByte 表示映像核对确认其为初值为零、可写且无加载器指针重定位的单字节全局存储。
/// HasExclusiveMethodOwner 表示符号或独占普查已证明其归属于当前方法。
/// </summary>
public sealed record GuardFlagLocation(
    GuardFlagId Flag,
    bool IsZeroInitializedWritableByte,
    bool HasExclusiveMethodOwner = false) : MemoryLocation
{
    public override string ToString() => $"{Flag}";
}

/// <summary>无法归类到已知语义位置的内存地址。</summary>
public sealed record UnknownLocation(string? Reason = null) : MemoryLocation
{
    public override string ToString() => Reason is null ? "unknown-location" : $"unknown-location({Reason})";
}

/// <summary>内存访问方向。</summary>
public enum AccessKind : byte { Read, Write }

/// <summary>
/// 一次内存访问站点的只读描述。
/// Read 时 Value 为读出的符号值；Write 时 Value 为写入的符号值。
/// </summary>
public sealed record AccessInfo(
    AccessSiteId Id,
    BlockId Block,
    AccessKind Kind,
    MemoryLocation Location,
    int ByteWidth,
    ValueId? Value,
    bool IsOrdered);

/// <summary>到达指定程序点的帧单元写入切片（用于核对栈上临时装箱、调用器参数数组等）。</summary>
public sealed record CellSliceWrite(
    int ByteOffset,
    int ByteSize,
    ValueId Value,
    AccessSiteId? WriteSite,
    bool CoversAllPaths);

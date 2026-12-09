namespace Cpp2CS.Runtime;

/// <summary>IL2CPP 运行时内部结构的种类；偏移由 <see cref="RuntimeStructLayout"/> 布局表统一提供。</summary>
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

/// <summary>
/// IL2CPP 运行时结构的字段标识；识别器只按语义字段名查询，不接触字节偏移。
/// 结构内的位域按具体成员名逐个加入（位位置写入 <see cref="RuntimeStructLayout"/>），不暴露位域所在的整字。
/// </summary>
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

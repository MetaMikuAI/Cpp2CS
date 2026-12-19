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

/// <summary>
/// 运行时结构种类与字节偏移到语义字段的统一查表（布局偏移归 <see cref="RuntimeStructLayout"/>，此处只做查询映射）。
/// 不返回任何位域整字；位域成员按需在布局表中给出位号后再逐项加入。
/// </summary>
public static class RuntimeFieldLookup
{
    public static (RuntimeFieldKind Field, int? ConstantIndex)? TryFieldAt(
        RuntimeStructLayout layout,
        RuntimeStructKind kind,
        long offset,
        int pointerSize)
    {
        if (offset < 0) return null;
        return kind switch
        {
            RuntimeStructKind.Object => ObjectField(layout, offset),
            RuntimeStructKind.Array => ArrayField(layout, offset),
            RuntimeStructKind.ArrayBounds => ArrayBoundsField(layout, offset),
            RuntimeStructKind.String => StringField(layout, offset),
            RuntimeStructKind.Class => ClassField(layout, offset),
            RuntimeStructKind.TypeHierarchy => pointerSize > 0 && offset % pointerSize == 0
                ? (RuntimeFieldKind.TypeHierarchyEntry, (int)(offset / pointerSize)) : null,
            RuntimeStructKind.VirtualInvokeData => layout.InvokeDataField(offset) switch
            {
                VtableField.MethodPointer => (RuntimeFieldKind.VirtualInvokeDataMethodPointer, null),
                VtableField.MethodInfo => (RuntimeFieldKind.VirtualInvokeDataMethodInfo, null),
                _ => null,
            },
            RuntimeStructKind.InterfaceOffsetPair => InterfaceOffsetPairField(layout, offset),
            RuntimeStructKind.MethodInfo => MethodInfoField(layout, offset),
            RuntimeStructKind.FieldInfo => FieldInfoField(layout, offset),
            RuntimeStructKind.Image => offset == layout.ImageAssembly ? (RuntimeFieldKind.ImageAssembly, null) : null,
            RuntimeStructKind.Delegate => DelegateField(layout, offset),
            RuntimeStructKind.ExceptionWrapper => offset == 0 ? (RuntimeFieldKind.ExceptionWrapperException, null) : null,
            RuntimeStructKind.RgctxTable => pointerSize > 0 && offset % pointerSize == 0
                ? (RuntimeFieldKind.RgctxEntry, (int)(offset / pointerSize)) : null,
            _ => null,
        };
    }

    private static (RuntimeFieldKind, int?)? ObjectField(RuntimeStructLayout layout, long offset)
    {
        if (offset == layout.ObjectKlass) return (RuntimeFieldKind.ObjectKlass, null);
        if (offset == layout.ObjectMonitor) return (RuntimeFieldKind.ObjectMonitor, null);
        return null;
    }

    private static (RuntimeFieldKind, int?)? ArrayField(RuntimeStructLayout layout, long offset)
    {
        if (ObjectField(layout, offset) is { } header) return header;
        if (offset == layout.ArrayBounds) return (RuntimeFieldKind.ArrayBounds, null);
        if (offset == layout.ArrayMaxLength) return (RuntimeFieldKind.ArrayMaxLength, null);
        return null;
    }

    private static (RuntimeFieldKind, int?)? ArrayBoundsField(RuntimeStructLayout layout, long offset)
    {
        if (layout.ArrayBoundSize <= 0) return null;
        var dimension = (int)(offset / layout.ArrayBoundSize);
        var inner = offset % layout.ArrayBoundSize;
        if (inner == layout.ArrayBoundLength) return (RuntimeFieldKind.ArrayBoundLength, dimension);
        if (inner == layout.ArrayBoundLowerBound) return (RuntimeFieldKind.ArrayBoundLowerBound, dimension);
        return null;
    }

    private static (RuntimeFieldKind, int?)? StringField(RuntimeStructLayout layout, long offset)
    {
        if (ObjectField(layout, offset) is { } header) return header;
        if (offset == layout.StringLength) return (RuntimeFieldKind.StringLength, null);
        if (offset == layout.StringChars) return (RuntimeFieldKind.StringChars, null);
        return null;
    }

    private static (RuntimeFieldKind, int?)? ClassField(RuntimeStructLayout layout, long offset)
    {
        if (offset == layout.ClassImage) return (RuntimeFieldKind.ClassImage, null);
        if (offset == layout.ClassByvalArg) return (RuntimeFieldKind.ClassByvalArg, null);
        if (offset == layout.ClassElementClass) return (RuntimeFieldKind.ClassElementClass, null);
        if (offset == layout.ClassCastClass) return (RuntimeFieldKind.ClassCastClass, null);
        if (offset == layout.ClassDeclaringType) return (RuntimeFieldKind.ClassDeclaringType, null);
        if (offset == layout.ClassParent) return (RuntimeFieldKind.ClassParent, null);
        if (offset == layout.ClassGenericClass) return (RuntimeFieldKind.ClassGenericClass, null);
        if (offset == layout.ClassFields) return (RuntimeFieldKind.ClassFields, null);
        if (offset == layout.ClassInterfaceOffsets) return (RuntimeFieldKind.ClassInterfaceOffsets, null);
        if (offset == layout.ClassStaticFields) return (RuntimeFieldKind.ClassStaticFields, null);
        if (offset == layout.ClassRgctxData) return (RuntimeFieldKind.ClassRgctxData, null);
        if (offset == layout.ClassTypeHierarchy) return (RuntimeFieldKind.ClassTypeHierarchy, null);
        if (offset == layout.ClassCctorStarted) return (RuntimeFieldKind.ClassCctorStarted, null);
        if (offset == layout.ClassCctorFinishedOrNoCctor) return (RuntimeFieldKind.ClassCctorFinishedOrNoCctor, null);
        if (offset == layout.ClassInstanceSize) return (RuntimeFieldKind.ClassInstanceSize, null);
        if (layout.ClassStackSlotSize >= 0 && offset == layout.ClassStackSlotSize) return (RuntimeFieldKind.ClassStackSlotSize, null);
        if (offset == layout.ClassActualSize) return (RuntimeFieldKind.ClassActualSize, null);
        if (offset == layout.ClassElementSize) return (RuntimeFieldKind.ClassElementSize, null);
        if (offset == layout.ClassThreadStaticFieldsOffset) return (RuntimeFieldKind.ClassThreadStaticFieldsOffset, null);
        if (offset == layout.ClassVtableCount) return (RuntimeFieldKind.ClassVtableCount, null);
        if (offset == layout.ClassInterfaceOffsetsCount) return (RuntimeFieldKind.ClassInterfaceOffsetsCount, null);
        if (offset == layout.ClassTypeHierarchyDepth) return (RuntimeFieldKind.ClassTypeHierarchyDepth, null);
        if (offset == layout.ClassRank) return (RuntimeFieldKind.ClassRank, null);
        if (layout.VtableEntryAt(offset) is (var slot, var field))
            return (field == VtableField.MethodPointer
                ? RuntimeFieldKind.ClassVtableMethodPointer
                : RuntimeFieldKind.ClassVtableMethodInfo, slot);
        return null;
    }

    private static (RuntimeFieldKind, int?)? InterfaceOffsetPairField(RuntimeStructLayout layout, long offset)
    {
        if (layout.InterfaceOffsetPairSize <= 0) return null;
        var index = (int)(offset / layout.InterfaceOffsetPairSize);
        var inner = offset % layout.InterfaceOffsetPairSize;
        if (inner == 0) return (RuntimeFieldKind.InterfaceOffsetPairInterfaceType, index == 0 ? null : index);
        if (inner == layout.InterfaceOffsetPairOffset) return (RuntimeFieldKind.InterfaceOffsetPairOffset, index == 0 ? null : index);
        return null;
    }

    private static (RuntimeFieldKind, int?)? MethodInfoField(RuntimeStructLayout layout, long offset)
    {
        if (offset == layout.MethodPointer) return (RuntimeFieldKind.MethodPointer, null);
        if (offset == layout.MethodVirtualPointer) return (RuntimeFieldKind.MethodVirtualPointer, null);
        if (offset == layout.MethodInvoker) return (RuntimeFieldKind.MethodInvoker, null);
        if (offset == layout.MethodKlass) return (RuntimeFieldKind.MethodKlass, null);
        if (offset == layout.MethodRgctxData) return (RuntimeFieldKind.MethodRgctxData, null);
        if (offset == layout.MethodGenericMethod) return (RuntimeFieldKind.MethodGenericMethod, null);
        if (offset == layout.MethodSlot) return (RuntimeFieldKind.MethodSlot, null);
        return null;
    }

    private static (RuntimeFieldKind, int?)? FieldInfoField(RuntimeStructLayout layout, long offset)
    {
        if (offset == layout.FieldType) return (RuntimeFieldKind.FieldType, null);
        if (offset == layout.FieldParent) return (RuntimeFieldKind.FieldParent, null);
        if (offset == layout.FieldOffset) return (RuntimeFieldKind.FieldOffset, null);
        return null;
    }

    private static (RuntimeFieldKind, int?)? DelegateField(RuntimeStructLayout layout, long offset)
    {
        if (ObjectField(layout, offset) is { } header) return header;
        if (offset == layout.DelegateMethodPtr) return (RuntimeFieldKind.DelegateMethodPtr, null);
        if (offset == layout.DelegateInvokeImpl) return (RuntimeFieldKind.DelegateInvokeImpl, null);
        if (offset == layout.DelegateTarget) return (RuntimeFieldKind.DelegateTarget, null);
        if (offset == layout.DelegateMethod) return (RuntimeFieldKind.DelegateMethod, null);
        if (offset == layout.DelegateMethodCode) return (RuntimeFieldKind.DelegateMethodCode, null);
        return null;
    }
}

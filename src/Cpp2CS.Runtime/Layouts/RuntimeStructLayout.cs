using Cpp2CS.Model;

namespace Cpp2CS.Runtime;

public enum VtableField { MethodPointer, MethodInfo }

/// <summary>
/// libil2cpp 运行时结构（Il2CppObject / Il2CppArray / Il2CppString / Il2CppClass / MethodInfo / FieldInfo / Il2CppDelegate 等）的字段偏移数据。
/// 属性名就是格式表里的行名，数值由 <see cref="Il2CppFormat"/> 填入；这个版本没有的字段为 -1。
/// </summary>
public sealed record RuntimeStructLayout
{
    /// <summary>用这种布局的最早的 Unity 正式版。</summary>
    public required string ReferenceVersion { get; init; }
    public required TargetAbi TargetAbi { get; init; }

    // Il2CppObject / Il2CppArray / Il2CppString
    public required int ObjectKlass { get; init; }
    public required int ObjectMonitor { get; init; }
    public required int ObjectHeaderSize { get; init; }
    public required int ArrayBounds { get; init; }
    public required int ArrayMaxLength { get; init; }
    public required int ArrayData { get; init; }
    public required int ArrayBoundSize { get; init; }
    public required int ArrayBoundLength { get; init; }
    public required int ArrayBoundLowerBound { get; init; }
    public required int StringLength { get; init; }
    public required int StringChars { get; init; }

    // Il2CppClass
    public required int ClassImage { get; init; }
    public required int ClassByvalArg { get; init; }
    public required int ClassElementClass { get; init; }
    public required int ClassCastClass { get; init; }
    public required int ClassDeclaringType { get; init; }
    public required int ClassParent { get; init; }
    public required int ClassGenericClass { get; init; }
    public required int ClassTypeMetadataHandle { get; init; }
    public required int ClassKlass { get; init; }
    public required int ClassFields { get; init; }
    public required int ClassMethods { get; init; }
    public required int ClassNestedTypes { get; init; }
    public required int ClassImplementedInterfaces { get; init; }
    public required int ClassInterfaceOffsets { get; init; }
    public required int ClassStaticFields { get; init; }
    public required int ClassRgctxData { get; init; }
    public required int ClassTypeHierarchy { get; init; }
    public required int ClassUnityUserData { get; init; }
    public required int ClassInitializationExceptionGCHandle { get; init; }
    public required int ClassCctorStarted { get; init; }
    public required int ClassCctorFinishedOrNoCctor { get; init; }
    public required int ClassCctorThread { get; init; }
    public required int ClassGenericContainerHandle { get; init; }
    public required int ClassInstanceSize { get; init; }
    public required int ClassStackSlotSize { get; init; }
    public required int ClassActualSize { get; init; }
    public required int ClassElementSize { get; init; }
    public required int ClassNativeSize { get; init; }
    public required int ClassStaticFieldsSize { get; init; }
    public required int ClassThreadStaticFieldsSize { get; init; }
    public required int ClassThreadStaticFieldsOffset { get; init; }
    public required int ClassFlags { get; init; }
    public required int ClassToken { get; init; }
    public required int ClassMethodCount { get; init; }
    public required int ClassVtableCount { get; init; }
    public required int ClassInterfacesCount { get; init; }
    public required int ClassInterfaceOffsetsCount { get; init; }
    public required int ClassTypeHierarchyDepth { get; init; }
    public required int ClassGenericRecursionDepth { get; init; }
    public required int ClassRank { get; init; }
    public required int ClassMinimumAlignment { get; init; }
    public required int ClassPackingSize { get; init; }
    /// <summary>
    /// 2022.2 之前 minimumAlignment 与 packingSize 之间还有一个字节 naturalAligment：值类型声明了 packing、对齐不到 4 时，
    /// 它作为别的类型的字段按里面字段自己的对齐排（FieldLayout::LayoutFields）。之后的版本去掉了这一项，照 packing 之后的对齐排。
    /// </summary>
    public bool FieldsUseNaturalAlignment => ClassPackingSize - ClassMinimumAlignment > 1;
    /// <summary>位域首字节：bit0 initialized_and_no_error，bit1 initialized，bit2 enumtype，bit3 nullabletype，bit4 is_generic，bit5 has_references，bit6 init_pending，bit7 size_init_pending。</summary>
    public required int ClassBitflags1 { get; init; }
    /// <summary>位域次字节：bit0 size_inited，bit1 has_finalize，bit2 has_cctor，bit3 is_blittable，bit4 is_import_or_windows_runtime，bit5 is_vtable_initialized，bit6 is_byref_like。</summary>
    public required int ClassBitflags2 { get; init; }
    /// <summary>has_cctor 所在的字节与掩码。</summary>
    public required int ClassHasCctor { get; init; }
    public required int ClassHasCctorMask { get; init; }
    /// <summary>内联的类初始化检查先看 has_cctor 再看 cctor_finished 时为 1；之后的版本只看后者，它对没有静态构造函数的类也置位。</summary>
    public required int ClassInitTestsHasCctor { get; init; }
    public required int ClassVtable { get; init; }

    // VirtualInvokeData / Il2CppRuntimeInterfaceOffsetPair
    public required int VirtualInvokeDataSize { get; init; }
    public required int VirtualInvokeDataMethod { get; init; }
    public required int InterfaceOffsetPairSize { get; init; }
    public required int InterfaceOffsetPairOffset { get; init; }

    // MethodInfo
    public required int MethodPointer { get; init; }
    public required int MethodVirtualPointer { get; init; }
    public required int MethodInvoker { get; init; }
    public required int MethodName { get; init; }
    public required int MethodKlass { get; init; }
    public required int MethodReturnType { get; init; }
    public required int MethodParameters { get; init; }
    public required int MethodRgctxData { get; init; }
    public required int MethodGenericMethod { get; init; }
    public required int MethodToken { get; init; }
    public required int MethodFlags { get; init; }
    public required int MethodIflags { get; init; }
    public required int MethodSlot { get; init; }
    public required int MethodParametersCount { get; init; }
    public required int MethodBitflags { get; init; }
    public required int MethodInfoSize { get; init; }

    // Il2CppImage
    public required int ImageAssembly { get; init; }

    // FieldInfo
    public required int FieldName { get; init; }
    public required int FieldType { get; init; }
    public required int FieldParent { get; init; }
    public required int FieldOffset { get; init; }
    public required int FieldToken { get; init; }
    public required int FieldInfoSize { get; init; }

    // Il2CppDelegate
    public required int DelegateMethodPtr { get; init; }
    public required int DelegateInvokeImpl { get; init; }
    public required int DelegateTarget { get; init; }
    public required int DelegateMethod { get; init; }
    public required int DelegateMethodCode { get; init; }

    public FieldRef? FieldInfoAt(DefinitionRef owner, long bytes, int first = 0)
    {
        if (bytes % FieldInfoSize != 0 || first < 0) return null;
        var slot = first + bytes / FieldInfoSize;
        return slot >= 0 && slot < owner.Definition.Fields.Count ? new FieldRef(owner.Definition.Fields[(int)slot], owner) : null;
    }

    public int VtableMethodPointer(int slot) => ClassVtable + slot * VirtualInvokeDataSize;

    public int VtableMethodInfo(int slot) => ClassVtable + slot * VirtualInvokeDataSize + VirtualInvokeDataMethod;

    public VtableField? InvokeDataField(long offset) => offset switch
    {
        0 => VtableField.MethodPointer,
        var v when v == VirtualInvokeDataMethod => VtableField.MethodInfo,
        _ => null,
    };

    /// <summary>从类起始处的字节偏移核实物理成员。元数据槽号 0xffff 表示没有虚表槽。</summary>
    public (int Slot, VtableField Field)? VtableEntryAt(long offset)
    {
        if (offset < ClassVtable) return null;
        var distance = offset - ClassVtable;
        var slot = distance / VirtualInvokeDataSize;
        if (slot >= ushort.MaxValue) return null;
        return InvokeDataField(distance % VirtualInvokeDataSize) is { } field ? ((int)slot, field) : null;
    }
}

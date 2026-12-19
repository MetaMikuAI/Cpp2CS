namespace Cpp2CS.Judge;

/// <summary>按 Il2CppVersions 的 2021.3.58f1.h 与 2022.3.62f2.h 独立核对的类字段偏移。缺失字段记为 -1。</summary>
internal sealed record VersionOffsets(
    int ClassStackSlotSize, uint ClassActualSize, uint ClassElementSize, uint ClassNativeSize,
    uint ClassStaticFieldsSize, uint ClassThreadStaticFieldsSize, uint ClassThreadStaticFieldsOffset,
    uint ClassFlags, uint ClassToken, uint ClassMethodCount, uint ClassVtableCount, uint ClassInterfacesCount,
    uint ClassInterfaceOffsetsCount, uint ClassTypeHierarchyDepth, uint ClassGenericRecursionDepth,
    uint ClassRank, uint ClassMinimumAlignment, int ClassNaturalAlignment, uint ClassPackingSize,
    uint ClassBitflags1, uint ClassBitflags2);

internal static class RuntimeLayout
{
    private static readonly VersionOffsets V2022_3 = new(
        ClassStackSlotSize: 0xFC, ClassActualSize: 0x100, ClassElementSize: 0x104, ClassNativeSize: 0x108,
        ClassStaticFieldsSize: 0x10C, ClassThreadStaticFieldsSize: 0x110, ClassThreadStaticFieldsOffset: 0x114,
        ClassFlags: 0x118, ClassToken: 0x11C, ClassMethodCount: 0x120, ClassVtableCount: 0x12A, ClassInterfacesCount: 0x12C,
        ClassInterfaceOffsetsCount: 0x12E, ClassTypeHierarchyDepth: 0x130, ClassGenericRecursionDepth: 0x131,
        ClassRank: 0x132, ClassMinimumAlignment: 0x133, ClassNaturalAlignment: -1, ClassPackingSize: 0x134,
        ClassBitflags1: 0x135, ClassBitflags2: 0x136);

    private static readonly VersionOffsets V2021_3 = new(
        ClassStackSlotSize: -1, ClassActualSize: 0xFC, ClassElementSize: 0x100, ClassNativeSize: 0x104,
        ClassStaticFieldsSize: 0x108, ClassThreadStaticFieldsSize: 0x10C, ClassThreadStaticFieldsOffset: 0x110,
        ClassFlags: 0x114, ClassToken: 0x118, ClassMethodCount: 0x11C, ClassVtableCount: 0x126, ClassInterfacesCount: 0x128,
        ClassInterfaceOffsetsCount: 0x12A, ClassTypeHierarchyDepth: 0x12C, ClassGenericRecursionDepth: 0x12D,
        ClassRank: 0x12E, ClassMinimumAlignment: 0x12F, ClassNaturalAlignment: 0x130, ClassPackingSize: 0x131,
        ClassBitflags1: 0x132, ClassBitflags2: 0x133);

    public static VersionOffsets ForVersion(double il2CppVersion) => il2CppVersion < 29.1 ? V2021_3 : V2022_3;

    internal static void CheckOffsets(Assertions check)
    {
        check.Equal(new VersionOffsets(-1, 0xFC, 0x100, 0x104, 0x108, 0x10C, 0x110, 0x114, 0x118, 0x11C,
            0x126, 0x128, 0x12A, 0x12C, 0x12D, 0x12E, 0x12F, 0x130, 0x131, 0x132, 0x133),
            ForVersion(29.0), "Unity 2021.3 类布局");
        check.Equal(new VersionOffsets(0xFC, 0x100, 0x104, 0x108, 0x10C, 0x110, 0x114, 0x118, 0x11C, 0x120,
            0x12A, 0x12C, 0x12E, 0x130, 0x131, 0x132, 0x133, -1, 0x134, 0x135, 0x136),
            ForVersion(29.1), "Unity 2022.3 类布局");
        check.True(ReferenceEquals(ForVersion(29.1), ForVersion(31.0)), "版本 31 沿用 29.1 类布局");
        check.True(ClassInstanceSize == 0xF8 && ClassVtable == 0x138, "类布局的共同边界");
    }

    public const int ObjectKlass = 0x00, ObjectMonitor = 0x08, ObjectHeaderSize = sizeof(ulong) * TargetDataLayout.ObjectHeaderPointers;
    public const int ArrayBounds = 0x10, ArrayMaxLength = 0x18, ArrayData = 0x20;
    // Il2CppArrayBounds：多维数组每维一项，长度为 il2cpp_array_size_t，下界为 int32
    public const int ArrayBoundSize = 0x10, ArrayBoundLength = 0x00, ArrayBoundLowerBound = 0x08;
    public const int StringLength = 0x10, StringChars = 0x14;

    public const int ClassImage = 0x00, ClassByvalArg = 0x20, ClassElementClass = 0x40, ClassCastClass = 0x48, ClassDeclaringType = 0x50,
        ClassParent = 0x58, ClassGenericClass = 0x60, ClassTypeMetadataHandle = 0x68, ClassKlass = 0x78, ClassFields = 0x80, ClassMethods = 0x98,
        ClassNestedTypes = 0xA0, ClassImplementedInterfaces = 0xA8, ClassInterfaceOffsets = 0xB0, ClassStaticFields = 0xB8, ClassRgctxData = 0xC0,
        ClassTypeHierarchy = 0xC8, ClassUnityUserData = 0xD0, ClassInitializationExceptionGCHandle = 0xD8, ClassCctorStarted = 0xDC,
        ClassCctorFinishedOrNoCctor = 0xE0, ClassCctorThread = 0xE8, ClassGenericContainerHandle = 0xF0, ClassInstanceSize = 0xF8,
        ClassVtable = 0x138;
    /// <summary>VirtualInvokeData { methodPtr; method }。</summary>
    public const int VirtualInvokeDataSize = 0x10, VirtualInvokeDataMethod = 0x08;
    /// <summary>Il2CppRuntimeInterfaceOffsetPair { interfaceType; offset }。</summary>
    public const int InterfaceOffsetPairSize = 0x10, InterfaceOffsetPairOffset = 0x08;

    public const int MethodPointer = 0x00, MethodVirtualPointer = 0x08, MethodInvoker = 0x10, MethodName = 0x18, MethodKlass = 0x20,
        MethodReturnType = 0x28, MethodParameters = 0x30, MethodRgctxData = 0x38, MethodGenericMethod = 0x40, MethodToken = 0x48,
        MethodFlags = 0x4C, MethodIflags = 0x4E, MethodSlot = 0x50, MethodParametersCount = 0x52, MethodBitflags = 0x53, MethodInfoSize = 0x58;

    // Il2CppImage { name; nameNoExt; assembly; ... }
    public const int ImageAssembly = 0x10;

    // FieldInfo { name; type; parent; offset; token }
    public const int FieldName = 0x00, FieldType = 0x08, FieldParent = 0x10, FieldOffset = 0x18, FieldToken = 0x1C;
    public const int FieldInfoSize = 0x20;

    public const int DelegateMethodPtr = 0x10, DelegateInvokeImpl = 0x18, DelegateTarget = 0x20, DelegateMethod = 0x28, DelegateMethodCode = 0x40;

    /// <summary>vtable 槽位 slot 的方法指针在 Il2CppClass 中的偏移。</summary>
    public static int VtableMethodPointer(int slot) => ClassVtable + slot * VirtualInvokeDataSize;
}

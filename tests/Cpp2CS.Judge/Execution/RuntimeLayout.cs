namespace Cpp2CS.Judge;

/// <summary>执行对照器使用的 ARM64 Itanium (Unity 2022.3.62f2) 运行时结构字段偏移（与 <see cref="Layout2022_3Itanium"/> 一致）。</summary>
internal static class RuntimeLayout
{
    public const string UnityVersion = "2022.3.62f2";

    public const int ObjectKlass = 0x00, ObjectMonitor = 0x08, ObjectHeaderSize = sizeof(ulong) * TargetDataLayout.ObjectHeaderPointers;
    public const int ArrayBounds = 0x10, ArrayMaxLength = 0x18, ArrayData = 0x20;
    public const int ArrayBoundSize = 0x10, ArrayBoundLength = 0x00, ArrayBoundLowerBound = 0x08;
    public const int StringLength = 0x10, StringChars = 0x14;

    public const int ClassImage = 0x00, ClassByvalArg = 0x20, ClassElementClass = 0x40, ClassCastClass = 0x48, ClassDeclaringType = 0x50,
        ClassParent = 0x58, ClassGenericClass = 0x60, ClassTypeMetadataHandle = 0x68, ClassKlass = 0x78, ClassFields = 0x80, ClassMethods = 0x98,
        ClassNestedTypes = 0xA0, ClassImplementedInterfaces = 0xA8, ClassInterfaceOffsets = 0xB0, ClassStaticFields = 0xB8, ClassRgctxData = 0xC0,
        ClassTypeHierarchy = 0xC8, ClassUnityUserData = 0xD0, ClassInitializationExceptionGCHandle = 0xD8, ClassCctorStarted = 0xDC,
        ClassCctorFinishedOrNoCctor = 0xE0, ClassCctorThread = 0xE8, ClassGenericContainerHandle = 0xF0, ClassInstanceSize = 0xF8,
        ClassStackSlotSize = 0xFC, ClassActualSize = 0x100, ClassElementSize = 0x104, ClassNativeSize = 0x108, ClassStaticFieldsSize = 0x10C,
        ClassThreadStaticFieldsSize = 0x110, ClassThreadStaticFieldsOffset = 0x114, ClassFlags = 0x118, ClassToken = 0x11C, ClassMethodCount = 0x120,
        ClassVtableCount = 0x12A, ClassInterfacesCount = 0x12C, ClassInterfaceOffsetsCount = 0x12E, ClassTypeHierarchyDepth = 0x130,
        ClassGenericRecursionDepth = 0x131, ClassRank = 0x132, ClassMinimumAlignment = 0x133, ClassPackingSize = 0x134,
        ClassBitflags1 = 0x135,
        ClassBitflags2 = 0x136,
        ClassVtable = 0x138;
    public const int VirtualInvokeDataSize = 0x10, VirtualInvokeDataMethod = 0x08;
    public const int InterfaceOffsetPairSize = 0x10, InterfaceOffsetPairOffset = 0x08;

    public const int MethodPointer = 0x00, MethodVirtualPointer = 0x08, MethodInvoker = 0x10, MethodName = 0x18, MethodKlass = 0x20,
        MethodReturnType = 0x28, MethodParameters = 0x30, MethodRgctxData = 0x38, MethodGenericMethod = 0x40, MethodToken = 0x48,
        MethodFlags = 0x4C, MethodIflags = 0x4E, MethodSlot = 0x50, MethodParametersCount = 0x52, MethodBitflags = 0x53, MethodInfoSize = 0x58;

    public const int ImageAssembly = 0x10;

    public const int FieldName = 0x00, FieldType = 0x08, FieldParent = 0x10, FieldOffset = 0x18, FieldToken = 0x1C;
    public const int FieldInfoSize = 0x20;

    public const int DelegateMethodPtr = 0x10, DelegateInvokeImpl = 0x18, DelegateTarget = 0x20, DelegateMethod = 0x28, DelegateMethodCode = 0x40;

    public static int VtableMethodPointer(int slot) => ClassVtable + slot * VirtualInvokeDataSize;
}

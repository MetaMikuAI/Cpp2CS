namespace Cpp2CS.Runtime;

/// <summary>
/// Unity 2021.3 的 Itanium 布局。按 2021.3.58f1.h 核对，仅覆盖 Il2CppClass 的差异。
/// instance_size 后没有 stack_slot_size，minimumAlignment 后另有一字节 naturalAligment。
/// </summary>
internal static class Layout2021_3Itanium
{
    internal static readonly RuntimeStructLayout Instance = Layout2022_3Itanium.Instance with
    {
        VersionSeries = "2021.3",
        ReferenceVersion = "2021.3.58f1",
        ClassStackSlotSize = -1,
        ClassActualSize = 0xFC,
        ClassElementSize = 0x100,
        ClassNativeSize = 0x104,
        ClassStaticFieldsSize = 0x108,
        ClassThreadStaticFieldsSize = 0x10C,
        ClassThreadStaticFieldsOffset = 0x110,
        ClassFlags = 0x114,
        ClassToken = 0x118,
        ClassMethodCount = 0x11C,
        ClassVtableCount = 0x126,
        ClassInterfacesCount = 0x128,
        ClassInterfaceOffsetsCount = 0x12A,
        ClassTypeHierarchyDepth = 0x12C,
        ClassGenericRecursionDepth = 0x12D,
        ClassRank = 0x12E,
        ClassMinimumAlignment = 0x12F,
        ClassPackingSize = 0x131,
        ClassBitflags1 = 0x132,
        ClassBitflags2 = 0x133,
    };
}

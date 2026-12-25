namespace Cpp2CS.Judge;

/// <summary>类位域（从 ClassBitflags1 起按 16 位读）里对照要写的几位。HasCctor 为 0 表示生成代码不看它，不必写。</summary>
internal sealed record ClassFlagBits(int Initialized, int Enum, int HasReferences, int SizeReady, int VtableReady, int HasCctor = 0);

/// <summary>随 Unity 版本变化的偏移，按 Il2CppVersions 的头文件独立核对，不取自恢复一侧的格式表。缺失字段记为 -1。</summary>
internal sealed record VersionOffsets(
    int ClassStackSlotSize, uint ClassActualSize, uint ClassElementSize, uint ClassNativeSize,
    uint ClassStaticFieldsSize, uint ClassThreadStaticFieldsSize, uint ClassThreadStaticFieldsOffset,
    uint ClassFlags, uint ClassToken, uint ClassMethodCount, uint ClassVtableCount, uint ClassInterfacesCount,
    uint ClassInterfaceOffsetsCount, uint ClassTypeHierarchyDepth, uint ClassGenericRecursionDepth,
    uint ClassRank, uint ClassMinimumAlignment, int ClassNaturalAlignment, uint ClassPackingSize,
    uint ClassBitflags1, uint ClassBitflags2)
{
    public uint ClassCctorStarted { get; init; } = 0xDC;
    public uint ClassCctorFinished { get; init; } = 0xE0;
    public ClassFlagBits Bits { get; init; } = new(Initialized: 0x3, Enum: 0x4, HasReferences: 0x20, SizeReady: 0x100, VtableReady: 0x2000);

    /// <summary>MethodInfo 里 invoker_method 之前有没有 virtualMethodPointer；其后的字段随之前移 8 字节。</summary>
    public bool HasVirtualMethodPointer { get; init; } = true;
    private uint MethodShift => HasVirtualMethodPointer ? 0u : 8u;
    public uint MethodName => 0x18 - MethodShift;
    public uint MethodKlass => 0x20 - MethodShift;
    public uint MethodRgctxData => 0x38 - MethodShift;
    public uint MethodToken => 0x48 - MethodShift;
    public uint MethodFlags => 0x4C - MethodShift;
    public uint MethodSlot => 0x50 - MethodShift;
    public uint MethodParametersCount => 0x52 - MethodShift;
    public int MethodInfoSize => (int)(0x58 - MethodShift);

    /// <summary>Il2CppCodeRegistration 的模块个数，数组指针紧随其后；Il2CppCodeGenModule 的提前构造类型表。</summary>
    public uint CodeModuleCount { get; init; } = 120;
    public uint ModuleEagerTypes { get; init; } = 112;
}

internal static class RuntimeLayout
{
    private static readonly VersionOffsets V2022_2 = new(
        ClassStackSlotSize: 0xFC, ClassActualSize: 0x100, ClassElementSize: 0x104, ClassNativeSize: 0x108,
        ClassStaticFieldsSize: 0x10C, ClassThreadStaticFieldsSize: 0x110, ClassThreadStaticFieldsOffset: 0x114,
        ClassFlags: 0x118, ClassToken: 0x11C, ClassMethodCount: 0x120, ClassVtableCount: 0x12A, ClassInterfacesCount: 0x12C,
        ClassInterfaceOffsetsCount: 0x12E, ClassTypeHierarchyDepth: 0x130, ClassGenericRecursionDepth: 0x131,
        ClassRank: 0x132, ClassMinimumAlignment: 0x133, ClassNaturalAlignment: -1, ClassPackingSize: 0x134,
        ClassBitflags1: 0x135, ClassBitflags2: 0x136);

    private static readonly VersionOffsets V2022_1 = new(
        ClassStackSlotSize: -1, ClassActualSize: 0xFC, ClassElementSize: 0x100, ClassNativeSize: 0x104,
        ClassStaticFieldsSize: 0x108, ClassThreadStaticFieldsSize: 0x10C, ClassThreadStaticFieldsOffset: 0x110,
        ClassFlags: 0x114, ClassToken: 0x118, ClassMethodCount: 0x11C, ClassVtableCount: 0x126, ClassInterfacesCount: 0x128,
        ClassInterfaceOffsetsCount: 0x12A, ClassTypeHierarchyDepth: 0x12C, ClassGenericRecursionDepth: 0x12D,
        ClassRank: 0x12E, ClassMinimumAlignment: 0x12F, ClassNaturalAlignment: 0x130, ClassPackingSize: 0x131,
        ClassBitflags1: 0x132, ClassBitflags2: 0x133);

    private static readonly VersionOffsets V2023_1 = V2022_2 with { ClassCctorStarted = 0xE0, ClassCctorFinished = 0xE4 };
    private static readonly VersionOffsets V2021_2 = V2022_1 with { CodeModuleCount = 104 };
    // 2021.1 及以前：初始化检查还看 has_cctor，位域里各位的次序几次调整过。
    private static readonly VersionOffsets V2021_1 = V2021_2 with { HasVirtualMethodPointer = false, ModuleEagerTypes = 120, Bits = new(0x3, 0x4, 0x10, 0x40, 0x800, 0x100) };
    private static readonly VersionOffsets V2021_1_24 = V2021_1 with { Bits = new(0x3, 0x4, 0x10, 0x80, 0x1000, 0x200) };
    private static readonly VersionOffsets V2020_3_20 = V2021_1 with { Bits = new(0x5, 0x8, 0x20, 0x100, 0x2000, 0x400) };
    private static readonly VersionOffsets V2020_2_4 = V2021_1 with { Bits = new(0x5, 0x8, 0x20, 0x80, 0x1000, 0x200) };
    private static readonly VersionOffsets V2020_2 = V2020_2_4 with { CodeModuleCount = 96, ModuleEagerTypes = 104 };

    /// <summary>每组从哪个正式版开始。</summary>
    private static readonly (string From, VersionOffsets Offsets)[] Versions =
    [
        ("2020.2.0", V2020_2), ("2020.2.4", V2020_2_4), ("2020.3.20", V2020_3_20), ("2021.1.0", V2021_1), ("2021.1.24", V2021_1_24),
        ("2021.2.0", V2021_2), ("2022.1.0", V2022_1), ("2022.2.0", V2022_2), ("2023.1.0", V2023_1),
    ];

    /// <summary>按恢复一侧认出的 Unity 版本取偏移；只借用版本，不借用它的布局。</summary>
    public static VersionOffsets Of(ProgramFacts facts) => ForUnity(facts.RuntimeLayout.ReferenceVersion);

    public static VersionOffsets ForUnity(string version)
    {
        static (int, int, int) Key(string text) => text.Split('f')[0].Split('.').Select(int.Parse).ToArray() is [var major, var minor, var patch] ? (major, minor, patch) : throw new FormatException(text);
        return Versions.Last(v => Key(v.From).CompareTo(Key(version)) <= 0).Offsets;
    }

    internal static void CheckOffsets(Assertions check)
    {
        var older = new VersionOffsets(-1, 0xFC, 0x100, 0x104, 0x108, 0x10C, 0x110, 0x114, 0x118, 0x11C,
            0x126, 0x128, 0x12A, 0x12C, 0x12D, 0x12E, 0x12F, 0x130, 0x131, 0x132, 0x133);
        var newer = new VersionOffsets(0xFC, 0x100, 0x104, 0x108, 0x10C, 0x110, 0x114, 0x118, 0x11C, 0x120,
            0x12A, 0x12C, 0x12E, 0x130, 0x131, 0x132, 0x133, -1, 0x134, 0x135, 0x136);
        check.Equal(older with { CodeModuleCount = 104 }, ForUnity("2021.3.40f1"), "Unity 2021.3 类布局");
        check.Equal(older, ForUnity("2022.1.0f1"), "Unity 2022.1 沿用 2021.3 类布局，注册表是新的");
        check.Equal(newer, ForUnity("2022.3.33f1"), "Unity 2022.3 类布局");
        check.Equal(newer with { ClassCctorStarted = 0xE0, ClassCctorFinished = 0xE4 }, ForUnity("6000.3.0f1"), "Unity 6 类布局：类初始化标志后移");
        check.True(ForUnity("2020.3.30f1") is { MethodInfoSize: 0x50, MethodKlass: 0x18, MethodRgctxData: 0x30, Bits.HasCctor: 0x400 }, "Unity 2020.3 的 MethodInfo 与 has_cctor 位");
        check.True(ForUnity("2022.3.33f1") is { MethodInfoSize: 0x58, MethodKlass: 0x20, MethodRgctxData: 0x38, Bits.HasCctor: 0 }, "Unity 2022.3 的 MethodInfo");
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
        ClassTypeHierarchy = 0xC8, ClassUnityUserData = 0xD0, ClassInitializationExceptionGCHandle = 0xD8,
        ClassGenericContainerHandle = 0xF0, ClassInstanceSize = 0xF8,
        ClassVtable = 0x138;
    /// <summary>VirtualInvokeData { methodPtr; method }。</summary>
    public const int VirtualInvokeDataSize = 0x10, VirtualInvokeDataMethod = 0x08;
    /// <summary>Il2CppRuntimeInterfaceOffsetPair { interfaceType; offset }。</summary>
    public const int InterfaceOffsetPairSize = 0x10, InterfaceOffsetPairOffset = 0x08;

    public const int MethodPointer = 0x00, MethodVirtualPointer = 0x08;

    // Il2CppImage { name; nameNoExt; assembly; ... }
    public const int ImageAssembly = 0x10;

    // FieldInfo { name; type; parent; offset; token }
    public const int FieldName = 0x00, FieldType = 0x08, FieldParent = 0x10, FieldOffset = 0x18, FieldToken = 0x1C;
    public const int FieldInfoSize = 0x20;

    public const int DelegateMethodPtr = 0x10, DelegateInvokeImpl = 0x18, DelegateTarget = 0x20, DelegateMethod = 0x28, DelegateMethodCode = 0x40;

    /// <summary>vtable 槽位 slot 的方法指针在 Il2CppClass 中的偏移。</summary>
    public static int VtableMethodPointer(int slot) => ClassVtable + slot * VirtualInvokeDataSize;
}

using System.Reflection;

namespace Cpp2CS.Tests;

/// <summary>运行时布局表的字段值核对：Itanium 表逐字段对应原静态布局常量，MSVC 表关键字段完整。</summary>
internal static class LayoutTableChecks
{
    private static readonly Dictionary<string, int> ItaniumOffsets = new()
    {
        ["ObjectKlass"] = 0x00,
        ["ObjectMonitor"] = 0x08,
        ["ObjectHeaderSize"] = 0x10,
        ["ArrayBounds"] = 0x10,
        ["ArrayMaxLength"] = 0x18,
        ["ArrayData"] = 0x20,
        ["ArrayBoundSize"] = 0x10,
        ["ArrayBoundLength"] = 0x00,
        ["ArrayBoundLowerBound"] = 0x08,
        ["StringLength"] = 0x10,
        ["StringChars"] = 0x14,
        ["ClassImage"] = 0x00,
        ["ClassByvalArg"] = 0x20,
        ["ClassElementClass"] = 0x40,
        ["ClassCastClass"] = 0x48,
        ["ClassDeclaringType"] = 0x50,
        ["ClassParent"] = 0x58,
        ["ClassGenericClass"] = 0x60,
        ["ClassTypeMetadataHandle"] = 0x68,
        ["ClassKlass"] = 0x78,
        ["ClassFields"] = 0x80,
        ["ClassMethods"] = 0x98,
        ["ClassNestedTypes"] = 0xA0,
        ["ClassImplementedInterfaces"] = 0xA8,
        ["ClassInterfaceOffsets"] = 0xB0,
        ["ClassStaticFields"] = 0xB8,
        ["ClassRgctxData"] = 0xC0,
        ["ClassTypeHierarchy"] = 0xC8,
        ["ClassUnityUserData"] = 0xD0,
        ["ClassInitializationExceptionGCHandle"] = 0xD8,
        ["ClassCctorStarted"] = 0xDC,
        ["ClassCctorFinishedOrNoCctor"] = 0xE0,
        ["ClassCctorThread"] = 0xE8,
        ["ClassGenericContainerHandle"] = 0xF0,
        ["ClassInstanceSize"] = 0xF8,
        ["ClassStackSlotSize"] = 0xFC,
        ["ClassActualSize"] = 0x100,
        ["ClassElementSize"] = 0x104,
        ["ClassNativeSize"] = 0x108,
        ["ClassStaticFieldsSize"] = 0x10C,
        ["ClassThreadStaticFieldsSize"] = 0x110,
        ["ClassThreadStaticFieldsOffset"] = 0x114,
        ["ClassFlags"] = 0x118,
        ["ClassToken"] = 0x11C,
        ["ClassMethodCount"] = 0x120,
        ["ClassVtableCount"] = 0x12A,
        ["ClassInterfacesCount"] = 0x12C,
        ["ClassInterfaceOffsetsCount"] = 0x12E,
        ["ClassTypeHierarchyDepth"] = 0x130,
        ["ClassGenericRecursionDepth"] = 0x131,
        ["ClassRank"] = 0x132,
        ["ClassMinimumAlignment"] = 0x133,
        ["ClassPackingSize"] = 0x134,
        ["ClassBitflags1"] = 0x135,
        ["ClassBitflags2"] = 0x136,
        ["ClassVtable"] = 0x138,
        ["VirtualInvokeDataSize"] = 0x10,
        ["VirtualInvokeDataMethod"] = 0x08,
        ["InterfaceOffsetPairSize"] = 0x10,
        ["InterfaceOffsetPairOffset"] = 0x08,
        ["MethodPointer"] = 0x00,
        ["MethodVirtualPointer"] = 0x08,
        ["MethodInvoker"] = 0x10,
        ["MethodName"] = 0x18,
        ["MethodKlass"] = 0x20,
        ["MethodReturnType"] = 0x28,
        ["MethodParameters"] = 0x30,
        ["MethodRgctxData"] = 0x38,
        ["MethodGenericMethod"] = 0x40,
        ["MethodToken"] = 0x48,
        ["MethodFlags"] = 0x4C,
        ["MethodIflags"] = 0x4E,
        ["MethodSlot"] = 0x50,
        ["MethodParametersCount"] = 0x52,
        ["MethodBitflags"] = 0x53,
        ["MethodInfoSize"] = 0x58,
        ["ImageAssembly"] = 0x10,
        ["FieldName"] = 0x00,
        ["FieldType"] = 0x08,
        ["FieldParent"] = 0x10,
        ["FieldOffset"] = 0x18,
        ["FieldToken"] = 0x1C,
        ["FieldInfoSize"] = 0x20,
        ["DelegateMethodPtr"] = 0x10,
        ["DelegateInvokeImpl"] = 0x18,
        ["DelegateTarget"] = 0x20,
        ["DelegateMethod"] = 0x28,
        ["DelegateMethodCode"] = 0x40,
    };

    private static readonly Dictionary<string, int> MsvcOffsets = new()
    {
        ["ObjectKlass"] = 0x00,
        ["ObjectMonitor"] = 0x08,
        ["ObjectHeaderSize"] = 0x10,
        ["ArrayBounds"] = 0x10,
        ["ArrayMaxLength"] = 0x18,
        ["ArrayData"] = 0x20,
        ["ArrayBoundSize"] = 0x10,
        ["ArrayBoundLength"] = 0x00,
        ["ArrayBoundLowerBound"] = 0x08,
        ["StringLength"] = 0x10,
        ["StringChars"] = 0x14,
        ["ClassImage"] = 0x00,
        ["ClassByvalArg"] = 0x20,
        ["ClassElementClass"] = 0x40,
        ["ClassCastClass"] = 0x48,
        ["ClassDeclaringType"] = 0x50,
        ["ClassParent"] = 0x58,
        ["ClassGenericClass"] = 0x60,
        ["ClassTypeMetadataHandle"] = 0x68,
        ["ClassKlass"] = 0x78,
        ["ClassFields"] = 0x80,
        ["ClassMethods"] = 0x98,
        ["ClassNestedTypes"] = 0xA0,
        ["ClassImplementedInterfaces"] = 0xA8,
        ["ClassInterfaceOffsets"] = 0xB0,
        ["ClassStaticFields"] = 0xB8,
        ["ClassRgctxData"] = 0xC0,
        ["ClassTypeHierarchy"] = 0xC8,
        ["ClassUnityUserData"] = 0xD0,
        ["ClassInitializationExceptionGCHandle"] = 0xD8,
        ["ClassCctorStarted"] = 0xDC,
        ["ClassCctorFinishedOrNoCctor"] = 0xE0,
        ["ClassCctorThread"] = 0xE8,
        ["ClassGenericContainerHandle"] = 0xF0,
        ["ClassInstanceSize"] = 0xF8,
        ["ClassStackSlotSize"] = 0xFC,
        ["ClassActualSize"] = 0x100,
        ["ClassElementSize"] = 0x104,
        ["ClassNativeSize"] = 0x108,
        ["ClassStaticFieldsSize"] = 0x10C,
        ["ClassThreadStaticFieldsSize"] = 0x110,
        ["ClassThreadStaticFieldsOffset"] = 0x114,
        ["ClassFlags"] = 0x118,
        ["ClassToken"] = 0x11C,
        ["ClassMethodCount"] = 0x120,
        ["ClassVtableCount"] = 0x12A,
        ["ClassInterfacesCount"] = 0x12C,
        ["ClassInterfaceOffsetsCount"] = 0x12E,
        ["ClassTypeHierarchyDepth"] = 0x130,
        ["ClassGenericRecursionDepth"] = 0x131,
        ["ClassRank"] = 0x132,
        ["ClassMinimumAlignment"] = 0x133,
        ["ClassPackingSize"] = 0x134,
        ["ClassBitflags1"] = 0x135,
        ["ClassBitflags2"] = 0x136,
        ["ClassVtable"] = 0x138,
        ["VirtualInvokeDataSize"] = 0x10,
        ["VirtualInvokeDataMethod"] = 0x08,
        ["InterfaceOffsetPairSize"] = 0x10,
        ["InterfaceOffsetPairOffset"] = 0x08,
        ["MethodPointer"] = 0x00,
        ["MethodVirtualPointer"] = 0x08,
        ["MethodInvoker"] = 0x10,
        ["MethodName"] = 0x18,
        ["MethodKlass"] = 0x20,
        ["MethodReturnType"] = 0x28,
        ["MethodParameters"] = 0x30,
        ["MethodRgctxData"] = 0x38,
        ["MethodGenericMethod"] = 0x40,
        ["MethodToken"] = 0x48,
        ["MethodFlags"] = 0x4C,
        ["MethodIflags"] = 0x4E,
        ["MethodSlot"] = 0x50,
        ["MethodParametersCount"] = 0x52,
        ["MethodBitflags"] = 0x53,
        ["MethodInfoSize"] = 0x58,
        ["ImageAssembly"] = 0x10,
        ["FieldName"] = 0x00,
        ["FieldType"] = 0x08,
        ["FieldParent"] = 0x10,
        ["FieldOffset"] = 0x18,
        ["FieldToken"] = 0x1C,
        ["FieldInfoSize"] = 0x20,
        ["DelegateMethodPtr"] = 0x10,
        ["DelegateInvokeImpl"] = 0x18,
        ["DelegateTarget"] = 0x20,
        ["DelegateMethod"] = 0x28,
        ["DelegateMethodCode"] = 0x40,
    };

    public static int Run()
    {
        var check = new Assertions();
        var itanium = RuntimeLayoutTable.Get("2022.3", TargetAbi.Itanium);
        check.Equal("2022.3", itanium.VersionSeries, "Itanium 版本系列");
        check.Equal("2022.3.62f2", itanium.ReferenceVersion, "Itanium 参考版本");
        check.Equal(TargetAbi.Itanium, itanium.TargetAbi, "Itanium 目标 ABI");
        var itaniumActual = Offsets(itanium);
        foreach (var (name, expected) in ItaniumOffsets)
            check.Equal(expected, itaniumActual.GetValueOrDefault(name, -1), $"Itanium {name}");
        check.Equal(ItaniumOffsets.Count, itaniumActual.Count, "Itanium 字段数量");
        check.Equal(0x168, itanium.VtableMethodPointer(3), "Itanium VtableMethodPointer(3)");
        check.Equal(0x170, itanium.VtableMethodInfo(3), "Itanium VtableMethodInfo(3)");
        check.True(ReferenceEquals(itanium, RuntimeLayoutTable.Get(TargetAbi.Itanium)), "Itanium 便捷重载返回同一布局");
        check.True(RuntimeLayoutTable.TryGet("2022.3", TargetAbi.Itanium) is not null, "TryGet 命中 Itanium");
        check.True(RuntimeLayoutTable.TryGet("未登记", TargetAbi.Itanium) is null, "TryGet 未登记返回 null");

        var msvc = RuntimeLayoutTable.Get("2022.3", TargetAbi.Msvc);
        check.Equal("2022.3", msvc.VersionSeries, "MSVC 版本系列");
        check.Equal("2022.3.62f2", msvc.ReferenceVersion, "MSVC 参考版本");
        check.Equal(TargetAbi.Msvc, msvc.TargetAbi, "MSVC 目标 ABI");
        check.True(ReferenceEquals(msvc, RuntimeLayoutTable.Get(TargetAbi.Msvc)), "MSVC 便捷重载返回同一布局");
        var msvcActual = Offsets(msvc);
        check.True(msvcActual.Keys.Order().SequenceEqual(ItaniumOffsets.Keys.Order()), "MSVC 字段集合与 Itanium 相同");
        foreach (var (name, expected) in MsvcOffsets)
            check.Equal(expected, msvcActual.GetValueOrDefault(name, -1), $"MSVC {name}");
        check.Equal(MsvcOffsets.Count, msvcActual.Count, "MSVC 字段数量");
        check.Equal(0x168, msvc.VtableMethodPointer(3), "MSVC VtableMethodPointer(3)");
        check.Equal(0x170, msvc.VtableMethodInfo(3), "MSVC VtableMethodInfo(3)");
        CheckVersions(check, TargetAbi.Itanium, ItaniumOffsets);
        CheckVersions(check, TargetAbi.Msvc, MsvcOffsets);
        return check.Finish("运行时布局表");
    }

    private static void CheckVersions(Assertions check, TargetAbi abi, Dictionary<string, int> current)
    {
        var offsets = new Dictionary<string, int>(current)
        {
            ["ClassStackSlotSize"] = -1,
            ["ClassActualSize"] = 0xFC,
            ["ClassElementSize"] = 0x100,
            ["ClassNativeSize"] = 0x104,
            ["ClassStaticFieldsSize"] = 0x108,
            ["ClassThreadStaticFieldsSize"] = 0x10C,
            ["ClassThreadStaticFieldsOffset"] = 0x110,
            ["ClassFlags"] = 0x114,
            ["ClassToken"] = 0x118,
            ["ClassMethodCount"] = 0x11C,
            ["ClassVtableCount"] = 0x126,
            ["ClassInterfacesCount"] = 0x128,
            ["ClassInterfaceOffsetsCount"] = 0x12A,
            ["ClassTypeHierarchyDepth"] = 0x12C,
            ["ClassGenericRecursionDepth"] = 0x12D,
            ["ClassRank"] = 0x12E,
            ["ClassMinimumAlignment"] = 0x12F,
            ["ClassPackingSize"] = 0x131,
            ["ClassBitflags1"] = 0x132,
            ["ClassBitflags2"] = 0x133,
        };
        var layout = RuntimeLayoutTable.Get("2021.3", abi);
        check.Equal("2021.3", layout.VersionSeries, $"{abi} 版本系列");
        check.Equal("2021.3.58f1", layout.ReferenceVersion, $"{abi} 参考版本");
        check.Equal(abi, layout.TargetAbi, $"{abi} 目标 ABI");
        var actual = Offsets(layout);
        check.Equal(offsets.Count, actual.Count, $"{abi} 2021.3 字段数量");
        foreach (var (name, expected) in offsets)
            check.Equal(expected, actual[name], $"{abi} 2021.3 {name}");
        check.True(RuntimeFieldLookup.TryFieldAt(layout, RuntimeStructKind.Class, -1, 8) is null,
            $"{abi} 缺失的栈槽大小不匹配负偏移");
        check.True(RuntimeFieldLookup.TryFieldAt(layout, RuntimeStructKind.Class, 0xFC, 8)?.Field == RuntimeFieldKind.ClassActualSize,
            $"{abi} 2021.3 的实例大小之后为实际大小");
        foreach (var (version, series) in new[] { (29.0, "2021.3"), (29.1, "2022.3"), (31.0, "2022.3") })
        {
            check.Equal(series, RuntimeLayoutTable.VersionSeriesFor(version), $"版本 {version} 布局系列");
            check.True(ReferenceEquals(RuntimeLayoutTable.Get(series, abi), RuntimeLayoutTable.ForVersion(abi, version)),
                $"{abi} 版本 {version} 选择对应布局");
        }
    }

    private static Dictionary<string, int> Offsets(RuntimeStructLayout layout)
    {
        var result = new Dictionary<string, int>();
        foreach (var property in typeof(RuntimeStructLayout).GetProperties(BindingFlags.Public | BindingFlags.Instance))
            if (property.PropertyType == typeof(int))
                result[property.Name] = (int)property.GetValue(layout)!;
        return result;
    }
}

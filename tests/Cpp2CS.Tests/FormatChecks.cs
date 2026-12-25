using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Input;

namespace Cpp2CS.Tests;

/// <summary>格式表：各版本归到哪一种格式、按代码证据选布局，以及按格式读取元数据表。</summary>
internal static class FormatChecks
{
    public static void Run(Assertions check)
    {
        Table(check);
        Selection(check);
        Metadata(check);
    }

    private static void Table(Assertions check)
    {
        foreach (var property in typeof(RuntimeStructLayout).GetProperties(BindingFlags.Public | BindingFlags.Instance).Where(p => p.PropertyType == typeof(int)))
            check.True(Il2CppFormats.All.Any(f => f.Has(property.Name)), $"格式表里有 {property.Name}");
        foreach (var group in Il2CppFormats.All.GroupBy(f => f.MetadataVersion))
            check.Equal(1, group.Select(f => string.Join("\n", f.Fields("").Where(c => c.Name.Contains('.') && !c.Name.StartsWith("msvc.", StringComparison.Ordinal)))).Distinct().Count(),
                $"文件头版本 {group.Key} 的各种格式元数据部分相同");

        static Il2CppFormat? Of(string version) => Il2CppFormats.ForUnity(UnityVersion.Parse(version));
        foreach (var (version, metadata) in new[] { ("2020.2.0f1", 27), ("2021.1.29f1", 27), ("2021.3.39f1", 29), ("2021.3.45f2", 31), ("2022.1.12f1", 29), ("2022.3.62f2", 31), ("6000.0.59f2", 31), ("6000.4.5f1", 39) })
            check.Equal(metadata, Of(version)?.MetadataVersion ?? 0, $"{version} 的文件头版本");
        check.True(Of("2019.4.40f1") is null && Of("6000.5.0f1") is null, "范围以外的版本没有格式");
        check.True(ReferenceEquals(Of("2022.3.33f1"), Of("2022.3.62f2")) && !ReferenceEquals(Of("2022.3.32f1"), Of("2022.3.33f1")), "同一次版本内按补丁号分段");
        var unity6 = RuntimeLayoutTable.Get("6000.0.59f2", TargetAbi.Itanium);
        check.Equal((0xE4, 0x130), (unity6.ClassCctorFinishedOrNoCctor, unity6.ClassTypeHierarchyDepth), "Unity 6 的类初始化标志后移 4 字节");
        var early = RuntimeLayoutTable.Get("2022.1", TargetAbi.Msvc);
        check.Equal((0xE0, 0x12C, -1), (early.ClassCctorFinishedOrNoCctor, early.ClassTypeHierarchyDepth, early.ClassStackSlotSize), "2022.1 的类结构与 2021.3 相同");
        var older = RuntimeLayoutTable.Get("2020.3.30f1", TargetAbi.Itanium);
        check.Equal((-1, 0x18, 0x50), (older.MethodVirtualPointer, older.MethodKlass, older.MethodInfoSize), "2020.3 的 MethodInfo 没有虚调用指针");
        check.True(UnityVersion.Parse("6000.0.9f1") < UnityVersion.Parse("6000.0.10f1") && UnityVersion.Parse("2022.3.62") == UnityVersion.Parse("2022.3.62f1"), "版本号按数值比较");
        check.True(!UnityVersion.TryParse("2022.3", out _) && !UnityVersion.TryParse("6000.3.0a5", out _) && !UnityVersion.TryParse("", out _), "不是正式版的写法不接受");
    }

    private static void Selection(Assertions check)
    {
        static ClassLayoutEvidence Evidence(int finished, int depth) => new(new Dictionary<(long, int), int> { [(finished, 4)] = 10, [(depth, 1)] = 10, [(0xB8, 8)] = 10 });
        var formats = Il2CppFormats.ForMetadata(29).Where(f => f.Has("CodeUnresolvedInstance")).ToArray();
        string? Chosen(ClassLayoutEvidence evidence, IReadOnlyList<Il2CppFormat> from, string? stated = null)
        {
            try { return FactsBuilder.SelectLayout(new FactChecks(), evidence, from, TargetAbi.Itanium, stated is null ? null : UnityVersion.Parse(stated)).ReferenceVersion; }
            catch (NotSupportedException refusal) { return "! " + refusal.Message; }
        }
        check.Equal("2022.1.0f1", Chosen(Evidence(0xE0, 0x12C), formats), "注册表是新的、类结构是旧的");
        check.Equal("2022.2.0f1", Chosen(Evidence(0xE0, 0x130), formats), "类结构加了栈槽大小");
        check.Equal("2023.1.0f1", Chosen(Evidence(0xE4, 0x130), formats), "类初始化标志后移");
        check.True(Chosen(Evidence(0xE8, 0x130), formats) is { } refused && refused.StartsWith("! 尚未支持", StringComparison.Ordinal) && refused.Contains("+0xe8（10 处）"), "没有相符的布局时停止并指出不同之处");
        check.True(Chosen(Evidence(0xE0, 0x12C), formats, "2023.1.0f1")!.StartsWith("! 尚未支持", StringComparison.Ordinal), "指明的版本也要与代码相符");
        check.True(Chosen(Evidence(0xE0, 0x130), formats, "6000.4.5f1")!.Contains("不是 Unity 6000.4.5f1 的"), "指明的版本与元数据不符");
        // 格式表里元数据版本相同的任意两组，要么由这些证据分得开，要么布局本来就相同，不需要另外指明版本。
        foreach (var abi in new[] { TargetAbi.Itanium, TargetAbi.Msvc })
            foreach (var format in Il2CppFormats.All)
            {
                var layout = format.Layout(abi);
                var own = new ClassLayoutEvidence(new Dictionary<(long, int), int>
                {
                    [(layout.ClassCctorFinishedOrNoCctor, 4)] = 10, [(layout.ClassStaticFields, 8)] = 10, [(layout.ClassTypeHierarchyDepth, 1)] = 10, [(layout.ClassHasCctor, 1)] = 5,
                }) { Bits = new Dictionary<(long, int), int> { [(layout.ClassHasCctor, layout.ClassHasCctorMask)] = 10 } };
                var fitting = Il2CppFormats.ForMetadata(format.MetadataVersion).Where(f => own.Conflicts(f.Layout(abi)).Count == 0).ToArray();
                check.True(fitting.Contains(format) && fitting.All(f => f.SameLayout(format, abi)), $"{format}（{abi}）的证据只与布局相同的格式相符：{string.Join("；", fitting.AsEnumerable())}");
            }
    }

    /// <summary>元数据版本 39 的一个最小文件：每段给出偏移、字节数、项数，类型索引的宽度由二进制里的类型数决定。</summary>
    private static void Metadata(Assertions check)
    {
        var format = Il2CppFormats.ForMetadata(39)[0];
        var names = format.Fields("Header.").Where(f => f.Name is not ("style" or "version")).OrderBy(f => int.Parse(f.Cell)).Select(f => f.Name).ToArray();
        var body = new List<byte>();
        var sections = names.ToDictionary(n => n, _ => (Offset: 0, Size: 0, Count: 0));
        void Section(string name, int count, params byte[] bytes)
        {
            sections[name] = (8 + names.Length * 12 + body.Count, bytes.Length, count);
            body.AddRange(bytes);
        }
        Section("strings", 0, [.. "abc\0"u8]);
        // 两个字段：名字、一字节的类型索引、令牌。
        Section("fields", 2, 1, 0, 0, 0, 0xFF, 7, 0, 0, 4, 0, 0, 0, 0, 0xFE, 8, 0, 0, 4);
        Section("interfaces", 3, 0, 0xFF, 5);
        Section("nestedTypes", 1, 9, 0, 0, 0);
        byte[] File(int fields = 2)
        {
            var bytes = new byte[8 + names.Length * 12 + body.Count];
            BinaryPrimitives.WriteUInt32LittleEndian(bytes, 0xFAB11BAF);
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(4), 39);
            for (var i = 0; i < names.Length; i++)
            {
                var (offset, size, count) = sections[names[i]];
                foreach (var (k, value) in new[] { offset, size, names[i] == "fields" ? fields : count }.Index()) BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(8 + i * 12 + k * 4), value);
            }
            body.CopyTo(bytes, 8 + names.Length * 12);
            return bytes;
        }
        var path = Path.Combine(Path.GetTempPath(), "cpp2cs-format-" + Guid.NewGuid().ToString("N"));
        MetadataFile Open(byte[] bytes) { System.IO.File.WriteAllBytes(path, bytes); try { return MetadataFile.Open(path); } finally { System.IO.File.Delete(path); } }
        bool Refused(Func<object> action) { try { action(); return false; } catch (InvalidDataException) { return true; } }

        var metadata = Open(File());
        metadata.SetTypeCount(200);
        var rows = metadata.Table("fields", "Field");
        check.Equal((2, -1, 0x04000007u), (rows.Count, rows[0]["typeIndex"], rows[0].U32("token")), "一字节索引全为 1 表示没有，后面的列随之前移");
        check.Equal((0xFE, "abc"), (rows[1]["typeIndex"], metadata.String(rows[1]["nameIndex"])), "一字节索引按无符号读");
        check.Equal("bc", metadata.String(rows[0]["nameIndex"]), "字符串从索引处读到结尾");
        check.True(metadata.Indices("interfaces", "Interface").SequenceEqual([0, -1, 5]) && metadata.Indices("nestedTypes", "NestedType").SequenceEqual([9]), "接口表按类型索引缩短，嵌套类型表不缩短");
        metadata.SetTypeCount(300);
        check.True(Refused(() => metadata.Table("fields", "Field")), "列宽与段的大小对不上时停止");
        check.True(Refused(() => { var other = Open(File(3)); other.SetTypeCount(200); return other.Table("fields", "Field"); }), "项数与段的大小对不上时停止");
        sections["events"] = (1 << 20, 4, 1);
        check.True(Refused(() => Open(File())), "段越过文件末尾时停止");

        var value = new ValueReader([0x03, 0x80 | 0x01, 0x00, 0xFF], compressed: true);
        check.Equal((-2, 128, int.MinValue), (value.CompressedInt32(), value.CompressedInt32(), value.CompressedInt32()), "压缩整数：最低位是符号，两字节的高位在前");
        var plain = new ValueReader([2, 0, 0, 0, 0x68, 0x69], compressed: false);
        check.True(plain.TryScalar(ElementKind.String, out var text) && text is "hi", "较早的版本字符串长度不压缩");
        check.True(!plain.TryScalar(ElementKind.ValueType, out _), "不是简单值的种类不读");
    }
}

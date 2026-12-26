using Cpp2CS.Pipeline;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>几个平台并列比较的口径：原因代号、三种占比、一致性、内容差别与换名，以及从产物目录和原版程序集读入。</summary>
internal static class PlatformReportChecks
{
    public static void Run(Assertions check)
    {
        Codes(check);
        MainCause(check);
        Shares(check);
        Gaps(check);
        Shapes(check);
        Renames(check);
        Reading(check);
    }

    private static void Codes(Assertions check)
    {
        foreach (var (reason, code) in new[]
        {
            ("内存 写入位置 &frame-70", "M-FRW"),
            ("内存 读取位置 Add(&frame-70, φ3)", "M-FRR"),
            ("内存 写入位置 &frame+10", "M-HOME"),
            ("内存 读取位置 Add(Add(ret@1000, φ4), 0x20:64)", "M-RET"),
            ("内存 读取位置 Add(Class<T>, 0x130:64)", "M-CLS"),
            ("内存 读取位置 Add([arg0]:64@1000, 0x40:64)", "M-IND"),
            ("内存 读取位置 Add(this, 0x28:64)", "M-THIS"),
            ("内存 写入位置 Add(φ91, 0x20:64)", "M-PHI"),
            ("内存 读取位置 0x89f853:64", "M-GLB"),
            ("内存 读取位置 Mul(φ1, 0x4:64)", "M-PTR"),
            ("内存 位置 StringChar 尚未接入", "M-CHR"),
            ("内存 位置 字段 A.b 对调用方不可访问", "M-ACC"),
            ("内存 指针来源", "M-OTH"),
            ("值 &frame-e0", "V-OTH"),
            ("值 拼接段 [φ1]:64@1000 作为 int", "V-CAT"),
            ("调用 目标或签名未知", "C-UNK"),
            ("调用 ref 实参的位置 arg0[0:64]", "C-REF"),
            ("构造 对象在构造函数调用前被使用", "K-USE"),
            ("构造函数没有调用本类或直接基类构造函数", "E-CTR"),
            ("运行时 P/Invoke 桩的描述符不能识别", "R-PIN"),
            ("运行时 Import", "R-RTM"),
            ("异常 区域交叉", "X-LFT"),
            ("从未见过的原因", "Z-OTH"),
        })
        {
            check.Equal(code, RecoveryReasons.Code(reason), $"原因代号 {reason}");
            check.True(RecoveryReasons.Names.ContainsKey(code), $"代号有说明 {code}");
        }
    }

    private static void MainCause(Assertions check)
    {
        var illegal = RecoveryReasons.Of(true, [], null, "ILVerify IL_0001 StackUnexpected Found=int；IL_00ff MethodAccess");
        check.Equal("I-ACC", illegal.Main, "几类 ILVerify 错误按固定次序取主因，不按出现次序");
        check.True(illegal.All.SetEquals(["I-ACC", "I-STK"]), "其余类别保留在全部代号里");
        check.Equal("I-OTH", RecoveryReasons.Of(true, [], null, "校验器异常").Main, "没有类别的不合法");
        string? Listed(string kinds) => RecoveryReasons.Listed(RecoveryReasons.Of(true, [], null, $"ILVerify {kinds}").All);
        check.Equal("I-ADR", RecoveryReasons.Of(true, [], null, "ILVerify IL_0006 InitOnly ldsflda").Main, "取只读静态字段的地址另有代号");
        check.Equal("I-INIT", RecoveryReasons.Of(true, [], null, "ILVerify IL_0006 InitOnly；IL_0010 InitOnly ldsflda").Main, "写只读字段照旧");
        check.Equal("取只读静态字段的地址", Listed("IL_0006 InitOnly ldsflda；IL_0010 UnmanagedPointer"), "原版也过不了的两类单列");
        check.Equal("指针类", Listed("IL_0006 UnmanagedPointer；IL_0010 ReturnPtrToStack"), "指针类单列");
        check.True(Listed("IL_0006 InitOnly") is null && Listed("IL_0006 InitOnly ldsflda；IL_0010 FieldAccess") is null, "反例：写只读字段、另有别的毛病的不单列");
        check.Equal("V-CAT", RecoveryReasons.Of(false, ["值 拼接段 x 作为 int", "内存 写入位置 &frame-10"], null, "内存 写入位置 &frame-10").Main, "有洞时取第一个独立洞");
        check.Equal("E-PTR", RecoveryReasons.Of(false, [], "指针偏移 类型或位宽不符", null).Main, "没有洞时取写出失败的原因");
        check.Equal("E-OTH", RecoveryReasons.Of(false, [], "从未见过的原因", null).Main, "认不出的写出失败不算未归类");
        check.Equal("M-FRW", RecoveryReasons.Of(false, [], null, "内存 写入位置 &frame-10").Main, "都没有时取级别原因");
    }

    private static PlatformMethod Method(string id, long bytes, string grade, OriginalStatus original = OriginalStatus.Passes, string code = "V-OTH") =>
        new(id, "0x1", id, bytes, grade, grade is "hole" or "illegal" ? code : null, "", original);

    private static PlatformRun Platform(string name, params PlatformMethod[] methods) => new(name, methods.ToDictionary(m => m.Identity));

    private static void Shares(Assertions check)
    {
        var share = PlatformShare.Of(Platform("a",
            Method("verified", 100, "verified"), Method("mismatch", 100, "mismatch"), Method("written", 100, "unverified", OriginalStatus.Fails),
            Method("hole", 200, "hole", OriginalStatus.Fails), Method("illegal", 100, "illegal"), Method("unknown", 200, "hole", OriginalStatus.Unknown),
            Method("declared", 200, "declaration", OriginalStatus.Unknown)));
        check.Equal(30.0, share.Current, "现行口径：声明留在分母里，与原生不一致的算写出");
        check.Equal(37.5, share.WithoutDeclarations, "声明从分母去掉");
        check.Equal(40.0, share.WithoutOriginalFailures, "原版过不了的从分子和分母一起去掉，不知道原版的留在分母里");
        check.Equal(new Amount(300, 2), share.OriginalFails, "原版过不了的合计");
        check.Equal(new Amount(200, 1), share.Unmatched, "声明不计入不知道原版的方法");
    }

    private static void Gaps(Assertions check)
    {
        var first = Platform("a", Method("both", 100, "unverified"), Method("onlyA", 100, "verified"), Method("onlyB", 60, "hole", code: "M-PHI"),
            Method("none", 40, "hole"), Method("declaredB", 500, "hole"), Method("absentC", 70, "illegal", code: "I-ACC"));
        var second = Platform("b", Method("both", 90, "unverified"), Method("onlyA", 110, "illegal", OriginalStatus.Fails, "I-ACC"), Method("onlyB", 50, "unverified"),
            Method("none", 50, "illegal"), Method("declaredB", 10, "declaration"), Method("absentC", 80, "unverified"));
        var third = Platform("c", Method("both", 80, "unverified"), Method("onlyA", 20, "hole"), Method("onlyB", 30, "hole"), Method("none", 40, "hole"), Method("declaredB", 9, "hole"));
        var result = PlatformComparison.Of([first, second, third]);
        check.Equal(4, result.SharedMethods, "只比每个平台都有、都不是声明的方法");
        var (a, b) = (result.Gaps[0], result.Gaps[1]);
        check.Equal(new Amount(300, 4), a.Total, "字节按各平台自己的算");
        check.Equal(new Amount(200, 2), a.Written, "自己写得出的");
        check.Equal(new Amount(260, 3), a.Anywhere, "至少一个平台写得出的");
        check.Equal(new Amount(60, 1), a.Behind, "差的部分不含谁都写不出的");
        check.Equal(new Amount(60, 1), a.ByCode["M-PHI"], "差的部分按主因归类");
        check.Equal(new Amount(110, 1), b.Behind, "另一个平台落后的方法");
        check.Equal(new Amount(0, 0), b.BehindOriginalPasses, "原版过不了的单独分开");
        check.True(result.Behind["a"].Select(m => (m.Method.Identity, m.Shared)).SequenceEqual([("absentC", false), ("onlyB", true)]),
            "落后清单包括只有一部分平台有的方法，按字节排");
        check.True(result.Behind["a"][1].WrittenOn.SequenceEqual(["b"]), "记下哪个平台写得出");
        foreach (var gap in result.Gaps)
            check.Equal(gap.Behind.Bytes, gap.ByCode.Values.Sum(x => x.Bytes), $"{gap.Name} 各类之和等于差的字节");
    }

    private static MethodShape Shape(string[] calls, string[]? constants = null) =>
        new([.. calls.Select(c => new CallTarget(c, $"Lib.dll|{c}", c[(c.IndexOf('(') < 0 ? 0 : c.IndexOf('('))..]))], [], constants ?? [], []);

    private static void Shapes(Assertions check)
    {
        var both = Shape(["A()", "B()"], ["1"]);
        check.Equal(ShapeDifference.Same, both.Compare(Shape(["A()", "B()"], ["1"]), ShapeAspect.Calls), "调用相同");
        check.Equal(ShapeDifference.Order, both.Compare(Shape(["B()", "A()"]), ShapeAspect.Calls), "只是次序不同");
        check.Equal(ShapeDifference.Content, both.Compare(Shape(["A()", "B()", "B()"]), ShapeAspect.Calls), "多调用一次也是内容不同");
        check.Equal(ShapeDifference.Content, both.Compare(Shape(["A()", "B()"], ["2"]), ShapeAspect.Constants), "常量不同");
        check.True(MethodShape.Except(["A()", "A()", "B()"], ["A()"]).SequenceEqual(["A()", "B()"]), "多出来的按次数算");

        PlatformRun On(string name, string grade, MethodShape? shape, OriginalStatus original = OriginalStatus.Passes) =>
            Platform(name, Method("m", 100, grade, original) with { Shape = shape });
        SharedMethod Shared(params PlatformRun[] runs) => PlatformComparison.Of(runs).Shared.Single();
        check.True(Shared(On("a", "verified", both), On("b", "unverified", both)).SameVerdict, "都写出就算结论一致，与对照结论无关");
        check.True(Shared(On("a", "hole", null), On("b", "illegal", null)).SameVerdict, "都没写出也算一致");
        check.True(!Shared(On("a", "verified", both), On("b", "hole", null)).SameVerdict, "一个写出一个没写出是不一致");
        check.True(Shared(On("a", "verified", both, OriginalStatus.Fails), On("b", "verified", both)).OriginalFails, "任一平台的原版过不了就单独分开");
        check.Equal(ShapeDifference.Content, Shared(On("a", "verified", both), On("b", "verified", both), On("c", "verified", Shape(["A()", "C()"]))).Compare(ShapeAspect.Calls),
            "取任意两个平台之间最大的差别，第三个平台不同也看得出来");
    }

    private static void Renames(Assertions check)
    {
        static CallTarget Target(string name, string definition, string signature, string arguments = "|", string? shared = null) =>
            new(name, $"Lib.dll|{definition}", signature, arguments, shared ?? arguments);
        static MethodShape Calls(params CallTarget[] targets) => new(targets, [], [], []);
        PlatformMethod Body(MethodShape shape, MethodShape? original) => Method("Lib.dll|Caller()", 10, "unverified") with { Shape = shape, OriginalShape = original };
        var folded = new Dictionary<(string, string), string>
        {
            [("Lib.dll|X(int)", "|")] = "0x10", [("Lib.dll|Y(int)", "|")] = "0x10", [("Lib.dll|Far(int)", "|")] = "0x18",
            [("Lib.dll|List::Add(T)", "System.Int32|")] = "0x20", [("Lib.dll|List::Add(T)", "System.Object|")] = "0x28", [("Lib.dll|Z(T)", "|")] = "0x28",
        };
        IReadOnlyList<RenamedCall> Renamed(MethodShape recovered, MethodShape original, bool known = true) =>
            OriginalDifference.Of(Platform("p", Body(recovered, original)) with { FoldedEntries = known ? folded : null }).Single().Renamed;
        var (x, y, far) = (Target("X", "X(int)", "int"), Target("Y", "Y(int)", "int"), Target("Far", "Far(int)", "int"));
        check.True(Renamed(Calls(y), Calls(x)).SequenceEqual([new("X", "Y", RenameKind.SameEntry)]), "同一个地址上形状相同的另一个方法");
        check.True(Renamed(Calls(far), Calls(x)).SequenceEqual([new("X", "Far", RenameKind.Other)]), "地址不同的不标同一地址");
        check.True(Renamed(Calls(y), Calls(x), known: false).SequenceEqual([new("X", "Y", RenameKind.Other)]), "没有同址清单时不猜");
        // 只差类型实参的调用共用一段机器码，地址当然相同，但不是写成了另一个方法。
        var (a, b) = (Target("Get<A>", "Get`1", "T", "|A", "|System.Object"), Target("Get<B>", "Get`1", "T", "|B", "|System.Object"));
        check.True(Renamed(Calls(b), Calls(a)).SequenceEqual([new("Get<A>", "Get<B>", RenameKind.TypeArguments)]), "同一个定义只差类型实参，单独分开");
        // 按具体实例合并：List<int>.Add 与 List<string>.Add 在不同的地址，后者走引用类型共享的那一份。
        var (ints, strings, z) = (Target("List<int>.Add", "List::Add(T)", "T", "System.Int32|"), Target("List<string>.Add", "List::Add(T)", "T", "System.String|", "System.Object|"), Target("Z", "Z(T)", "T"));
        check.True(Renamed(Calls(z), Calls(strings)).SequenceEqual([new("List<string>.Add", "Z", RenameKind.SameEntry)]), "没有登记的实例按共享代码查地址");
        check.True(Renamed(Calls(z), Calls(ints)).SequenceEqual([new("List<int>.Add", "Z", RenameKind.Other)]), "另一个实例在别的地址，不能用定义代表");
        // 先配有把握的：Far 与 X 形状相同，不能抢走与 X 同址的 Y。
        var other = Target("Other", "Other(int)", "int");
        check.True(Renamed(Calls(far, y), Calls(x, other)).ToHashSet().SetEquals([new("X", "Y", RenameKind.SameEntry), new("Other", "Far", RenameKind.Other)]), "同址的先配，与出现的次序无关");
        check.Equal(0, Renamed(Calls(Target("S", "S(string)", "string")), Calls(x)).Count, "形状不同的不算换名");
        check.Equal(0, Renamed(Calls(x), Calls(x, y)).Count, "只是少了一次调用不算换名");
        check.Equal(1, Renamed(Calls(y, y), Calls(x)).Count, "原版少掉的一次调用只配一次");
        var inlined = OriginalDifference.Of(Platform("p", Body(Shape(["B()"]), Shape(["A(int)", "B()"])))).Single();
        check.True(inlined.Missing(ShapeAspect.Calls).SequenceEqual(["A(int)"]) && inlined.Extra(ShapeAspect.Calls).Count == 0, "少掉与多出的调用分开列");
        check.Equal(0, OriginalDifference.Of(Platform("p", Method("h", 1, "hole"), Method("n", 1, "verified") with { Shape = Shape([]) })).Count, "没写出的和原版里找不到的不比");
    }

    private static void Reading(Assertions check)
    {
        var root = Directory.CreateTempSubdirectory("cpp2cs-platforms-").FullName;
        try
        {
            // 两边声明次序相反，令牌因此不同；只有签名能把它们对上。
            var product = Path.Combine(root, "product");
            var original = Path.Combine(root, "original");
            var tokens = Library(Path.Combine(product, "assemblies"), ["Plain", "Generic", "Pointer"]);
            Library(original, ["Pointer", "Generic", "Plain"]);
            CoreLibrary(original);
            File.WriteAllText(Path.Combine(product, "run.json"), """{"status":"complete"}""");
            var rows = new[] { ("Plain", "unverified", ""), ("Generic", "hole", "值 未定义"), ("Pointer", "hole", "内存 写入位置 &frame-10") };
            File.WriteAllLines(Path.Combine(product, "grades.tsv"), rows.Select((r, i) => $"0x{i + 1:x}\tLib.dll\t0x{tokens[r.Item1]:x8}\tT.{r.Item1}\t100\t{r.Item2}\t{r.Item3}"));
            File.WriteAllLines(Path.Combine(product, "recovery.jsonl"), rows.Select((r, i) =>
                $$"""{"address":"0x{{i + 1:x}}","holes":[{{(r.Item3.Length == 0 ? "" : $$"""{"reason":"值 连带","derived":true},{"reason":"{{r.Item3}}","derived":false}""")}}],"emitProblem":null}"""));

            check.True(PlatformRunReader.Read("p", product, original).FoldedEntries is null, "产物没有同址清单时留空，不当成没有合并");
            File.WriteAllLines(Path.Combine(product, "folded-entries.tsv"), ["0x10\tLib.dll\tSystem.Void T::Plain()\t|", "0x10\tLib.dll\tSystem.Void T::Generic()`1\t|System.Object"]);
            var run = PlatformRunReader.Read("p", product, original);
            check.Equal("0x10", run.FoldedEntry(new("", "Lib.dll|System.Void T::Generic()`1", "", "|System.String", "|System.Object")), "读入同址清单，按共享实例查到地址");
            check.Equal(3, run.Methods.Count, "读入全部方法");
            PlatformMethod Find(string name) => run.Methods.Values.Single(m => m.Name == "T." + name);
            check.Equal("V-UND", Find("Generic").Code, "跳过连带的洞，取第一个独立洞");
            check.True(Find("Plain").Code is null, "写出的方法没有主因");
            check.Equal(OriginalStatus.Passes, Find("Plain").Original, "令牌不同时按签名找到原版方法");
            check.Equal(OriginalStatus.Passes, Find("Generic").Original, "签名相同而泛型参数个数不同的方法不混在一起");
            check.Equal(OriginalStatus.Fails, Find("Pointer").Original, "原版写原始指针，过不了 ILVerify");
            check.True(Find("Plain") is { Shape: not null, OriginalShape: not null } && Find("Generic").Shape is null, "只读写出的方法体的内容");
            using (var assemblies = new AssemblyDirectory(original))
            {
                var shape = assemblies.Shape(assemblies.Method("Lib.dll", "Lib.dll|System.Void T::Pointer()")!)!;
                check.True(shape.Constants.SequenceEqual(["0", "0"]) && shape.Targets.Count == 0, "短形式的整数常量按值记");
                var caller = assemblies.Shape(assemblies.Method("Lib.dll", "Lib.dll|System.Void T::Caller()")!)!;
                check.True(caller.Targets.Select(t => t.Definition).Take(2).SequenceEqual(["Lib.dll|System.Void T::Plain()", null]), "调用目标解析到定义；目录里没有的程序集解析不到");
                check.True(caller.Constants.SequenceEqual(["\"a\"", "300", "300"]), "字符串加引号；整数常量不分宽度");
                check.Equal("False|System.Int32&|System.Void", caller.Targets[1].Signature, "形状不计 in 参数带的修饰符");
                check.True(caller.Targets[2] is { Definition: "Lib.dll|System.Void T::Generic()`1", Arguments: "|System.String", SharedArguments: "|System.Object" }, "引用类型的实参按共享代码换成 Object");
                check.True(caller.Targets[3] is { Arguments: "|System.Int32", SharedArguments: "|System.Int32" }, "值类型的实参不换");
            }
            check.True(PlatformRunReader.Read("p", product, null).Methods.Values.All(m => m.Original == OriginalStatus.Unknown), "没有原版时都不知道");
            File.Delete(Path.Combine(original, "mscorlib.dll"));
            check.True(PlatformRunReader.Read("p", product, original).Methods.Values.All(m => m.Original == OriginalStatus.Unknown), "原版目录缺系统程序集时不下结论");
            File.WriteAllText(Path.Combine(product, "run.json"), """{"status":"running"}""");
            check.True(Rejects(product), "没有完成的恢复不读");
        }
        finally { Directory.Delete(root, recursive: true); }

        static bool Rejects(string product)
        {
            try { PlatformRunReader.Read("p", product, null); return false; }
            catch (InvalidDataException) { return true; }
        }
    }

    /// <summary>写一个程序集，方法按给定次序排列。Generic 另有一个只差泛型参数个数的重载。Pointer 和那个重载写原始指针，过不了校验。</summary>
    private static Dictionary<string, uint> Library(string directory, string[] order)
    {
        Directory.CreateDirectory(directory);
        using var assembly = AssemblyDefinition.CreateAssembly(new("Lib", new(1, 0)), "Lib.dll", ModuleKind.Dll);
        var module = assembly.MainModule;
        var core = new AssemblyNameReference("mscorlib", new(4, 0));
        module.AssemblyReferences.Clear();
        module.AssemblyReferences.Add(core);
        var voidType = new TypeReference("System", "Void", module, core);
        var type = new TypeDefinition("", "T", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, new TypeReference("System", "Object", module, core));
        module.Types.Add(type);
        var methods = new Dictionary<string, MethodDefinition>();
        foreach (var name in order)
        {
            var method = methods[name] = Add(name);
            if (name == "Generic")
            {
                method.GenericParameters.Add(new("TValue", method));
                Store(Add(name));
            }
            if (name == "Pointer") Store(method);
            else method.Body.GetILProcessor().Emit(OpCodes.Ret);
        }
        var caller = Add("Caller").Body.GetILProcessor();
        caller.Emit(OpCodes.Call, methods["Plain"]);
        var intType = new TypeReference("System", "Int32", module, core, valueType: true);
        var away = new MethodReference("Away", voidType, new("", "Other", module, new AssemblyNameReference("Absent", new(1, 0))));
        away.Parameters.Add(new(new RequiredModifierType(new("System.Runtime.InteropServices", "InAttribute", module, core), new ByReferenceType(intType))));
        caller.Emit(OpCodes.Call, away);
        foreach (var argument in new[] { new TypeReference("System", "String", module, core), intType })
        {
            var instance = new GenericInstanceMethod(methods["Generic"]);
            instance.GenericArguments.Add(argument);
            caller.Emit(OpCodes.Call, instance);
        }
        caller.Emit(OpCodes.Ldstr, "a");
        caller.Emit(OpCodes.Ldc_I4, 300);
        caller.Emit(OpCodes.Ldc_I8, 300L);
        caller.Emit(OpCodes.Ret);
        assembly.Write(Path.Combine(directory, "Lib.dll"));
        return methods.ToDictionary(m => m.Key, m => m.Value.MetadataToken.ToUInt32());

        MethodDefinition Add(string name)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, voidType);
            type.Methods.Add(method);
            return method;
        }

        void Store(MethodDefinition method)
        {
            var il = method.Body.GetILProcessor();
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Conv_U);
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Stind_I4);
            il.Emit(OpCodes.Ret);
        }
    }

    private static void CoreLibrary(string directory)
    {
        using var assembly = AssemblyDefinition.CreateAssembly(new("mscorlib", new(4, 0)), "mscorlib.dll", ModuleKind.Dll);
        var module = assembly.MainModule;
        module.AssemblyReferences.Clear();
        var root = Type("Object", null);
        var value = Type("ValueType", root);
        foreach (var name in new[] { "Void", "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64", "Single", "Double", "IntPtr", "UIntPtr" }) Type(name, value);
        foreach (var name in new[] { "String", "Array", "Enum", "Delegate", "MulticastDelegate", "Exception", "TypedReference", "RuntimeTypeHandle", "RuntimeMethodHandle", "RuntimeFieldHandle", "Nullable`1" }) Type(name, root);
        assembly.Write(Path.Combine(directory, "mscorlib.dll"));

        TypeDefinition Type(string name, TypeReference? parent)
        {
            var type = new TypeDefinition("System", name, TypeAttributes.Public, parent);
            module.Types.Add(type);
            return type;
        }
    }
}

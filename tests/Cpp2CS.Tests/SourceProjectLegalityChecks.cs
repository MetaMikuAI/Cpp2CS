using System.Xml.Linq;
using Cpp2CS.Output;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Mono.Cecil.Rocks;

namespace Cpp2CS.Tests;

/// <summary>源码工程导出、引用整理与可编译合法性变换的白盒正反例。</summary>
internal static class SourceProjectLegalityChecks
{
    public static void Run(Assertions check)
    {
        var temp = Directory.CreateTempSubdirectory("cpp2cs-src-check-").FullName;
        try
        {
            CheckProjectAndReferences(check, temp);
            CheckMinimalCorlibGuards(check, temp);
            CheckLegalityTransforms(check, temp);
            CheckExtendedLegalityTransforms(check, temp);
            CheckWidenedDeclarations(check, temp);
        }
        finally
        {
            if (Directory.Exists(temp)) Directory.Delete(temp, recursive: true);
        }
    }

    /// <summary>方法体带着内联留下的越权访问：声明只放宽、不收窄；依赖里带公钥的友元声明在引用副本里只留名字。</summary>
    private static void CheckWidenedDeclarations(Assertions check, string root)
    {
        var input = Directory.CreateDirectory(Path.Combine(root, "case5-in")).FullName;
        var corlibPath = BuildCorlib(Path.Combine(input, "mscorlib.dll"), includeAwaiter: false, includeSpecialNames: true, makeUnsafePublic: true, includeAddByteOffset: true, externalRefName: null);
        var app = Path.Combine(input, "AppWide.dll");
        using (var corlib = ModuleDefinition.ReadModule(corlibPath))
        {
            const string Friend = "System.Runtime.CompilerServices.InternalsVisibleToAttribute";
            using var friends = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("Friends", new Version(1, 0, 0, 0)), "Friends.dll", ModuleKind.Dll);
            var declared = new TypeDefinition("System.Runtime.CompilerServices", "InternalsVisibleToAttribute", TypeAttributes.NotPublic | TypeAttributes.Class, friends.MainModule.ImportReference(corlib.GetType("System.Attribute")));
            var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName | MethodAttributes.HideBySig, friends.MainModule.TypeSystem.Void)
            {
                Parameters = { new ParameterDefinition(friends.MainModule.TypeSystem.String) }, Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
            };
            declared.Methods.Add(ctor);
            friends.MainModule.Types.Add(declared);
            foreach (var name in new[] { "AppWide, PublicKey=0024", "Another, PublicKey=0024" })
                friends.CustomAttributes.Add(new CustomAttribute(ctor) { ConstructorArguments = { new CustomAttributeArgument(friends.MainModule.TypeSystem.String, name) } });
            check.True(friends.CustomAttributes.All(a => a.AttributeType.FullName == Friend), "友元声明的用例用的是正确的特性类型");
            friends.Write(Path.Combine(input, "Friends.dll"));

            using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("AppWide", new Version(1, 0, 0, 0)), "AppWide.dll", ModuleKind.Dll);
            var module = assembly.MainModule;
            var (integer, none, root0) = (module.TypeSystem.Int32, module.TypeSystem.Void, module.ImportReference(corlib.GetType("System.Object")));
            var owner = new TypeDefinition("Sample", "Owner", TypeAttributes.Public | TypeAttributes.Class, root0);
            var other = new TypeDefinition("Sample", "Other", TypeAttributes.Public | TypeAttributes.Class, root0);
            module.Types.Add(owner);
            module.Types.Add(other);
            MethodDefinition Accessor(string name, MethodAttributes access, bool setter)
            {
                var method = new MethodDefinition(name, access | MethodAttributes.SpecialName | MethodAttributes.HideBySig, setter ? none : integer);
                if (setter) method.Parameters.Add(new ParameterDefinition("value", ParameterAttributes.None, integer));
                var il = method.Body.GetILProcessor();
                if (!setter) il.Emit(OpCodes.Ldc_I4_1);
                il.Emit(OpCodes.Ret);
                owner.Methods.Add(method);
                return method;
            }
            void Property(string name, MethodAttributes get, MethodAttributes set) => owner.Properties.Add(new PropertyDefinition(name, PropertyAttributes.None, integer)
            {
                GetMethod = Accessor("get_" + name, get, false), SetMethod = Accessor("set_" + name, set, true),
            });
            Property("Guarded", MethodAttributes.Family, MethodAttributes.Private);
            Property("Open", MethodAttributes.Public, MethodAttributes.Private);
            Property("Untouched", MethodAttributes.Family, MethodAttributes.Private);
            var kept = new FieldDefinition("kept", FieldAttributes.Family, integer);
            owner.Fields.Add(kept);
            var poke = new MethodDefinition("Poke", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, none) { Parameters = { new ParameterDefinition("target", ParameterAttributes.None, owner) } };
            var code = poke.Body.GetILProcessor();
            foreach (var name in new[] { "set_Guarded", "set_Open" })
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Callvirt, owner.Methods.Single(m => m.Name == name));
            }
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Stfld, kept);
            code.Emit(OpCodes.Ret);
            other.Methods.Add(poke);
            assembly.Write(app);
        }

        var refs = Path.Combine(root, "case5-refs");
        SourceReferences.Prepare(app, input, refs);
        using var widened = ModuleDefinition.ReadModule(Path.Combine(refs, "AppWide.dll"));
        MethodDefinition Method(string name) => widened.GetType("Sample.Owner").Methods.Single(m => m.Name == name);
        check.True(Method("set_Guarded").IsFamilyOrAssembly && Method("get_Guarded").IsFamily, "属性的另一个访问器是 protected 时，放宽为 protected internal（CS0274）");
        check.True(Method("set_Open").IsAssembly, "另一个访问器是 public 时，放宽为 internal");
        check.True(Method("set_Untouched").IsPrivate, "反例：没有越权访问的访问器不放宽");
        check.True(widened.GetType("Sample.Owner").Fields.Single().IsFamilyOrAssembly, "protected 字段放宽后派生类仍可访问");
        using var granted = AssemblyDefinition.ReadAssembly(Path.Combine(refs, "Friends.dll"));
        check.True(granted.CustomAttributes.Select(a => (string)a.ConstructorArguments[0].Value).SequenceEqual(["AppWide", "Another, PublicKey=0024"]), "授权本程序集的友元声明只留名字，别的不动（CS0281）");
    }

    private static void CheckProjectAndReferences(Assertions check, string root)
    {
        var input = Path.Combine(root, "case1-in");
        Directory.CreateDirectory(input);
        var corlib = BuildCorlib(Path.Combine(input, "mscorlib.dll"), includeAwaiter: true, includeSpecialNames: false, makeUnsafePublic: false, includeAddByteOffset: false, externalRefName: "Dep");
        var sysCore = BuildSystemCore(Path.Combine(input, "System.Core.dll"), corlib);
        var dep = BuildDep(Path.Combine(input, "Dep.dll"), corlib);
        var app = BuildApp(Path.Combine(input, "App.dll"), corlib, sysCore, dep);

        var projOut = Path.Combine(root, "case1-proj");
        var written = SourceProject.Write(app, input, projOut, _ => true);
        check.True(written > 0, "SourceProject 导出主程序集类型文件");

        var appDir = Path.Combine(projOut, "App.dll");
        var csproj = XDocument.Load(Path.Combine(appDir, "App.csproj"));
        string? Prop(string name) => csproj.Root?.Element("PropertyGroup")?.Element(name)?.Value;
        check.Equal("netstandard2.0", Prop("TargetFramework"), "csproj TargetFramework 固定为 netstandard2.0");
        check.Equal("true", Prop("DisableImplicitFrameworkReferences"), "csproj 禁用隐式框架引用");
        check.Equal("true", Prop("SkipResolvePackageAssets"), "csproj 跳过 NuGet 资产解析");
        check.Equal("false", Prop("GenerateDependencyFile"), "csproj 禁用 deps.json 生成");
        check.Equal("true", Prop("NoStdLib"), "csproj 启用 NoStdLib");
        check.Equal("true", Prop("NoConfig"), "csproj 启用 NoConfig");
        check.Equal("false", Prop("EnableNETAnalyzers"), "csproj 关闭 NETAnalyzers");
        check.Equal("false", Prop("ProduceReferenceAssembly"), "csproj 关闭引用程序集生成");
        var refPrivates = csproj.Root?.Element("ItemGroup")?.Elements("Reference").Select(e => e.Element("Private")?.Value).ToArray() ?? [];
        check.True(refPrivates.Length >= 3 && refPrivates.All(v => v == "false"), "csproj 所有 Reference 标记 Private=false");

        check.True(File.Exists(Path.Combine(appDir, "Properties", "AwaiterExtensions.cs")), "mscorlib 有 INotifyCompletion 时生成 AwaiterExtensions.cs");
        var stripped = File.ReadAllText(Path.Combine(appDir, "Properties", "StrippedAttributes.cs"));
        check.True(stripped.Contains("SpecialNameAttribute", StringComparison.Ordinal) && stripped.Contains("IndexerNameAttribute", StringComparison.Ordinal),
            "mscorlib 缺少 SpecialNameAttribute / IndexerNameAttribute 时由 StrippedAttributes.cs 补齐");

        var refsDir = Path.Combine(appDir, "references");
        using (var refCorlib = ModuleDefinition.ReadModule(Path.Combine(refsDir, "mscorlib.dll")))
        {
            check.Equal(0, refCorlib.AssemblyReferences.Count(r => !string.Equals(r.Name, "mscorlib", StringComparison.OrdinalIgnoreCase)), "非主程序集 mscorlib 的外部程序集引用清空");
            var unsafeType = refCorlib.GetType("System.Runtime.CompilerServices.Unsafe");
            check.True(unsafeType is { IsPublic: true }, "非主程序集 mscorlib 的 Unsafe 放宽为 public");
            check.True(unsafeType?.Methods.Any(m => m.Name == "AddByteOffset" && m.Parameters.Count == 2 && m.Parameters[1].ParameterType.FullName == "System.IntPtr") == true,
                "mscorlib 缺失 AddByteOffset(ref T, IntPtr) 时自动补齐");
        }

        using (var refDep = ModuleDefinition.ReadModule(Path.Combine(refsDir, "Dep.dll")))
        {
            foreach (var name in new[] { "Illegal", "Unrecovered", "Await", "NativeImports" })
            {
                var hidden = refDep.Types.FirstOrDefault(t => t.Name == name);
                check.True(hidden is { IsNotPublic: true } && hidden.Namespace.StartsWith("Cpp2CS.Isolated_", StringComparison.Ordinal),
                    $"依赖程序集 {name} 隔离到独立命名空间且设为 NotPublic");
            }
        }

        using (var origApp = ModuleDefinition.ReadModule(app))
        using (var refApp = ModuleDefinition.ReadModule(Path.Combine(refsDir, "App.dll")))
        {
            var origIllegal = origApp.GetType("Sample.Widget").Methods.First(m => m.Name == "IllegalMethod");
            var refIllegal = refApp.GetType("Sample.Widget").Methods.First(m => m.Name == "IllegalMethod");
            check.True(origIllegal.Body.Instructions.Count > 2, "原始 App.dll 中 Illegal 方法体未被修改");
            check.True(refIllegal.Body.Instructions is [{ OpCode.Code: Code.Ldnull }, { OpCode.Code: Code.Throw }],
                "references 中的 Illegal 方法体替换为 throw null");

            var refWidget = refApp.GetType("Sample.Widget");
            check.True(refWidget.Fields.Any(f => f.Name == "<ValidProp>k__BackingField"), "有效自动属性保留原有后备字段");
            check.True(refWidget.Fields.All(f => f.Name != "<BrokenProp>k__BackingField") && refWidget.Fields.Any(f => f.Name.Contains("BrokenProp", StringComparison.Ordinal)),
                "getter 为抛异常的伪自动属性退回普通字段");
        }

        // 当 mscorlib 为主程序集时：不清空 AssemblyReferences，只将带 Illegal 标记的方法体改回 throw null
        var corlibAsMainRefs = Path.Combine(root, "case1-corlib-main-refs");
        SourceReferences.Prepare(Path.Combine(input, "mscorlib.dll"), input, corlibAsMainRefs);
        using var mainCorlib = ModuleDefinition.ReadModule(Path.Combine(corlibAsMainRefs, "mscorlib.dll"));
        check.True(mainCorlib.AssemblyReferences.Count > 0, "mscorlib 作为主程序集时保留程序集引用");
        var corlibIllegal = mainCorlib.GetType("System.Array").Methods.First(m => m.Name == "IllegalHelper");
        var corlibKeep = mainCorlib.GetType("System.Array").Methods.First(m => m.Name == "KeepHelper");
        check.True(corlibIllegal.Body.Instructions is [{ OpCode.Code: Code.Ldnull }, { OpCode.Code: Code.Throw }],
            "mscorlib 作为主程序集时仅将 Illegal 方法替换为 throw null");
        check.True(corlibKeep.Body.Instructions is [{ OpCode.Code: Code.Ret }],
            "mscorlib 作为主程序集时非 Illegal 方法保留原实现");
    }

    private static void CheckMinimalCorlibGuards(Assertions check, string root)
    {
        var input = Path.Combine(root, "case2-in");
        Directory.CreateDirectory(input);
        var corlib = BuildCorlib(Path.Combine(input, "mscorlib.dll"), includeAwaiter: false, includeSpecialNames: true, makeUnsafePublic: true, includeAddByteOffset: true, externalRefName: null);
        var dep = BuildDep(Path.Combine(input, "Dep.dll"), corlib);
        var projOut = Path.Combine(root, "case2-proj");
        SourceProject.Write(dep, input, projOut, _ => true);

        var depDir = Path.Combine(projOut, "Dep.dll");
        check.True(!File.Exists(Path.Combine(depDir, "Properties", "AwaiterExtensions.cs")),
            "mscorlib 无公开 INotifyCompletion 时不生成 AwaiterExtensions.cs");
        var strippedPath = Path.Combine(depDir, "Properties", "StrippedAttributes.cs");
        var stripped = File.Exists(strippedPath) ? File.ReadAllText(strippedPath) : "";
        check.True(!stripped.Contains("SpecialNameAttribute", StringComparison.Ordinal) && !stripped.Contains("IndexerNameAttribute", StringComparison.Ordinal),
            "mscorlib 已公开 SpecialNameAttribute / IndexerNameAttribute 时不重复生成");
    }

    private static void CheckLegalityTransforms(Assertions check, string root)
    {
        var input = Path.Combine(root, "case3-in");
        Directory.CreateDirectory(input);
        var corlib = BuildCorlib(Path.Combine(input, "mscorlib.dll"), includeAwaiter: true, includeSpecialNames: false, makeUnsafePublic: false, includeAddByteOffset: false, externalRefName: null);
        var sysCore = BuildSystemCore(Path.Combine(input, "System.Core.dll"), corlib);
        var dep = BuildDep(Path.Combine(input, "Dep.dll"), corlib);
        var app = BuildApp(Path.Combine(input, "App.dll"), corlib, sysCore, dep);

        var refs = Path.Combine(root, "case3-refs");
        SourceReferences.Prepare(app, input, refs);
        var sources = Decompilation.Decompile(Path.Combine(refs, "App.dll"), refs, _ => true, assemblyAttributes: true, groupByName: true);

        var assemblyInfo = sources.FirstOrDefault(s => s.TypeName is null)?.Source ?? "";
        check.True(!assemblyInfo.Contains("AssemblyKeyFile", StringComparison.Ordinal), "AssemblyInfo 移除 AssemblyKeyFile 特性");
        check.True(!assemblyInfo.Contains("WriteOnlyProp =", StringComparison.Ordinal) && !assemblyInfo.Contains("InternalGetterProp =", StringComparison.Ordinal),
            "AssemblyInfo 移除不可读的具名特性参数");

        string TextOf(string fullName) => sources.First(s => s.TypeName == fullName).Source;
        var widget = TextOf("Sample.Widget");
        check.True(!widget.Contains("RunClassConstructor", StringComparison.Ordinal) || !widget.Contains("SecretHelper", StringComparison.Ordinal),
            "移除不可访问外部类型的 RuntimeHelpers.RunClassConstructor 调用");
        check.True(widget.Contains("RunClassConstructor(typeof(PublicHelper).TypeHandle)", StringComparison.Ordinal) || widget.Contains("RunClassConstructor(typeof(global::Dep.PublicHelper).TypeHandle)", StringComparison.Ordinal) || widget.Contains("PublicHelper).TypeHandle", StringComparison.Ordinal),
            "保留可访问外部类型的 RuntimeHelpers.RunClassConstructor 调用");
        check.True(widget.Contains("Array.Empty<", StringComparison.Ordinal) && !widget.Contains("EmptyArray", StringComparison.Ordinal),
            "System.EmptyArray<T>.Value 折回 Array.Empty<T>()");
        check.True(widget.Contains("throw new global::System.ArgumentOutOfRangeException()", StringComparison.Ordinal)
                && widget.Contains("throw new global::System.ArgumentNullException()", StringComparison.Ordinal)
                && !widget.Contains("ThrowHelper", StringComparison.Ordinal)
                && !widget.Contains("System.Linq.Error", StringComparison.Ordinal),
            "ThrowHelper 与 System.Linq.Error 折回对应公开异常抛出");
        check.True(widget.Contains("Enumerable.ToArray<", StringComparison.Ordinal) && !widget.Contains("Buffer<", StringComparison.Ordinal),
            "System.Linq.Buffer<T>.ToArray 折回 Enumerable.ToArray 并删除未使用的 Buffer 局部");
        check.True(!widget.Contains("..ctor", StringComparison.Ordinal),
            "移除 Unrecovered.Value<T>()..ctor() 构造残留");
        check.True(widget.Contains("WriteOnlyProp") == false && widget.Contains("InternalGetterProp") == false && widget.Contains("PublicRwProp = 7"),
            "类型特性上只保留可读可写的公开具名参数");
        var legacyEnum = TextOf("Sample.LegacyState");
        check.True(legacyEnum.Contains("DeadAlias = 1", StringComparison.Ordinal) && !legacyEnum.Contains("DeadAlias = Dead", StringComparison.Ordinal),
            "枚举成员引用 Obsolete(error=true) 成员时折回整数常量");
        check.True(widget.Contains("operator !=", StringComparison.Ordinal) && widget.Contains("!(a == b)"),
            "单边成对运算符自动补齐缺失的配对运算符");

        var genericBox = TextOf("Sample.GenericBox");
        check.True(genericBox.Contains("EqualityComparer<T>.Default.Equals", StringComparison.Ordinal),
            "无约束泛型 x == default(T) 改写为 EqualityComparer<T>.Default.Equals");
        check.True(genericBox.Contains("BoxNode<T>", StringComparison.Ordinal) && !genericBox.Contains("(BoxNode<object>)", StringComparison.Ordinal),
            "共享泛型结构体局部变量声明与初始化强转一致改写为 BoxNode<T>");

        var pairImpl = TextOf("Sample.TupleImpl");
        check.True(pairImpl.Contains("ITupleGeneric<(int, int NamedOnly)>", StringComparison.Ordinal),
            "基类型列表从方法签名补回仅部分元素具名的元组名称");

        var ctorChain = TextOf("Sample.SwitchCtor");
        check.True(ctorChain.Contains(": this(", StringComparison.Ordinal) && !ctorChain.Contains("._002Ector", StringComparison.Ordinal),
            "带 switch 局部变量准备的构造函数转发内联为 : this(...)");

        var structPeer = TextOf("Sample.StructA");
        check.True(structPeer.Contains("Unsafe.As<global::Sample.StructA, StructB>(ref this).Value", StringComparison.Ordinal)
                && !structPeer.Contains("Unsafe.As<global::Sample.StructA, StructB>(ref this).ReadOnlyProbe", StringComparison.Ordinal),
            "非只读结构体中 (StructB)this 改写为 Unsafe.As<From, To>(ref this)，只读成员内保持不改写");
    }

    internal static string BuildCorlib(string path, bool includeAwaiter, bool includeSpecialNames, bool makeUnsafePublic, bool includeAddByteOffset, string? externalRefName)
    {
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("mscorlib", new Version(4, 0, 0, 0)), "mscorlib.dll", ModuleKind.Dll);
        var module = assembly.MainModule;
        if (externalRefName is not null)
            module.AssemblyReferences.Add(new AssemblyNameReference(externalRefName, new Version(1, 0, 0, 0)));

        TypeDefinition AddType(string ns, string name, TypeAttributes attrs, TypeReference? baseType = null)
        {
            var t = new TypeDefinition(ns, name, attrs, baseType);
            module.Types.Add(t);
            return t;
        }

        var obj = AddType("System", "Object", TypeAttributes.Public | TypeAttributes.Class);
        var valueType = AddType("System", "ValueType", TypeAttributes.Public | TypeAttributes.Class, obj);
        var enumType = AddType("System", "Enum", TypeAttributes.Public | TypeAttributes.Class, valueType);
        var voidType = AddType("System", "Void", TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        var boolType = AddType("System", "Boolean", TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        var int32 = AddType("System", "Int32", TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        AddType("System", "UInt64", TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        var intPtrType = AddType("System", "IntPtr", TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        var strType = AddType("System", "String", TypeAttributes.Public | TypeAttributes.Sealed, obj);
        obj.Methods.Add(DefaultCtor(voidType, (TypeReference?)null));
        valueType.Methods.Add(DefaultCtor(voidType, obj));
        var typeType = AddType("System", "Type", TypeAttributes.Public | TypeAttributes.Abstract, obj);
        var typeHandle = AddType("System", "RuntimeTypeHandle", TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        typeType.Methods.Add(new MethodDefinition("GetTypeFromHandle", MethodAttributes.Public | MethodAttributes.Static, typeType)
        {
            Parameters = { new ParameterDefinition("handle", ParameterAttributes.None, typeHandle) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ldnull), Instruction.Create(OpCodes.Ret) } },
        });
        var attr = AddType("System", "Attribute", TypeAttributes.Public | TypeAttributes.Abstract, obj);
        attr.Methods.Add(DefaultCtor(voidType, obj));
        var exception = AddType("System", "Exception", TypeAttributes.Public | TypeAttributes.Class, obj);
        exception.Methods.Add(DefaultCtor(voidType, obj));
        foreach (var exName in new[] { "ArgumentNullException", "ArgumentOutOfRangeException", "InvalidOperationException",
            "NullReferenceException", "IndexOutOfRangeException", "ArrayTypeMismatchException" })
        {
            var ex = AddType("System", exName, TypeAttributes.Public | TypeAttributes.Class, exception);
            ex.Methods.Add(DefaultCtor(voidType, obj));
        }

        AddType("System", "MulticastDelegate", TypeAttributes.Public | TypeAttributes.Abstract, AddType("System", "Delegate", TypeAttributes.Public | TypeAttributes.Abstract, obj));

        // System.ValueTuple`2
        var vt2 = AddType("System", "ValueTuple`2", TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        var vtT1 = new GenericParameter("T1", vt2);
        var vtT2 = new GenericParameter("T2", vt2);
        vt2.GenericParameters.Add(vtT1);
        vt2.GenericParameters.Add(vtT2);
        vt2.Fields.Add(new FieldDefinition("Item1", FieldAttributes.Public, vtT1));
        vt2.Fields.Add(new FieldDefinition("Item2", FieldAttributes.Public, vtT2));
        vt2.Methods.Add(new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, voidType)
        {
            Parameters = { new ParameterDefinition("item1", ParameterAttributes.None, vtT1), new ParameterDefinition("item2", ParameterAttributes.None, vtT2) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
        });

        // System.ObsoleteAttribute
        var obsolete = AddType("System", "ObsoleteAttribute", TypeAttributes.Public | TypeAttributes.Sealed, attr);
        obsolete.Methods.Add(new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, voidType)
        {
            Parameters =
            {
                new ParameterDefinition("message", ParameterAttributes.None, strType),
                new ParameterDefinition("error", ParameterAttributes.None, boolType),
            },
            Body = { Instructions = { Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Call, obj.Methods[0]), Instruction.Create(OpCodes.Ret) } },
        });

        // System.Reflection.AssemblyKeyFileAttribute
        var keyFile = AddType("System.Reflection", "AssemblyKeyFileAttribute", TypeAttributes.Public | TypeAttributes.Sealed, attr);
        keyFile.Methods.Add(new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, voidType)
        {
            Parameters = { new ParameterDefinition("keyFile", ParameterAttributes.None, strType) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Call, obj.Methods[0]), Instruction.Create(OpCodes.Ret) } },
        });

        // System.Array (plus IllegalHelper / KeepHelper for corlib-as-main sanitization test)
        var sysArray = AddType("System", "Array", TypeAttributes.Public | TypeAttributes.Abstract, obj);
        var emptyMethod = new MethodDefinition("Empty", MethodAttributes.Public | MethodAttributes.Static, voidType);
        var emptyT = new GenericParameter("T", emptyMethod);
        emptyMethod.GenericParameters.Add(emptyT);
        emptyMethod.ReturnType = new ArrayType(emptyT);
        emptyMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Ldnull));
        emptyMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        sysArray.Methods.Add(emptyMethod);

        var illegalAttrType = AddType("Cpp2CS", "Illegal", TypeAttributes.Public | TypeAttributes.Sealed, attr);
        illegalAttrType.Methods.Add(DefaultCtor(voidType, obj));
        var illegalHelper = new MethodDefinition("IllegalHelper", MethodAttributes.Public | MethodAttributes.Static, voidType);
        illegalHelper.CustomAttributes.Add(new CustomAttribute(illegalAttrType.Methods[0]));
        illegalHelper.Body.Instructions.Add(Instruction.Create(OpCodes.Nop));
        illegalHelper.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        sysArray.Methods.Add(illegalHelper);
        var keepHelper = new MethodDefinition("KeepHelper", MethodAttributes.Public | MethodAttributes.Static, voidType);
        keepHelper.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        sysArray.Methods.Add(keepHelper);

        // System.EmptyArray`1.Value
        var emptyArray = AddType("System", "EmptyArray`1", TypeAttributes.NotPublic | TypeAttributes.Abstract | TypeAttributes.Sealed, obj);
        var eaT = new GenericParameter("T", emptyArray);
        emptyArray.GenericParameters.Add(eaT);
        emptyArray.Fields.Add(new FieldDefinition("Value", FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly, new ArrayType(eaT)));

        // System.ThrowHelper
        var throwHelper = AddType("System", "ThrowHelper", TypeAttributes.NotPublic | TypeAttributes.Abstract | TypeAttributes.Sealed, obj);
        foreach (var name in new[] { "ThrowArgumentOutOfRangeException", "ThrowArgumentNullException", "ThrowInvalidOperationException" })
            throwHelper.Methods.Add(new MethodDefinition(name, MethodAttributes.Assembly | MethodAttributes.Static, voidType)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ldnull), Instruction.Create(OpCodes.Throw) } },
            });

        // System.Collections.Generic.IEnumerable`1, EqualityComparer`1
        var ienum = AddType("System.Collections.Generic", "IEnumerable`1", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        ienum.GenericParameters.Add(new GenericParameter("T", ienum));

        var eqComparer = AddType("System.Collections.Generic", "EqualityComparer`1", TypeAttributes.Public | TypeAttributes.Abstract, obj);
        var eqT = new GenericParameter("T", eqComparer);
        eqComparer.GenericParameters.Add(eqT);
        var eqInst = new GenericInstanceType(eqComparer) { GenericArguments = { eqT } };
        eqComparer.Properties.Add(new PropertyDefinition("Default", PropertyAttributes.None, eqInst)
        {
            GetMethod = new MethodDefinition("get_Default", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.SpecialName, eqInst)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ldnull), Instruction.Create(OpCodes.Ret) } },
            },
        });
        eqComparer.Methods.Add(eqComparer.Properties[0].GetMethod);
        eqComparer.Methods.Add(new MethodDefinition("Equals", MethodAttributes.Public | MethodAttributes.Abstract | MethodAttributes.Virtual, boolType)
        {
            Parameters = { new ParameterDefinition("x", ParameterAttributes.None, eqT), new ParameterDefinition("y", ParameterAttributes.None, eqT) },
        });

        // System.Runtime.CompilerServices.*
        var runtimeHelpers = AddType("System.Runtime.CompilerServices", "RuntimeHelpers", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, obj);
        runtimeHelpers.Methods.Add(new MethodDefinition("RunClassConstructor", MethodAttributes.Public | MethodAttributes.Static, voidType)
        {
            Parameters = { new ParameterDefinition("type", ParameterAttributes.None, typeHandle) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
        });
        var cga = AddType("System.Runtime.CompilerServices", "CompilerGeneratedAttribute", TypeAttributes.Public | TypeAttributes.Sealed, attr);
        cga.Methods.Add(DefaultCtor(voidType, obj));
        var isReadOnly = AddType("System.Runtime.CompilerServices", "IsReadOnlyAttribute", TypeAttributes.Public | TypeAttributes.Sealed, attr);
        isReadOnly.Methods.Add(DefaultCtor(voidType, obj));
        var tupleNames = AddType("System.Runtime.CompilerServices", "TupleElementNamesAttribute", TypeAttributes.Public | TypeAttributes.Sealed, attr);
        tupleNames.Methods.Add(new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, voidType)
        {
            Parameters = { new ParameterDefinition("transformNames", ParameterAttributes.None, new ArrayType(strType)) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Call, obj.Methods[0]), Instruction.Create(OpCodes.Ret) } },
        });

        if (includeAwaiter)
            AddType("System.Runtime.CompilerServices", "INotifyCompletion", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);

        if (includeSpecialNames)
        {
            var sna = AddType("System.Runtime.CompilerServices", "SpecialNameAttribute", TypeAttributes.Public | TypeAttributes.Sealed, attr);
            sna.Methods.Add(DefaultCtor(voidType, obj));
            var ina = AddType("System.Runtime.CompilerServices", "IndexerNameAttribute", TypeAttributes.Public | TypeAttributes.Sealed, attr);
            ina.Methods.Add(new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, voidType)
            {
                Parameters = { new ParameterDefinition("indexerName", ParameterAttributes.None, strType) },
                Body = { Instructions = { Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Call, obj.Methods[0]), Instruction.Create(OpCodes.Ret) } },
            });
        }

        var unsafeType = AddType("System.Runtime.CompilerServices", "Unsafe",
            (makeUnsafePublic ? TypeAttributes.Public : TypeAttributes.NotPublic) | TypeAttributes.Abstract | TypeAttributes.Sealed, obj);
        var asMethod = new MethodDefinition("As", MethodAttributes.Public | MethodAttributes.Static, voidType);
        var asFrom = new GenericParameter("TFrom", asMethod);
        var asTo = new GenericParameter("TTo", asMethod);
        asMethod.GenericParameters.Add(asFrom);
        asMethod.GenericParameters.Add(asTo);
        asMethod.ReturnType = new ByReferenceType(asTo);
        asMethod.Parameters.Add(new ParameterDefinition("source", ParameterAttributes.None, new ByReferenceType(asFrom)));
        asMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Ldnull));
        asMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Throw));
        unsafeType.Methods.Add(asMethod);
        if (includeAddByteOffset)
        {
            var addOffset = new MethodDefinition("AddByteOffset", MethodAttributes.Public | MethodAttributes.Static, voidType);
            var addT = new GenericParameter("T", addOffset);
            addOffset.GenericParameters.Add(addT);
            addOffset.ReturnType = new ByReferenceType(addT);
            addOffset.Parameters.Add(new ParameterDefinition("source", ParameterAttributes.None, new ByReferenceType(addT)));
            addOffset.Parameters.Add(new ParameterDefinition("byteOffset", ParameterAttributes.None, intPtrType));
            addOffset.Body.Instructions.Add(Instruction.Create(OpCodes.Ldnull));
            addOffset.Body.Instructions.Add(Instruction.Create(OpCodes.Throw));
            unsafeType.Methods.Add(addOffset);
        }

        assembly.Write(path);
        return path;
    }

    private static string BuildSystemCore(string path, string corlibPath)
    {
        using var corlib = ModuleDefinition.ReadModule(corlibPath);
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("System.Core", new Version(4, 0, 0, 0)), "System.Core.dll", ModuleKind.Dll);
        var module = assembly.MainModule;
        var objRef = module.ImportReference(corlib.GetType("System.Object"));
        var ienumRef = module.ImportReference(corlib.GetType("System.Collections.Generic.IEnumerable`1"));

        var enumerable = new TypeDefinition("System.Linq", "Enumerable", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, objRef);
        module.Types.Add(enumerable);
        var toArray = new MethodDefinition("ToArray", MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Void);
        var t = new GenericParameter("TSource", toArray);
        toArray.GenericParameters.Add(t);
        toArray.ReturnType = new ArrayType(t);
        toArray.Parameters.Add(new ParameterDefinition("source", ParameterAttributes.None, new GenericInstanceType(ienumRef) { GenericArguments = { t } }));
        toArray.Body.Instructions.Add(Instruction.Create(OpCodes.Ldnull));
        toArray.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        enumerable.Methods.Add(toArray);

        var error = new TypeDefinition("System.Linq", "Error", TypeAttributes.NotPublic | TypeAttributes.Abstract | TypeAttributes.Sealed, objRef);
        module.Types.Add(error);
        error.Methods.Add(new MethodDefinition("ArgumentNull", MethodAttributes.Assembly | MethodAttributes.Static, module.ImportReference(corlib.GetType("System.Exception")))
        {
            Parameters = { new ParameterDefinition("s", ParameterAttributes.None, module.TypeSystem.String) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ldnull), Instruction.Create(OpCodes.Ret) } },
        });

        var buffer = new TypeDefinition("System.Linq", "Buffer`1", TypeAttributes.NotPublic | TypeAttributes.Sealed, module.ImportReference(corlib.GetType("System.ValueType")));
        var bufT = new GenericParameter("TElement", buffer);
        buffer.GenericParameters.Add(bufT);
        module.Types.Add(buffer);
        buffer.Methods.Add(new MethodDefinition(".ctor", MethodAttributes.Assembly | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, module.TypeSystem.Void)
        {
            Parameters = { new ParameterDefinition("source", ParameterAttributes.None, new GenericInstanceType(ienumRef) { GenericArguments = { bufT } }) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
        });
        buffer.Methods.Add(new MethodDefinition("ToArray", MethodAttributes.Assembly, new ArrayType(bufT))
        {
            Body = { Instructions = { Instruction.Create(OpCodes.Ldnull), Instruction.Create(OpCodes.Ret) } },
        });

        assembly.Write(path);
        return path;
    }

    private static string BuildDep(string path, string corlibPath)
    {
        using var corlib = ModuleDefinition.ReadModule(corlibPath);
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("Dep", new Version(1, 0, 0, 0)), "Dep.dll", ModuleKind.Dll);
        var module = assembly.MainModule;
        var objRef = module.ImportReference(corlib.GetType("System.Object"));
        var attrRef = module.ImportReference(corlib.GetType("System.Attribute"));
        var attrCtor = module.ImportReference(corlib.GetType("System.Attribute").Methods.First(m => m.IsConstructor));

        foreach (var marker in new[] { "Illegal", "Unrecovered", "Await", "NativeImports" })
            module.Types.Add(new TypeDefinition("Cpp2CS", marker, TypeAttributes.Public | TypeAttributes.Sealed, attrRef)
            {
                Methods = { DefaultCtor(module, objRef) },
            });

        module.Types.Add(new TypeDefinition("Dep", "SecretHelper", TypeAttributes.NotPublic | TypeAttributes.Class, objRef) { Methods = { DefaultCtor(module, objRef) } });
        module.Types.Add(new TypeDefinition("Dep", "PublicHelper", TypeAttributes.Public | TypeAttributes.Class, objRef) { Methods = { DefaultCtor(module, objRef) } });

        var depAttr = new TypeDefinition("Dep", "SampleAttribute", TypeAttributes.Public | TypeAttributes.Sealed, attrRef);
        module.Types.Add(depAttr);
        depAttr.Methods.Add(DefaultCtor(module, attrCtor));
        depAttr.Properties.Add(new PropertyDefinition("WriteOnlyProp", PropertyAttributes.None, module.TypeSystem.Int32)
        {
            SetMethod = new MethodDefinition("set_WriteOnlyProp", MethodAttributes.Public | MethodAttributes.SpecialName, module.TypeSystem.Void)
            {
                Parameters = { new ParameterDefinition("value", ParameterAttributes.None, module.TypeSystem.Int32) },
                Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
            },
        });
        depAttr.Methods.Add(depAttr.Properties[^1].SetMethod);
        depAttr.Properties.Add(new PropertyDefinition("InternalGetterProp", PropertyAttributes.None, module.TypeSystem.Int32)
        {
            GetMethod = new MethodDefinition("get_InternalGetterProp", MethodAttributes.Assembly | MethodAttributes.SpecialName, module.TypeSystem.Int32)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_0), Instruction.Create(OpCodes.Ret) } },
            },
            SetMethod = new MethodDefinition("set_InternalGetterProp", MethodAttributes.Public | MethodAttributes.SpecialName, module.TypeSystem.Void)
            {
                Parameters = { new ParameterDefinition("value", ParameterAttributes.None, module.TypeSystem.Int32) },
                Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
            },
        });
        depAttr.Methods.Add(depAttr.Properties[^1].GetMethod);
        depAttr.Methods.Add(depAttr.Properties[^1].SetMethod);
        depAttr.Properties.Add(new PropertyDefinition("PublicRwProp", PropertyAttributes.None, module.TypeSystem.Int32)
        {
            GetMethod = new MethodDefinition("get_PublicRwProp", MethodAttributes.Public | MethodAttributes.SpecialName, module.TypeSystem.Int32)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_0), Instruction.Create(OpCodes.Ret) } },
            },
            SetMethod = new MethodDefinition("set_PublicRwProp", MethodAttributes.Public | MethodAttributes.SpecialName, module.TypeSystem.Void)
            {
                Parameters = { new ParameterDefinition("value", ParameterAttributes.None, module.TypeSystem.Int32) },
                Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
            },
        });
        depAttr.Methods.Add(depAttr.Properties[^1].GetMethod);
        depAttr.Methods.Add(depAttr.Properties[^1].SetMethod);

        assembly.Write(path);
        return path;
    }

    private static string BuildApp(string path, string corlibPath, string sysCorePath, string depPath)
    {
        using var corlib = ModuleDefinition.ReadModule(corlibPath);
        using var sysCore = ModuleDefinition.ReadModule(sysCorePath);
        using var dep = ModuleDefinition.ReadModule(depPath);
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("App", new Version(1, 0, 0, 0)), "App.dll", ModuleKind.Dll);
        var module = assembly.MainModule;

        var objRef = module.ImportReference(corlib.GetType("System.Object"));
        var objCtor = module.ImportReference(corlib.GetType("System.Object").Methods.First(m => m.IsConstructor));
        var valRef = module.ImportReference(corlib.GetType("System.ValueType"));
        var enumRef = module.ImportReference(corlib.GetType("System.Enum"));
        var attrRef = module.ImportReference(corlib.GetType("System.Attribute"));
        var attrCtor = module.ImportReference(corlib.GetType("System.Attribute").Methods.First(m => m.IsConstructor));
        var typeGetFromHandle = module.ImportReference(corlib.GetType("System.Type").Methods.First(m => m.Name == "GetTypeFromHandle"));
        var runClassCtor = module.ImportReference(corlib.GetType("System.Runtime.CompilerServices.RuntimeHelpers").Methods.First(m => m.Name == "RunClassConstructor"));
        var obsoleteCtor = module.ImportReference(corlib.GetType("System.ObsoleteAttribute").Methods.First(m => m.IsConstructor));
        var keyFileCtor = module.ImportReference(corlib.GetType("System.Reflection.AssemblyKeyFileAttribute").Methods.First(m => m.IsConstructor));
        var cgaCtor = module.ImportReference(corlib.GetType("System.Runtime.CompilerServices.CompilerGeneratedAttribute").Methods.First(m => m.IsConstructor));
        var isReadOnlyCtor = module.ImportReference(corlib.GetType("System.Runtime.CompilerServices.IsReadOnlyAttribute").Methods.First(m => m.IsConstructor));
        var tupleNamesCtor = module.ImportReference(corlib.GetType("System.Runtime.CompilerServices.TupleElementNamesAttribute").Methods.First(m => m.IsConstructor));
        var ienumType = corlib.GetType("System.Collections.Generic.IEnumerable`1");
        var vt2Type = corlib.GetType("System.ValueTuple`2");
        var vt2Ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, corlib.TypeSystem.Void);
        var vt2Inst = module.ImportReference(new GenericInstanceType(vt2Type) { GenericArguments = { module.TypeSystem.Int32, module.TypeSystem.Int32 } });
        var vt2CtorRef = module.ImportReference(new MethodReference(".ctor", module.TypeSystem.Void, vt2Inst)
        {
            HasThis = true,
            Parameters = { new ParameterDefinition(module.TypeSystem.Int32), new ParameterDefinition(module.TypeSystem.Int32) },
        });
        var emptyArrayType = corlib.GetType("System.EmptyArray`1");
        var emptyArrayInt = module.ImportReference(new GenericInstanceType(emptyArrayType) { GenericArguments = { module.TypeSystem.Int32 } });
        var emptyArrayValue = module.ImportReference(new FieldReference("Value", new ArrayType(module.TypeSystem.Int32), emptyArrayInt));
        var throwOor = module.ImportReference(corlib.GetType("System.ThrowHelper").Methods.First(m => m.Name == "ThrowArgumentOutOfRangeException"));
        var errorArgNull = module.ImportReference(sysCore.GetType("System.Linq.Error").Methods.First(m => m.Name == "ArgumentNull"));
        var bufferType = sysCore.GetType("System.Linq.Buffer`1");
        var bufferInt = module.ImportReference(new GenericInstanceType(bufferType) { GenericArguments = { module.TypeSystem.Int32 } });
        var ienumInt = module.ImportReference(new GenericInstanceType(ienumType) { GenericArguments = { module.TypeSystem.Int32 } });
        var bufferCtor = module.ImportReference(new MethodReference(".ctor", module.TypeSystem.Void, bufferInt)
        {
            HasThis = true,
            Parameters = { new ParameterDefinition(ienumInt) },
        });
        var bufferToArray = module.ImportReference(new MethodReference("ToArray", new ArrayType(module.TypeSystem.Int32), bufferInt) { HasThis = true });

        var depSecret = module.ImportReference(dep.GetType("Dep.SecretHelper"));
        var depPublic = module.ImportReference(dep.GetType("Dep.PublicHelper"));
        var sampleAttr = dep.GetType("Dep.SampleAttribute");
        var sampleAttrCtor = module.ImportReference(sampleAttr.Methods.First(m => m.IsConstructor));

        // 自身 Cpp2CS 占位类型
        var illegalAttr = new TypeDefinition("Cpp2CS", "Illegal", TypeAttributes.Public | TypeAttributes.Sealed, attrRef) { Methods = { DefaultCtor(module, attrCtor) } };
        module.Types.Add(illegalAttr);
        var unrecovered = new TypeDefinition("Cpp2CS", "Unrecovered", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, objRef);
        var unrecVal = new MethodDefinition("Value", MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Void);
        var unrecT = new GenericParameter("T", unrecVal);
        unrecVal.GenericParameters.Add(unrecT);
        unrecVal.ReturnType = unrecT;
        unrecVal.Parameters.Add(new ParameterDefinition("address", ParameterAttributes.None, module.TypeSystem.UInt64));
        unrecVal.Body.Instructions.Add(Instruction.Create(OpCodes.Ldnull));
        unrecVal.Body.Instructions.Add(Instruction.Create(OpCodes.Throw));
        unrecovered.Methods.Add(unrecVal);
        var unrecAt = new MethodDefinition("At", MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Void)
        {
            Parameters = { new ParameterDefinition("address", ParameterAttributes.None, module.TypeSystem.UInt64) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
        };
        unrecovered.Methods.Add(unrecAt);
        module.Types.Add(unrecovered);

        // Assembly-level attributes: KeyFile + invalid/valid named arguments
        var kfAttr = new CustomAttribute(keyFileCtor);
        kfAttr.ConstructorArguments.Add(new CustomAttributeArgument(module.TypeSystem.String, "secret.snk"));
        assembly.CustomAttributes.Add(kfAttr);
        var asmSampleAttr = new CustomAttribute(sampleAttrCtor);
        asmSampleAttr.Properties.Add(new CustomAttributeNamedArgument("WriteOnlyProp", new CustomAttributeArgument(module.TypeSystem.Int32, 1)));
        asmSampleAttr.Properties.Add(new CustomAttributeNamedArgument("InternalGetterProp", new CustomAttributeArgument(module.TypeSystem.Int32, 2)));
        asmSampleAttr.Properties.Add(new CustomAttributeNamedArgument("PublicRwProp", new CustomAttributeArgument(module.TypeSystem.Int32, 7)));
        assembly.CustomAttributes.Add(asmSampleAttr);

        // LegacyState enum with Obsolete(error: true) field
        var legacyEnum = new TypeDefinition("Sample", "LegacyState", TypeAttributes.Public | TypeAttributes.Sealed, enumRef);
        legacyEnum.Fields.Add(new FieldDefinition("value__", FieldAttributes.Public | FieldAttributes.SpecialName | FieldAttributes.RTSpecialName, module.TypeSystem.Int32));
        legacyEnum.Fields.Add(new FieldDefinition("Alive", FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.Literal | FieldAttributes.HasDefault, legacyEnum) { Constant = 0 });
        var deadField = new FieldDefinition("Dead", FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.Literal | FieldAttributes.HasDefault, legacyEnum) { Constant = 1 };
        var obsAttr = new CustomAttribute(obsoleteCtor);
        obsAttr.ConstructorArguments.Add(new CustomAttributeArgument(module.TypeSystem.String, "removed"));
        obsAttr.ConstructorArguments.Add(new CustomAttributeArgument(module.TypeSystem.Boolean, true));
        deadField.CustomAttributes.Add(obsAttr);
        legacyEnum.Fields.Add(deadField);
        legacyEnum.Fields.Add(new FieldDefinition("DeadAlias", FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.Literal | FieldAttributes.HasDefault, legacyEnum) { Constant = 1 });
        module.Types.Add(legacyEnum);

        // Sample.Widget
        var widget = new TypeDefinition("Sample", "Widget", TypeAttributes.Public | TypeAttributes.Class, objRef);
        widget.Methods.Add(DefaultCtor(module, objCtor));
        var typeSampleAttr = new CustomAttribute(sampleAttrCtor);
        typeSampleAttr.Properties.Add(new CustomAttributeNamedArgument("WriteOnlyProp", new CustomAttributeArgument(module.TypeSystem.Int32, 1)));
        typeSampleAttr.Properties.Add(new CustomAttributeNamedArgument("InternalGetterProp", new CustomAttributeArgument(module.TypeSystem.Int32, 2)));
        typeSampleAttr.Properties.Add(new CustomAttributeNamedArgument("PublicRwProp", new CustomAttributeArgument(module.TypeSystem.Int32, 7)));
        widget.CustomAttributes.Add(typeSampleAttr);

        // ValidProp & BrokenProp (for SourceReferences auto-property demotion test)
        var validField = new FieldDefinition("<ValidProp>k__BackingField", FieldAttributes.Private, module.TypeSystem.Int32);
        validField.CustomAttributes.Add(new CustomAttribute(cgaCtor.Resolve() != null ? cgaCtor : module.ImportReference(corlib.GetType("System.Runtime.CompilerServices.CompilerGeneratedAttribute").Methods[0])));
        widget.Fields.Add(validField);
        var validGet = new MethodDefinition("get_ValidProp", MethodAttributes.Public | MethodAttributes.SpecialName, module.TypeSystem.Int32);
        validGet.Body.Instructions.Add(Instruction.Create(OpCodes.Ldarg_0));
        validGet.Body.Instructions.Add(Instruction.Create(OpCodes.Ldfld, validField));
        validGet.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        widget.Methods.Add(validGet);
        widget.Properties.Add(new PropertyDefinition("ValidProp", PropertyAttributes.None, module.TypeSystem.Int32) { GetMethod = validGet });

        var brokenField = new FieldDefinition("<BrokenProp>k__BackingField", FieldAttributes.Private, module.TypeSystem.Int32);
        brokenField.CustomAttributes.Add(new CustomAttribute(cgaCtor));
        widget.Fields.Add(brokenField);
        var brokenGet = new MethodDefinition("get_BrokenProp", MethodAttributes.Public | MethodAttributes.SpecialName, module.TypeSystem.Int32);
        brokenGet.Body.Instructions.Add(Instruction.Create(OpCodes.Ldnull));
        brokenGet.Body.Instructions.Add(Instruction.Create(OpCodes.Throw));
        widget.Methods.Add(brokenGet);
        widget.Properties.Add(new PropertyDefinition("BrokenProp", PropertyAttributes.None, module.TypeSystem.Int32) { GetMethod = brokenGet });

        var writeFields = new MethodDefinition("WriteFields", MethodAttributes.Public, module.TypeSystem.Int32);
        writeFields.Body.Instructions.Add(Instruction.Create(OpCodes.Ldarg_0));
        writeFields.Body.Instructions.Add(Instruction.Create(OpCodes.Ldfld, brokenField));
        writeFields.Body.Instructions.Add(Instruction.Create(OpCodes.Ldarg_0));
        writeFields.Body.Instructions.Add(Instruction.Create(OpCodes.Ldfld, validField));
        writeFields.Body.Instructions.Add(Instruction.Create(OpCodes.Add));
        writeFields.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        widget.Methods.Add(writeFields);

        // IllegalMethod (for References stubbing)
        var illegalMethod = new MethodDefinition("IllegalMethod", MethodAttributes.Public, module.TypeSystem.Int32);
        illegalMethod.CustomAttributes.Add(new CustomAttribute(illegalAttr.Methods.First(m => m.IsConstructor)));
        illegalMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Ldc_I4_1));
        illegalMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Ldc_I4_2));
        illegalMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Add));
        illegalMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        widget.Methods.Add(illegalMethod);

        // RunAllTransforms: RunClassConstructor(SecretHelper/PublicHelper), EmptyArray.Value, ThrowHelper, Error.ArgumentNull, Buffer.ToArray, Unrecovered..ctor, Obsolete enum
        var runAll = new MethodDefinition("RunAll", MethodAttributes.Public | MethodAttributes.Static, new ArrayType(module.TypeSystem.Int32))
        {
            Parameters =
            {
                new ParameterDefinition("flag", ParameterAttributes.None, module.TypeSystem.Int32),
                new ParameterDefinition("seq", ParameterAttributes.None, ienumInt),
            },
        };
        var bufLocal = new VariableDefinition(bufferInt);
        runAll.Body.Variables.Add(bufLocal);
        runAll.Body.InitLocals = true;
        var il = runAll.Body.GetILProcessor();
        // RunClassConstructor(typeof(SecretHelper).TypeHandle) & typeof(PublicHelper).TypeHandle
        il.Emit(OpCodes.Ldtoken, depSecret);
        il.Emit(OpCodes.Call, runClassCtor);
        il.Emit(OpCodes.Ldtoken, depPublic);
        il.Emit(OpCodes.Call, runClassCtor);
        // Unrecovered.Value<object>(10)..ctor()
        var unrecObj = new GenericInstanceMethod(unrecVal) { GenericArguments = { objRef } };
        il.Emit(OpCodes.Ldc_I8, 10L);
        il.Emit(OpCodes.Call, unrecObj);
        il.Emit(OpCodes.Call, objCtor);
        // flag == 1 -> ThrowHelper
        var lbl1 = il.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Ldc_I4_1);
        il.Emit(OpCodes.Bne_Un, lbl1);
        il.Emit(OpCodes.Call, throwOor);
        il.Append(lbl1);
        // flag == 2 -> throw Error.ArgumentNull("seq")
        var lbl2 = il.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Ldc_I4_2);
        il.Emit(OpCodes.Bne_Un, lbl2);
        il.Emit(OpCodes.Ldstr, "seq");
        il.Emit(OpCodes.Call, errorArgNull);
        il.Emit(OpCodes.Throw);
        il.Append(lbl2);
        // flag == 3 -> Buffer<int>(seq).ToArray()
        var lbl3 = il.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Ldc_I4_3);
        il.Emit(OpCodes.Bne_Un, lbl3);
        il.Emit(OpCodes.Ldarg_1);
        il.Emit(OpCodes.Newobj, bufferCtor);
        il.Emit(OpCodes.Stloc, bufLocal);
        il.Emit(OpCodes.Ldloca, bufLocal);
        il.Emit(OpCodes.Call, bufferToArray);
        il.Emit(OpCodes.Ret);
        il.Append(lbl3);
        // flag == 4 -> return (int)LegacyState.Dead (Obsolete enum)
        var lbl4 = il.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Ldc_I4_4);
        il.Emit(OpCodes.Bne_Un, lbl4);
        il.Emit(OpCodes.Ldc_I4_1);
        il.Emit(OpCodes.Box, legacyEnum);
        il.Emit(OpCodes.Pop);
        var stateArg = new MethodDefinition("ReadObsoleteEnum", MethodAttributes.Public | MethodAttributes.Static, legacyEnum);
        stateArg.Body.Instructions.Add(Instruction.Create(OpCodes.Ldc_I4_1));
        stateArg.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        widget.Methods.Add(stateArg);
        il.Append(lbl4);
        // default -> return EmptyArray<int>.Value
        il.Emit(OpCodes.Ldsfld, emptyArrayValue);
        il.Emit(OpCodes.Ret);
        widget.Methods.Add(runAll);

        // Unpaired operator == without !=
        var opEq = new MethodDefinition("op_Equality", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.SpecialName, module.TypeSystem.Boolean)
        {
            Parameters = { new ParameterDefinition("a", ParameterAttributes.None, widget), new ParameterDefinition("b", ParameterAttributes.None, widget) },
            Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_0), Instruction.Create(OpCodes.Ret) } },
        };
        widget.Methods.Add(opEq);
        module.Types.Add(widget);

        // Sample.BoxNode`1<T> + Sample.GenericBox`1<T>
        var boxNode = new TypeDefinition("Sample", "BoxNode`1", TypeAttributes.Public | TypeAttributes.Sealed, valRef);
        var nodeT = new GenericParameter("T", boxNode);
        boxNode.GenericParameters.Add(nodeT);
        var boxItem = new FieldDefinition("Item", FieldAttributes.Public, nodeT);
        boxNode.Fields.Add(boxItem);
        module.Types.Add(boxNode);

        var genericBox = new TypeDefinition("Sample", "GenericBox`1", TypeAttributes.Public | TypeAttributes.Class, objRef);
        var boxT = new GenericParameter("T", genericBox);
        genericBox.GenericParameters.Add(boxT);
        genericBox.Methods.Add(DefaultCtor(module, objCtor));
        var boxNodeT = new GenericInstanceType(boxNode) { GenericArguments = { boxT } };
        var boxNodeObj = new GenericInstanceType(boxNode) { GenericArguments = { objRef } };
        var itemOnObj = module.ImportReference(new FieldReference("Item", boxNode.GenericParameters[0], boxNodeObj));
        var nodeVar = new VariableDefinition(boxNodeT);
        var makeNode = new MethodDefinition("MakeNode", MethodAttributes.Public, boxNodeT)
        {
            Body =
            {
                Variables = { nodeVar },
                InitLocals = true,
                Instructions = { Instruction.Create(OpCodes.Ldloca_S, nodeVar), Instruction.Create(OpCodes.Initobj, boxNodeT), Instruction.Create(OpCodes.Ldloc_0), Instruction.Create(OpCodes.Ret) },
            },
        };
        genericBox.Methods.Add(makeNode);

        var checkDefault = new MethodDefinition("CheckDefault", MethodAttributes.Public, module.TypeSystem.Boolean)
        {
            Parameters = { new ParameterDefinition("x", ParameterAttributes.None, boxT) },
        };
        var defVar = new VariableDefinition(boxT);
        var sharedVar = new VariableDefinition(boxNodeObj);
        checkDefault.Body.Variables.Add(defVar);
        checkDefault.Body.Variables.Add(sharedVar);
        checkDefault.Body.InitLocals = true;
        var gil = checkDefault.Body.GetILProcessor();
        gil.Emit(OpCodes.Ldarg_0);
        gil.Emit(OpCodes.Call, makeNode);
        gil.Emit(OpCodes.Stloc, sharedVar);
        gil.Emit(OpCodes.Ldarg_1);
        gil.Emit(OpCodes.Ldloca, defVar);
        gil.Emit(OpCodes.Initobj, boxT);
        gil.Emit(OpCodes.Ldloc, defVar);
        gil.Emit(OpCodes.Ceq);
        gil.Emit(OpCodes.Ldloc, sharedVar);
        gil.Emit(OpCodes.Ldfld, itemOnObj);
        gil.Emit(OpCodes.Ldnull);
        gil.Emit(OpCodes.Ceq);
        gil.Emit(OpCodes.And);
        gil.Emit(OpCodes.Ret);
        genericBox.Methods.Add(checkDefault);
        module.Types.Add(genericBox);

        // Interface partial tuple element names on base type list
        var iface = new TypeDefinition("Sample", "ITupleGeneric`1", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var ifaceT = new GenericParameter("T", iface);
        iface.GenericParameters.Add(ifaceT);
        var ifaceMethod = new MethodDefinition("Accept", MethodAttributes.Public | MethodAttributes.Abstract | MethodAttributes.Virtual | MethodAttributes.NewSlot, module.TypeSystem.Void)
        {
            Parameters = { new ParameterDefinition("value", ParameterAttributes.None, ifaceT) },
        };
        iface.Methods.Add(ifaceMethod);
        module.Types.Add(iface);

        var ifaceTupleInst = new GenericInstanceType(iface) { GenericArguments = { vt2Inst } };
        var impl = new TypeDefinition("Sample", "TupleImpl", TypeAttributes.Public | TypeAttributes.Class, objRef);
        impl.Interfaces.Add(new InterfaceImplementation(ifaceTupleInst));
        impl.Methods.Add(DefaultCtor(module, objCtor));
        var implMethod = new MethodDefinition("Accept", MethodAttributes.Public | MethodAttributes.Final | MethodAttributes.Virtual | MethodAttributes.NewSlot, module.TypeSystem.Void)
        {
            Parameters = { new ParameterDefinition("value", ParameterAttributes.None, vt2Inst) },
        };
        implMethod.Parameters[0].CustomAttributes.Add(new CustomAttribute(tupleNamesCtor)
        {
            ConstructorArguments =
            {
                new CustomAttributeArgument(new ArrayType(module.TypeSystem.String), new[]
                {
                    new CustomAttributeArgument(module.TypeSystem.String, null!),
                    new CustomAttributeArgument(module.TypeSystem.String, "NamedOnly"),
                }),
            },
        });
        implMethod.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        impl.Methods.Add(implMethod);
        module.Types.Add(impl);

        // SwitchCtor: switch(mode) -> this(x, y)
        var sw = new TypeDefinition("Sample", "SwitchCtor", TypeAttributes.Public | TypeAttributes.Class, objRef);
        var targetCtor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, module.TypeSystem.Void)
        {
            Parameters =
            {
                new ParameterDefinition("x", ParameterAttributes.None, module.TypeSystem.Int32),
                new ParameterDefinition("y", ParameterAttributes.None, module.TypeSystem.Int32),
            },
            Body = { Instructions = { Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Call, objCtor), Instruction.Create(OpCodes.Ret) } },
        };
        sw.Methods.Add(targetCtor);
        var mainCtor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, module.TypeSystem.Void)
        {
            Parameters = { new ParameterDefinition("mode", ParameterAttributes.None, module.TypeSystem.Int32) },
        };
        var vx = new VariableDefinition(module.TypeSystem.Int32);
        var vy = new VariableDefinition(module.TypeSystem.Int32);
        mainCtor.Body.Variables.Add(vx);
        mainCtor.Body.Variables.Add(vy);
        mainCtor.Body.InitLocals = true;
        var sil = mainCtor.Body.GetILProcessor();
        var arm1 = sil.Create(OpCodes.Ldc_I4_S, (sbyte)10);
        var armDef = sil.Create(OpCodes.Ldc_I4_S, (sbyte)30);
        var join = sil.Create(OpCodes.Ldarg_0);
        sil.Emit(OpCodes.Ldarg_1);
        sil.Emit(OpCodes.Switch, new[] { armDef, arm1 });
        sil.Emit(OpCodes.Br, armDef);
        sil.Append(arm1);
        sil.Emit(OpCodes.Stloc, vx);
        sil.Emit(OpCodes.Ldc_I4_S, (sbyte)20);
        sil.Emit(OpCodes.Stloc, vy);
        sil.Emit(OpCodes.Br, join);
        sil.Append(armDef);
        sil.Emit(OpCodes.Stloc, vx);
        sil.Emit(OpCodes.Ldc_I4_S, (sbyte)40);
        sil.Emit(OpCodes.Stloc, vy);
        sil.Append(join);
        sil.Emit(OpCodes.Ldloc, vx);
        sil.Emit(OpCodes.Ldloc, vy);
        sil.Emit(OpCodes.Call, targetCtor);
        sil.Emit(OpCodes.Ret);
        sw.Methods.Add(mainCtor);
        module.Types.Add(sw);

        // StructA & StructB for direct unrelated struct cast (non-readonly vs readonly)
        var structB = new TypeDefinition("Sample", "StructB", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, valRef);
        var bVal = new FieldDefinition("Value", FieldAttributes.Public, module.TypeSystem.Int32);
        structB.Fields.Add(bVal);
        var bRo = new MethodDefinition("ReadOnlyProbe", MethodAttributes.Public, module.TypeSystem.Int32)
        {
            Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_0), Instruction.Create(OpCodes.Ret) } },
        };
        structB.Methods.Add(bRo);
        module.Types.Add(structB);

        var structA = new TypeDefinition("Sample", "StructA", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, valRef);
        structA.Fields.Add(new FieldDefinition("Value", FieldAttributes.Public, module.TypeSystem.Int32));
        var readOther = new MethodDefinition("ReadOther", MethodAttributes.Public, module.TypeSystem.Int32)
        {
            Body = { Instructions = { Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Ldfld, bVal), Instruction.Create(OpCodes.Ret) } },
        };
        structA.Methods.Add(readOther);
        var roMethod = new MethodDefinition("ReadOnlyOther", MethodAttributes.Public, module.TypeSystem.Int32)
        {
            Body = { Instructions = { Instruction.Create(OpCodes.Ldarg_0), Instruction.Create(OpCodes.Call, bRo), Instruction.Create(OpCodes.Ret) } },
        };
        roMethod.CustomAttributes.Add(new CustomAttribute(isReadOnlyCtor));
        structA.Methods.Add(roMethod);
        module.Types.Add(structA);

        assembly.Write(path);
        return path;
    }

    private static void CheckExtendedLegalityTransforms(Assertions check, string root)
    {
        var input = Path.Combine(root, "case4-in");
        Directory.CreateDirectory(input);
        var corlibPath = Path.Combine(input, "mscorlib.dll");
        BuildCorlib(corlibPath, includeAwaiter: true, includeSpecialNames: true, makeUnsafePublic: true, includeAddByteOffset: true, externalRefName: null);
        using (var corlibAsm = AssemblyDefinition.ReadAssembly(corlibPath, new ReaderParameters { ReadWrite = true, InMemory = true }))
        {
            var cm = corlibAsm.MainModule;
            var objRef = cm.TypeSystem.Object;
            var env = new TypeDefinition("System", "Environment", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, objRef);
            var getTid = new MethodDefinition("get_CurrentManagedThreadId", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.SpecialName, cm.TypeSystem.Int32)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_1), Instruction.Create(OpCodes.Ret) } },
            };
            env.Methods.Add(getTid);
            env.Properties.Add(new PropertyDefinition("CurrentManagedThreadId", PropertyAttributes.None, cm.TypeSystem.Int32) { GetMethod = getTid });
            cm.Types.Add(env);

            var trace = new TypeDefinition("System.Diagnostics", "TraceEventCache", TypeAttributes.Public | TypeAttributes.BeforeFieldInit, objRef);
            trace.Methods.Add(DefaultCtor(cm, objRef));
            trace.Methods.Add(new MethodDefinition("GetThreadId", MethodAttributes.Assembly | MethodAttributes.Static, cm.TypeSystem.Int32)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_1), Instruction.Create(OpCodes.Ret) } },
            });
            cm.Types.Add(trace);
            corlibAsm.Write(corlibPath);
        }

        string BuildNsDep(string fileName, string ns, string uniqueName, bool includeSecret)
        {
            using var cMod = ModuleDefinition.ReadModule(corlibPath);
            var objRef = cMod.TypeSystem.Object;
            using var asm = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(Path.GetFileNameWithoutExtension(fileName), new Version(1, 0, 0, 0)), fileName, ModuleKind.Dll);
            var mod = asm.MainModule;
            var impObj = mod.ImportReference(objRef);

            var conflict = new TypeDefinition(ns, "Conflict", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, impObj);
            conflict.Methods.Add(new MethodDefinition("Ping", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Int32)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_1), Instruction.Create(OpCodes.Ret) } },
            });
            mod.Types.Add(conflict);

            var unique = new TypeDefinition(ns, uniqueName, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, impObj);
            unique.Methods.Add(new MethodDefinition("Pong", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Int32)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_2), Instruction.Create(OpCodes.Ret) } },
            });
            mod.Types.Add(unique);

            if (includeSecret)
            {
                var nsTrigger = new TypeDefinition("DepB", "Trigger", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, impObj);
                nsTrigger.Methods.Add(new MethodDefinition("Touch", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Int32)
                {
                    Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_3), Instruction.Create(OpCodes.Ret) } },
                });
                mod.Types.Add(nsTrigger);

                var secret = new TypeDefinition(ns, "Secret", TypeAttributes.NotPublic | TypeAttributes.Class, impObj);
                secret.Methods.Add(DefaultCtor(mod, impObj));
                secret.Fields.Add(new FieldDefinition("Hidden", FieldAttributes.Public, mod.TypeSystem.Int32));
                mod.Types.Add(secret);
            }

            var outPath = Path.Combine(input, fileName);
            asm.Write(outPath);
            return outPath;
        }

        var depAPath = BuildNsDep("DepA.dll", "DepA", "Unique", includeSecret: true);
        var depBPath = BuildNsDep("DepB.dll", "DepB", "UniqueB", includeSecret: false);

        var appPath = Path.Combine(input, "AppExt.dll");
        using (var cMod = ModuleDefinition.ReadModule(corlibPath))
        using (var aMod = ModuleDefinition.ReadModule(depAPath))
        using (var asm = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("AppExt", new Version(1, 0, 0, 0)), "AppExt.dll", ModuleKind.Dll))
        {
            var mod = asm.MainModule;
            var objRef = mod.ImportReference(cMod.TypeSystem.Object);
            var objCtor = mod.ImportReference(cMod.GetType("System.Object").Methods.First(m => m.IsConstructor));
            var traceTid = mod.ImportReference(cMod.GetType("System.Diagnostics.TraceEventCache").Methods.First(m => m.Name == "GetThreadId"));
            var pingA = mod.ImportReference(aMod.GetType("DepA", "Conflict").Methods.First(m => m.Name == "Ping"));
            var pongA = mod.ImportReference(aMod.GetType("DepA", "Unique").Methods.First(m => m.Name == "Pong"));
            var touchB = mod.ImportReference(aMod.GetType("DepB", "Trigger").Methods.First(m => m.Name == "Touch"));
            var secretType = mod.ImportReference(aMod.GetType("DepA", "Secret"));
            var secretField = mod.ImportReference(aMod.GetType("DepA", "Secret").Fields.First(f => f.Name == "Hidden"));

            var unrecovered = new TypeDefinition("Cpp2CS", "Unrecovered", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, objRef);
            var uVal = new MethodDefinition("Value", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Void);
            var uT = new GenericParameter("T", uVal);
            uVal.GenericParameters.Add(uT);
            uVal.ReturnType = uT;
            uVal.Parameters.Add(new ParameterDefinition("address", ParameterAttributes.None, mod.TypeSystem.UInt64));
            uVal.Body.Instructions.Add(Instruction.Create(OpCodes.Ldnull));
            uVal.Body.Instructions.Add(Instruction.Create(OpCodes.Throw));
            unrecovered.Methods.Add(uVal);
            var exRef = mod.ImportReference(cMod.GetType("System.Exception"));
            var uFail = new MethodDefinition("Fail", MethodAttributes.Public | MethodAttributes.Static, exRef)
            {
                Parameters = { new ParameterDefinition("address", ParameterAttributes.None, mod.TypeSystem.UInt64) },
                Body = { Instructions = { Instruction.Create(OpCodes.Ldnull), Instruction.Create(OpCodes.Ret) } },
            };
            unrecovered.Methods.Add(uFail);
            mod.Types.Add(unrecovered);

            var iface = new TypeDefinition("Sample", "IProp", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
            var ifaceGet = new MethodDefinition("get_Value", MethodAttributes.Public | MethodAttributes.Abstract | MethodAttributes.Virtual | MethodAttributes.NewSlot | MethodAttributes.SpecialName, mod.TypeSystem.Int32);
            iface.Methods.Add(ifaceGet);
            iface.Properties.Add(new PropertyDefinition("Value", PropertyAttributes.None, mod.TypeSystem.Int32) { GetMethod = ifaceGet });
            mod.Types.Add(iface);

            var marker = new TypeDefinition("Sample", "IMarker", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
            mod.Types.Add(marker);

            var cctorHost = new TypeDefinition("Sample", "CctorHost", TypeAttributes.Public | TypeAttributes.Class, objRef);
            var cctor = new MethodDefinition(".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, mod.TypeSystem.Void)
            {
                Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
            };
            cctorHost.Methods.Add(cctor);
            mod.Types.Add(cctorHost);

            var host = new TypeDefinition("Sample", "ExtHost", TypeAttributes.Public | TypeAttributes.Class, objRef);
            host.Interfaces.Add(new InterfaceImplementation(iface));
            host.Methods.Add(DefaultCtor(mod, objCtor));

            var dupParams = new MethodDefinition("DupDiscard", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Void)
            {
                Parameters =
                {
                    new ParameterDefinition("_", ParameterAttributes.None, mod.TypeSystem.Int32),
                    new ParameterDefinition("x", ParameterAttributes.None, mod.TypeSystem.Int32),
                    new ParameterDefinition("_", ParameterAttributes.None, mod.TypeSystem.Int32),
                },
                Body = { Instructions = { Instruction.Create(OpCodes.Ret) } },
            };
            host.Methods.Add(dupParams);

            var explGet = new MethodDefinition("Sample.IProp.get_Value",
                MethodAttributes.Private | MethodAttributes.Final | MethodAttributes.Virtual | MethodAttributes.HideBySig | MethodAttributes.NewSlot | MethodAttributes.SpecialName,
                mod.TypeSystem.Int32)
            {
                Overrides = { ifaceGet },
                Body = { Instructions = { Instruction.Create(OpCodes.Ldc_I4_5), Instruction.Create(OpCodes.Ret) } },
            };
            host.Methods.Add(explGet);

            var cmpIface = new MethodDefinition("CmpIface", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Boolean);
            var tpIface = new GenericParameter("T", cmpIface);
            tpIface.Constraints.Add(new GenericParameterConstraint(marker));
            cmpIface.GenericParameters.Add(tpIface);
            cmpIface.Parameters.Add(new ParameterDefinition("x", ParameterAttributes.None, tpIface));
            var dv1 = new VariableDefinition(tpIface);
            cmpIface.Body.Variables.Add(dv1);
            cmpIface.Body.InitLocals = true;
            var cil1 = cmpIface.Body.GetILProcessor();
            cil1.Emit(OpCodes.Ldarg_0);
            cil1.Emit(OpCodes.Ldloca, dv1);
            cil1.Emit(OpCodes.Initobj, tpIface);
            cil1.Emit(OpCodes.Ldloc, dv1);
            cil1.Emit(OpCodes.Ceq);
            cil1.Emit(OpCodes.Ret);
            host.Methods.Add(cmpIface);

            var cmpClass = new MethodDefinition("CmpClass", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Boolean);
            var tpClass = new GenericParameter("U", cmpClass) { Attributes = GenericParameterAttributes.ReferenceTypeConstraint };
            cmpClass.GenericParameters.Add(tpClass);
            cmpClass.Parameters.Add(new ParameterDefinition("x", ParameterAttributes.None, tpClass));
            var cil2 = cmpClass.Body.GetILProcessor();
            cil2.Emit(OpCodes.Ldarg_0);
            cil2.Emit(OpCodes.Ldnull);
            cil2.Emit(OpCodes.Ceq);
            cil2.Emit(OpCodes.Ret);
            host.Methods.Add(cmpClass);

            var useRefs = new MethodDefinition("UseCrossRefs", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Int32)
            {
                Body =
                {
                    Instructions =
                    {
                        Instruction.Create(OpCodes.Call, cctor),
                        Instruction.Create(OpCodes.Call, pingA),
                        Instruction.Create(OpCodes.Call, pongA),
                        Instruction.Create(OpCodes.Add),
                        Instruction.Create(OpCodes.Call, touchB),
                        Instruction.Create(OpCodes.Add),
                        Instruction.Create(OpCodes.Call, traceTid),
                        Instruction.Create(OpCodes.Add),
                        Instruction.Create(OpCodes.Ret),
                    },
                },
            };
            host.Methods.Add(useRefs);

            var brokenUnrec = new MethodDefinition("BrokenUnrec", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Int32)
            {
                Body =
                {
                    Instructions =
                    {
                        Instruction.Create(OpCodes.Ldc_I4, 42),
                        Instruction.Create(OpCodes.Conv_I8),
                        Instruction.Create(OpCodes.Call, new GenericInstanceMethod(uVal) { GenericArguments = { secretType } }),
                        Instruction.Create(OpCodes.Ldfld, secretField),
                        Instruction.Create(OpCodes.Ret),
                    },
                },
            };
            host.Methods.Add(brokenUnrec);

            var validUnrec = new MethodDefinition("ValidUnrec", MethodAttributes.Public | MethodAttributes.Static, mod.TypeSystem.Int32)
            {
                Body =
                {
                    Instructions =
                    {
                        Instruction.Create(OpCodes.Ldc_I4, 7),
                        Instruction.Create(OpCodes.Conv_I8),
                        Instruction.Create(OpCodes.Call, new GenericInstanceMethod(uVal) { GenericArguments = { mod.TypeSystem.Int32 } }),
                        Instruction.Create(OpCodes.Ldc_I4_1),
                        Instruction.Create(OpCodes.Add),
                        Instruction.Create(OpCodes.Ret),
                    },
                },
            };
            host.Methods.Add(validUnrec);

            mod.Types.Add(host);
            asm.Write(appPath);
        }

        var refs = Path.Combine(root, "case4-refs");
        SourceReferences.Prepare(appPath, input, refs);
        var sources = Decompilation.Decompile(Path.Combine(refs, "AppExt.dll"), refs, _ => true, assemblyAttributes: false, groupByName: true);
        var extText = sources.First(s => s.TypeName == "Sample.ExtHost").Source;

        check.True(!extText.Contains("(int _, int x, int _)", StringComparison.Ordinal) && extText.Contains("_2", StringComparison.Ordinal),
            "重复参数名 _ 消歧为不同标识符（正例）");
        check.True(extText.Contains("IProp.Value", StringComparison.Ordinal) && !extText.Contains("IProp.get_Value", StringComparison.Ordinal),
            "缺失 PropertyDefinition 的显式接口属性还原为属性语法（正例）");
        check.True(extText.Contains("EqualityComparer<T>.Default.Equals", StringComparison.Ordinal),
            "仅接口约束的类型参数 == default(T) 改写为 EqualityComparer<T>.Default.Equals（正例）");
        check.True(!extText.Contains("EqualityComparer<U>.Default.Equals", StringComparison.Ordinal),
            "带 class 约束的类型参数保留 == default/null 写法（反例）");
        check.True(extText.Contains("DepA.Conflict.Ping()", StringComparison.Ordinal),
            "多命名空间同名类型引用写成完全限定名（正例）");
        check.True(!extText.Contains("DepA.Unique.Pong()", StringComparison.Ordinal) && extText.Contains("Unique.Pong()", StringComparison.Ordinal),
            "无冲突的简单类型名保持短名（反例）");
        check.True(extText.Contains("Environment.CurrentManagedThreadId", StringComparison.Ordinal) && !extText.Contains("TraceEventCache", StringComparison.Ordinal),
            "TraceEventCache.GetThreadId 折回公开 CurrentManagedThreadId（正例）");
        check.True(extText.Contains("RunClassConstructor(typeof(", StringComparison.Ordinal) && extText.Contains("CctorHost).TypeHandle)", StringComparison.Ordinal) && !extText.Contains("_002Ecctor", StringComparison.Ordinal),
            "显式 .cctor 调用改写为 RuntimeHelpers.RunClassConstructor（正例）");
        check.True(extText.Contains("throw global::Cpp2CS.Unrecovered.Fail(", StringComparison.Ordinal) && !extText.Contains("Secret", StringComparison.Ordinal),
            "含外部不可访问成员的 Unrecovered 体退回 Unrecovered.Fail 占位（正例）");
        check.True(extText.Contains("Unrecovered.Value<int>(7uL) + 1", StringComparison.Ordinal),
            "可编译的 Unrecovered<int> 体保留原局部恢复语句（反例）");
    }

    private static MethodDefinition DefaultCtor(TypeReference voidType, TypeReference? baseType)
    {
        var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, voidType);
        if (baseType is not null)
        {
            ctor.Body.Instructions.Add(Instruction.Create(OpCodes.Ldarg_0));
            ctor.Body.Instructions.Add(Instruction.Create(OpCodes.Call, new MethodReference(".ctor", voidType, baseType) { HasThis = true }));
        }
        ctor.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        return ctor;
    }

    private static MethodDefinition DefaultCtor(ModuleDefinition module, TypeReference? baseType)
        => DefaultCtor(module.TypeSystem.Void, baseType);

    private static MethodDefinition DefaultCtor(ModuleDefinition module, MethodReference baseCtor)
    {
        var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, module.TypeSystem.Void);
        ctor.Body.Instructions.Add(Instruction.Create(OpCodes.Ldarg_0));
        ctor.Body.Instructions.Add(Instruction.Create(OpCodes.Call, baseCtor));
        ctor.Body.Instructions.Add(Instruction.Create(OpCodes.Ret));
        return ctor;
    }
}

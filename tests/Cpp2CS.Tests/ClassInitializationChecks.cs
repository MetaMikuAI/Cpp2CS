using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>类初始化触发规则、无静态构造声明的消去、标准库补入声明与显式初始化写出的正反例。</summary>
internal static class ClassInitializationChecks
{
    private sealed class TestLayouts : ITypeLayouts
    {
        private readonly Dictionary<TypeDef, TypeLayout> layouts = [];
        private readonly Dictionary<TypeDef, (int Size, int Alignment)> primitives = [];

        public void Primitive(TypeDef type, int size) => primitives[type] = (size, Math.Min(size, 8));

        public void Struct(TypeDef owner, TypeRef self, int size = 4)
        {
            layouts[owner] = new TypeLayout
            {
                Type = (DefinitionRef)self,
                InstanceSize = TypeLayout.ObjectHeaderSize + size,
                ActualSize = TypeLayout.ObjectHeaderSize + size,
                MinimumAlignment = Math.Min(size, 8),
                HasReferences = false,
                Fields = [],
                Statics = [],
                StaticSize = 0,
                ThreadStatics = [],
                FromMetadata = true,
            };
        }

        public void Statics(TypeDef owner, TypeRef self, params FieldDef[] fields)
        {
            var slots = fields.Select((field, i) => new FieldSlot(field, field.Type, i * 4)).ToArray();
            layouts[owner] = new TypeLayout
            {
                Type = (DefinitionRef)self,
                InstanceSize = TypeLayout.ObjectHeaderSize + 4,
                ActualSize = TypeLayout.ObjectHeaderSize + 4,
                MinimumAlignment = 4,
                HasReferences = false,
                Fields = [],
                Statics = slots,
                StaticSize = fields.Length * 4,
                ThreadStatics = [],
                FromMetadata = true,
            };
        }

        public TypeLayout? Of(DefinitionRef type) =>
            type.Arguments.Count == 0 && layouts.TryGetValue(type.Definition, out var layout) && layout.Type.Equals(type) ? layout : null;

        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) =>
            TrySizeAndAlignment(type) ?? throw new InvalidDataException($"测试类型 {type} 没有布局");

        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => type switch
        {
            DefinitionRef d when d.Arguments.Count == 0 && primitives.TryGetValue(d.Definition, out var size) => size,
            DefinitionRef d when d.Arguments.Count == 0 && layouts.TryGetValue(d.Definition, out var layout) =>
                (layout.InstanceSize - TypeLayout.ObjectHeaderSize, layout.MinimumAlignment),
            DefinitionRef d when d.Arguments.Count == 0 && !d.Definition.IsValueType => (8, 8),
            _ => null,
        };
    }

    private sealed class EmptyEnvironment : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => null;
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    private sealed class Fixture
    {
        public required ProgramModel Model { get; init; }
        public required ManagedTypes Types { get; init; }
        public required TypeDef RefInit { get; init; }
        public required TypeDef ValueInit { get; init; }
        public required TypeDef BaseInit { get; init; }
        public required TypeDef Derived { get; init; }
        public required TypeDef NoCtor { get; init; }
        public required TypeDef Other { get; init; }
        public required FieldDef RefStaticField { get; init; }
        public required MethodDef RefStaticMethod { get; init; }
        public required MethodDef RefInstanceMethod { get; init; }
        public required MethodDef RefCtor { get; init; }
        public required MethodDef ValueInstanceMethod { get; init; }
        public required MethodDef BaseCtor { get; init; }
        public required MethodDef DerivedCtor { get; init; }
        public required MethodDef OtherMethod { get; init; }
        public required FieldDef StaticField { get; init; }
    }

    public static void Run(Assertions check)
    {
        SupplementCases(check);
        SuppressionCases(check);
        TriggerCases(check);
        BoxedCases(check);
    }

    private static void SupplementCases(Assertions check)
    {
        var image = MinimalImage();
        var types = new List<TypeDef>();
        TypeDef AddType(string assembly, string ns, string name, bool valueType, TypeAttributes attributes)
        {
            var type = new TypeDef
            {
                Index = types.Count, Assembly = assembly, Namespace = ns, Name = name, Token = 0,
                Attributes = attributes, IsValueType = valueType, IsEnum = false,
            };
            types.Add(type);
            return type;
        }
        var corlib = new List<TypeDef>();
        string[] primitiveNames =
        [
            "Void", "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64",
            "Single", "Double", "IntPtr", "UIntPtr", "TypedReference", "RuntimeTypeHandle", "RuntimeFieldHandle", "RuntimeMethodHandle",
        ];
        var primitives = new Dictionary<string, TypeDef>(StringComparer.Ordinal);
        foreach (var name in primitiveNames)
        {
            var type = AddType("mscorlib.dll", "System", name, true, TypeAttributes.Public | TypeAttributes.Sealed);
            corlib.Add(type);
            primitives[name] = type;
        }
        var valueType = AddType("mscorlib.dll", "System", "ValueType", false, TypeAttributes.Public | TypeAttributes.Abstract);
        var objectType = AddType("mscorlib.dll", "System", "Object", false, TypeAttributes.Public);
        var stringType = AddType("mscorlib.dll", "System", "String", false, TypeAttributes.Public | TypeAttributes.Sealed);
        var runtimeHelpers = AddType("mscorlib.dll", "System.Runtime.CompilerServices", "RuntimeHelpers", false,
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
        var math = AddType("mscorlib.dll", "System", "Math", false, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        corlib.AddRange([valueType, objectType, stringType, runtimeHelpers, math]);
        math.BaseType = new DefinitionRef(objectType, []);
        valueType.BaseType = new DefinitionRef(objectType, []);
        stringType.BaseType = new DefinitionRef(objectType, []);
        runtimeHelpers.BaseType = new DefinitionRef(objectType, []);
        foreach (var type in primitives.Values) type.BaseType = new DefinitionRef(valueType, []);

        var driverType = AddType("Tests.dll", "Tests", "Driver", false, TypeAttributes.Public | TypeAttributes.Sealed);
        driverType.BaseType = new DefinitionRef(objectType, []);
        var methods = new List<MethodDef>();
        var driver = new MethodDef
        {
            Index = 0, Owner = driverType, Name = "Invoke", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1,
            ReturnType = new DefinitionRef(primitives["Void"], []),
        };
        methods.Add(driver);
        driverType.Methods = [driver];
        // Math 只剩下 Floor，其余被裁掉。
        var floor = new MethodDef
        {
            Index = 1, Owner = math, Name = "Floor", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1,
            ReturnType = new DefinitionRef(primitives["Double"], []), Parameters = [new ParameterDef("d", new DefinitionRef(primitives["Double"], []), ParameterAttributes.None, null, false)],
        };
        methods.Add(floor);
        math.Methods = [floor];

        var mscorlib = new AssemblyDef
        {
            Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new Version(4, 0, 0, 0),
            Culture = "", PublicKey = [], Types = corlib,
        };
        var tests = new AssemblyDef
        {
            Name = "Tests.dll", AssemblyName = "Tests", Version = new Version(1, 0, 0, 0),
            Culture = "", PublicKey = [], Types = [driverType],
        };
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = 31, Assemblies = [mscorlib, tests], Types = types, Methods = methods,
            Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var layouts = new TestLayouts();
        foreach (var (name, size) in new[] { ("Void", 0), ("Boolean", 1), ("Char", 2), ("SByte", 1), ("Byte", 1), ("Int16", 2), ("UInt16", 2),
                     ("Int32", 4), ("UInt32", 4), ("Int64", 8), ("UInt64", 8), ("Single", 4), ("Double", 8), ("IntPtr", 8), ("UIntPtr", 8),
                     ("RuntimeTypeHandle", 8), ("RuntimeFieldHandle", 8), ("RuntimeMethodHandle", 8) })
            if (size > 0) layouts.Primitive(primitives[name], size);
        var managed = new ManagedTypes(model, layouts);
        var run = managed.CorlibMethod("System.Runtime.CompilerServices.RuntimeHelpers", "RunClassConstructor", managed.RuntimeTypeHandle);
        check.True(run is { Method.IsSupplemental: true, Method.IsStatic: true }, "标准库补入 RuntimeHelpers.RunClassConstructor 声明");
        check.True(run is not null && run.Method.Owner.FullName == "System.Runtime.CompilerServices.RuntimeHelpers"
            && run.Method.Parameters.Count == 1 && run.Method.Parameters[0].Type.Equals(managed.RuntimeTypeHandle)
            && run.Method.ReturnType is DefinitionRef { Definition.Name: "Void" },
            "补入声明的所属类型、参数与返回类型");
        check.True(StandardLibrarySupplements.Applicable(managed).Any(m => m.Method.IsSupplemental),
            "适用清单枚举到补入声明");
        check.True(managed.CorlibMethod("System.Runtime.CompilerServices.RuntimeHelpers", "RunClassConstructor", managed.Int32) is null,
            "签名不符时不返回补入声明");

        check.True(managed.CorlibMethod("System.Math", "Floor", managed.Double)?.Method == floor, "元数据里还在的方法不补");
        check.True(managed.CorlibMethod("System.Math", "Truncate", managed.Double) is { Method: { IsSupplemental: true, IsStatic: true } } truncate && truncate.Method.ReturnType.Equals(managed.Double),
            "被裁掉的数值方法按公开签名补上");
        check.True(managed.CorlibMethod("System.Math", "Truncate", managed.Single) is null, "没有的重载不补");
        check.True(managed.CorlibMethod("System.BitConverter", "Int32BitsToSingle", managed.Int32) is null, "所在类型也不在时不补");

        var skeleton = new Skeleton(model, managed);
        // RunClassConstructor，以及 Math 除 Floor 之外的六个。
        check.Equal(7, skeleton.SupplementalMethods.Count, "骨架构造时挂入可适用的补入声明");
        var definition = skeleton.Method(run!.Method);
        check.True(!definition.HasBody && definition.ImplAttributes == Mono.Cecil.MethodImplAttributes.InternalCall,
            "补入声明是无方法体的 InternalCall 占位声明");
        check.True(definition.Parameters.Count == 1 && definition.ReturnType.FullName == "System.Void",
            "补入声明写出参数与返回类型签名");

        var body = new ManagedBody(new MethodRef(driver, [], []), [new ManagedBlock(0, [
            new ManagedCall(0, new ManagedInvocation(run, null, [new TypeHandleValue(managed.Object, managed.RuntimeTypeHandle, 64)], false), null),
            new ManagedReturn(4, null),
        ])]);
        new BodyEmitter(skeleton, managed).BuildInstance(body);

        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-classinit-" + Guid.NewGuid().ToString("N"));
        try
        {
            skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            var tokens = new[]
            {
                new PublishedCilVerifier.MethodToken(Skeleton.ImageFileName(driver.Owner.Assembly), checked((int)skeleton.Method(driver).MetadataToken.ToUInt32())),
                new PublishedCilVerifier.MethodToken(Skeleton.ImageFileName(run.Method.Owner.Assembly), checked((int)definition.MetadataToken.ToUInt32())),
            };
            var failures = PublishedCilVerifier.Check(directory, images, tokens);
            foreach (var (token, failure) in failures)
                check.True(false, $"补入声明写出 ILVerify 不合法 {token.Module} 0x{token.Token:x}：{failure.Detail}");
            check.Equal(0, failures.Count, "调用补入声明的骨架与补入声明通过 ILVerify");

            var runtime = new RecordingLowering(managed);
            var lowered = RuntimeOps.Of(OpKind.RunClassConstructor)!.Lower!(runtime, out var terminal);
            check.True(lowered && terminal is null && runtime.Statements.Count == 0,
                "紧随触发操作的显式初始化被吸收");
            runtime = new RecordingLowering(managed) { Initialize = false };
            lowered = RuntimeOps.Of(OpKind.RunClassConstructor)!.Lower!(runtime, out terminal);
            var explicitCall = runtime.Statements.OfType<ManagedCall>().SingleOrDefault();
            check.True(lowered && terminal is null && explicitCall is not null
                && explicitCall.Invocation.Method.Method.IsSupplemental && explicitCall.Invocation.Method.Method.IsStatic
                && explicitCall.Invocation.Arguments is [TypeHandleValue { Target: DefinitionRef target }]
                && target.Definition == driverType,
                "没有触发操作时写出显式 RuntimeHelpers.RunClassConstructor");
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }
    }

    private static void SuppressionCases(Assertions check)
    {
        var fixture = Build();
        var caller = new MethodRef(fixture.RefCtor, [], []);
        var noCtorFunction = Function(new Call(0, CallKind.Direct, Expr.C(0, 64)) { Arguments = [], Sources = [] });
        check.True(Effects(fixture, caller, noCtorFunction, null).Initializes(noCtorFunction.Blocks[0], 0, new DefinitionRef(fixture.NoCtor, [])),
            "无 .cctor 的封闭具体类型直接吸收显式初始化");
        // 实例有没有 .cctor 要到运行时才知道。
        foreach (var isMethod in new[] { false, true })
            check.True(!Effects(fixture, caller, noCtorFunction, null).Initializes(noCtorFunction.Blocks[0], 0, new GenericParameterRef("T", isMethod, 0)), "开放泛型参数的显式初始化保留");

        // 判空与随后的访问之间隔着显式初始化：没有 .cctor 时什么也不做，判空照样并入访问；有的话静态构造先执行，次序不能变。
        bool Absorbed(TypeRef owner)
        {
            var target = new Variable(Storage.Gpr(19), 0);
            var check = new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NullCheck, null), Arguments = [new Use(target, 64)], Sources = [Storage.Gpr(0)] };
            var function = Function(check, RunClassConstructorCall(4, owner), new Define(8, new Variable(Storage.Temp(1), 1), new Load(new Binary(BinOp.Add, new Use(target, 64), Expr.C(0x18, 64), 64), 32)));
            var values = ValueModel.Build(function, new EmptyEnvironment());
            TypeOracle oracle = new(fixture.Types, new ProgramFacts(new BaseFacts { Model = fixture.Model, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Itanium) }), caller, call => new CallShape(call, [], null), values);
            return new EffectAnalysis(values, oracle, caller, [], function.Blocks).Absorbed(function.Blocks[0], 1, SymTable.Resolve(values.Operands(check)[1]), null);
        }
        check.True(Absorbed(new DefinitionRef(fixture.NoCtor, [])), "判空越过没有 .cctor 的类型的显式初始化");
        check.True(!Absorbed(new DefinitionRef(fixture.RefInit, [])) && !Absorbed(new GenericParameterRef("T", false, 0)), "反例：有 .cctor 的类型、开放泛型参数的显式初始化可能执行别的代码");
        // 帧的模型里它也不会经已逃逸的地址写入。
        CallMemoryEffects memory = new(call => new(call, [], null), null!);
        check.True(!memory.WritesEscaped(RunClassConstructorCall(0, new DefinitionRef(fixture.NoCtor, []))) && memory.WritesEscaped(RunClassConstructorCall(0, new DefinitionRef(fixture.RefInit, []))), "没有 .cctor 的类型的显式初始化不写内存");
        Prelude(check);
    }

    /// <summary>派生类的构造函数内联之后只剩基类构造：分配与基类构造之间可以隔着什么也不做的显式初始化。</summary>
    private static void Prelude(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        const MethodAttributes special = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        var (ancestor, node, initialized) = (f.AddType("Tests.dll", "Base", TypeAttributes.Public), f.AddType("Tests.dll", "Node", TypeAttributes.Public), f.AddType("Tests.dll", "Initialized", TypeAttributes.Public));
        node.BaseType = new DefinitionRef(ancestor, []);
        var constructor = f.AddMethod(ancestor, ".ctor", special, f.Void, 0x06000011);
        f.AddMethod(initialized, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000012);
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000013);
        bool Found(TypeDef owner)
        {
            var created = new Variable(Storage.Gpr(0), 1);
            var type = new DefinitionRef(node, []);
            var allocation = new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NewObject, type), Arguments = [new Symbol(SymbolKind.Class, type)], Sources = [Storage.Gpr(0)], Results = [Storage.Gpr(0)], Defines = [created] };
            var function = Function(allocation, RunClassConstructorCall(4, new DefinitionRef(owner, [])),
                new Call(8, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(constructor, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(created, 64), Expr.C(0, 64)] });
            function.Renumber();
            var facts = f.BuildFacts([]);
            var method = new MethodRef(caller, [], []);
            var signature = facts.Abi.Machine(method, out _)!;
            var environment = new Cpp2CS.Recovery.MethodEnvironment(method, signature, new CallShapes(facts, facts.Abi, (_, _) => false)) { Layout = new([]) };
            var values = ValueModel.Build(function, environment);
            TypeOracle oracle = new(f.Types, facts, method, environment.Shape, values);
            var analysis = new Cpp2CS.Recovery.MethodAnalysis(method, 0, signature, function, new(), environment.Layout, values) { Environment = environment };
            return new InlinedConstructions(analysis, oracle).Find(allocation) is { Base.Method: var found } && found == constructor;
        }
        check.True(Found(node) && Found(initialized), "分配与基类构造之间隔着显式初始化也认得出来：能不能写成构造由模板证明决定");
    }

    private static void TriggerCases(Assertions check)
    {
        var fixture = Build();
        var refInit = new DefinitionRef(fixture.RefInit, []);
        var valueInit = new DefinitionRef(fixture.ValueInit, []);
        var baseInit = new DefinitionRef(fixture.BaseInit, []);
        var caller = new MethodRef(fixture.RefCtor, [], []);
        var staticField = new Symbol(SymbolKind.StaticFields, refInit);

        bool Check(string name, bool expected, TypeRef owner, MethodRef current, params (Stmt Statement, MethodRef? Callee)[] statements)
        {
            var block = new Block(0) { Statements = [.. statements.Select(s => s.Statement), new Return(0x100)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x200, CodeRegion.Managed, default), Blocks = [block] };
            var callees = new Dictionary<Call, MethodRef>(ReferenceEqualityComparer.Instance);
            foreach (var (statement, callee) in statements)
                if (callee is not null) callees[(Call)statement] = callee;
            var actual = Effects(fixture, current, function, callees).Initializes(block, 0, owner);
            check.Equal(expected, actual, name);
            return actual;
        }

        // 正例：静态字段读写、引用静态方法、引用 newobj、装箱、值类型实例方法、派生调用基类构造。
        Check("静态字段读取触发类初始化吸收", true, refInit, caller,
            (new Define(0x10, new Variable(Storage.Temp(0), 1), new Load(staticField, 32)), null));
        Check("静态字段写入触发类初始化吸收", true, refInit, caller,
            (new Store(0x10, staticField, Expr.C(1, 32)), null));
        Check("引用类型静态方法触发类初始化吸收", true, refInit, caller,
            (ManagedCall(0x10, new MethodRef(fixture.RefStaticMethod, [], [])), new MethodRef(fixture.RefStaticMethod, [], [])));
        Check("引用类型 newobj 触发类初始化吸收", true, refInit, caller,
            (new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.NewObject, refInit) }, null));
        Check("值类型装箱触发类初始化吸收", true, valueInit, caller,
            (new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.Box, valueInit) }, null));
        Check("值类型实例方法触发类初始化吸收", true, valueInit, caller,
            (ManagedCall(0x10, new MethodRef(fixture.ValueInstanceMethod, [], [])), new MethodRef(fixture.ValueInstanceMethod, [], [])));
        // 元数据 31 以前的生成器不在值类型实例方法的调用之前插检查，静态方法照旧。
        foreach (var (metadata, instance) in new[] { (27.0, false), (29.0, false), (31.0, true), (39.0, true) })
        {
            var versioned = Build(metadata);
            foreach (var (name, expected, callee) in new[] { ("值类型实例方法", instance, versioned.ValueInstanceMethod), ("引用类型静态方法", true, versioned.RefStaticMethod) })
            {
                var call = ManagedCall(0x10, new MethodRef(callee, [], []));
                var function = new MachineFunction { Entry = 0, Range = new(0, 0x200, CodeRegion.Managed, default), Blocks = [new Block(0) { Statements = [call, new Return(0x100)] }] };
                check.Equal(expected, Effects(versioned, new MethodRef(versioned.OtherMethod, [], []), function, new(ReferenceEqualityComparer.Instance) { [call] = new MethodRef(callee, [], []) })
                    .Initializes(function.Blocks[0], 0, new DefinitionRef(callee.Owner, [])), $"元数据 {metadata}：{name}是否触发类初始化");
            }
        }
        var derivedCtor = new MethodRef(fixture.DerivedCtor, [], []);
        Check("派生类构造函数调用基类构造函数触发基类初始化吸收", true, baseInit, derivedCtor,
            (ManagedCall(0x10, new MethodRef(fixture.BaseCtor, [], [])), new MethodRef(fixture.BaseCtor, [], [])));

        // 反例：值类型 newobj、引用实例方法、同类构造互调、本类 .cctor 内、中间隔着其他副作用。
        Check("值类型 newobj 不触发类初始化", false, valueInit, caller,
            (new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.NewObject, valueInit) }, null));
        Check("引用类型普通实例方法不触发类初始化", false, refInit, caller,
            (ManagedCall(0x10, new MethodRef(fixture.RefInstanceMethod, [], [])), new MethodRef(fixture.RefInstanceMethod, [], [])));
        var sameCtorCall = new MethodRef(fixture.RefCtor, [], []);
        Check("同类引用构造函数互调不触发本类初始化", false, refInit, caller,
            (ManagedCall(0x10, sameCtorCall), sameCtorCall));
        var cctorCaller = new MethodRef(fixture.RefInit.Methods.First(m => m.Name == ".cctor"), [], []);
        Check("本类 .cctor 内部调用不触发本类初始化", false, refInit, cctorCaller,
            (ManagedCall(0x10, new MethodRef(fixture.RefStaticMethod, [], [])), new MethodRef(fixture.RefStaticMethod, [], [])));
        Check("中间隔着其他副作用时保留显式初始化", false, refInit, caller,
            (ManagedCall(0x10, new MethodRef(fixture.OtherMethod, [], [])), new MethodRef(fixture.OtherMethod, [], [])),
            (new Define(0x20, new Variable(Storage.Temp(1), 1), new Load(staticField, 32)), null));

        // 判过空的对象再判一次不会抛出，不挡住后面的静态字段；对别的对象判空可能抛出，初始化要在它之前。
        foreach (var again in new[] { true, false })
        {
            Variable Held(int number) => new(Storage.Temp(number), 1);
            Define Read(ulong at, int number) => new(at, Held(number), new Load(new Binary(BinOp.Add, staticField, Expr.C((ulong)number * 8, 64), 64), 64));
            Call Test(ulong at, int number) => new(at, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NullCheck, null), Arguments = [new Use(Held(number), 64)], Sources = [Storage.Gpr(0)] };
            var function = Function(Read(0x8, 2), Read(0xc, 3), Test(0x10, 2), Test(0x18, again ? 2 : 3), new Define(0x20, new Variable(Storage.Temp(1), 1), new Load(staticField, 32)));
            check.Equal(again, Effects(fixture, caller, function, null).Initializes(function.Blocks[0], 3, refInit), again ? "已知非空的判空不挡住类初始化吸收" : "可能抛出的判空挡住类初始化吸收");
        }
    }

    private static Call ManagedCall(ulong address, MethodRef callee) =>
        new(address, CallKind.Direct, Expr.C(0, 64))
        {
            Arguments = [],
            Sources = [],
        };

    private static Call RunClassConstructorCall(ulong address, TypeRef owner) =>
        new(address, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.RunClassConstructor, owner) };

    private static MachineFunction Function(params Stmt[] statements) =>
        new()
        {
            Entry = 0, Range = new(0, 0x200, CodeRegion.Managed, default),
            Blocks = [new Block(0) { Statements = [.. statements, new Return(0x100)] }],
        };

    /// <summary>装箱的结果是否已知非空：值类型一定得到新对象，Nullable 与类型形参可能得到空引用。</summary>
    private static void BoxedCases(Assertions check)
    {
        var fixture = Build();
        var caller = new MethodRef(fixture.OtherMethod, [], []);
        var nullable = new TypeDef { Index = 9000, Assembly = "mscorlib.dll", Namespace = "System", Name = "Nullable`1", Token = 0, Attributes = TypeAttributes.Public, IsValueType = true, IsEnum = false };
        foreach (var (type, expected) in new (TypeRef, bool)[] { (new DefinitionRef(fixture.ValueInit, []), true), (new DefinitionRef(nullable, [fixture.Types.Int32]), false), (new GenericParameterRef("T", true, 0), false) })
        {
            var result = new Variable(Storage.Gpr(0), 1);
            var box = new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Box, type), Arguments = [new Symbol(SymbolKind.Class, type), new FrameAddress(-32)], Defines = [result], Results = [Storage.Gpr(0)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x200, CodeRegion.Managed, default), Blocks = [new Block(0) { Statements = [box, new Return(0x100)] }] };
            var values = ValueModel.Build(function, new EmptyEnvironment());
            TypeOracle oracle = new(fixture.Types, new ProgramFacts(new BaseFacts { Model = fixture.Model, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Itanium) }), caller, call => new CallShape(call, [], null), values);
            check.Equal(expected, new EffectAnalysis(values, oracle, caller, [], function.Blocks).KnownNonNull(function.Blocks[0], 1, values.Syms.Result(box, 0, 64)), $"装箱的结果已知非空：{type}");
        }
    }

    private static EffectAnalysis Effects(Fixture fixture, MethodRef caller, MachineFunction function, Dictionary<Call, MethodRef>? callees)
    {
        var values = ValueModel.Build(function, new EmptyEnvironment());
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = fixture.Model,
            RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Itanium),
        });
        TypeOracle oracle = new(fixture.Types, facts, caller,
            call => new CallShape(call, callees is not null && callees.TryGetValue(call, out var callee) ? [callee] : [], null),
            values);
        return new EffectAnalysis(values, oracle, caller, [], function.Blocks);
    }

    private static Fixture Build(double metadataVersion = 31)
    {
        var image = MinimalImage();
        var types = new List<TypeDef>();
        TypeDef AddType(string assembly, string ns, string name, bool valueType, TypeAttributes attributes)
        {
            var type = new TypeDef
            {
                Index = types.Count, Assembly = assembly, Namespace = ns, Name = name, Token = 0,
                Attributes = attributes, IsValueType = valueType, IsEnum = false,
            };
            types.Add(type);
            return type;
        }
        var corlib = new List<TypeDef>();
        string[] primitiveNames =
        [
            "Void", "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64",
            "Single", "Double", "IntPtr", "UIntPtr", "TypedReference", "RuntimeTypeHandle", "RuntimeFieldHandle", "RuntimeMethodHandle",
        ];
        var primitives = new Dictionary<string, TypeDef>(StringComparer.Ordinal);
        foreach (var name in primitiveNames)
        {
            var type = AddType("mscorlib.dll", "System", name, true, TypeAttributes.Public | TypeAttributes.Sealed);
            corlib.Add(type);
            primitives[name] = type;
        }
        var valueType = AddType("mscorlib.dll", "System", "ValueType", false, TypeAttributes.Public | TypeAttributes.Abstract);
        var objectType = AddType("mscorlib.dll", "System", "Object", false, TypeAttributes.Public);
        var stringType = AddType("mscorlib.dll", "System", "String", false, TypeAttributes.Public | TypeAttributes.Sealed);
        var runtimeHelpers = AddType("mscorlib.dll", "System.Runtime.CompilerServices", "RuntimeHelpers", false,
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
        corlib.AddRange([valueType, objectType, stringType, runtimeHelpers]);
        valueType.BaseType = new DefinitionRef(objectType, []);
        stringType.BaseType = new DefinitionRef(objectType, []);
        runtimeHelpers.BaseType = new DefinitionRef(objectType, []);
        foreach (var type in primitives.Values) type.BaseType = new DefinitionRef(valueType, []);

        var refInit = AddType("Tests.dll", "Tests", "RefInit", false, TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var valueInit = AddType("Tests.dll", "Tests", "ValueInit", true,
            TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
        var baseInit = AddType("Tests.dll", "Tests", "BaseInit", false, TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var derived = AddType("Tests.dll", "Tests", "Derived", false, TypeAttributes.Public);
        var noCtor = AddType("Tests.dll", "Tests", "NoCtor", false, TypeAttributes.Public);
        var other = AddType("Tests.dll", "Tests", "Other", false, TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var testsTypes = new List<TypeDef> { refInit, valueInit, baseInit, derived, noCtor, other };
        refInit.BaseType = new DefinitionRef(objectType, []);
        valueInit.BaseType = new DefinitionRef(valueType, []);
        baseInit.BaseType = new DefinitionRef(objectType, []);
        derived.BaseType = new DefinitionRef(baseInit, []);
        noCtor.BaseType = new DefinitionRef(objectType, []);
        other.BaseType = new DefinitionRef(objectType, []);

        var methods = new List<MethodDef>();
        var fields = new List<FieldDef>();
        MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes, TypeRef? returnType = null)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = 0, Attributes = attributes,
                ImplAttributes = 0, Slot = -1, ReturnType = returnType ?? new DefinitionRef(primitives["Void"], []),
            };
            methods.Add(method);
            owner.Methods = [.. owner.Methods, method];
            return method;
        }
        var voidType = new DefinitionRef(primitives["Void"], []);
        var cctorAttributes = MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        AddMethod(refInit, ".cctor", cctorAttributes);
        AddMethod(refInit, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        var refStaticMethod = AddMethod(refInit, "Static", MethodAttributes.Public | MethodAttributes.Static);
        var refInstanceMethod = AddMethod(refInit, "Instance", MethodAttributes.Public);
        var refCtor = refInit.Methods.First(m => m.Name == ".ctor");
        AddMethod(valueInit, ".cctor", cctorAttributes);
        var valueInstance = AddMethod(valueInit, "Step", MethodAttributes.Public);
        AddMethod(baseInit, ".cctor", cctorAttributes);
        var baseCtor = AddMethod(baseInit, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        var derivedCtor = AddMethod(derived, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        var otherMethod = AddMethod(other, "Touch", MethodAttributes.Public | MethodAttributes.Static);

        var staticField = new FieldDef
        {
            Index = 0, Owner = refInit, Name = "Counter", Type = new DefinitionRef(primitives["Int32"], []),
            Attributes = FieldAttributes.Private | FieldAttributes.Static, Offset = 0,
        };
        fields.Add(staticField);
        refInit.Fields = [staticField];

        var mscorlib = new AssemblyDef
        {
            Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new Version(4, 0, 0, 0),
            Culture = "", PublicKey = [], Types = corlib,
        };
        var tests = new AssemblyDef
        {
            Name = "Tests.dll", AssemblyName = "Tests", Version = new Version(1, 0, 0, 0),
            Culture = "", PublicKey = [], Types = testsTypes,
        };
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = metadataVersion, Assemblies = [mscorlib, tests], Types = types, Methods = methods,
            Fields = fields, RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var layouts = new TestLayouts();
        foreach (var (name, size) in new[] { ("Void", 0), ("Boolean", 1), ("Char", 2), ("SByte", 1), ("Byte", 1), ("Int16", 2), ("UInt16", 2),
                     ("Int32", 4), ("UInt32", 4), ("Int64", 8), ("UInt64", 8), ("Single", 4), ("Double", 8), ("IntPtr", 8), ("UIntPtr", 8),
                     ("RuntimeTypeHandle", 8), ("RuntimeFieldHandle", 8), ("RuntimeMethodHandle", 8) })
            if (size > 0) layouts.Primitive(primitives[name], size);
        layouts.Struct(valueInit, new DefinitionRef(valueInit, []));
        layouts.Statics(refInit, new DefinitionRef(refInit, []), staticField);
        layouts.Statics(other, new DefinitionRef(other, []),
            new FieldDef { Index = 1, Owner = other, Name = "Marker", Type = new DefinitionRef(primitives["Int32"], []), Attributes = FieldAttributes.Static, Offset = 0 });
        var managed = new ManagedTypes(model, layouts);
        return new Fixture
        {
            Model = model, Types = managed, RefInit = refInit, ValueInit = valueInit, BaseInit = baseInit,
            Derived = derived, NoCtor = noCtor, Other = other, RefStaticField = staticField,
            RefStaticMethod = refStaticMethod, RefInstanceMethod = refInstanceMethod, RefCtor = refCtor,
            ValueInstanceMethod = valueInstance, BaseCtor = baseCtor, DerivedCtor = derivedCtor,
            OtherMethod = otherMethod, StaticField = staticField,
        };
    }

    private static ImageDocument MinimalImage()
    {
        var bytes = new byte[120];
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(16), 3);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(18), 183);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(20), 1);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(32), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(52), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(54), 56);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(56), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(64), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(68), 4);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(96), 120);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(104), 120);
        return ImageDocument.Parse(bytes);
    }

    private sealed class RecordingLowering(ManagedTypes types) : IRuntimeLowering
    {
        public ManagedTypes Types => types;
        public Call Call { get; } = new(0, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.RunClassConstructor, null) };
        public RuntimeOp Op => Call.Op!;
        public TypeRef? ClassOperand { get; } = new DefinitionRef(types.Model.Types.First(t => t.Name == "Driver"), []);
        public IReadOnlyList<Sym> Arguments => [];
        public Sym Result => throw new NotSupportedException();
        public Sym ResultAt(int index) => throw new NotSupportedException();
        public bool InFault => throw new NotSupportedException();
        public bool Initialize { get; init; } = true;
        public List<ManagedStatement> Statements { get; } = [];
        public ManagedTypes TypesValue => types;

        public bool InitializesNext(TypeRef owner) => Initialize;
        public void Emit(ManagedStatement statement) => Statements.Add(statement);
        public ManagedValue Input(int index) => throw new NotSupportedException();
        public void Assign(int index, ManagedValue value) => throw new NotSupportedException();
        public TypeRef? TypeOf(Sym sym) => throw new NotSupportedException();
        public LocalValue Local(Sym sym, TypeRef type) => throw new NotSupportedException();
        public LocalValue Temporary(TypeRef type) => throw new NotSupportedException();
        public ManagedValue Field(ManagedValue receiver, FieldRef field) => throw new NotSupportedException();
        public void AwaitConstruction() => throw new NotSupportedException();
        public bool Absorb(Sym target) => throw new NotSupportedException();
        public bool KnownNonNull(Sym target) => throw new NotSupportedException();
        public bool AbsorbBounds(Sym index, Sym length) => throw new NotSupportedException();
        public bool InCatchOf(Sym exception) => throw new NotSupportedException();
        public MethodRef? ExceptionConstructor(string fullName) => throw new NotSupportedException();
        public bool IsCurrent(MethodRef target) => false;
        public ManagedValue Hole(string reason, TypeRef? type) => throw new NotSupportedException();
        public Sym? ClassOwner(Sym klass) => throw new NotSupportedException();
    }
}

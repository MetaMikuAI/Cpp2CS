using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;
using Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>只读字段写入、不可访问调用与字段访问证明的正反例。</summary>
internal static class ReadonlyAccessChecks
{
    public static void Run(Assertions check)
    {
        InitOnlyEmission(check);
        SolverInverse(check);
        PendingCallProof(check);
        UnusedPendingRead(check);
        AccessorProofAndEmission(check);
        ComposedProof(check);
    }

    private sealed class Layouts : ITypeLayouts
    {
        private readonly Dictionary<TypeDef, TypeLayout> layouts = [];
        private readonly Dictionary<TypeDef, int> primitives = [];

        public void Primitive(TypeDef type, int size) => primitives[type] = size;

        public void Struct(TypeDef type, TypeRef self, params (FieldDef Field, TypeRef Type, int Size, int Offset)[] fields)
        {
            var slots = fields.OrderBy(f => f.Offset).Select(f => new FieldSlot(f.Field, f.Type, TypeLayout.ObjectHeaderSize + f.Offset)).ToArray();
            var size = fields.Length == 0 ? 1 : fields.Max(f => f.Offset + f.Size);
            layouts[type] = new TypeLayout
            {
                Type = (DefinitionRef)self,
                InstanceSize = TypeLayout.ObjectHeaderSize + size,
                ActualSize = TypeLayout.ObjectHeaderSize + size,
                MinimumAlignment = size >= 8 ? 8 : size >= 4 ? 4 : size >= 2 ? 2 : 1,
                HasReferences = false,
                Fields = slots,
                Statics = [],
                StaticSize = 0,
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
            DefinitionRef d when d.Arguments.Count == 0 && primitives.TryGetValue(d.Definition, out var size) => (size, Math.Min(size, 8)),
            DefinitionRef d when d.Arguments.Count == 0 && layouts.TryGetValue(d.Definition, out var layout) =>
                (layout.InstanceSize - TypeLayout.ObjectHeaderSize, layout.MinimumAlignment),
            DefinitionRef d when d.Arguments.Count == 0 && !d.Definition.IsValueType => (8, 8),
            _ => null,
        };
    }

    private sealed class Fixture
    {
        public required ProgramModel Model { get; init; }
        public required ManagedTypes Types { get; init; }
        public required Skeleton Skeleton { get; init; }
        public required DefinitionRef Pair { get; init; }
        public required DefinitionRef Box { get; init; }
        public required DefinitionRef Worker { get; init; }
        public required DefinitionRef Caller { get; init; }
        public required FieldDef PairFirst { get; init; }
        public required FieldDef PairSecond { get; init; }
        public required FieldDef BoxReadonly { get; init; }
        public required FieldDef WorkerSecret { get; init; }
        public required FieldDef WorkerFlags { get; init; }
        public required FieldDef WorkerBadFlags { get; init; }
        public required FieldDef WorkerSmall { get; init; }
        public required FieldDef WorkerSmallSigned { get; init; }
        public required MethodDef PairCtorDirect { get; init; }
        public required MethodDef PairCtorLocal { get; init; }
        public required MethodDef PairMake { get; init; }
        public required MethodDef PairMakeBad { get; init; }
        public required MethodDef WorkerPrivate { get; init; }
        public required MethodDef WorkerCallPrivate { get; init; }
        public required MethodDef WorkerOther { get; init; }
        public required MethodDef WorkerGetValue { get; init; }
        public required MethodDef WorkerGetFlag { get; init; }
        public required MethodDef WorkerGetSmall { get; init; }
        public required MethodDef WorkerGetSmallBad { get; init; }
        public required MethodDef WorkerGetBadFlag { get; init; }
        public required MethodDef CallerWriteExternal { get; init; }
        public required MethodDef CallerReadExternal { get; init; }
        public required MethodDef CallerDirectPrivate { get; init; }
        public required MethodDef CallerCallPublic { get; init; }
        public required MethodDef CallerProvenCall { get; init; }
        public required MethodDef CallerAccessValue { get; init; }
        public required MethodDef CallerAccessFlag { get; init; }
        public required MethodDef CallerAccessSmall { get; init; }
        public required MethodDef CallerUseFactory { get; init; }
        public required MethodDef CallerProvenCompose { get; init; }
        public required Dictionary<string, MethodDef> Methods { get; init; }
    }

    private static Fixture Build()
    {
        var image = MinimalImage();
        var layouts = new Layouts();
        var types = new List<TypeDef>();
        var fields = new List<FieldDef>();
        var methods = new List<MethodDef>();
        var byName = new Dictionary<string, MethodDef>();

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
        FieldDef AddField(TypeDef owner, string name, TypeRef type, int offset, FieldAttributes attributes)
        {
            var field = new FieldDef { Index = fields.Count, Owner = owner, Name = name, Type = type, Attributes = attributes, Offset = offset };
            fields.Add(field);
            owner.Fields = [.. owner.Fields, field];
            return field;
        }
        MethodDef AddMethod(TypeDef owner, string key, string name, MethodAttributes attributes, TypeRef returnType, params ParameterDef[] parameters)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = 0, Attributes = attributes,
                ImplAttributes = 0, Slot = -1, ReturnType = returnType, Parameters = parameters,
            };
            methods.Add(method);
            owner.Methods = [.. owner.Methods, method];
            if (key.Length > 0) byName[key] = method;
            return method;
        }

        var corlib = new List<TypeDef>();
        var sizes = new Dictionary<string, int>
        {
            ["Boolean"] = 1, ["Char"] = 2, ["SByte"] = 1, ["Byte"] = 1, ["Int16"] = 2, ["UInt16"] = 2,
            ["Int32"] = 4, ["UInt32"] = 4, ["Int64"] = 8, ["UInt64"] = 8, ["Single"] = 4, ["Double"] = 8,
            ["IntPtr"] = 8, ["UIntPtr"] = 8, ["RuntimeTypeHandle"] = 8, ["RuntimeFieldHandle"] = 8, ["RuntimeMethodHandle"] = 8,
            ["TypedReference"] = 0, ["Void"] = 0,
        };
        var primitives = new Dictionary<string, TypeDef>();
        foreach (var name in sizes.Keys)
        {
            var type = AddType("mscorlib.dll", "System", name, true, TypeAttributes.Public | TypeAttributes.Sealed);
            corlib.Add(type);
            primitives[name] = type;
            if (sizes[name] > 0) layouts.Primitive(type, sizes[name]);
        }
        var valueType = AddType("mscorlib.dll", "System", "ValueType", false, TypeAttributes.Public | TypeAttributes.Abstract);
        var objectType = AddType("mscorlib.dll", "System", "Object", false, TypeAttributes.Public);
        var stringType = AddType("mscorlib.dll", "System", "String", false, TypeAttributes.Public | TypeAttributes.Sealed);
        var nre = AddType("mscorlib.dll", "System", "NullReferenceException", false, TypeAttributes.Public);
        corlib.AddRange([valueType, objectType, stringType, nre]);
        TypeRef Ref(TypeDef t) => new DefinitionRef(t, []);
        valueType.BaseType = Ref(objectType);
        stringType.BaseType = Ref(objectType);
        nre.BaseType = Ref(objectType);
        foreach (var type in primitives.Values) type.BaseType = Ref(valueType);

        var int32 = Ref(primitives["Int32"]);
        var int64 = Ref(primitives["Int64"]);
        var uint16 = Ref(primitives["UInt16"]);
        var int16 = Ref(primitives["Int16"]);
        var boolean = Ref(primitives["Boolean"]);
        var voidType = new PrimitiveRef("void");

        var pair = AddType("Tests.dll", "Tests", "Pair", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var box = AddType("Tests.dll", "Tests", "Box", false, TypeAttributes.Public);
        var worker = AddType("Tests.dll", "Tests", "Worker", false, TypeAttributes.Public);
        var caller = AddType("Tests.dll", "Tests", "Caller", false, TypeAttributes.Public | TypeAttributes.Sealed);
        pair.BaseType = Ref(valueType);
        box.BaseType = Ref(objectType);
        worker.BaseType = Ref(objectType);
        caller.BaseType = Ref(objectType);
        DefinitionRef pairRef = new(pair, []), boxRef = new(box, []), workerRef = new(worker, []), callerRef = new(caller, []);

        var pairFirst = AddField(pair, "first", int32, 0, FieldAttributes.Private | FieldAttributes.InitOnly);
        var pairSecond = AddField(pair, "second", int32, 4, FieldAttributes.Private | FieldAttributes.InitOnly);
        var boxReadonly = AddField(box, "readonlyValue", int32, 0x10, FieldAttributes.Private | FieldAttributes.InitOnly);
        var workerSecret = AddField(worker, "secret", int32, 0x10, FieldAttributes.Private);
        var workerFlags = AddField(worker, "flags", int32, 0x14, FieldAttributes.Private);
        var workerBadFlags = AddField(worker, "badFlags", int32, 0x18, FieldAttributes.Private);
        var workerSmall = AddField(worker, "small", uint16, 0x1c, FieldAttributes.Private);
        var workerSmallSigned = AddField(worker, "smallSigned", int16, 0x20, FieldAttributes.Private);

        AddMethod(nre, "", ".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
            new PrimitiveRef("void"));

        const MethodAttributes instance = MethodAttributes.Public | MethodAttributes.HideBySig;
        var ctorAttrs = MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        var pairCtorDirect = AddMethod(pair, "PairCtor", ".ctor", ctorAttrs, voidType, new ParameterDef("value", int32, 0, null, false));
        var pairCtorLocal = AddMethod(pair, "PairCtorLocal", ".ctor", ctorAttrs, voidType, new ParameterDef("value", int64, 0, null, false));
        var pairMake = AddMethod(pair, "PairMake", "Make", MethodAttributes.Public | MethodAttributes.Static, pairRef,
            new ParameterDef("a", int32, 0, null, false), new ParameterDef("b", int32, 0, null, false));
        var pairMakeBad = AddMethod(pair, "PairMakeBad", "MakeBad", MethodAttributes.Public | MethodAttributes.Static, pairRef,
            new ParameterDef("a", int32, 0, null, false), new ParameterDef("b", int32, 0, null, false));

        var workerPrivate = AddMethod(worker, "WorkerPrivate", "Private", MethodAttributes.Private | MethodAttributes.HideBySig | MethodAttributes.Static, voidType);
        var workerCallPrivate = AddMethod(worker, "WorkerCallPrivate", "CallPrivate", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.Static, voidType);
        var workerOther = AddMethod(worker, "WorkerOther", "Other", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.Static, voidType);
        var workerGetValue = AddMethod(worker, "WorkerGetValue", "get_Value", instance, int32);
        var workerGetFlag = AddMethod(worker, "WorkerGetFlag", "get_Flag", instance, boolean);
        var workerGetSmall = AddMethod(worker, "WorkerGetSmall", "get_Small", instance, int32);
        var workerGetSmallBad = AddMethod(worker, "WorkerGetSmallBad", "get_SmallBad", instance, int32);
        var workerGetBadFlag = AddMethod(worker, "WorkerGetBadFlag", "get_BadFlag", instance, boolean);

        var callerWriteExternal = AddMethod(caller, "CallerWriteExternal", "WriteExternal", MethodAttributes.Public | MethodAttributes.Static, voidType,
            new ParameterDef("box", boxRef, 0, null, false), new ParameterDef("value", int32, 0, null, false));
        var callerReadExternal = AddMethod(caller, "CallerReadExternal", "ReadExternal", MethodAttributes.Public | MethodAttributes.Static, int32,
            new ParameterDef("box", boxRef, 0, null, false));
        var callerDirectPrivate = AddMethod(caller, "CallerDirectPrivate", "DirectPrivate", MethodAttributes.Public | MethodAttributes.Static, voidType);
        var callerCallPublic = AddMethod(caller, "CallerCallPublic", "CallPublic", MethodAttributes.Public | MethodAttributes.Static, voidType);
        var callerProvenCall = AddMethod(caller, "CallerProvenCall", "ProvenCall", MethodAttributes.Public | MethodAttributes.Static, voidType);
        var callerAccessValue = AddMethod(caller, "CallerAccessValue", "AccessValue", MethodAttributes.Public | MethodAttributes.Static, int32,
            new ParameterDef("worker", workerRef, 0, null, false));
        var callerAccessFlag = AddMethod(caller, "CallerAccessFlag", "AccessFlag", MethodAttributes.Public | MethodAttributes.Static, boolean,
            new ParameterDef("worker", workerRef, 0, null, false));
        var callerAccessSmall = AddMethod(caller, "CallerAccessSmall", "AccessSmall", MethodAttributes.Public | MethodAttributes.Static, int32,
            new ParameterDef("worker", workerRef, 0, null, false));
        var callerUseFactory = AddMethod(caller, "CallerUseFactory", "UseFactory", MethodAttributes.Public | MethodAttributes.Static, pairRef,
            new ParameterDef("a", int32, 0, null, false), new ParameterDef("b", int32, 0, null, false));
        var callerProvenCompose = AddMethod(caller, "CallerProvenCompose", "ProvenCompose", MethodAttributes.Public | MethodAttributes.Static, pairRef,
            new ParameterDef("a", int32, 0, null, false), new ParameterDef("b", int32, 0, null, false));

        layouts.Struct(pair, pairRef, (pairFirst, int32, 4, 0), (pairSecond, int32, 4, 4));

        var mscorlib = new AssemblyDef { Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new Version(4, 0, 0, 0), Culture = "", PublicKey = [], Types = corlib };
        var tests = new AssemblyDef { Name = "Tests.dll", AssemblyName = "Tests", Version = new Version(1, 0, 0, 0), Culture = "", PublicKey = [], Types = [pair, box, worker, caller] };
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = 31, Assemblies = [mscorlib, tests], Types = types, Methods = methods,
            Fields = fields, RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        return new Fixture
        {
            Model = model, Types = new ManagedTypes(model, layouts), Skeleton = new Skeleton(model),
            Pair = pairRef, Box = boxRef, Worker = workerRef, Caller = callerRef,
            PairFirst = pairFirst, PairSecond = pairSecond, BoxReadonly = boxReadonly,
            WorkerSecret = workerSecret, WorkerFlags = workerFlags, WorkerBadFlags = workerBadFlags, WorkerSmall = workerSmall, WorkerSmallSigned = workerSmallSigned,
            PairCtorDirect = pairCtorDirect, PairCtorLocal = pairCtorLocal, PairMake = pairMake, PairMakeBad = pairMakeBad,
            WorkerPrivate = workerPrivate, WorkerCallPrivate = workerCallPrivate, WorkerOther = workerOther,
            WorkerGetValue = workerGetValue, WorkerGetFlag = workerGetFlag, WorkerGetSmall = workerGetSmall,
            WorkerGetSmallBad = workerGetSmallBad, WorkerGetBadFlag = workerGetBadFlag,
            CallerWriteExternal = callerWriteExternal, CallerReadExternal = callerReadExternal, CallerDirectPrivate = callerDirectPrivate,
            CallerCallPublic = callerCallPublic, CallerProvenCall = callerProvenCall, CallerAccessValue = callerAccessValue,
            CallerAccessFlag = callerAccessFlag, CallerAccessSmall = callerAccessSmall, CallerUseFactory = callerUseFactory,
            CallerProvenCompose = callerProvenCompose, Methods = byName,
        };
    }

    private static ManagedBody Body(MethodDef method, params ManagedStatement[] statements) =>
        new(new MethodRef(method, [], []), [new ManagedBlock(0, statements)]);

    private static Mono.Cecil.Cil.MethodBody Emit(Fixture fixture, ManagedBody body)
    {
        var emitted = new BodyEmitter(fixture.Skeleton, fixture.Types).BuildInstance(body);
        var method = fixture.Skeleton.Method(body.Method.Method);
        method.Body = emitted;
        return emitted;
    }

    private static void Published(Assertions check, Fixture fixture, string name,
        IReadOnlyList<(MethodDef Method, string Label)> positive, IReadOnlyList<(MethodDef Method, string Label, string Marker)> negative, (MethodDef Method, string Marker)? without = null)
    {
        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-readonly-" + Guid.NewGuid().ToString("N"));
        try
        {
            fixture.Skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            PublishedCilVerifier.MethodToken Token(MethodDef method) =>
                new(Skeleton.ImageFileName(method.Owner.Assembly), checked((int)fixture.Skeleton.Method(method).MetadataToken.ToUInt32()));
            var failures = PublishedCilVerifier.Check(directory, images, positive.Select(p => Token(p.Method)));
            foreach (var (token, failure) in failures)
                check.True(false, $"{name} 正例 ILVerify 不合法 {token.Module} 0x{token.Token:x}：{failure.Detail}");
            check.Equal(0, failures.Count, $"{name} 正例全部通过 ILVerify");
            foreach (var (method, label, marker) in negative)
            {
                var failed = PublishedCilVerifier.Check(directory, images, [Token(method)]);
                check.True(failed.Count == 1 && failed.Values.Single().Detail.Contains(marker) && !(without is var (excluded, mark) && excluded == method && failed.Values.Single().Detail.Contains(mark)),
                    $"{name} 反例{label}被 ILVerify 拒绝（{marker}）" + (failed.Count == 1 ? $"：{failed.Values.Single().Detail}" : $"：失败数 {failed.Count}"));
            }
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }
    }

    private static void InitOnlyEmission(Assertions check)
    {
        var fixture = Build();
        var types = fixture.Types;
        var int32 = types.Int32;
        var owner = new TypeDef { Index = 950, Name = "ReadonlyOwner", Namespace = "Tests", Assembly = "Tests.dll", Token = 0, Attributes = TypeAttributes.Public, IsValueType = true, IsEnum = false };
        var other = new TypeDef { Index = 951, Name = "ReadonlyOther", Namespace = "Tests", Assembly = "Tests.dll", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var instanceField = new FieldDef { Index = 950, Owner = owner, Name = "value", Type = int32, Attributes = FieldAttributes.Private | FieldAttributes.InitOnly, Offset = 0 };
        var staticField = new FieldDef { Index = 951, Owner = owner, Name = "shared", Type = int32, Attributes = FieldAttributes.Private | FieldAttributes.InitOnly | FieldAttributes.Static, Offset = 0 };
        MethodDef Declared(TypeDef type, string name, bool isStatic) => new()
        {
            Index = 950, Owner = type, Name = name, Token = 0, Slot = -1,
            Attributes = MethodAttributes.Public | (isStatic ? MethodAttributes.Static : 0), ImplAttributes = 0,
        };
        var instanceCtor = Declared(owner, ".ctor", false);
        var staticCtor = Declared(owner, ".cctor", true);
        var otherCtor = Declared(other, ".ctor", false);
        check.True(BodyBuilder.IsOwnerInitializer(instanceCtor, instanceField) && BodyBuilder.IsOwnerInitializer(staticCtor, staticField)
            && !BodyBuilder.IsOwnerInitializer(instanceCtor, staticField) && !BodyBuilder.IsOwnerInitializer(staticCtor, instanceField)
            && !BodyBuilder.IsOwnerInitializer(otherCtor, instanceField), "只读字段只在所属类型的对应构造函数中可直接写入");
        var pairThis = new ArgumentValue(-1, new ByRefRef(fixture.Pair), 64);
        var directValue = new ArgumentValue(0, int32, 32);
        var direct = Body(fixture.PairCtorDirect,
            new ManagedStore(0, new FieldValue(pairThis, new(fixture.PairFirst, fixture.Pair), int32, 32), directValue),
            new ManagedStore(4, new FieldValue(pairThis, new(fixture.PairSecond, fixture.Pair), int32, 32), directValue),
            new ManagedReturn(8, null));
        Emit(fixture, direct);
        check.True(fixture.Skeleton.Method(fixture.PairCtorDirect).Body.Instructions.Any(i => i.OpCode == Mono.Cecil.Cil.OpCodes.Stfld),
            "所属类型构造函数直接写只读字段写成 stfld");
        var local = new LocalValue(new Variable(Storage.Temp(0), 1), fixture.Pair, types.ValueWidth(fixture.Pair));
        var longValue = new ArgumentValue(0, types.Int64, 64);
        var localWrite = Body(fixture.PairCtorLocal,
            new ManagedAssignment(0, local, new ComposedValue(fixture.Pair, [])),
            new ManagedStore(0, new FieldValue(local, new(fixture.PairFirst, fixture.Pair), int32, 32),
                new ConversionValue(ConvKind.Truncate, longValue, int32, 32)),
            new ManagedReturn(8, null));
        Emit(fixture, localWrite);
        check.True(fixture.Skeleton.Method(fixture.PairCtorLocal).Body.Instructions.Any(i => i.OpCode == Mono.Cecil.Cil.OpCodes.Stfld),
            "构造局部副本写只读字段写成 stfld");
        var box = new ArgumentValue(0, fixture.Box, 64);
        var externalWrite = Body(fixture.CallerWriteExternal,
            new ManagedStore(0, new FieldValue(box, new(fixture.BoxReadonly, fixture.Box), int32, 32), new ArgumentValue(1, int32, 32)),
            new ManagedReturn(4, null));
        Emit(fixture, externalWrite);
        Published(check, fixture, "只读字段",
            [(fixture.PairCtorDirect, "所属类型构造函数直接写 this")],
            [(fixture.PairCtorLocal, "构造函数写局部副本", "InitOnly"), (fixture.CallerWriteExternal, "外部类型写只读字段", "FieldAccess")]);

        // 写只读静态字段与取它的地址，ILVerify 报的是同一类错误，说明里要分得开。
        var shared = new Mono.Cecil.FieldDefinition("shared", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static | Mono.Cecil.FieldAttributes.InitOnly, fixture.Skeleton.Method(fixture.CallerAccessValue).ReturnType);
        fixture.Skeleton.Method(fixture.WorkerOther).DeclaringType.Fields.Add(shared);
        Raw(fixture.CallerCallPublic, Instruction.Create(OpCodes.Ldsflda, shared), Instruction.Create(OpCodes.Pop));
        Raw(fixture.CallerProvenCall, Instruction.Create(OpCodes.Ldc_I4_1), Instruction.Create(OpCodes.Stsfld, shared));
        Published(check, fixture, "只读静态字段", [], [(fixture.CallerCallPublic, "取地址", "InitOnly ldsflda"), (fixture.CallerProvenCall, "写入", "InitOnly")], (fixture.CallerProvenCall, "ldsflda"));

        void Raw(MethodDef method, params Instruction[] instructions)
        {
            var definition = fixture.Skeleton.Method(method);
            definition.Body = new(definition);
            foreach (var instruction in instructions.Append(Instruction.Create(OpCodes.Ret))) definition.Body.Instructions.Add(instruction);
        }
    }

    private static void SolverInverse(Assertions check)
    {
        var terms = new TermTable();
        var formal = terms.Atom(AtomKind.Formal, "p", 32);
        var small = terms.Atom(AtomKind.Formal, "s", 8);
        Term Trial(Term template, Term caller, out Solver solver)
        {
            solver = new Solver(terms);
            return solver.Unify(template, caller) ? (solver.Bound(formal) ?? solver.Bound(small) ?? terms.Zero64) : terms.Constant(0x7f, 32);
        }
        check.True(Trial(terms.Binary(BinOp.Add, formal, terms.Constant(8, 32), 32), terms.Constant(13, 32), out var solver) == terms.Constant(5, 32),
            "常量加法反解形参");
        check.True(Trial(terms.Binary(BinOp.Sub, formal, terms.Constant(8, 32), 32), terms.Constant(13, 32), out solver) == terms.Constant(21, 32),
            "常量减法反解形参");
        check.True(Trial(terms.Binary(BinOp.Mul, formal, terms.Constant(3, 32), 32), terms.Constant(21, 32), out solver) == terms.Constant(7, 32),
            "常量乘法整除反解形参");
        check.True(Trial(terms.Binary(BinOp.Shl, formal, terms.Constant(2, 32), 32), terms.Constant(20, 32), out solver) == terms.Constant(5, 32),
            "常量左移反解形参");
        check.True(Trial(terms.Convert(ConvKind.ZeroExtend, small, 32), terms.Constant(200, 32), out solver) == terms.Constant(200, 8),
            "零扩展反解形参");
        check.True(Trial(terms.Convert(ConvKind.ZeroExtend, small, 32), terms.Constant(0x100, 32), out solver) == terms.Constant(0x7f, 32),
            "零扩展高位非零不反解");
        check.True(Trial(terms.Binary(BinOp.Mul, formal, terms.Constant(4, 32), 32), terms.Constant(2, 32), out solver) == terms.Constant(0x7f, 32),
            "常量乘法无解时拒绝");
        var identity = terms.Binary(BinOp.Add, terms.Atom(AtomKind.Argument, 0, 64), terms.Atom(AtomKind.Formal, "offset", 64), 64);
        var identitySolver = new Solver(terms);
        check.True(identitySolver.Unify(identity, terms.Atom(AtomKind.Argument, 0, 64))
            && identitySolver.Bound(terms.Atom(AtomKind.Formal, "offset", 64)) == terms.Constant(0, 64), "地址加偏移等于原地址时偏移为零");
    }

    private static ManagedBody Declared(ManagedBody body)
    {
        var definition = body.Method.Method;
        var used = body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)))
            .SelectMany(ManagedValues.Walk).OfType<ArgumentValue>().Where(a => a.Index >= 0).GroupBy(a => a.Index).ToDictionary(g => g.Key, g => g.First().Type);
        if (used.Count == 0 || definition.Parameters.Count > used.Keys.Max()) return body;
        definition.Parameters = Enumerable.Range(0, used.Keys.Max() + 1)
            .Select(i => new ParameterDef($"p{i}", used.TryGetValue(i, out var type) ? type : new PrimitiveRef("int"), 0, null, false)).ToList();
        return body;
    }

    private static TemplateResult Prove(Fixture fixture, MethodDef callerDefinition, ManagedBody body, Func<MethodRef, MethodRecoveryResult?> summaries)
    {
        var caller = new MethodRef(callerDefinition, [], []);
        body = body with { Method = caller };
        var evidence = new InlineEvidence(fixture.Types, caller, summaries);
        return new InlineProof(fixture.Types, caller, summaries, evidence).Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0);
    }

    private static void PendingCallProof(Assertions check)
    {
        var fixture = Build();
        var types = fixture.Types;
        var worker = new MethodRef(fixture.WorkerPrivate, [], []);
        var wrapper = new MethodRef(fixture.WorkerCallPrivate, [], []);
        var other = new MethodRef(fixture.WorkerOther, [], []);
        var wrapperBody = new ManagedBody(wrapper,
            [new(0, [new ManagedCall(0, new ManagedInvocation(worker, null, [], false), null), new ManagedReturn(4, null)])]);
        var otherBody = new ManagedBody(other,
            [new(0, [new ManagedReturn(0, null)])]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested.Equals(wrapper) ? new(wrapper, 0, wrapperBody, [])
            : requested.Equals(other) ? new(other, 0, otherBody, []) : null;
        var pending = Body(fixture.CallerProvenCall,
            new ManagedCall(0, new ManagedInvocation(worker, null, [], false), null)
            { Pending = new PendingAccess(0, "内存 调用 Worker.Private 对调用方不可访问", false) },
            new ManagedReturn(4, null));
        var recovered = Prove(fixture, fixture.CallerProvenCall, pending, Summary);
        var calls = recovered.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().ToArray();
        check.True(recovered.Holes.Count == 0 && calls.Any(c => c.Inlined && c.Invocation.Method.Equals(wrapper))
            && calls.All(c => c.Invocation.Method.Equals(wrapper)), "不可访问调用的可访问包装模板证明并折回");
        Emit(fixture, recovered.Body);
        check.True(fixture.Skeleton.Method(fixture.CallerProvenCall).Body.Instructions.Any(i =>
            i.Operand is Mono.Cecil.MethodReference m && m.Name == "CallPrivate"), "折回后的调用指向可访问包装方法");
        var direct = Body(fixture.CallerDirectPrivate,
            new ManagedCall(0, new ManagedInvocation(worker, null, [], false), null), new ManagedReturn(4, null));
        Emit(fixture, direct);
        var publicCall = Body(fixture.CallerCallPublic,
            new ManagedCall(0, new ManagedInvocation(wrapper, null, [], false), null), new ManagedReturn(4, null));
        Emit(fixture, publicCall);
        Published(check, fixture, "不可访问调用",
            [(fixture.CallerProvenCall, "包装折回"), (fixture.CallerCallPublic, "直接可访问调用")],
            [(fixture.CallerDirectPrivate, "直接调用私有方法", "MethodAccess")]);
        var evidence = new InlineEvidence(types, new MethodRef(fixture.CallerProvenCall, [], []), Summary);
        var candidates = evidence.CallCandidates(worker, fixture.Worker).Select(m => m.Method).ToArray();
        check.True(candidates.Contains(fixture.WorkerCallPrivate) && candidates.Contains(fixture.WorkerOther)
            && candidates.Contains(fixture.WorkerPrivate) && !candidates.Contains(fixture.PairCtorDirect),
            "调用候选枚举声明类型上的非构造方法");
        var baseType = new TypeDef { Index = 900, Name = "SlotBase", Namespace = "Tests", Assembly = "Tests.dll", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var derivedType = new TypeDef { Index = 901, Name = "SlotDerived", Namespace = "Tests", Assembly = "Tests.dll", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var otherType = new TypeDef { Index = 902, Name = "SlotOther", Namespace = "Tests", Assembly = "Tests.dll", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        derivedType.BaseType = new DefinitionRef(baseType, []);
        MethodDef Virtual(TypeDef owner, int slot) => new()
        {
            Index = 900 + slot, Owner = owner, Name = "Run", Token = 0, Slot = slot,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot, ImplAttributes = 0,
        };
        var baseVirtual = Virtual(baseType, 0);
        var derivedVirtual = Virtual(derivedType, 0);
        var otherVirtual = Virtual(otherType, 0);
        check.True(Joint.SameSlot(baseVirtual, derivedVirtual) && !Joint.SameSlot(baseVirtual, otherVirtual),
            "虚表槽相同且类型有继承关系才是同一槽");
    }

    /// <summary>读出的值没有人用时，不可访问的字段不用读，只留下接收者的判空。</summary>
    private static void UnusedPendingRead(Assertions check)
    {
        var fixture = Build();
        var types = fixture.Types;
        var worker = new ArgumentValue(0, fixture.Worker, 64);
        FieldValue Hidden(TypeRef type) => new(worker, new FieldRef(fixture.WorkerSecret, fixture.Worker), type, 64) { Pending = new PendingAccess(0, "内存 字段 Worker.secret 对调用方不可访问", false) };
        // 返回没有证明、原样留下的读取个数，以及有没有对接收者判空。
        (int Left, bool Checked) Read(ManagedValue value, bool used)
        {
            var local = new LocalValue(new Variable(Storage.Temp(0), 1), types.Int32, 32);
            var result = Prove(fixture, fixture.CallerProvenCall, Body(fixture.CallerProvenCall, new ManagedAssignment(0, local, value), new ManagedReturn(4, used ? local : null)), _ => null);
            var remaining = result.Body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk).Count(v => v is FieldValue { Unfolded: true });
            return (remaining, result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCheck>().Any(c => c.Condition is ComparisonValue { Condition: Cond.Eq, Left: ArgumentValue { Index: 0 } }));
        }
        var embedded = new FieldValue(Hidden(fixture.Pair), new FieldRef(fixture.PairFirst, fixture.Pair), types.Int32, 32);
        check.Equal((0, true), Read(Hidden(types.Int32), used: false), "没有人用的不可访问字段只留下判空");
        check.Equal((0, true), Read(embedded, used: false), "读的是不可访问字段里内嵌结构体的一个字段时同样");
        check.True(Read(embedded, used: true) is { Left: > 0 }, "反例：读出的值有人用时留洞");
        var behind = new FieldValue(Hidden(fixture.Box), new FieldRef(fixture.BoxReadonly, fixture.Box), types.Int32, 32);
        check.True(Read(behind, used: false) is { Left: > 0 }, "反例：中间隔着对象引用时，它为空也会抛出，不能省掉这次读取");
    }

    private static void AccessorProofAndEmission(Assertions check)
    {
        var fixture = Build();
        var types = fixture.Types;
        var workerRef = fixture.Worker;
        var int32 = types.Int32;
        var boolean = types.Boolean;
        check.True(types.WideningInteger(types.UInt16, int32) && types.WideningInteger(types.Int16, int32)
            && !types.WideningInteger(int32, types.Int16) && !types.WideningInteger(types.String, int32),
            "扩展整数只接受更窄的整数字段");
        var self = new ArgumentValue(-1, workerRef, 64);
        var secret = new FieldRef(fixture.WorkerSecret, workerRef);
        var flags = new FieldRef(fixture.WorkerFlags, workerRef);
        var badFlags = new FieldRef(fixture.WorkerBadFlags, workerRef);
        var small = new FieldRef(fixture.WorkerSmall, workerRef);
        var smallSigned = new FieldRef(fixture.WorkerSmallSigned, workerRef);
        MethodRecoveryResult? Summary(MethodRef requested)
        {
            ManagedValue Read(FieldRef field, TypeRef type, int width, ManagedValue receiver) => new FieldValue(receiver, field, type, width);
            var method = requested.Method;
            if (method == fixture.WorkerGetValue)
                return new(requested, 0, new(requested, [new(0, [new ManagedReturn(0, Read(secret, int32, 32, self))])]), []);
            if (method == fixture.WorkerGetFlag)
                return new(requested, 0, new(requested, [new(0, [new ManagedReturn(0,
                    new ComparisonValue(Cond.Ne, Read(flags, int32, 32, self), new ConstantValue(0, int32, 32), boolean))])]), []);
            if (method == fixture.WorkerGetSmall)
                return new(requested, 0, new(requested, [new(0, [new ManagedReturn(0,
                    new ConversionValue(ConvKind.ZeroExtend, Read(small, types.UInt16, 16, self), int32, 32))])]), []);
            if (method == fixture.WorkerGetSmallBad)
                return new(requested, 0, new(requested, [new(0, [new ManagedReturn(0,
                    new ConversionValue(ConvKind.ZeroExtend, Read(smallSigned, types.Int16, 16, self), int32, 32))])]), []);
            if (method == fixture.WorkerGetBadFlag)
                return new(requested, 0, new(requested, [new(0, [new ManagedReturn(0,
                    new ComparisonValue(Cond.Ne, Read(badFlags, int32, 32, self), new ConstantValue(1, int32, 32), boolean))])]), []);
            return null;
        }
        var callerRef = new MethodRef(fixture.CallerAccessValue, [], []);
        var evidence = new InlineEvidence(types, callerRef, Summary);
        var prover = new InlineProof(types, callerRef, Summary, evidence);
        var exact = prover.Accessor(secret, int32, false, workerRef);
        var flagAccessor = prover.Accessor(flags, int32, false, workerRef);
        var widened = prover.Accessor(small, int32, false, workerRef);
        check.True(exact is { BoolTest: false } && exact.Method.Method == fixture.WorkerGetValue, "精确字段访问器可证明");
        check.True(flagAccessor is { BoolTest: true } && flagAccessor.Method.Method == fixture.WorkerGetFlag, "非零布尔访问器可证明");
        check.True(widened is { BoolTest: false } && widened.Method.Method == fixture.WorkerGetSmall, "整数零扩展访问器可证明");
        var getter = new MethodRef(fixture.WorkerGetValue, [], []);
        FieldAccessor? Replaced(ManagedBody? published) => new InlineProof(types, callerRef, Summary, new InlineEvidence(types, callerRef, Summary),
            new Dictionary<MethodRef, ReplacedTemplate> { [getter] = new(Summary(getter)!.Body!, published) }).Accessor(secret, int32, false, workerRef);
        var published = Summary(getter)!.Body! with { };
        check.True(Replaced(published) is { ProofBody: { } proof } && ReferenceEquals(proof, published), "访问器以换用的发布体为依据");
        check.True(Replaced(null) is null && Replaced(new(getter, [new(0, [new ManagedReturn(0, new ConstantValue(0, int32, 32))])])) is null,
            "撤回的访问器和发布体不是单一字段访问的访问器都不再使用");
        var fresh = new InlineEvidence(types, callerRef, Summary);
        var negativeProver = new InlineProof(types, callerRef, Summary, fresh);
        check.True(negativeProver.Accessor(smallSigned, int32, false, workerRef) is null, "扩展方式不匹配的访问器拒绝");
        check.True(negativeProver.Accessor(badFlags, int32, false, workerRef) is null, "非零常量的布尔比较不视作非零测试访问器");
        var receiver = new ArgumentValue(0, workerRef, 64);
        ManagedValue Pending(FieldRef field, TypeRef type, int width) => new FieldValue(receiver, field, type, width)
        {
            Pending = new PendingAccess(0, "内存 字段对调用方不可访问", false),
        };
        var compared = Body(fixture.CallerAccessFlag,
            new ManagedReturn(0, new ComparisonValue(Cond.Ne, Pending(flags, int32, 32), new ConstantValue(0, int32, 32), boolean)));
        var comparedResult = Prove(fixture, fixture.CallerAccessFlag, compared, Summary);
        var comparedField = comparedResult.Body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s)).SelectMany(ManagedValues.Walk)
            .OfType<FieldValue>().FirstOrDefault();
        check.True(comparedResult.Holes.Count == 0 && comparedField?.Accessor is { BoolTest: true } && comparedField.Pending is null,
            "待证字段与零比较时替换为布尔测试访问器");
        Emit(fixture, comparedResult.Body);
        var plain = Body(fixture.CallerAccessValue,
            new ManagedReturn(0, Pending(flags, int32, 32)));
        var plainResult = Prove(fixture, fixture.CallerAccessValue, plain, Summary);
        check.True(plainResult.Body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s)).SelectMany(ManagedValues.Walk)
            .OfType<FieldValue>().All(f => f.Accessor is not { BoolTest: true }), "非布尔位置的整数字段读取不替换为布尔测试访问器");
        var nonzero = Body(fixture.CallerAccessFlag,
            new ManagedReturn(0, new ComparisonValue(Cond.Eq, Pending(flags, int32, 32), new ConstantValue(1, int32, 32), boolean)));
        var nonzeroResult = Prove(fixture, fixture.CallerAccessFlag, nonzero, Summary);
        check.True(nonzeroResult.Body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s)).SelectMany(ManagedValues.Walk)
            .OfType<FieldValue>().All(f => f.Accessor is not { BoolTest: true }), "与非零常量比较不替换为布尔测试访问器");
        var widenedAccessor = widened!;
        var widenedValue = new FieldValue(receiver, small, int32, 32) { Accessor = widenedAccessor };
        var widenBody = Body(fixture.CallerAccessSmall, new ManagedReturn(0, widenedValue));
        var widenEmitted = Emit(fixture, widenBody);
        check.True(widenEmitted.Instructions.Any(i => i.OpCode == Mono.Cecil.Cil.OpCodes.Call
            && (i.Operand as Mono.Cecil.MethodReference)?.Name == "get_Small")
            && widenEmitted.Instructions.All(i => i.OpCode != Mono.Cecil.Cil.OpCodes.Castclass),
            "扩展访问器写出直接调用，不补 castclass");
        var directRead = Body(fixture.CallerReadExternal,
            new ManagedReturn(0, new FieldValue(new ArgumentValue(0, workerRef, 64), secret, int32, 32)));
        Emit(fixture, directRead);
        Published(check, fixture, "字段访问器",
            [(fixture.CallerAccessFlag, "布尔测试访问器"), (fixture.CallerAccessSmall, "扩展访问器")],
            [(fixture.CallerReadExternal, "直接读私有字段", "FieldAccess")]);
    }

    private static void ComposedProof(Assertions check)
    {
        var fixture = Build();
        var types = fixture.Types;
        var int32 = types.Int32;
        var first = new FieldRef(fixture.PairFirst, fixture.Pair);
        var second = new FieldRef(fixture.PairSecond, fixture.Pair);
        var make = new MethodRef(fixture.PairMake, [], []);
        var makeBad = new MethodRef(fixture.PairMakeBad, [], []);
        var a = new ArgumentValue(0, int32, 32);
        var b = new ArgumentValue(1, int32, 32);
        var makeBody = new ManagedBody(make, [new(0, [new ManagedReturn(0,
            new ComposedValue(fixture.Pair, [([first], a), ([second], b)]))])]);
        var makeBadBody = new ManagedBody(makeBad, [new(0, [new ManagedReturn(0,
            new ComposedValue(fixture.Pair, [([first], new ConstantValue(0, int32, 32)), ([second], new ConstantValue(0, int32, 32))]))])]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested.Equals(make) ? new(make, 0, makeBody, [])
            : requested.Equals(makeBad) ? new(makeBad, 0, makeBadBody, []) : null;
        var localPair = new LocalValue(new Variable(Storage.Temp(0), 1), fixture.Pair, types.ValueWidth(fixture.Pair));
        var pending = Body(fixture.CallerProvenCompose,
            new ManagedAssignment(0, localPair, new ComposedValue(fixture.Pair, [([first], a), ([second], b)])
            {
                Unfolded = true,
                Pending = new PendingAccess(0, "内存 字段不可直接写入，结构体值按叶子组成", true),
            }),
            new ManagedReturn(4, localPair));
        var recovered = Prove(fixture, fixture.CallerProvenCompose, pending, Summary);
        var calls = recovered.Body.Blocks.SelectMany(bb => bb.Statements).OfType<ManagedCall>().ToArray();
        check.True(recovered.Holes.Count == 0 && calls.Any(c => c.Inlined && c.Invocation.Method.Equals(make)),
            "只读结构体组成的工厂模板证明并折回");
        Emit(fixture, recovered.Body);
        var rawCompose = Body(fixture.CallerUseFactory,
            new ManagedReturn(0, new ComposedValue(fixture.Pair, [([first], a), ([second], b)])));
        Emit(fixture, rawCompose);
        Published(check, fixture, "只读结构体组成",
            [(fixture.CallerProvenCompose, "工厂模板折回")],
            [(fixture.CallerUseFactory, "直接按只读叶子组成", "InitOnly")]);
        var badLocal = new LocalValue(new Variable(Storage.Temp(0), 1), fixture.Pair, types.ValueWidth(fixture.Pair));
        var badBody = Body(fixture.CallerProvenCompose,
            new ManagedAssignment(0, badLocal, new ComposedValue(fixture.Pair, [([first], new ConstantValue(9, int32, 32)), ([second], new ConstantValue(10, int32, 32))])
            {
                Unfolded = true,
                Pending = new PendingAccess(0, "内存 字段不可直接写入，结构体值按叶子组成", true),
            }),
            new ManagedReturn(4, badLocal));
        MethodRecoveryResult? BadSummary(MethodRef requested) => requested.Equals(makeBad) ? new(makeBad, 0, makeBadBody, []) : null;
        var bad = Prove(fixture, fixture.CallerProvenCompose, badBody, BadSummary);
        check.True(bad.Body.Blocks.SelectMany(bb => bb.Statements).OfType<ManagedCall>().All(c => !c.Inlined),
            "工厂模板与叶子值不一致时拒绝折回");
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
}

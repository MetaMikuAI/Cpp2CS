using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>内联证明四条语义规矩（调用点事实裁枝、类初始化、出口中间值重算、新鲜单元改名）的正反例单元测试。</summary>
internal static class InlineRulesChecks
{
    public static void Run(Assertions check)
    {
        RuleA_FreshAllocPrunesNullCheck(check);
        RuleA_UnknownSourceDoesNotPrune(check);
        RuleA_EscapedConstantCellDoesNotPrune(check);
        RuleA_UnescapedConstantCellIsKnown(check);

        RuleB_AlreadyInitializedFolds(check);
        RuleB_UninitializedDoesNotFold(check);
        RuleB_OtherClassMethodDoesNotFold(check);

        RuleC_PureUnreadFieldRecomputesAndFolds(check);
        RuleC_TemplateWritesFieldDoesNotFold(check);
        RuleC_InaccessibleRecomputeDoesNotFold(check);

        RuleD_FreshCellsBijectionFolds(check);
        RuleD_CellReadBeforeRegionDoesNotFold(check);
        RuleD_CellAddressLeakedElsewhereDoesNotFold(check);
    }

    private sealed class EmptyLayouts : ITypeLayouts
    {
        private readonly Dictionary<TypeDef, int> primitives = [];
        private readonly Dictionary<TypeDef, TypeLayout> structs = [];
        public void Primitive(TypeDef type, int size) => primitives[type] = size;
        public void Struct(TypeDef type, DefinitionRef self, params (FieldDef Field, TypeRef Type, int Size, int Offset)[] fields)
        {
            var slots = fields.OrderBy(f => f.Offset).Select(f => new FieldSlot(f.Field, f.Type, TypeLayout.ObjectHeaderSize + f.Offset)).ToArray();
            var size = fields.Length == 0 ? 1 : fields.Max(f => f.Offset + f.Size);
            structs[type] = new TypeLayout
            {
                Type = self, InstanceSize = TypeLayout.ObjectHeaderSize + size, ActualSize = TypeLayout.ObjectHeaderSize + size,
                MinimumAlignment = size >= 8 ? 8 : size >= 4 ? 4 : size >= 2 ? 2 : 1,
                HasReferences = false, Fields = slots, Statics = [], StaticSize = 0, ThreadStatics = [], FromMetadata = true,
            };
        }
        public TypeLayout? Of(DefinitionRef type) => structs.GetValueOrDefault(type.Definition);
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => TrySizeAndAlignment(type) ?? (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => type switch
        {
            DefinitionRef d when primitives.TryGetValue(d.Definition, out var size) => (size, Math.Min(size, 8)),
            DefinitionRef d when structs.TryGetValue(d.Definition, out var layout) => (layout.ActualSize - TypeLayout.ObjectHeaderSize, layout.MinimumAlignment),
            _ => null,
        };
    }

    private sealed class Env
    {
        public required ManagedTypes Types { get; init; }
        public required EmptyLayouts Layouts { get; init; }
        public required AssemblyDef Core { get; init; }
        public required AssemblyDef App { get; init; }
        public required List<TypeDef> AllTypes { get; init; }
        public required List<MethodDef> AllMethods { get; init; }
        public required List<FieldDef> AllFields { get; init; }
        public required TypeDef Obj { get; init; }
        public required TypeDef Val { get; init; }
        public required DefinitionRef Int32 { get; init; }
        public required DefinitionRef Bool { get; init; }
        public required PrimitiveRef Void { get; init; }
        public required MethodDef NreCtor { get; init; }
        public required MethodDef RunCctor { get; init; }

        public TypeDef AddType(AssemblyDef asm, string ns, string name, TypeAttributes attrs, TypeRef? baseType = null, bool isValue = false)
        {
            var td = new TypeDef
            {
                Index = AllTypes.Count, Assembly = asm.Name, Namespace = ns, Name = name,
                Token = (uint)(0x02000001 + AllTypes.Count), Attributes = attrs, IsValueType = isValue, IsEnum = false,
                BaseType = baseType ?? new DefinitionRef(isValue ? Val : Obj, []),
            };
            asm.Types = [.. asm.Types, td];
            AllTypes.Add(td);
            return td;
        }

        public MethodDef AddMethodWithAttrs(TypeDef owner, string name, MethodAttributes attrs, TypeRef ret, params (string Name, TypeRef Type, ParameterAttributes ParamAttrs)[] ps)
        {
            var m = new MethodDef
            {
                Index = AllMethods.Count, Owner = owner, Name = name, Token = (uint)(0x06000001 + AllMethods.Count),
                Attributes = attrs, ImplAttributes = MethodImplAttributes.IL, Slot = -1, ReturnType = ret,
                Parameters = ps.Select(p => new ParameterDef(p.Name, p.Type, p.ParamAttrs, null, false)).ToArray(),
            };
            owner.Methods = [.. owner.Methods, m];
            AllMethods.Add(m);
            return m;
        }

        public MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attrs, TypeRef ret, params (string Name, TypeRef Type)[] ps) =>
            AddMethodWithAttrs(owner, name, attrs, ret, ps.Select(p => (p.Name, p.Type, ParameterAttributes.None)).ToArray());

        public FieldDef AddField(TypeDef owner, string name, FieldAttributes attrs, TypeRef type)
        {
            var f = new FieldDef { Index = AllFields.Count, Owner = owner, Name = name, Attributes = attrs, Type = type, Offset = 0 };
            owner.Fields = [.. owner.Fields, f];
            AllFields.Add(f);
            return f;
        }

        public static MethodRef Ref(MethodDef m) => new(m, [], []);
        public static DefinitionRef Ref(TypeDef t) => new(t, []);
        public static FieldRef Ref(FieldDef f) => new(f, new DefinitionRef(f.Owner, []));
        public static LocalValue Local(int id, TypeRef type) => new(new Variable(Storage.Temp(id), 1), type, type is DefinitionRef { Definition.IsValueType: true } d && d.Definition.Name is not ("Int32" or "Boolean") ? 0 : (ManagedTypes.PrimitiveName(type) == "Boolean" ? 8 : (ManagedTypes.PrimitiveName(type) == "Int32" ? 32 : 64)));
    }

    private static Env CreateEnv()
    {
        var core = new AssemblyDef { Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new Version(1, 0, 0, 0), Culture = "", PublicKey = [] };
        var app = new AssemblyDef { Name = "App.dll", AssemblyName = "App", Version = new Version(1, 0, 0, 0), Culture = "", PublicKey = [] };
        var allTypes = new List<TypeDef>();
        var allMethods = new List<MethodDef>();
        var allFields = new List<FieldDef>();
        var layouts = new EmptyLayouts();
        TypeDef MakeType(AssemblyDef asm, string ns, string name, TypeAttributes attrs, TypeRef? baseType = null, bool isValue = false)
        {
            var td = new TypeDef
            {
                Index = allTypes.Count, Assembly = asm.Name, Namespace = ns, Name = name,
                Token = (uint)(0x02000001 + allTypes.Count), Attributes = attrs, IsValueType = isValue, IsEnum = false, BaseType = baseType,
            };
            asm.Types = [.. asm.Types, td];
            allTypes.Add(td);
            return td;
        }
        var obj = MakeType(core, "System", "Object", TypeAttributes.Public | TypeAttributes.Class);
        var val = MakeType(core, "System", "ValueType", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var primSizes = new (string Name, int Size)[]
        {
            ("Boolean", 1), ("Char", 2), ("SByte", 1), ("Byte", 1), ("Int16", 2), ("UInt16", 2),
            ("Int32", 4), ("UInt32", 4), ("Int64", 8), ("UInt64", 8), ("Single", 4), ("Double", 8),
            ("IntPtr", 8), ("UIntPtr", 8), ("RuntimeTypeHandle", 8), ("RuntimeFieldHandle", 8), ("RuntimeMethodHandle", 8),
            ("Void", 0),
        };
        var prims = new Dictionary<string, TypeDef>();
        foreach (var (name, size) in primSizes)
        {
            var td = MakeType(core, "System", name, TypeAttributes.Public | TypeAttributes.Sealed, new DefinitionRef(val, []), isValue: true);
            prims[name] = td;
            if (size > 0) layouts.Primitive(td, size);
        }
        MakeType(core, "System", "String", TypeAttributes.Public | TypeAttributes.Sealed, new DefinitionRef(obj, []));
        var nre = MakeType(core, "System", "NullReferenceException", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var rh = MakeType(core, "System.Runtime.CompilerServices", "RuntimeHelpers", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var model = new ProgramModel
        {
            Image = null!, MetadataVersion = 29, Assemblies = [core, app], Types = allTypes,
            Methods = allMethods, Fields = allFields, RuntimeTypes = [], MethodSpecs = [], FieldRefs = [],
            StringLiterals = [], Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var types = new ManagedTypes(model, layouts);
        var voidType = new PrimitiveRef("void");
        var nreCtor = new MethodDef
        {
            Index = allMethods.Count, Owner = nre, Name = ".ctor", Token = (uint)(0x06000001 + allMethods.Count),
            Attributes = MethodAttributes.Public | MethodAttributes.RTSpecialName, ImplAttributes = MethodImplAttributes.IL, Slot = -1, ReturnType = voidType, Parameters = [],
        };
        nre.Methods = [nreCtor];
        allMethods.Add(nreCtor);
        var runCctor = new MethodDef
        {
            Index = allMethods.Count, Owner = rh, Name = "RunClassConstructor", Token = (uint)(0x06000001 + allMethods.Count),
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = MethodImplAttributes.IL, Slot = -1, ReturnType = voidType,
            Parameters = [new ParameterDef("type", types.RuntimeTypeHandle, ParameterAttributes.None, null, false)],
        };
        rh.Methods = [runCctor];
        allMethods.Add(runCctor);
        return new Env
        {
            Types = types, Layouts = layouts, Core = core, App = app, AllTypes = allTypes, AllMethods = allMethods, AllFields = allFields,
            Obj = obj, Val = val, Int32 = types.Int32, Bool = types.Boolean, Void = voidType, NreCtor = nreCtor, RunCctor = runCctor,
        };
    }

    private static bool FoldedTo(TemplateResult res, MethodDef target) =>
        res.Holes.Count == 0
        && res.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Invocation.Method.Method == target);

    // ---- 规矩甲 ----

    private static void RuleA_FreshAllocPrunesNullCheck(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var boxRef = Env.Ref(box);
        var boxCtor = e.AddMethod(box, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, e.Void);
        var secret = e.AddMethod(box, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("x", boxRef));
        var pub = e.AddMethod(box, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", boxRef));
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void);

        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedCheck(0, new ComparisonValue(Cond.Eq, new ArgumentValue(0, boxRef, 64), new ConstantValue(0, boxRef, 64), e.Bool), Env.Ref(e.NreCtor)),
                new ManagedCall(1, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, boxRef, 64)], false), null),
                new ManagedReturn(2, null),
            ]),
        ]);
        var loc = Env.Local(0, boxRef);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedAssignment(0x10, loc, new NewObjectValue(Env.Ref(boxCtor), [])),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [loc], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 Secret 对调用方不可访问", false) },
                new ManagedReturn(0x12, null),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(FoldedTo(res, pub), "规矩甲正例：刚分配的非空对象应裁掉模板空检并折回调用");
    }

    private static void RuleA_UnknownSourceDoesNotPrune(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var boxRef = Env.Ref(box);
        var secret = e.AddMethod(box, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("x", boxRef));
        var pub = e.AddMethod(box, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", boxRef));
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", boxRef));

        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedCheck(0, new ComparisonValue(Cond.Eq, new ArgumentValue(0, boxRef, 64), new ConstantValue(0, boxRef, 64), e.Bool), Env.Ref(e.NreCtor)),
                new ManagedCall(1, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, boxRef, 64)], false), null),
                new ManagedReturn(2, null),
            ]),
        ]);
        var arg = new ArgumentValue(0, boxRef, 64);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [arg], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 Secret 对调用方不可访问", false) },
                new ManagedReturn(0x12, null),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(!FoldedTo(res, pub), "规矩甲反例：来源未知的参数不得裁掉模板空检");
    }

    private static void RuleA_EscapedConstantCellDoesNotPrune(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var secret = e.AddMethod(box, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("flag", new ByRefRef(e.Bool)));
        var pub = e.AddMethod(box, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("flag", new ByRefRef(e.Bool)));
        var mut = e.AddMethod(box, "Touch", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("flag", new ByRefRef(e.Bool)));
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void);

        var flagArg = new ArgumentValue(0, new ByRefRef(e.Bool), 64);
        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedBranch(0, new IndirectValue(flagArg, e.Bool, 8), new ManagedEdge(1, []), new ManagedEdge(2, [])),
            ]),
            new ManagedBlock(1, [new ManagedCheck(1, new ConstantValue(1, e.Bool, 1), Env.Ref(e.NreCtor)), new ManagedReturn(1, null)]),
            new ManagedBlock(2, [new ManagedCall(2, new ManagedInvocation(Env.Ref(secret), null, [flagArg], false), null), new ManagedReturn(2, null)]),
        ]);
        var flag = Env.Local(0, e.Bool);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedStore(0x10, flag, new ConstantValue(0, e.Bool, 8)),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(mut), null, [new AddressValue(flag)], false), null),
                new ManagedCall(0x12, new ManagedInvocation(Env.Ref(secret), null, [new AddressValue(flag)], false), null)
                    { Pending = new PendingAccess(0x12, "内存 调用 Secret 对调用方不可访问", false) },
                new ManagedReturn(0x13, null),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        var facts = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(callerBody, e.Types)).At(0, 2);
        check.True(!facts.Vars.ContainsKey(flag.Variable) && facts.Escaped.Contains(flag.Variable), "规矩甲反例：写入常量后地址传出过的局部单元必须标记逃逸并清除常量事实");
        check.True(!FoldedTo(res, pub), "规矩甲反例：已逃逸局部单元不得用于裁掉模板分支");
    }

    private static void RuleA_UnescapedConstantCellIsKnown(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var mut = e.AddMethod(box, "Touch", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("flag", new ByRefRef(e.Bool)));
        var nop = e.AddMethod(box, "Nop", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var flag = Env.Local(0, e.Bool);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedStore(0x10, flag, new ConstantValue(0, e.Bool, 8)),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(nop), null, [], false), null),
                new ManagedCall(0x12, new ManagedInvocation(Env.Ref(mut), null, [new AddressValue(flag)], false), null),
                new ManagedReturn(0x13, null),
            ]),
        ]);
        var facts = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(callerBody, e.Types)).At(0, 2);
        check.True(facts.Vars.TryGetValue(flag.Variable, out var v) && v is ConstantValue { Bits: 0 } && !facts.Escaped.Contains(flag.Variable),
            "规矩甲正例：写入常量后未再写且未逃逸的局部单元应保留常量事实");
    }

    // ---- 规矩乙 ----

    private static (Env Env, TypeDef Target, MethodDef Secret, MethodDef Pub, ManagedBody PubBody) BuildRuleBFixture()
    {
        var e = CreateEnv();
        var target = e.AddType(e.Core, "Core", "Target", TypeAttributes.Public | TypeAttributes.Class);
        e.AddMethod(target, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
        var secret = e.AddMethod(target, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void);
        var pub = e.AddMethod(target, "CallPub", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedCall(0, new ManagedInvocation(Env.Ref(e.RunCctor), null, [new TypeHandleValue(Env.Ref(target), e.Types.RuntimeTypeHandle, 64)], false), null),
                new ManagedCall(1, new ManagedInvocation(Env.Ref(secret), null, [], false), null),
                new ManagedReturn(2, null),
            ]),
        ]);
        return (e, target, secret, pub, pubBody);
    }

    private static void RuleB_AlreadyInitializedFolds(Assertions check)
    {
        var (e, target, secret, pub, pubBody) = BuildRuleBFixture();
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedCall(0x10, new ManagedInvocation(Env.Ref(e.RunCctor), null, [new TypeHandleValue(Env.Ref(target), e.Types.RuntimeTypeHandle, 64)], false), null),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 Secret 对调用方不可访问", false) },
                new ManagedReturn(0x12, null),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(FoldedTo(res, pub), "规矩乙正例：此前已执行 RunClassConstructor 的路径应折回带类初始化的模板");
    }

    private static void RuleB_UninitializedDoesNotFold(Assertions check)
    {
        var (e, _, secret, pub, pubBody) = BuildRuleBFixture();
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 Secret 对调用方不可访问", false) },
                new ManagedReturn(0x12, null),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(!FoldedTo(res, pub), "规矩乙反例：尚未初始化目标类时不得折回会触发 .cctor 的模板");
    }

    private static void RuleB_OtherClassMethodDoesNotFold(Assertions check)
    {
        var (e, _, secret, pub, pubBody) = BuildRuleBFixture();
        var other = e.AddType(e.App, "App", "Other", TypeAttributes.Public | TypeAttributes.Class);
        e.AddMethod(other, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
        var caller = e.AddMethod(other, "Run", MethodAttributes.Public, e.Void);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 Secret 对调用方不可访问", false) },
                new ManagedReturn(0x12, null),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(!FoldedTo(res, pub), "规矩乙反例：另一个类的方法未初始化目标类时不得折回");
    }

    // ---- 规矩丙 ----

    private static void RuleC_PureUnreadFieldRecomputesAndFolds(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var boxRef = Env.Ref(box);
        var pubField = e.AddField(box, "PublicVal", FieldAttributes.Public, e.Int32);
        var privOther = e.AddField(box, "_other", FieldAttributes.Private, e.Int32);
        var nop = e.AddMethod(box, "Nop", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var pub = e.AddMethod(box, "TouchOther", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("b", boxRef));
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("b", boxRef));

        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedCall(0, new ManagedInvocation(Env.Ref(nop), null, [], false), null),
                new ManagedStore(1, new FieldValue(new ArgumentValue(0, boxRef, 64), Env.Ref(privOther), e.Int32, 32), new ConstantValue(7, e.Int32, 32)),
                new ManagedReturn(2, null),
            ]),
        ]);
        var arg = new ArgumentValue(0, boxRef, 64);
        var mid = Env.Local(0, e.Int32);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedCall(0x0f, new ManagedInvocation(Env.Ref(nop), null, [], false), null),
                new ManagedAssignment(0x10, mid, new FieldValue(arg, Env.Ref(pubField), e.Int32, 32)),
                new ManagedStore(0x11, new FieldValue(arg, Env.Ref(privOther), e.Int32, 32) { Pending = new PendingAccess(0x11, "内存 字段 Core.Box._other 对调用方不可访问", true) },
                    new ConstantValue(7, e.Int32, 32)),
                new ManagedReturn(0x12, mid),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(FoldedTo(res, pub), $"规矩丙正例：模板未写入所依赖的可访问字段时纯中间值应能在调用后重算并折回（洞：{string.Join("；", res.Holes.Select(h => h.Reason))}）");
    }

    private static void RuleC_TemplateWritesFieldDoesNotFold(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var boxRef = Env.Ref(box);
        var pubField = e.AddField(box, "PublicVal", FieldAttributes.Public, e.Int32);
        var privOther = e.AddField(box, "_other", FieldAttributes.Private, e.Int32);
        var nop = e.AddMethod(box, "Nop", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var pub = e.AddMethod(box, "MutateVal", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("b", boxRef));
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("b", boxRef));

        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedCall(0, new ManagedInvocation(Env.Ref(nop), null, [], false), null),
                new ManagedStore(1, new FieldValue(new ArgumentValue(0, boxRef, 64), Env.Ref(pubField), e.Int32, 32), new ConstantValue(9, e.Int32, 32)),
                new ManagedStore(2, new FieldValue(new ArgumentValue(0, boxRef, 64), Env.Ref(privOther), e.Int32, 32), new ConstantValue(7, e.Int32, 32)),
                new ManagedReturn(3, null),
            ]),
        ]);
        var arg = new ArgumentValue(0, boxRef, 64);
        var mid = Env.Local(0, e.Int32);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedCall(0x0f, new ManagedInvocation(Env.Ref(nop), null, [], false), null),
                new ManagedAssignment(0x10, mid, new FieldValue(arg, Env.Ref(pubField), e.Int32, 32)),
                new ManagedStore(0x11, new FieldValue(arg, Env.Ref(pubField), e.Int32, 32), new ConstantValue(9, e.Int32, 32)),
                new ManagedStore(0x12, new FieldValue(arg, Env.Ref(privOther), e.Int32, 32) { Pending = new PendingAccess(0x12, "内存 字段 Core.Box._other 对调用方不可访问", true) },
                    new ConstantValue(7, e.Int32, 32)),
                new ManagedReturn(0x13, mid),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(!FoldedTo(res, pub), "规矩丙反例：模板改写了中间值依赖的字段时不得在调用后重算");
    }

    private static void RuleC_InaccessibleRecomputeDoesNotFold(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var boxRef = Env.Ref(box);
        var privField = e.AddField(box, "_secretVal", FieldAttributes.Private, e.Int32);
        var privOther = e.AddField(box, "_other", FieldAttributes.Private, e.Int32);
        var pub = e.AddMethod(box, "TouchOther", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("b", boxRef));
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("b", boxRef));

        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedStore(0, new FieldValue(new ArgumentValue(0, boxRef, 64), Env.Ref(privOther), e.Int32, 32), new ConstantValue(7, e.Int32, 32)),
                new ManagedReturn(1, null),
            ]),
        ]);
        var arg = new ArgumentValue(0, boxRef, 64);
        var mid = Env.Local(0, e.Int32);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedAssignment(0x10, mid, new FieldValue(arg, Env.Ref(privField), e.Int32, 32) { Pending = new PendingAccess(0x10, "内存 字段 Core.Box._secretVal 对调用方不可访问", false) }),
                new ManagedStore(0x11, new FieldValue(arg, Env.Ref(privOther), e.Int32, 32) { Pending = new PendingAccess(0x11, "内存 字段 Core.Box._other 对调用方不可访问", true) },
                    new ConstantValue(7, e.Int32, 32)),
                new ManagedReturn(0x12, mid),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(!FoldedTo(res, pub), "规矩丙反例：中间值重算需越权访问且无模板或访问器可折时不得折回");
    }

    // ---- 规矩丁 ----

    private static (Env Env, DefinitionRef InfoRef, FieldDef ValField, MethodDef Secret, MethodDef Pub, ManagedBody PubBody) BuildRuleDFixture()
    {
        var e = CreateEnv();
        var info = e.AddType(e.Core, "Core", "Info", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
        var infoRef = Env.Ref(info);
        var valField = e.AddField(info, "Value", FieldAttributes.Public, e.Int32);
        e.Layouts.Struct(info, infoRef, (valField, e.Int32, 4, 0));
        var helper = e.AddType(e.Core, "Core", "InfoHelper", TypeAttributes.Public | TypeAttributes.Class);
        var secret = e.AddMethodWithAttrs(helper, "FillInfo", MethodAttributes.Private | MethodAttributes.Static, e.Void,
            ("h", e.Int32, ParameterAttributes.None), ("info", new ByRefRef(infoRef), ParameterAttributes.Out));
        var pub = e.AddMethod(helper, "GetValue", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("h", e.Int32));
        var tCell = Env.Local(0, infoRef);
        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedStore(0, tCell, new ComposedValue(infoRef, [])),
                new ManagedCall(1, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, e.Int32, 32), new AddressValue(tCell)], false), null),
                new ManagedReturn(2, new FieldValue(tCell, Env.Ref(valField), e.Int32, 32)),
            ]),
        ]);
        return (e, infoRef, valField, secret, pub, pubBody);
    }

    private static void RuleD_FreshCellsBijectionFolds(Assertions check)
    {
        var (e, infoRef, valField, secret, pub, pubBody) = BuildRuleDFixture();
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("h", e.Int32));
        var cCell = Env.Local(1, infoRef);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedStore(0x10, cCell, new ComposedValue(infoRef, [])),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, e.Int32, 32), new AddressValue(cCell)], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 FillInfo 对调用方不可访问", false) },
                new ManagedReturn(0x12, new FieldValue(cCell, Env.Ref(valField), e.Int32, 32)),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(FoldedTo(res, pub), "规矩丁正例：两侧新鲜未泄漏局部单元应能一一对应并折回调用");
    }

    private static void RuleD_CellReadBeforeRegionDoesNotFold(Assertions check)
    {
        var (e, infoRef, valField, secret, pub, pubBody) = BuildRuleDFixture();
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var barrier = e.AddMethod(callerType, "Barrier", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("h", e.Int32));
        var cCell = Env.Local(1, infoRef);
        var prev = Env.Local(2, e.Int32);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedStore(0x08, new FieldValue(cCell, Env.Ref(valField), e.Int32, 32), new ArgumentValue(0, e.Int32, 32)),
                new ManagedAssignment(0x09, prev, new FieldValue(cCell, Env.Ref(valField), e.Int32, 32)),
                new ManagedCall(0x0a, new ManagedInvocation(Env.Ref(barrier), null, [], false), null),
                new ManagedStore(0x10, cCell, new ComposedValue(infoRef, [])),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, e.Int32, 32), new AddressValue(cCell)], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 FillInfo 对调用方不可访问", false) },
                new ManagedReturn(0x12, new BinaryValue(BinOp.Add, prev, new FieldValue(cCell, Env.Ref(valField), e.Int32, 32), e.Int32, 32)),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(!FoldedTo(res, pub), "规矩丁反例：在这一段之前已经被读过的局部单元不得按新鲜单元改名折回");
    }

    private static void RuleD_CellAddressLeakedElsewhereDoesNotFold(Assertions check)
    {
        var (e, infoRef, valField, secret, pub, pubBody) = BuildRuleDFixture();
        var sinkType = e.AddType(e.App, "App", "Sink", TypeAttributes.Public | TypeAttributes.Class);
        var sink = e.AddMethod(sinkType, "Save", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("p", new ByRefRef(infoRef)));
        var caller = e.AddMethod(sinkType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("h", e.Int32));
        var cCell = Env.Local(1, infoRef);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedCall(0x09, new ManagedInvocation(Env.Ref(sink), null, [new AddressValue(cCell)], false), null),
                new ManagedStore(0x10, cCell, new ComposedValue(infoRef, [])),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, e.Int32, 32), new AddressValue(cCell)], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 FillInfo 对调用方不可访问", false) },
                new ManagedReturn(0x12, new FieldValue(cCell, Env.Ref(valField), e.Int32, 32)),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(!FoldedTo(res, pub), "规矩丁反例：地址去过别处的局部单元不得按新鲜单元改名折回");
    }
}

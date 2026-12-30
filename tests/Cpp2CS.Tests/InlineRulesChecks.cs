using System.Collections.Immutable;
using System.Reflection;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>内联证明四条语义规矩（调用点事实裁枝、类初始化、出口中间值重算、新鲜单元改名）的正反例单元测试。</summary>
internal static partial class InlineRulesChecks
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
        RuleD_CellReadBeforeRegionFolds(check);
        RuleD_CellAddressLeakedElsewhereDoesNotFold(check);

        RuleA_EscapedLocalAndArgNeverReAddedToNonNull(check);
        RuleA_ConditionalAndShortCircuitDoNotMarkFacts(check);
        RuleB_CctorReadonlyStaticNotImmutableAcrossBarrier(check);
        RuleB_GenericInstantiationsInitializedSeparately(check);
        RuleD_RollbackRestoresCellMapInverse(check);
        Referrers_FilterBeforeCap(check);
        Foldback(check);
        Constructions(check);
        ConstructionPlaces(check);
        Async(check);
        Access(check);
        Loops(check);
        Residue(check);
        Lent(check);
        Crossed(check);
        Agrees(check);
        Reach(check);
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

        public MethodDef AddMethodWithAttrs(TypeDef owner, string name, MethodAttributes attrs, TypeRef ret, params (string Name, TypeRef Type, ParameterAttributes ParamAttrs)[] ps) =>
            AddSlotted(owner, name, attrs, -1, ret, ps);

        public MethodDef AddSlotted(TypeDef owner, string name, MethodAttributes attrs, int slot, TypeRef ret, params (string Name, TypeRef Type, ParameterAttributes ParamAttrs)[] ps)
        {
            var m = new MethodDef
            {
                Index = AllMethods.Count, Owner = owner, Name = name, Token = (uint)(0x06000001 + AllMethods.Count),
                Attributes = attrs, ImplAttributes = MethodImplAttributes.IL, Slot = slot, ReturnType = ret,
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

    private static Env CreateEnv(double metadataVersion = 31)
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
        MakeType(core, "System", "MemoryExtensions", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        MakeType(core, "System.Runtime.InteropServices", "MemoryMarshal", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var nre = MakeType(core, "System", "NullReferenceException", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var rh = MakeType(core, "System.Runtime.CompilerServices", "RuntimeHelpers", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var model = new ProgramModel
        {
            Image = null!, MetadataVersion = metadataVersion, Assemblies = [core, app], Types = allTypes,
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
        // 返回指针的方法能把收到的地址带出去；只收引用的，调用返回之后地址就没有了。
        var mut = e.AddMethod(box, "Touch", MethodAttributes.Public | MethodAttributes.Static, new PointerRef(e.Bool), ("flag", new ByRefRef(e.Bool)));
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

    private static void RuleD_CellReadBeforeRegionFolds(Assertions check)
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
        check.True(FoldedTo(res, pub) && res.Body.Blocks.SelectMany(b => b.Statements).Take(3).OfType<ManagedAssignment>().Any(a => a.Target.Variable.Equals(prev.Variable)),
            "规矩丁：局部在这一段之前读过、写过都不要紧，这一段里两侧的内容相同就能改名；之前读出的值保留");
    }

    private static void RuleD_CellAddressLeakedElsewhereDoesNotFold(Assertions check)
    {
        var (e, infoRef, valField, secret, pub, pubBody) = BuildRuleDFixture();
        var sinkType = e.AddType(e.App, "App", "Sink", TypeAttributes.Public | TypeAttributes.Class);
        var sink = e.AddMethod(sinkType, "Save", MethodAttributes.Public | MethodAttributes.Static, new PointerRef(infoRef), ("p", new ByRefRef(infoRef)));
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

    // ---- 缓存隔离与规矩边界反例 ----

    private static void RuleA_EscapedLocalAndArgNeverReAddedToNonNull(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var boxRef = Env.Ref(box);
        var field = e.AddField(box, "Val", FieldAttributes.Public, e.Int32);
        var save = e.AddMethod(box, "Save", MethodAttributes.Public | MethodAttributes.Static, new PointerRef(boxRef), ("x", new ByRefRef(boxRef)));
        var barrier = e.AddMethod(box, "Barrier", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var secret = e.AddMethod(box, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("x", boxRef));
        var pub = e.AddMethod(box, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", boxRef));
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("a", boxRef));

        var x = Env.Local(0, boxRef);
        var readVal = Env.Local(1, e.Int32);
        var arg0 = new ArgumentValue(0, boxRef, 64);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedAssignment(0x01, x, new NewObjectValue(Env.Ref(e.AddMethod(box, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, e.Void)), [])),
                new ManagedCall(0x02, new ManagedInvocation(Env.Ref(save), null, [new AddressValue(x)], false), null),
                new ManagedCall(0x03, new ManagedInvocation(Env.Ref(save), null, [new AddressValue(arg0)], false), null),
                new ManagedAssignment(0x04, readVal, new BinaryValue(BinOp.Add,
                    new FieldValue(x, Env.Ref(field), e.Int32, 32),
                    new FieldValue(arg0, Env.Ref(field), e.Int32, 32), e.Int32, 32)),
                new ManagedCall(0x05, new ManagedInvocation(Env.Ref(barrier), null, [], false), null),
                new ManagedCall(0x06, new ManagedInvocation(Env.Ref(secret), null, [x], false), null)
                    { Pending = new PendingAccess(0x06, "内存 调用 Secret 对调用方不可访问", false) },
                new ManagedReturn(0x07, readVal),
            ]),
        ]);
        var facts = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(callerBody, e.Types)).At(0, 5);
        check.True(facts.Escaped.Contains(x.Variable) && !facts.NonNull.Contains(x.Variable),
            "规矩甲反例：已逃逸局部后续解引用不得再加入 NonNull");
        check.True(facts.EscapedArgs.Contains(0) && !facts.NonNullArgs.Contains(0),
            "规矩甲反例：已取址实参后续解引用不得再加入 NonNullArgs");

        var storeArgBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedAssignment(0x01, readVal, new FieldValue(arg0, Env.Ref(field), e.Int32, 32)),
                new ManagedStore(0x02, arg0, new ConstantValue(0, boxRef, 64)),
                new ManagedReturn(0x03, readVal),
            ]),
        ]);
        var storeFacts = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(storeArgBody, e.Types)).At(0, 2);
        check.True(!storeFacts.NonNullArgs.Contains(0), "规矩甲反例：被改写的实参不得留在 NonNullArgs");

        var pubBody = new ManagedBody(Env.Ref(pub), [
            new ManagedBlock(0, [
                new ManagedCheck(0, new ComparisonValue(Cond.Eq, new ArgumentValue(0, boxRef, 64), new ConstantValue(0, boxRef, 64), e.Bool), Env.Ref(e.NreCtor)),
                new ManagedCall(1, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, boxRef, 64)], false), null),
                new ManagedReturn(2, null),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == pub ? new(m, 0x100, pubBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 4);
        check.True(!FoldedTo(res, pub), "规矩甲反例：逃逸局部解引用并经过屏障后不得用于裁掉模板空检");
    }

    private static void RuleA_ConditionalAndShortCircuitDoNotMarkFacts(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var boxRef = Env.Ref(box);
        var field = e.AddField(box, "Val", FieldAttributes.Public, e.Int32);
        var staticType = e.AddType(e.Core, "Core", "LazyStat", TypeAttributes.Public | TypeAttributes.Class);
        e.AddMethod(staticType, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
        var staticField = e.AddField(staticType, "S", FieldAttributes.Public | FieldAttributes.Static, e.Int32);
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32,
            ("cond", e.Bool), ("a", boxRef), ("b", boxRef));

        var cond = new ArgumentValue(0, e.Bool, 8);
        var argA = new ArgumentValue(1, boxRef, 64);
        var argB = new ArgumentValue(2, boxRef, 64);
        var dst = Env.Local(0, e.Int32);
        var body = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedAssignment(0x01, dst, new ChoiceValue(cond,
                    new FieldValue(argA, Env.Ref(field), e.Int32, 32),
                    new StaticFieldValue(Env.Ref(staticField), e.Int32, 32), e.Int32, 32)),
                new ManagedBranch(0x02, new BooleanValue(true, cond,
                    new ComparisonValue(Cond.Eq, new FieldValue(argB, Env.Ref(field), e.Int32, 32), new ConstantValue(0, e.Int32, 32), e.Bool),
                    e.Bool), new ManagedEdge(1, []), new ManagedEdge(2, [])),
            ]),
            new ManagedBlock(1, [new ManagedReturn(0x03, dst)]),
            new ManagedBlock(2, [new ManagedReturn(0x04, dst)]),
        ]);
        var prog = Cpp2CS.Recovery.Inlining.Program.Compile(body, e.Types);
        var afterChoice = new EntryFacts(prog).At(0, 1);
        check.True(!afterChoice.NonNullArgs.Contains(1), "规矩甲反例：三目分支内的解引用不得加入 NonNullArgs");
        check.True(!afterChoice.Initialized.Contains(Env.Ref(staticType)), "规矩甲反例：三目分支内的静态访问不得加入 Initialized");

        var positiveBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedAssignment(0x01, dst, new ChoiceValue(
                    new ComparisonValue(Cond.Eq, new FieldValue(argA, Env.Ref(field), e.Int32, 32), new ConstantValue(0, e.Int32, 32), e.Bool),
                    new ConstantValue(1, e.Int32, 32), new ConstantValue(2, e.Int32, 32), e.Int32, 32)),
                new ManagedReturn(0x02, dst),
            ]),
        ]);
        var afterPos = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(positiveBody, e.Types)).At(0, 1);
        check.True(afterPos.NonNullArgs.Contains(1), "规矩甲正例：三目条件中的解引用必然求值，应加入 NonNullArgs");

        var scBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedAssignment(0x01, dst, new ConversionValue(ConvKind.ZeroExtend,
                    new BooleanValue(true, cond,
                        new ComparisonValue(Cond.Eq, new FieldValue(argB, Env.Ref(field), e.Int32, 32), new ConstantValue(0, e.Int32, 32), e.Bool),
                        e.Bool), e.Int32, 32)),
                new ManagedReturn(0x02, dst),
            ]),
        ]);
        var afterSc = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(scBody, e.Types)).At(0, 1);
        check.True(!afterSc.NonNullArgs.Contains(2), "规矩甲反例：短路布尔右侧的解引用不得加入 NonNullArgs");
    }

    private static void RuleB_CctorReadonlyStaticNotImmutableAcrossBarrier(Assertions check)
    {
        var e = CreateEnv();
        var target = e.AddType(e.Core, "Core", "CctorTarget", TypeAttributes.Public | TypeAttributes.Class);
        var roField = e.AddField(target, "RoVal", FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly, e.Int32);
        var cctor = e.AddMethod(target, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
        // 确认 Applied/WithUnchanged/Snapshot 不丢掉 ActiveCctors：若丢失，RoVal 会被当作版本 0 的只读静态常量。
        var cctorTarget = Env.Ref(target);
        var solver = new Solver(new TermTable(e.Types), e.Types);
        var interp = new Interpreter(e.Types, solver, new InlineEvidence(e.Types, Env.Ref(cctor), _ => null));
        var active = ImmutableHashSet.Create(InstantiationComparer.Instance, cctorTarget);
        var init = ImmutableHashSet.Create(InstantiationComparer.Instance, cctorTarget);
        var state = new SideState { Frames = [], Version = 0, Initialized = init, ActiveCctors = active };
        var loc = solver.Terms.StaticRoot(solver.Terms.Path([Env.Ref(roField)]));
        var leaf = new Leaf(FieldPath.Empty, e.Int32, 32, false);
        var beforeBarrier = interp.ReadScalar(state, loc, leaf, false)!;
        check.Equal(0, beforeBarrier.Aux, "静态字段在版本 0 读取时版本号应为 0");
        interp.Barrier(state);
        var afterBarrier = interp.ReadScalar(state, loc, leaf, false)!;
        check.Equal(1, afterBarrier.Aux, "规矩乙反例：本类 .cctor 执行中不得把 static readonly 视作不可变版本 0");
        var applied = RegionProver.Applied(solver, state);
        check.Equal(1, interp.ReadScalar(applied, loc, leaf, false)!.Aux,
            "规矩乙反例：Applied 重建状态必须保留 ActiveCctors，跨屏障读取不得按只读静态版本 0 重算");
        var unchanged = RegionProver.WithUnchanged(state, new HashSet<ulong>());
        check.Equal(1, interp.ReadScalar(unchanged, loc, leaf, false)!.Aux,
            "规矩乙反例：WithUnchanged 重建状态必须保留 ActiveCctors");
        var point = new TracePoint(0, 0, ImmutableDictionary<Variable, Term>.Empty, [], 1, 0,
            ImmutableHashSet.Create<Term>(ReferenceEqualityComparer.Instance),
            ImmutableHashSet.Create<Term>(ReferenceEqualityComparer.Instance))
        { Initialized = init, ActiveCctors = active };
        var snapshot = RegionProver.Snapshot(point);
        check.Equal(1, interp.ReadScalar(snapshot, loc, leaf, false)!.Aux,
            "规矩乙反例：Snapshot 重建状态必须保留 ActiveCctors");
    }

    private static void RuleB_GenericInstantiationsInitializedSeparately(Assertions check)
    {
        var e = CreateEnv();
        var gen = e.AddType(e.Core, "Core", "Gen`1", TypeAttributes.Public | TypeAttributes.Class);
        gen.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None, Constraints = [] }];
        e.AddMethod(gen, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
        var secretDef = e.AddMethod(gen, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void);
        var pubDef = e.AddMethod(gen, "CallPub", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var genInt = new DefinitionRef(gen, [e.Int32]);
        var genStr = new DefinitionRef(gen, [e.Types.String]);
        var secretStr = new MethodRef(secretDef, [e.Types.String], []);
        var pubStr = new MethodRef(pubDef, [e.Types.String], []);
        var pubInt = new MethodRef(pubDef, [e.Int32], []);

        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var callerBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedCall(0x10, new ManagedInvocation(Env.Ref(e.RunCctor), null, [new TypeHandleValue(genInt, e.Types.RuntimeTypeHandle, 64)], false), null),
                new ManagedCall(0x11, new ManagedInvocation(secretStr, null, [], false), null)
                    { Pending = new PendingAccess(0x11, "内存 调用 Secret 对调用方不可访问", false) },
                new ManagedReturn(0x12, null),
            ]),
        ]);
        var facts = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(callerBody, e.Types)).At(0, 1);
        check.True(facts.Initialized.Contains(genInt) && !facts.Initialized.Contains(genStr),
            "泛型实例初始化集合应区分 Gen<int> 与 Gen<string>");

        var pubStrBody = new ManagedBody(pubStr, [
            new ManagedBlock(0, [
                new ManagedCall(0, new ManagedInvocation(Env.Ref(e.RunCctor), null, [new TypeHandleValue(genStr, e.Types.RuntimeTypeHandle, 64)], false), null),
                new ManagedCall(1, new ManagedInvocation(secretStr, null, [], false), null),
                new ManagedReturn(2, null),
            ]),
        ]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Equals(pubStr) ? new(m, 0x100, pubStrBody, []) : null;
        var ev = new InlineEvidence(e.Types, Env.Ref(caller), Summary);
        check.True(ev.CallFailure(pubInt, null, null, facts.Initialized) is null, "已初始化 Gen<int> 时 CallFailure 应放行 Gen<int>.CallPub");
        check.True(ev.CallFailure(pubStr, null, null, facts.Initialized) is not null, "仅初始化 Gen<int> 时 CallFailure 不得放行 Gen<string>.CallPub");
        var bfi = e.AddType(e.Core, "Core", "BfiType", TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.BeforeFieldInit);
        e.AddMethod(bfi, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
        var bfiMethod = e.AddMethod(bfi, "CallPub", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        check.True(ev.CallFailure(Env.Ref(bfiMethod), null, null, facts.Initialized) is not null, "BeforeFieldInit 类型未初始化时 CallFailure 仍不得放行");
        var res = new InlineProof(e.Types, Env.Ref(caller), Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 1);
        check.True(!FoldedTo(res, pubDef), "仅初始化 Gen<int> 时不得折回会触发 Gen<string>..cctor 的模板");
    }

    private static void RuleD_RollbackRestoresCellMapInverse(Assertions check)
    {
        var (e, infoRef, valField, _, _, _) = BuildRuleDFixture();
        var helper = e.AddType(e.Core, "Core", "Pair", TypeAttributes.Public | TypeAttributes.Class);
        var foo = e.AddMethodWithAttrs(helper, "Foo", MethodAttributes.Public | MethodAttributes.Static, e.Void,
            ("p", new ByRefRef(infoRef), ParameterAttributes.None));
        var fooRef = Env.Ref(foo);
        var aCell1 = Env.Local(0, infoRef);
        var aCell2 = Env.Local(1, infoRef);
        var bCell = Env.Local(2, infoRef);
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void);

        // 模板体 Foo：若 p.Value == 1，用新鲜单元 tmp 置 0 后再调 Foo(ref tmp) 并写回 p；否则直接返回。
        var pArg = new ArgumentValue(0, new ByRefRef(infoRef), 64);
        var fooBody = new ManagedBody(fooRef, [
            new ManagedBlock(0, [
                new ManagedBranch(0,
                    new ComparisonValue(Cond.Eq, new FieldValue(new IndirectValue(pArg, infoRef, 0), Env.Ref(valField), e.Int32, 32),
                        new ConstantValue(1, e.Int32, 32), e.Bool),
                    new ManagedEdge(1, []), new ManagedEdge(2, [])),
            ]),
            new ManagedBlock(1, [
                new ManagedStore(1, aCell2, new ComposedValue(infoRef, [])),
                new ManagedStore(2, new FieldValue(aCell2, Env.Ref(valField), e.Int32, 32), new ConstantValue(0, e.Int32, 32)),
                new ManagedCall(3, new ManagedInvocation(fooRef, null, [new AddressValue(aCell2)], false), null),
                new ManagedStore(4, new IndirectValue(pArg, infoRef, 0), aCell2),
                new ManagedReturn(5, null),
            ]),
            new ManagedBlock(2, [new ManagedReturn(6, null)]),
        ]);
        // A 侧：aCell1.Value = 1 后内联调用 Foo(ref aCell1)；B 侧：bCell.Value = 0 后直接调用 Foo(ref bCell)。
        // 首次 Match 试配 (aCell1, bCell) 后因 Value 1!=0 失败并回滚；若漏回滚 CellMapInverse，展开后二次试配 (aCell2, bCell) 会被脏记录挡住。
        var aBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedStore(0, aCell1, new ComposedValue(infoRef, [])),
                new ManagedStore(1, new FieldValue(aCell1, Env.Ref(valField), e.Int32, 32), new ConstantValue(1, e.Int32, 32)),
                new ManagedCall(2, new ManagedInvocation(fooRef, null, [new AddressValue(aCell1)], false), null) { Inlined = true },
                new ManagedReturn(3, null),
            ]),
        ]);
        var bBody = new ManagedBody(Env.Ref(caller), [
            new ManagedBlock(0, [
                new ManagedStore(0, bCell, new ComposedValue(infoRef, [])),
                new ManagedStore(1, new FieldValue(bCell, Env.Ref(valField), e.Int32, 32), new ConstantValue(0, e.Int32, 32)),
                new ManagedCall(2, new ManagedInvocation(fooRef, null, [new AddressValue(bCell)], false), null),
                new ManagedReturn(3, null),
            ]),
        ]);
        var fooProg = Cpp2CS.Recovery.Inlining.Program.Compile(fooBody, e.Types);
        var aProg = Cpp2CS.Recovery.Inlining.Program.Compile(aBody, e.Types);
        var bProg = Cpp2CS.Recovery.Inlining.Program.Compile(bBody, e.Types);
        var solver = new Solver(new TermTable(e.Types), e.Types);
        var interp = new Interpreter(e.Types, solver, new InlineEvidence(e.Types, Env.Ref(caller), _ => null));
        var joint = new Joint(interp, m => m.Method == foo ? fooProg : null, JointMode.Discovery);
        var start = new JointPath
        {
            A = new SideState { Frames = [new Frame { Program = aProg, Id = 1, Unit = aProg.BlockUnits[0], Op = 0, Arguments = [solver.Terms.Zero64], Temps = new Term[Math.Max(1, aProg.Temps)], Fresh = true }] },
            B = new SideState { Frames = [new Frame { Program = bProg, Id = 0, Unit = bProg.BlockUnits[0], Op = 0, Arguments = [solver.Terms.Zero64], Temps = new Term[Math.Max(1, bProg.Temps)], Fresh = true }] },
            Phi = [],
        };
        var outcomes = joint.Run(start, stopAtFailure: false);
        check.True(outcomes.Count > 0 && outcomes.All(o => o.Success),
            $"规矩丁反例：Match 失败回滚必须同时恢复 CellMap 和 CellMapInverse（失败：{string.Join("；", outcomes.Where(o => !o.Success).Select(o => o.Failure))}）");
    }

    private sealed class EmptyCodeMap : ICodeMap
    {
        public ImageDocument Image => null!;
        public IReadOnlyList<CodeFunction> Functions => [];
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => -1;
        public CodeFunction? At(ulong address) => null;
        public bool IsEntry(ulong address) => false;
        public int EntryIndex(ulong address) => -1;
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => CodeRegion.Other;
    }

    private static void Referrers_FilterBeforeCap(Assertions check)
    {
        var e = CreateEnv();
        var secretOwner = e.AddType(e.Core, "Core", "Secret", TypeAttributes.Public | TypeAttributes.Class);
        var secret = e.AddMethod(secretOwner, "Hidden", MethodAttributes.Private | MethodAttributes.Static, e.Void);
        var list = new List<MethodRef>();
        for (var i = 0; i < 40; i++)
        {
            var m = e.AddMethod(secretOwner, $"A_Priv_{i:D2}", MethodAttributes.Private | MethodAttributes.Static, e.Void);
            list.Add(Env.Ref(m));
        }
        var pub = e.AddMethod(secretOwner, "Z_Pub", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        list.Add(Env.Ref(pub));
        var referrers = MemberReferrers.FromMaps(new EmptyCodeMap(), methods: new() { [secret] = list.ToArray() });
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var filtered = referrers.ForMethod(secret, e.App.Name, out var clipped, m => ManagedAccess.Method(e.Types, callerType, m, null));
        check.Equal(1, filtered.Count, "反向候选应先过滤再截断，避免不可访问方法挤掉可访问候选");
        check.Equal(pub, filtered[0].Method, "过滤后应保留唯一可访问候选");
        check.Equal(0, clipped, "过滤后不超过上限时截断数应为 0");
    }
}

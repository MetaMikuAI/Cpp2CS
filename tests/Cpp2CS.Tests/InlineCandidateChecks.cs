using System.Reflection;
using Cpp2CS.Contracts;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;

namespace Cpp2CS.Tests;

/// <summary>第一批内联候选扩展、字符串构造契约、跨程序集组成与不可访问窄化回退的单元测试。</summary>
internal static class InlineCandidateChecks
{
    public static void Run(Assertions check)
    {
        StringCreateStringContract(check);
        ConstructorCandidate(check);
        CrossAssemblyAndCap(check);
        UnprovedCrossAssemblyComposedBecomesHole(check);
        ReferenceViewsWidensInaccessibleSubtype(check);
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

    private static AssemblyDef MakeAsm(string name) =>
        new() { Name = $"{name}.dll", AssemblyName = name, Version = new Version(1, 0, 0, 0), Culture = "", PublicKey = [] };

    private static (ProgramModel Model, ManagedTypes Types, EmptyLayouts Layouts, List<AssemblyDef> Asms, List<TypeDef> TypesList, List<MethodDef> Methods, List<FieldDef> Fields, TypeDef Obj, TypeDef ValType, TypeDef Int32, TypeDef Str) BaseModel()
    {
        var core = MakeAsm("mscorlib");
        var app = MakeAsm("App");
        var asms = new List<AssemblyDef> { core, app };
        var allTypes = new List<TypeDef>();
        var allMethods = new List<MethodDef>();
        var allFields = new List<FieldDef>();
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
        var layouts = new EmptyLayouts();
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
        var i32 = prims["Int32"];
        var str = MakeType(core, "System", "String", TypeAttributes.Public | TypeAttributes.Sealed, new DefinitionRef(obj, []));
        var nre = MakeType(core, "System", "NullReferenceException", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        AddMethod(allMethods, nre, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, new PrimitiveRef("void"));
        var model = new ProgramModel
        {
            Image = null!, MetadataVersion = 29, Assemblies = asms, Types = allTypes,
            Methods = allMethods, Fields = allFields, RuntimeTypes = [], MethodSpecs = [], FieldRefs = [],
            StringLiterals = [], Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var types = new ManagedTypes(model, layouts);
        return (model, types, layouts, asms, allTypes, allMethods, allFields, obj, val, i32, str);
    }

    private static TypeDef AddType(List<TypeDef> allTypes, AssemblyDef asm, string ns, string name, TypeAttributes attrs, TypeRef? baseType, bool isValue = false)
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

    private static MethodDef AddMethod(List<MethodDef> allMethods, TypeDef owner, string name, MethodAttributes attrs, TypeRef ret, params (string Name, TypeRef Type)[] ps)
    {
        var m = new MethodDef
        {
            Index = allMethods.Count, Owner = owner, Name = name, Token = (uint)(0x06000001 + allMethods.Count),
            Attributes = attrs, ImplAttributes = MethodImplAttributes.IL, Slot = -1, ReturnType = ret,
            Parameters = ps.Select(p => new ParameterDef(p.Name, p.Type, ParameterAttributes.None, null, false)).ToArray(),
        };
        owner.Methods = [.. owner.Methods, m];
        allMethods.Add(m);
        return m;
    }

    private static FieldDef AddField(List<FieldDef> allFields, TypeDef owner, string name, FieldAttributes attrs, TypeRef type)
    {
        var f = new FieldDef { Index = allFields.Count, Owner = owner, Name = name, Attributes = attrs, Type = type, Offset = 0 };
        owner.Fields = [.. owner.Fields, f];
        allFields.Add(f);
        return f;
    }

    private static void StringCreateStringContract(Assertions check)
    {
        var (_, types, _, asms, allTypes, allMethods, _, _, _, i32, str) = BaseModel();
        var ch = allTypes.First(t => t.Name == "Char");
        var charArray = new ArrayRef(new DefinitionRef(ch, []), 1);
        var strRef = new DefinitionRef(str, []);
        var i32Ref = new DefinitionRef(i32, []);
        var voidType = new PrimitiveRef("void");
        var ctor = AddMethod(allMethods, str, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, voidType, ("value", charArray));
        var create = AddMethod(allMethods, str, "CreateString", MethodAttributes.Private, strRef, ("value", charArray));
        var createMismatch = AddMethod(allMethods, str, "CreateString", MethodAttributes.Private, strRef, ("value", charArray), ("extra", i32Ref));
        var createStatic = AddMethod(allMethods, str, "CreateString", MethodAttributes.Private | MethodAttributes.Static, strRef, ("value", charArray));
        var nullReceiver = new ConstantValue(0, strRef, 64);
        var nonNullReceiver = new LocalValue(new Variable(Storage.Temp(1), 1), strRef, 64);
        var arrArg = new LocalValue(new Variable(Storage.Temp(2), 1), charArray, 64);
        var i32Arg = new ConstantValue(1, i32Ref, 32);

        var matched = BodyBuilder.StringConstructor(new MethodRef(create, [], []), nullReceiver, [arrArg], i32);
        check.True(matched is not null && matched.Method == ctor, "String.CreateString 空接收者且签名全同应映射为 String..ctor");
        var forwarded = AddMethod(allMethods, str, "Ctor", MethodAttributes.Private | MethodAttributes.Static, strRef, ("value", charArray));
        var other = AddMethod(allMethods, str, "Create", MethodAttributes.Private | MethodAttributes.Static, strRef, ("value", charArray));
        check.True(BodyBuilder.StringConstructor(new MethodRef(forwarded, [], []), null, [arrArg], i32)?.Method == ctor, "CreateString 转调的静态方法 String.Ctor 同样映射为 String..ctor");
        check.True(BodyBuilder.StringConstructor(new MethodRef(other, [], []), null, [arrArg], i32) is null
            && BodyBuilder.StringConstructor(new MethodRef(forwarded, [], []), null, [arrArg, i32Arg], i32) is null, "反例：别的静态方法、参数表不匹配不映射");
        check.True(BodyBuilder.StringConstructor(new MethodRef(forwarded, [], []), null, [arrArg], str) is null, "反例：String 自己的 CreateString 转调 Ctor，改成构造会绕回它自己");
        check.True(BodyBuilder.StringConstructor(new MethodRef(create, [], []), nonNullReceiver, [arrArg], i32) is null, "String.CreateString 非空接收者不应映射");
        check.True(BodyBuilder.StringConstructor(new MethodRef(createStatic, [], []), null, [arrArg], i32) is null, "String.CreateString 静态方法不应映射");
        check.True(BodyBuilder.StringConstructor(new MethodRef(createMismatch, [], []), nullReceiver, [arrArg, i32Arg], i32) is null, "String.CreateString 参数表不匹配不应映射");
        _ = asms;
    }

    private static void ConstructorCandidate(Assertions check)
    {
        var (_, types, layouts, asms, allTypes, allMethods, allFields, obj, val, i32, _) = BaseModel();
        var (core, app) = (asms[0], asms[1]);
        var i32Ref = new DefinitionRef(i32, []);
        var pair = AddType(allTypes, core, "Core", "Pair", TypeAttributes.Public | TypeAttributes.Sealed, new DefinitionRef(val, []), isValue: true);
        var pairRef = new DefinitionRef(pair, []);
        var field = AddField(allFields, pair, "v", FieldAttributes.Private, i32Ref);
        layouts.Struct(pair, pairRef, (field, i32Ref, 4, 0));
        var voidType = new PrimitiveRef("void");
        var helper = AddMethod(allMethods, pair, "InitRaw", MethodAttributes.Private, voidType, ("x", i32Ref));
        var vctor = AddMethod(allMethods, pair, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, voidType, ("x", i32Ref));

        var refBox = AddType(allTypes, core, "Core", "RefBox", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var refBoxRef = new DefinitionRef(refBox, []);
        var refHelper = AddMethod(allMethods, refBox, "Secret", MethodAttributes.Private, voidType);
        var refCtor = AddMethod(allMethods, refBox, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, voidType);

        var callerType = AddType(allTypes, app, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var caller = AddMethod(allMethods, callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, voidType, ("p", new ByRefRef(pairRef)), ("x", i32Ref), ("r", refBoxRef));

        var vctorRef = new MethodRef(vctor, [], []);
        var helperRef = new MethodRef(helper, [], []);
        var refCtorRef = new MethodRef(refCtor, [], []);
        var refHelperRef = new MethodRef(refHelper, [], []);
        var callerRef = new MethodRef(caller, [], []);

        var vctorBody = new ManagedBody(vctorRef, [new ManagedBlock(0, [
            new ManagedCall(0, new ManagedInvocation(helperRef, new ArgumentValue(-1, new ByRefRef(pairRef), 64), [new ArgumentValue(0, i32Ref, 32)], false), null),
            new ManagedReturn(0, null),
        ])]);
        var refCtorBody = new ManagedBody(refCtorRef, [new ManagedBlock(0, [
            new ManagedCall(0, new ManagedInvocation(refHelperRef, new ArgumentValue(-1, refBoxRef, 64), [], false), null),
            new ManagedReturn(0, null),
        ])]);

        MethodRecoveryResult? Summary(MethodRef m) => m.Method == vctor ? new(m, 0x100, vctorBody, [])
            : m.Method == refCtor ? new(m, 0x200, refCtorBody, []) : null;

        var ev = new InlineEvidence(types, callerRef, Summary);
        check.True(ev.CallCandidates(helperRef, new ByRefRef(pairRef)).Any(m => m.Method == vctor), "CallCandidates 应包含值类型 .ctor");
        var vCallerBody = new ManagedBody(callerRef, [new ManagedBlock(0, [
            new ManagedCall(0x10, new ManagedInvocation(helperRef, new ArgumentValue(0, new ByRefRef(pairRef), 64), [new ArgumentValue(1, i32Ref, 32)], false), null)
                { Pending = new PendingAccess(0x10, "内存 调用 InitRaw 对调用方不可访问", false) },
            new ManagedReturn(0x10, null),
        ])]);
        var vRes = new InlineProof(types, callerRef, Summary, ev).Run(vCallerBody, new Dictionary<Variable, PendingConstruction>(), 0);
        check.True(vRes.Holes.Count == 0 && vRes.Body.Blocks[0].Statements.OfType<ManagedCall>().Any(c => c.Invocation.Method.Method == vctor), "值类型 .ctor 作为模板应折回成调用");

        var rCallerBody = new ManagedBody(callerRef, [new ManagedBlock(0, [
            new ManagedCall(0x20, new ManagedInvocation(refHelperRef, new ArgumentValue(2, refBoxRef, 64), [], false), null)
                { Pending = new PendingAccess(0x20, "内存 调用 Secret 对调用方不可访问", false) },
            new ManagedReturn(0x20, null),
        ])]);
        var rRes = new InlineProof(types, callerRef, Summary, ev).Run(rCallerBody, new Dictionary<Variable, PendingConstruction>(), 0);
        check.True(!rRes.Body.Blocks[0].Statements.OfType<ManagedCall>().Any(c => c.Invocation.Method.Method == refCtor), "普通方法不应把引用类型 .ctor 当作 call 折回");
    }

    private static void CrossAssemblyAndCap(Assertions check)
    {
        var (_, types, _, asms, allTypes, allMethods, _, obj, _, i32, _) = BaseModel();
        var (core, app) = (asms[0], asms[1]);
        var other = MakeAsm("HelperAsm");
        asms.Add(other);
        var i32Ref = new DefinitionRef(i32, []);

        var secretType = AddType(allTypes, core, "Core", "Secret", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var secretCall = AddMethod(allMethods, secretType, "Hidden", MethodAttributes.Private | MethodAttributes.Static, i32Ref);

        var wrapType = AddType(allTypes, other, "Help", "Wrap", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var wrap = AddMethod(allMethods, wrapType, "Get", MethodAttributes.Public | MethodAttributes.Static, i32Ref);

        var many = new List<MethodRef> { new(wrap, [], []) };
        for (var i = 0; i < 40; i++)
        {
            var extra = AddMethod(allMethods, wrapType, $"Extra_{i:D2}", MethodAttributes.Public | MethodAttributes.Static, i32Ref);
            many.Add(new(extra, [], []));
        }
        var referrers = MemberReferrers.FromMaps(new EmptyCodeMap(), methods: new() { [secretCall] = many.ToArray() });
        var callerType = AddType(allTypes, app, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var caller = AddMethod(allMethods, callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, i32Ref);

        var wrapRef = new MethodRef(wrap, [], []);
        var secretRef = new MethodRef(secretCall, [], []);
        var callerRef = new MethodRef(caller, [], []);
        var list1 = referrers.ForMethod(secretCall, app.Name, out var clipped1);
        var list2 = referrers.ForMethod(secretCall, app.Name, out var clipped2);
        check.Equal(MemberReferrers.MaxPerMember, list1.Count, "反向候选应受上限截断");
        check.Equal(41 - MemberReferrers.MaxPerMember, clipped1, "截断数量应准确");
        check.True(list1.SequenceEqual(list2) && clipped1 == clipped2, "超出上限后的候选次序必须确定");

        var singleRef = MemberReferrers.FromMaps(new EmptyCodeMap(), methods: new() { [secretCall] = [wrapRef] });
        var tmp = new LocalValue(new Variable(Storage.Temp(0), 1), i32Ref, 32);
        var wrapBody = new ManagedBody(wrapRef, [new ManagedBlock(0, [
            new ManagedCall(0, new ManagedInvocation(secretRef, null, [], false), tmp),
            new ManagedReturn(0, tmp),
        ])]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Method == wrap ? new(m, 0x300, wrapBody, []) : null;
        var ev = new InlineEvidence(types, callerRef, Summary, referrers: singleRef);
        var ret = new LocalValue(new Variable(Storage.Temp(1), 1), i32Ref, 32);
        var callerBody = new ManagedBody(callerRef, [new ManagedBlock(0, [
            new ManagedCall(0x30, new ManagedInvocation(secretRef, null, [], false), ret)
                { Pending = new PendingAccess(0x30, "内存 调用 Hidden 对调用方不可访问", false) },
            new ManagedReturn(0x30, ret),
        ])]);
        var res = new InlineProof(types, callerRef, Summary, ev).Run(callerBody, new Dictionary<Variable, PendingConstruction>(), 2);
        check.True(res.Holes.Count == 0 && res.Body.Blocks[0].Statements.OfType<ManagedCall>().Any(c => c.Invocation.Method.Method == wrap), "跨程序集反向引用模板应折回成调用");
    }

    private static void UnprovedCrossAssemblyComposedBecomesHole(Assertions check)
    {
        var (_, types, layouts, asms, allTypes, allMethods, allFields, obj, val, i32, _) = BaseModel();
        var (core, app) = (asms[0], asms[1]);
        var i32Ref = new DefinitionRef(i32, []);
        var ext = AddType(allTypes, core, "Core", "ExtStruct", TypeAttributes.Public | TypeAttributes.Sealed, new DefinitionRef(val, []), isValue: true);
        var extRef = new DefinitionRef(ext, []);
        var priv = AddField(allFields, ext, "_x", FieldAttributes.Private, i32Ref);
        layouts.Struct(ext, extRef, (priv, i32Ref, 4, 0));

        var callerType = AddType(allTypes, app, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var caller = AddMethod(allMethods, callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, extRef, ("x", i32Ref));
        var callerRef = new MethodRef(caller, [], []);

        var composed = new ComposedValue(extRef, [([new FieldRef(priv, extRef)], new ArgumentValue(0, i32Ref, 32))])
        {
            Unfolded = false,
            Pending = new PendingAccess(0x40, "内存 字段 Core.ExtStruct._x 对调用方不可访问，结构体值按叶子组成", true),
        };
        var body = new ManagedBody(callerRef, [new ManagedBlock(0, [new ManagedReturn(0x40, composed)])]);
        var ev = new InlineEvidence(types, callerRef, _ => null);
        var res = new InlineProof(types, callerRef, _ => null, ev).Run(body, new Dictionary<Variable, PendingConstruction>(), 0);
        check.True(res.Holes.Count == 1 && res.Body.Blocks[0].Statements[0] is ManagedReturn { Value: HoleValue }, "未证明的跨程序集 ComposedValue 在收尾必须转为洞，不能直接写出");

        var sameAsmComposed = composed with { Unfolded = true };
        var body2 = new ManagedBody(callerRef, [new ManagedBlock(0, [new ManagedReturn(0x41, sameAsmComposed)])]);
        var res2 = new InlineProof(types, callerRef, _ => null, ev).Run(body2, new Dictionary<Variable, PendingConstruction>(), 0);
        check.True(res2.Holes.Count == 0 && res2.Body.Blocks[0].Statements[0] is ManagedReturn { Value: ComposedValue { Pending: null } }, "标记为 Unfolded 的组成收尾应去掉待证标记保持写出");
    }

    private static void ReferenceViewsWidensInaccessibleSubtype(Assertions check)
    {
        var (_, types, _, asms, allTypes, allMethods, _, obj, _, _, _) = BaseModel();
        var (core, app) = (asms[0], asms[1]);
        var pubBase = AddType(allTypes, core, "Core", "PubBase", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var internalSub = AddType(allTypes, core, "Core", "InternalSub", TypeAttributes.NotPublic | TypeAttributes.Class, new DefinitionRef(pubBase, []));
        var pubSub = AddType(allTypes, core, "Core", "PubSub", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(pubBase, []));

        var callerType = AddType(allTypes, app, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class, new DefinitionRef(obj, []));
        var caller = AddMethod(allMethods, callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, new DefinitionRef(pubBase, []), ("x", new DefinitionRef(pubBase, [])));
        var callerRef = new MethodRef(caller, [], []);
        var arg = new ArgumentValue(0, new DefinitionRef(pubBase, []), 64);
        var subRef = new DefinitionRef(internalSub, []);
        var pubSubRef = new DefinitionRef(pubSub, []);

        var bodyHidden = new ManagedBody(callerRef, [
            new ManagedBlock(0, [
                new ManagedBranch(0, new ComparisonValue(Cond.Ne, new IsInstValue(arg, subRef, null), new ConstantValue(0, types.Object, 64), types.Boolean),
                    new ManagedEdge(1, []), new ManagedEdge(2, [])),
            ]),
            new ManagedBlock(1, [new ManagedReturn(1, arg)]),
            new ManagedBlock(2, [new ManagedReturn(2, new ConstantValue(0, new DefinitionRef(pubBase, []), 64))]),
        ]);
        var outHidden = ReferenceViews.Run(bodyHidden, types);
        check.True(outHidden.Blocks[1].Statements[0] is ManagedReturn { Value: ArgumentValue }, "访问不到的内部子类窄化应退回可访问的基类，不写 castclass");

        var bodyVisible = new ManagedBody(callerRef, [
            new ManagedBlock(0, [
                new ManagedBranch(0, new ComparisonValue(Cond.Ne, new IsInstValue(arg, pubSubRef, null), new ConstantValue(0, types.Object, 64), types.Boolean),
                    new ManagedEdge(1, []), new ManagedEdge(2, [])),
            ]),
            new ManagedBlock(1, [new ManagedReturn(1, arg)]),
            new ManagedBlock(2, [new ManagedReturn(2, new ConstantValue(0, new DefinitionRef(pubBase, []), 64))]),
        ]);
        var outVisible = ReferenceViews.Run(bodyVisible, types);
        check.True(outVisible.Blocks[1].Statements[0] is ManagedReturn { Value: CheckedCastValue c } && c.Target.Equals(pubSubRef), "可访问子类仍应正常窄化");
    }
}

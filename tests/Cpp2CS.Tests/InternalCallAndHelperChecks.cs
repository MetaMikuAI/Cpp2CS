using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Tests;

/// <summary>内部调用实现表、元数据槽选择改写与新增 helper 指纹的正反例。</summary>
internal static class InternalCallAndHelperChecks
{
    private sealed class StubLayouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    private sealed class StubCodeMap : ICodeMap
    {
        private readonly Dictionary<ulong, CodeFunction> functions;
        private readonly Dictionary<ulong, int> indices;
        public StubCodeMap(ImageDocument? image = null, Dictionary<ulong, uint>? words = null, params CodeFunction[] list)
        {
            Image = image ?? MinimalImage();
            functions = list.ToDictionary(f => f.Start);
            indices = list.Select((f, i) => (f.Start, i)).ToDictionary(p => p.Start, p => p.i);
            Words = words ?? [];
        }
        public ImageDocument Image { get; }
        public Dictionary<ulong, uint> Words { get; }
        public IReadOnlyList<CodeFunction> Functions => functions.Values.ToArray();
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => functions.Values.FirstOrDefault(f => f.Contains(address)) is { } f ? indices[f.Start] : -1;
        public CodeFunction? At(ulong address) => functions.Values.FirstOrDefault(f => f.Contains(address));
        public bool IsEntry(ulong address) => functions.ContainsKey(address);
        public int EntryIndex(ulong address) => indices.GetValueOrDefault(address, -1);
        public uint? Word(ulong pc) => Words.TryGetValue(pc, out var word) ? word : null;
        public CodeRegion RegionOf(ulong address) => At(address)?.Region ?? CodeRegion.Other;
    }

    private sealed class StubScan : ICodeScan
    {
        private readonly Dictionary<int, CodeRef[]> refs;
        private readonly Dictionary<int, FunctionShape> shapes;
        public StubScan(ICodeMap map, Dictionary<ulong, CodeRef[]> byStart, Dictionary<ulong, FunctionShape>? shapes = null)
        {
            Map = map;
            refs = byStart.ToDictionary(p => map.EntryIndex(p.Key), p => p.Value);
            this.shapes = (shapes ?? []).ToDictionary(p => map.EntryIndex(p.Key), p => p.Value);
        }
        public ICodeMap Map { get; }
        public IReadOnlyList<CodeRef> All => refs.Values.SelectMany(r => r).ToArray();
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => refs.TryGetValue(function, out var list) ? list : [];
        public FunctionShape ShapeOf(int function) => shapes.GetValueOrDefault(function, new FunctionShape(0, 0, 1, 0));
    }

    private sealed class StubMachine : IMachine
    {
        private readonly Dictionary<ulong, Stmt[]> program;
        private readonly Func<ulong, ulong, bool>? hasGlobalData;
        public StubMachine(Dictionary<ulong, Stmt[]>? program = null, Func<ulong, ulong, bool>? hasGlobalData = null)
        {
            this.program = program ?? [];
            this.hasGlobalData = hasGlobalData;
        }
        public Architecture Architecture => Architecture.Arm64;
        public ImageDocument Image => MinimalImage();
        public CallingConvention Convention { get; } = Arm64Machine.CreateConvention();
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => hasGlobalData?.Invoke(start, end) ?? false;
        public int Lift(ulong address, List<Stmt> output)
        {
            if (!program.TryGetValue(address, out var statements)) return 0;
            output.AddRange(statements);
            return 4;
        }
    }

    public static void Run(Assertions check)
    {
        InternalCallImplementationsCases(check);
        InternalCallSignatureCases(check);
        InitMetadataSlotSelectionCases(check);
        InitMetadataPhiSelectionCase(check);
        HelperFingerprintCases(check);
        RelocatedFieldFingerprintCases(check);
        DefaultClassCases(check);
        OutlinedInvokerInliningCases(check);
        ExpandedBodyCases(check);
        SmallHelperExpansionCases(check);
        SplitArmInterfaceSlotZeroAndBridgeCases(check);
        TemplateExpansionCases(check);
        StaticCrtImportAndExceptionHelperSymbolCases(check);
        ReadOnlyStringSectionCases(check);
    }

    private static void InternalCallSignatureCases(Assertions check)
    {
        var int32 = new TypeDef
        {
            Index = 0, Assembly = "mscorlib.dll", Namespace = "System", Name = "Int32", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        };
        int32.BaseType = new DefinitionRef(int32, []);
        var intType = new DefinitionRef(int32, []);
        var owner = new TypeDef
        {
            Index = 1, Assembly = "Tests.dll", Namespace = "Tests", Name = "Calls", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        MethodDef Add(int index, string name, ulong address, MethodAttributes attributes, TypeRef returnType, params ParameterDef[] parameters)
        {
            var method = new MethodDef
            {
                Index = index, Owner = owner, Name = name, Token = (uint)(0x06000001 + index),
                Attributes = attributes, ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1,
                Address = address, ReturnType = returnType,
            };
            method.Parameters = parameters;
            return method;
        }
        var instance = Add(0, "Instance", 0x9000, MethodAttributes.Public, intType);
        var statics = Add(1, "Static", 0x9010, MethodAttributes.Public | MethodAttributes.Static, new PrimitiveRef("void"));
        var refs = Add(2, "Refs", 0x9020, MethodAttributes.Public, intType,
            new ParameterDef("a", new ByRefRef(intType), ParameterAttributes.None, null, false),
            new ParameterDef("b", new ByRefRef(intType), ParameterAttributes.Out, null, false));
        var conflictInt = Add(3, "ConflictInt", 0x9030, MethodAttributes.Public | MethodAttributes.Static, intType);
        var conflictVoid = Add(4, "ConflictVoid", 0x9030, MethodAttributes.Public | MethodAttributes.Static, new PrimitiveRef("void"));
        var model = new ProgramModel
        {
            Image = MinimalImage(), MetadataVersion = 31, Assemblies = [], Types = [int32, owner],
            Methods = [instance, statics, refs, conflictInt, conflictVoid], Fields = [], RuntimeTypes = [],
            MethodSpecs = [], FieldRefs = [], StringLiterals = [], Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var impls = new InternalCallImplementations(new Dictionary<ulong, MethodDef[]>
        {
            [0x9000] = [instance], [0x9010] = [statics], [0x9020] = [refs], [0x9030] = [conflictInt, conflictVoid],
        }, new HashSet<ulong> { 0x9000, 0x9010, 0x9020, 0x9030 });
        IFunctionFacts facts = new BaseFacts
        {
            Model = model, Abi = new ManagedAbi(new StubLayouts(), RuntimeLayoutTable.Get(TargetAbi.Itanium)), InternalCalls = impls,
            Helpers = HelperDirectory.Empty, Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                Rgctx = new Dictionary<(string Image, uint Token), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        };
        var callFacts = (ICallFacts)facts;
        var instanceSignature = callFacts.ResolveSignature(0x9000);
        check.True(instanceSignature is { Source: "internal-call", MethodInfo: null }
            && instanceSignature.Reads.SequenceEqual([Storage.Gpr(0)]) && instanceSignature.Results.SequenceEqual([Storage.Gpr(0)]),
            "内部调用原生实现去掉隐藏 MethodInfo 尾参，实例接收者与返回值位置不变");
        var staticSignature = callFacts.ResolveSignature(0x9010);
        check.True(staticSignature is { Source: "internal-call", MethodInfo: null }
            && staticSignature.Reads.Length == 0 && staticSignature.Results.Length == 0,
            "无参静态内部调用实现不把隐藏 MethodInfo 当作实参");
        var refSignature = callFacts.ResolveSignature(0x9020);
        check.True(refSignature is { Source: "internal-call", MethodInfo: null }
            && refSignature.Reads.SequenceEqual([Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)])
            && refSignature.Results.SequenceEqual([Storage.Gpr(0)]),
            "实例内部调用实现保留 this、ref 与 out 的位置，只去掉隐藏 MethodInfo");
        check.True(callFacts.ResolveSignature(0x9030) is null, "同一内部调用实现地址对应签名冲突的方法时不猜测");
    }

    private static void InitMetadataPhiSelectionCase(Assertions check)
    {
        const ulong helper = 0x44a6d4, slotA = 0x8100, slotB = 0x8108, slotC = 0x8110;
        var facts = SlotFacts(helper, slotA, slotB, slotC);
        var head = new Block(0) { End = 4 };
        var left = new Block(4) { End = 0x0c };
        var right = new Block(0x0c) { End = 0x14 };
        var merge = new Block(0x14) { End = 0x24 };
        var branchCondition = new Compare(Cond.Eq, new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64));
        head.Statements.Add(new Branch(0, branchCondition, 4, 0x0c));
        var leftValue = new Variable(Storage.Temp(1), 1);
        var rightValue = new Variable(Storage.Temp(2), 1);
        left.Statements.Add(new Define(4, leftValue, Expr.C(slotA, 64)));
        left.Statements.Add(new Jump(8, 0x14));
        right.Statements.Add(new Define(0x0c, rightValue, Expr.C(slotB, 64)));
        right.Statements.Add(new Jump(0x10, 0x14));
        var phiValue = new Variable(Storage.Temp(3), 1);
        var selectVariable = new Variable(Storage.Temp(4), 1);
        var result = new Variable(Storage.Gpr(0), 1);
        merge.Statements.Add(new Phi(0x14, phiValue, [leftValue, rightValue]));
        merge.Statements.Add(new Define(0x14, selectVariable, new Select(branchCondition, new Use(phiValue, 64), Expr.C(slotC, 64), 64)));
        var call = new Call(0x18, CallKind.Direct, Expr.C(helper, 64))
        {
            Arguments = [new Use(selectVariable, 64)], Sources = [Storage.Gpr(0)],
            Results = [Storage.Gpr(0)], Defines = [result],
        };
        merge.Statements.Add(call);
        merge.Statements.Add(new Return(0x1c));
        MachineFunction.AddEdge(head, left);
        MachineFunction.AddEdge(head, right);
        MachineFunction.AddEdge(left, merge);
        MachineFunction.AddEdge(right, merge);
        var function = new MachineFunction
        {
            Entry = 0, Range = new CodeFunction(0, 0x24, CodeRegion.Managed, BoundaryEvidence.EhFrame), Blocks = [head, left, right, merge],
        };
        var state = new IdiomState(new IdiomRewriter(new ProgramFacts(facts)), function);
        check.True(state.MetadataSlotPhis(), "元数据槽 φ 出现在 Select 实参中时建立槽符号 φ 与选择");
        check.True(!merge.Statements.OfType<Call>().Any(c => c.Target == Expr.C(helper, 64)),
            "包含槽 φ 的 InitMetadata 调用被改写为槽符号的选择");
        check.True(merge.Statements.OfType<Define>().Any(d => d.Target == result
                && d.Value is Select { True: Use, False: Symbol { Kind: SymbolKind.String } })
            && state.Result.InitializedSlots.SetEquals([slotA, slotB, slotC]),
            "选择的两臂分别来自槽符号 φ 与直接槽符号，并登记所有初始化槽位");
    }

    private static void InternalCallImplementationsCases(Assertions check)
    {
        var owner = new TypeDef
        {
            Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = "InternalOwner", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var first = new MethodDef
        {
            Index = 0, Owner = owner, Name = "First", Token = 0x06000001,
            Attributes = MethodAttributes.Public | MethodAttributes.Static,
            ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1, Address = 0x100,
        };
        var indirect = new MethodDef
        {
            Index = 1, Owner = owner, Name = "Indirect", Token = 0x06000002,
            Attributes = MethodAttributes.Public | MethodAttributes.Static,
            ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1, Address = 0x110,
        };
        var known = new MethodDef
        {
            Index = 2, Owner = owner, Name = "Known", Token = 0x06000003,
            Attributes = MethodAttributes.Public | MethodAttributes.Static,
            ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1, Address = 0x120,
        };
        var twoTargets = new MethodDef
        {
            Index = 3, Owner = owner, Name = "TwoTargets", Token = 0x06000004,
            Attributes = MethodAttributes.Public | MethodAttributes.Static,
            ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1, Address = 0x130,
        };
        // 第二个内部调用的实现体先做别的事，再尾跳到第三个的实现体。
        var working = new MethodDef
        {
            Index = 4, Owner = owner, Name = "Working", Token = 0x06000005,
            Attributes = MethodAttributes.Public | MethodAttributes.Static,
            ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1, Address = 0x140,
        };
        var shared = new MethodDef
        {
            Index = 5, Owner = owner, Name = "Shared", Token = 0x06000006,
            Attributes = MethodAttributes.Public | MethodAttributes.Static,
            ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1, Address = 0x150,
        };
        // 实现是一条跳到别的函数中间的跳板。
        var inside = new MethodDef
        {
            Index = 6, Owner = owner, Name = "Inside", Token = 0x06000007,
            Attributes = MethodAttributes.Public | MethodAttributes.Static,
            ImplAttributes = MethodImplAttributes.InternalCall, Slot = -1, Address = 0x160,
        };
        owner.Methods = [first, indirect, known, twoTargets, working, shared, inside];
        var model = new ProgramModel
        {
            Image = MinimalImage(), MetadataVersion = 31, Assemblies = [], Types = [owner], Methods = [first, indirect, known, twoTargets, working, shared, inside],
            Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        CodeFunction Function(ulong start, ulong size) => new(start, start + size, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var map = new StubCodeMap(null, null,
            Function(0x100, 0x10), Function(0x110, 0x10), Function(0x120, 0x10), Function(0x130, 0x10),
            Function(0x140, 0x10), Function(0x150, 0x10), Function(0x160, 0x10), Function(0x840, 0x04),
            Function(0x200, 0x04), Function(0x300, 0x10), Function(0x400, 0x04), Function(0x800, 0x08), Function(0x820, 0x08),
            Function(0x600, 0x08), Function(0x700, 0x08), Function(0x710, 0x08),
            Function(0x900, 0x04), Function(0x910, 0x08));
        var scan = new StubScan(map,
            new Dictionary<ulong, CodeRef[]>
            {
                [0x100] = [new CodeRef(0x104, 0x200, RefKind.TailCall, 0)],
                [0x110] = [new CodeRef(0x114, 0x500, RefKind.Call, 0)],
                [0x120] = [new CodeRef(0x124, 0x600, RefKind.Call, 0)],
                [0x130] = [new CodeRef(0x134, 0x700, RefKind.Call, 0), new CodeRef(0x138, 0x710, RefKind.Call, 0)],
                [0x140] = [new CodeRef(0x144, 0x800, RefKind.Call, 0)],
                [0x150] = [new CodeRef(0x154, 0x820, RefKind.Call, 0)],
                [0x160] = [new CodeRef(0x164, 0x840, RefKind.Call, 0)],
                [0x200] = [new CodeRef(0x200, 0x300, RefKind.TailCall, 0)],
                [0x800] = [new CodeRef(0x804, 0x820, RefKind.TailCall, 0)],
                [0x400] = [new CodeRef(0x400, 0x200, RefKind.TailCall, 0)],
                [0x900] = [new CodeRef(0x900, 0x910, RefKind.TailCall, 0)],
            },
            new Dictionary<ulong, FunctionShape>
            {
                [0x110] = new FunctionShape(1, 0, 0, 0),
            });
        var machine = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x200] = [new Jump(0x200, 0x300)],
            [0x800] = [new Assign(0x800, Storage.Gpr(0), new Binary(BinOp.Add, new Read(Storage.Gpr(0), 64), Expr.C(1, 64), 64))],
            [0x804] = [new Jump(0x804, 0x820)],
            [0x840] = [new Jump(0x840, 0x824)],
            [0x400] = [new Jump(0x400, 0x200)],
            [0x900] = [new Jump(0x900, 0x910)],
        });
        var registrations = new Registrations
        {
            CodeRegistration = 0, MetadataRegistration = 0,
            Entries = [new CodeEntry(0x100, EntryKind.Method, new MethodRef(first, [], []), 0, null),
                new CodeEntry(0x600, EntryKind.Method, null, 1, "known")],
            ByAddress = new Dictionary<ulong, CodeEntry[]>
            {
                [0x100] = [new CodeEntry(0x100, EntryKind.Method, new MethodRef(first, [], []), 0, null)],
                [0x600] = [new CodeEntry(0x600, EntryKind.Method, null, 1, "known")],
            },
            Rgctx = new Dictionary<(string Image, uint Token), RgctxEntry[]>(),
            MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(),
            InvokerOf = new Dictionary<MethodDef, int>(),
        };
        var built = InternalCallImplementations.Build(model, map, scan, HelperDirectory.Empty, registrations, machine);
        check.True(built.At(0x200).SequenceEqual([first]) && built.At(0x300).SequenceEqual([first]),
            "InternalCall 包装的直接目标与跳转链都映射到对应方法");
        check.True(built.At(0x400).SequenceEqual([first]) && built.Contains(0x400),
            "纯跳转跳板把目标方法映射传播到 Methods 并进入 Blocked");
        check.True(built.At(0x800).SequenceEqual([working]) && built.At(0x820).SequenceEqual([shared]),
            "实现体做过别的事再尾跳到的函数只是它自己那个内部调用的实现");
        check.True(built.At(0x840).SequenceEqual([inside]) && built.At(0x824).Length == 0, "跳板跳到函数中间时不再往下传");
        check.True(!built.Contains(0x110) && built.At(0x110).Length == 0, "惰性解析的间接调用包装不算内部调用实现");
        check.True(!built.Contains(0x120) && !built.Contains(0x600), "目标已有登记身份时不映射为内部调用实现");
        check.True(!built.Contains(0x130) && !built.Contains(0x700) && !built.Contains(0x710), "包装调用多个未知目标时不映射");
        check.True(!built.Contains(0x900) && built.At(0x900).Length == 0, "跳到非实现地址的跳板不进入实现表");
    }

    private static BaseFacts SlotFacts(ulong helper, params ulong[] slots)
    {
        var map = new StubCodeMap(MinimalImage(), null, new CodeFunction(0, 0x40, CodeRegion.Managed, BoundaryEvidence.EhFrame));
        map.Words[helper] = 0;
        var usages = new UsageSlots
        {
            Slots = slots.Select((address, i) => new UsageSlot(address,
                new Usage(UsageKind.StringLiteral, (uint)(i + 1), $"slot{i}"), 0, 0)).ToDictionary(s => s.Address),
            UnreferencedDecodable = new Dictionary<ulong, Usage>(),
            SlotAddressBeforeCall = new Dictionary<ulong, int>(),
        };
        var helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
        {
            [helper] = new RuntimeHelper(helper, HelperKind.InitMetadata, null, "test", 1),
        });
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var abi = new ManagedAbi(new StubLayouts(), layout);
        var model = new ProgramModel
        {
            Image = MinimalImage(), MetadataVersion = 31, Assemblies = [], Types = [], Methods = [], Fields = [],
            RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        return new BaseFacts
        {
            Model = model,
            Code = map, Scan = new StubScan(map, new Dictionary<ulong, CodeRef[]>()),
            Machine = new Arm64Machine(map), Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                Rgctx = new Dictionary<(string Image, uint Token), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
            Usages = usages, Helpers = helpers, Layouts = new FieldLayouts(model), Abi = abi,
            RuntimeLayout = layout, Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
        };
    }

    private static bool RewriteInitMetadata(BaseFacts facts, Expr argument, out IdiomState state, out Call call)
    {
        var block = new Block(0) { End = 0x20 };
        var argumentVariable = new Variable(Storage.Temp(1), 1);
        block.Statements.Add(new Define(4, argumentVariable, argument));
        var result = new Variable(Storage.Gpr(0), 1);
        call = new Call(8, CallKind.Direct, Expr.C(0x44a6d4, 64))
        {
            Arguments = [new Use(argumentVariable, 64)], Sources = [Storage.Gpr(0)],
            Results = [Storage.Gpr(0)], Defines = [result],
        };
        block.Statements.Add(call);
        block.Statements.Add(new Return(0x10));
        var function = new MachineFunction
        {
            Entry = 0, Range = new CodeFunction(0, 0x20, CodeRegion.Managed, BoundaryEvidence.EhFrame), Blocks = [block],
        };
        state = new IdiomState(new IdiomRewriter(new ProgramFacts(facts)), function);
        return state.Direct(block, 1, call) is null && state.lazyValues.Count == 1;
    }

    private static void InitMetadataSlotSelectionCases(Assertions check)
    {
        const ulong helper = 0x44a6d4, slotA = 0x8000, slotB = 0x8008, slotC = 0x8010;
        var facts = SlotFacts(helper, slotA, slotB, slotC);
        var condition = new Compare(Cond.Eq, new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64));
        var nested = new Select(condition, Expr.C(slotA, 64), new Select(condition, Expr.C(slotB, 64), Expr.C(slotC, 64), 64), 64);
        check.True(RewriteInitMetadata(facts, nested, out var state, out _)
            && state.lazyValues[0].Value is Select { True: Symbol { Kind: SymbolKind.String, Value: "slot0" }, False: Select { True: Symbol { Value: "slot1" }, False: Symbol { Value: "slot2" } } },
            "InitMetadata 的嵌套 Select 槽地址改写为对应槽符号的 Select");
        check.True(state.SlotValue(nested, out var slots) is Select && slots.Select(s => s.Address).SequenceEqual([slotA, slotB, slotC])
            && state.Result.InitializedSlots.SetEquals([slotA, slotB, slotC]),
            "嵌套 Select 的全部叶节点槽位都登记为已初始化");

        var mixed = new Select(condition, Expr.C(slotA, 64), Expr.C(0x9000, 64), 64);
        check.True(!RewriteInitMetadata(facts, mixed, out var rejected, out _) && rejected.lazyValues.Count == 0
            && rejected.Result.InitializedSlots.Count == 0,
            "InitMetadata 的 Select 含未登记地址时不改写");
        check.True(!RewriteInitMetadata(facts, Expr.C(0x9008, 64), out var plain, out _) && plain.lazyValues.Count == 0,
            "InitMetadata 的实参不是已登记槽地址时不改写");

        // 按字段选字符串：字段在调用之前读，字符串在调用之后取。判断仍用调用之前读到的值。
        var (before, chosen, text) = (new Variable(Storage.Gpr(8), 1), new Variable(Storage.Gpr(9), 1), new Variable(Storage.Gpr(1), 1));
        var field = new Load(new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0x18, 64), 64), 32);
        (bool Changed, Expr Text) Choose(Expr tested)
        {
            var block = new Block(0) { End = 0x20, Statements = [new Define(0, before, new Ir.Convert(ConvKind.ZeroExtend, field, 64)),
                new Define(4, chosen, new Select(new Compare(Cond.Eq, tested, Expr.C(0, 32)), Expr.C(slotA, 64), Expr.C(slotB, 64), 64)),
                new Call(8, CallKind.Direct, Expr.C(0x9100, 64)) { Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64)], Sources = [Storage.Gpr(0)] },
                new Define(0xc, text, new Load(new Use(chosen, 64), 64)), new Return(0x10) { Value = new Use(text, 64) }] };
            var function = new MachineFunction { Entry = 0, Range = new CodeFunction(0, 0x20, CodeRegion.Managed, BoundaryEvidence.EhFrame), Blocks = [block] };
            return (new IdiomState(new IdiomRewriter(new ProgramFacts(facts)), function).StringSlotChoices(), ((Define)block.Statements[3]).Value);
        }
        check.True(Choose(new Use(before, 32)) is (true, Select { Condition: Compare { Left: Use { Variable: var kept } }, True: Symbol { Value: "slot0" }, False: Symbol { Value: "slot1" } }) && kept == before,
            "按条件选的字符串改写后，条件仍是调用之前读到的值");
        check.True(Choose(field) is (false, Load), "条件自己读内存时，不把这次读取搬到调用之后");
    }

    /// <summary>较新的编译器和较早的运行时写出的同一批函数：标志在奇数偏移上先算地址再读，查接口之前先调用别的函数，加锁之后才读方法的 RGCTX。</summary>
    private static void RelocatedFieldFingerprintCases(Assertions check)
    {
        var layout = RuntimeLayoutTable.Get("6000.0.59f2", TargetAbi.Itanium);
        CodeFunction Function(ulong start, ulong size) => new(start, start + size, CodeRegion.Runtime, BoundaryEvidence.EhFrame);
        static uint Ldr(int t, int n, int offset) => 0xF9400000u | (uint)(offset / 8) << 10 | (uint)n << 5 | (uint)t;
        static uint Str(int t, int n, int offset) => 0xF9000000u | (uint)(offset / 8) << 10 | (uint)n << 5 | (uint)t;
        static uint Add(int d, int n, int offset) => 0x91000000u | (uint)offset << 10 | (uint)n << 5 | (uint)d;
        const uint ret = 0xD65F03C0, call = 0x94000001, returnSelf = 0xAA1303E0;
        IReadOnlyDictionary<ulong, RuntimeHelper> Identify(int flags, bool publishes)
        {
            var words = new Dictionary<ulong, uint>
            {
                [0x1000] = 0xB9400000u | (uint)(layout.ClassInitializationExceptionGCHandle / 4) << 10, [0x1004] = ret,
                [0x2000] = Add(8, 0, flags), [0x2004] = 0x79400108, [0x2008] = ret, // ldrh w8, [x8]
                [0x3000] = 0xAA0003F3, [0x3004] = call, [0x3008] = returnSelf, [0x300c] = ret,
                [0x4000] = call, [0x4004] = call, [0x4008] = call, [0x400c] = call, [0x4010] = call,
                [0x4014] = Ldr(8, 0, layout.MethodRgctxData), [0x4018] = Ldr(9, 0, layout.MethodGenericMethod),
                [0x401c] = publishes ? Str(8, 0, layout.MethodRgctxData) : Ldr(8, 0, layout.MethodRgctxData), [0x4020] = ret,
            };
            var map = new StubCodeMap(MinimalImage(), words, Function(0x1000, 8), Function(0x2000, 0xc), Function(0x3000, 0x10), Function(0x4000, 0x24));
            var scan = new StubScan(map, new Dictionary<ulong, CodeRef[]>
            {
                [0x1000] = [new CodeRef(0x1000, 0x2000, RefKind.Call, 0)],
                [0x3000] = [new CodeRef(0x3004, 0x4000, RefKind.Call, 0)],
            });
            return new RuntimeHelpers(map, scan, layout, new Dictionary<ulong, int>()).Identify(new Dictionary<ulong, int> { [0x1000] = 1, [0x3000] = 1 });
        }
        var found = Identify(layout.ClassBitflags1, true);
        check.Equal(HelperKind.InitializedTypeInfo, found[0x1000].Kind, "标志的地址先算出来再读 16 位，仍是类初始化");
        check.Equal(HelperKind.InitMethodRgctx, found[0x3000].Kind, "加锁之后才读 rgctx_data，建好之后写回");
        var other = Identify(layout.ClassBitflags1 + 2, false);
        check.Equal(HelperKind.Unknown, other[0x1000].Kind, "算出的是别的字段的地址");
        check.Equal(HelperKind.Unknown, other[0x3000].Kind, "读取靠后又没有写回，不是建立 RGCTX");

        // il2cpp_object_get_virtual_method：先调用一个函数判断是不是接口，读到接口表之后的那次调用才是查接口的慢路径。
        ulong? Slow(params (ulong Site, ulong Target)[] calls)
        {
            var image = ExportImage("il2cpp_object_get_virtual_method", 0x1000);
            var words = new Dictionary<ulong, uint>
            {
                [0x1000] = call, [0x1004] = 0x79400000u | (uint)(layout.ClassInterfaceOffsetsCount / 2) << 10 | 8, [0x1008] = Ldr(9, 0, layout.ClassInterfaceOffsets),
                [0x100c] = call, [0x1010] = ret, [0x2000] = ret, [0x3000] = ret,
            };
            var map = new StubCodeMap(image, words, Function(0x1000, 0x14), Function(0x2000, 4), Function(0x3000, 4));
            var scan = new StubScan(map, new Dictionary<ulong, CodeRef[]> { [0x1000] = [.. calls.Select(c => new CodeRef(c.Site, c.Target, RefKind.Call, 0))] });
            return new RuntimeHelpers(map, scan, layout, new Dictionary<ulong, int>()).Identify(new Dictionary<ulong, int> { [0x2000] = 1, [0x3000] = 1 })
                .Where(h => h.Value.Kind == HelperKind.InterfaceLookup).Select(h => (ulong?)h.Key).SingleOrDefault();
        }
        check.Equal((ulong?)0x3000, Slow((0x1000, 0x2000), (0x100c, 0x3000)), "查接口的慢路径取读到接口表之后的调用");
        check.Equal((ulong?)null, Slow((0x1000, 0x2000)), "读到接口表之后没有调用时不认");
    }

    /// <summary>默认类表：从填表的代码读出每个地址放的类。</summary>
    private static void DefaultClassCases(Assertions check)
    {
        const ulong table = 0x9000, fill = 0x1000;
        string[] names = ["Object", "Byte", "Void", "Boolean", "Int16", "Int32", "Int64", "Single", "Double", "Char", "String", "Enum", "Array", "Delegate", "MulticastDelegate", "Type", "Exception", "Thread"];
        TypeDef Class(string name) => new()
        {
            Index = 0, Assembly = "mscorlib.dll", Namespace = "System", Name = name, Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var types = names.Select(Class).ToArray();
        var text = "System\0" + string.Concat(names.Select(n => n + "\0"));
        var image = ExternCallChecks.TestImage(text);
        ulong Address(string name) => ExternCallChecks.StringAddress + (ulong)text.IndexOf("\0" + name + "\0", StringComparison.Ordinal) + 1;
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = 31, Assemblies = [], Types = types, Methods = [], Fields = [],
            RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [], Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        Read X(int index) => new(Storage.Gpr(index), 64);
        DefaultClasses Read(int count, Func<int, Stmt[]>? store = null, bool twice = false)
        {
            // 每一项：取两个名字、调用、写进表里；表的地址在循环外放进跨调用保留的寄存器。
            var program = new Dictionary<ulong, Stmt[]> { [fill] = [new Assign(fill, Storage.Gpr(19), Expr.C(table, 64))] };
            var pc = fill + 4;
            for (var i = 0; i < count; i++)
            {
                program[pc] = [new Assign(pc, Storage.Gpr(1), Expr.C(ExternCallChecks.StringAddress, 64)), new Assign(pc, Storage.Gpr(2), Expr.C(Address(names[i]), 64))];
                program[pc + 4] = [new Call(pc + 4, CallKind.Direct, Expr.C(0x5000, 64))];
                program[pc + 8] = store?.Invoke(i) ?? [new Store(pc + 8, new Binary(BinOp.Add, X(19), Expr.C((ulong)i * 8, 64), 64), X(0))];
                pc += 12;
            }
            CodeFunction[] functions = [new(fill, pc, CodeRegion.Runtime, default), new(pc, pc + 4, CodeRegion.Runtime, default)];
            var map = new StubCodeMap(image, null, functions);
            var landmark = new CodeRef(fill + 4, Address("MulticastDelegate"), RefKind.Address, 0);
            var scan = new StubScan(map, new Dictionary<ulong, CodeRef[]> { [fill] = [landmark], [pc] = twice ? [landmark] : [] });
            return DefaultClasses.Build(model, map, scan, new StubMachine(program));
        }
        var all = Read(names.Length);
        check.True(all.Slots.Count == names.Length && names.Select((n, i) => all.At(table + (ulong)i * 8) is DefinitionRef d && d.Definition.Name == n).All(x => x), "逐项读出每个地址放的类");
        check.True(all.At(table + (ulong)names.Length * 8) is null, "表以外的地址没有类");
        check.Equal(0, Read(8).Slots.Count, "只取了几个类的不是那张表");
        check.Equal(names.Length - 2, Read(names.Length, i => i == 3 ? [new Store(0, X(19), X(0))] : [new Store(0, new Binary(BinOp.Add, X(19), Expr.C((ulong)i * 8, 64), 64), X(0))]).Slots.Count,
            "同一个地址写过两个类时都不算");
        check.Equal(0, Read(names.Length, i => [new Call(0, CallKind.Direct, Expr.C(0x6000, 64)), new Store(0, new Binary(BinOp.Add, X(19), Expr.C((ulong)i * 8, 64), 64), X(0))]).Slots.Count,
            "写进去的是后来别的调用的结果");
        check.Equal(0, Read(names.Length, i => [new Jump(0, fill), new Store(0, new Binary(BinOp.Add, X(19), Expr.C((ulong)i * 8, 64), 64), X(0))]).Slots.Count, "跳走之后寄存器里不一定还是刚才的值");
    }

    private static void HelperFingerprintCases(Assertions check)
    {
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        CodeFunction Function(ulong start, ulong size) => new(start, start + size, CodeRegion.Runtime, BoundaryEvidence.EhFrame);
        var words = new Dictionary<ulong, uint>
        {
            [0x2000] = 0xb940d800, // ldr w0, [x0, #0xd8] initializationExceptionGCHandle
            [0x2004] = 0xd65f03c0, // ret
            [0x3000] = 0x3944d408, // ldrb w8, [x0, #0x135] initialized 位
            [0x3004] = 0xd65f03c0,
            [0x1000] = 0x3944d408, // ldrb w8, [x0, #0x135]
            [0x1004] = 0x140003ff, // b 0x2000
            [0x5000] = 0x39414c08, // ldrb w8, [x0, #0x53] MethodBitflags
            [0x5004] = 0xf9402009, // ldr x9, [x0, #0x40]
            [0x5008] = 0xf9402029, // ldr x9, [x1, #0x40]
            [0x500c] = 0xd65f03c0,
            [0x7000] = 0xf9402000, // ldr x0, [x0, #0x40]
            [0x7004] = 0x3944d408, // ldrb w8, [x0, #0x135]
            [0x7008] = 0xd65f03c0,
        };
        var map = new StubCodeMap(MinimalImage(), words,
            Function(0x1000, 0x08), Function(0x2000, 0x08), Function(0x3000, 0x08), Function(0x5000, 0x24), Function(0x7000, 0x24));
        var scan = new StubScan(map, new Dictionary<ulong, CodeRef[]>
        {
            [0x1000] = [new CodeRef(0x1004, 0x2000, RefKind.TailCall, 0)],
            [0x2000] = [new CodeRef(0x2000, 0x3000, RefKind.Call, 0)],
            [0x5000] = [new CodeRef(0x5000, 0x6000, RefKind.Call, 0)],
            [0x7000] = [new CodeRef(0x7004, 0x2000, RefKind.Call, 0)],
        });
        var helpers = new RuntimeHelpers(map, scan, layout, new Dictionary<ulong, int>());
        var results = helpers.Identify(new Dictionary<ulong, int> { [0x1000] = 1, [0x5000] = 1, [0x7000] = 1 });
        check.Equal(HelperKind.InitializedTypeInfo, results[0x1000].Kind, "InitializedTypeInfo 快路径指纹：检查类初始化位后进入慢路径");
        check.Equal(HelperKind.GenericVirtualResolver, results[0x5000].Kind, "GenericVirtualResolver 指纹：按 MethodBitflags 与泛型方法上下文取封闭方法");
        check.Equal(HelperKind.ReferenceOrContainsReferences, results[0x7000].Kind, "ReferenceOrContainsReferences 指纹：类型实参引用或类 has_references 位");

        var wrongWords = new Dictionary<ulong, uint>(words);
        wrongWords[0x1000] = 0x3944cc08; // ldrb w8, [x0, #0x133] 不是 initialized 位
        wrongWords[0x5008] = 0xf9402429; // 第二个泛型上下文读取使用错误偏移
        wrongWords[0x7004] = 0x3944cc08;
        var wrongMap = new StubCodeMap(MinimalImage(), wrongWords,
            Function(0x1000, 0x08), Function(0x2000, 0x08), Function(0x3000, 0x08), Function(0x5000, 0x24), Function(0x7000, 0x24));
        var wrongScan = new StubScan(wrongMap, new Dictionary<ulong, CodeRef[]>
        {
            [0x1000] = [new CodeRef(0x1004, 0x2000, RefKind.TailCall, 0)],
            [0x2000] = [new CodeRef(0x2000, 0x3000, RefKind.Call, 0)],
            [0x5000] = [new CodeRef(0x5000, 0x6000, RefKind.Call, 0)],
            [0x7000] = [new CodeRef(0x7004, 0x2000, RefKind.Call, 0)],
        });
        var wrong = new RuntimeHelpers(wrongMap, wrongScan, layout, new Dictionary<ulong, int>())
            .Identify(new Dictionary<ulong, int> { [0x1000] = 1, [0x5000] = 1, [0x7000] = 1 });
        check.True(wrong.Values.All(h => h.Kind == HelperKind.Unknown), "指纹偏移或指令证据不符时不识别");

        // 展开库从系统库导入时与静态链接时是同一个操作。
        CodeFunction Plt(ulong start, string name) => new(start, start + 0x10, CodeRegion.Plt, BoundaryEvidence.EhFrame) { Import = name };
        var importMap = new StubCodeMap(MinimalImage(), [], Plt(0x8000, "_Unwind_Resume"), Plt(0x8010, "memcpy"));
        var imported = new RuntimeHelpers(importMap, new StubScan(importMap, []), layout, new Dictionary<ulong, int>()).Identify(new Dictionary<ulong, int> { [0x8000] = 1, [0x8010] = 1 });
        check.Equal(HelperKind.UnwindResume, imported[0x8000].Kind, "导入的 _Unwind_Resume 是继续展开");
        check.True(imported[0x8010] is { Kind: HelperKind.Import, Detail: "memcpy" }, "其余导入仍按名字交给后面");

        var prototype = HelperPrototypes.Fixed(HelperKind.ResolveIcall);
        check.True(prototype is { Operation: null, ParameterCount: 1, ReturnsValue: true },
            "HelperPrototypes.Fixed 登记 ResolveIcall 为单参有返回值原型");

        var exchangeWords = new Dictionary<ulong, uint>
        {
            [0x4000] = 0xa9bf4ffe, [0x4004] = 0xc85ffc13, [0x4008] = 0xc808fc01, [0x400c] = 0x35ffffc8,
            [0x4010] = 0xd5033bbf, [0x4014] = 0x940007fb, [0x4018] = 0xaa1303e0, [0x401c] = 0xa8c14ffe, [0x4020] = 0xd65f03c0,
            [0x6000] = 0xd65f03c0,
        };
        var exchangeImage = ExportImage("il2cpp_gc_wbarrier_set_field", 0x6000);
        var exchangeMap = new StubCodeMap(exchangeImage, exchangeWords, Function(0x4000, 36), Function(0x6000, 4));
        var exchangeScan = new StubScan(exchangeMap, new Dictionary<ulong, CodeRef[]>
        {
            [0x4000] = [new CodeRef(0x4014, 0x6000, RefKind.Call, 0)],
        });
        var exchange = new RuntimeHelpers(exchangeMap, exchangeScan, layout, new Dictionary<ulong, int>())
            .Identify(new Dictionary<ulong, int> { [0x4000] = 1 });
        check.Equal(HelperKind.ExchangeReference, exchange[0x4000].Kind,
            "ExchangeReference 指纹：独占读写交换重试、内存屏障、GC 写屏障并返回旧引用");

        var alteredWords = new Dictionary<ulong, uint>(exchangeWords) { [0x4008] = 0xc808fc02 };
        var alteredMap = new StubCodeMap(exchangeImage, alteredWords, Function(0x4000, 36), Function(0x6000, 4));
        var alteredScan = new StubScan(alteredMap, new Dictionary<ulong, CodeRef[]>
        {
            [0x4000] = [new CodeRef(0x4014, 0x6000, RefKind.Call, 0)],
        });
        var altered = new RuntimeHelpers(alteredMap, alteredScan, layout, new Dictionary<ulong, int>())
            .Identify(new Dictionary<ulong, int> { [0x4000] = 1 });
        check.Equal(HelperKind.Unknown, altered[0x4000].Kind, "引用交换指令序列不符时不识别为 ExchangeReference");

        var bareWords = new Dictionary<ulong, uint>(exchangeWords);
        var bareMap = new StubCodeMap(MinimalImage(), bareWords, Function(0x4000, 36), Function(0x6000, 4));
        var bareScan = new StubScan(bareMap, new Dictionary<ulong, CodeRef[]>
        {
            [0x4000] = [new CodeRef(0x4014, 0x6000, RefKind.Call, 0)],
        });
        var bare = new RuntimeHelpers(bareMap, bareScan, layout, new Dictionary<ulong, int>())
            .Identify(new Dictionary<ulong, int> { [0x4000] = 1 });
        check.Equal(HelperKind.Unknown, bare[0x4000].Kind, "屏障调用目标不是已识别写屏障时不识别为 ExchangeReference");
    }

    private static void OutlinedInvokerInliningCases(Assertions check)
    {
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var x0 = Storage.Gpr(0);
        var x1 = Storage.Gpr(1);
        var x2 = Storage.Gpr(2);
        var x3 = Storage.Gpr(3);
        var x19 = Storage.Gpr(19);
        const ulong callerDirect = 0x1000;
        const ulong callerTail = 0x1100;
        const ulong callerNeg = 0x1200;
        const ulong virtualStub = 0x2000;
        const ulong ifaceStub = 0x2100;
        const ulong globalStub = 0x2200;
        const ulong unknownCallStub = 0x2300;
        const ulong registeredStub = 0x2400;
        const ulong ifaceLookup = 0x3000;
        const ulong otherCallee = 0x3100;

        var functions = new[]
        {
            new CodeFunction(callerDirect, callerDirect + 16, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(callerTail, callerTail + 8, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(callerNeg, callerNeg + 20, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(virtualStub, virtualStub + 24, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(ifaceStub, ifaceStub + 24, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(globalStub, globalStub + 24, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(unknownCallStub, unknownCallStub + 24, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(registeredStub, registeredStub + 24, CodeRegion.Managed, BoundaryEvidence.EhFrame),
        };
        var map = new StubCodeMap(MinimalImage(), [], functions);
        var program = new Dictionary<ulong, Stmt[]>
        {
            // 1. 直接与尾调用虚调用器桩
            [callerDirect] = [new Call(callerDirect, CallKind.Direct, Expr.C(virtualStub, 64))],
            [callerDirect + 4] = [new Call(callerDirect + 4, CallKind.Direct, Expr.C(ifaceStub, 64))],
            [callerDirect + 8] = [new Return(callerDirect + 8)],
            [callerTail] = [new Call(callerTail, CallKind.Tail, Expr.C(virtualStub, 64))],
            [virtualStub] = [new Assign(virtualStub, x2, new Load(new Read(x1, 64), 64))],
            [virtualStub + 4] = [new Assign(virtualStub + 4, x3, new Load(new Binary(BinOp.Add, new Binary(BinOp.Add, new Read(x2, 64), new Binary(BinOp.Shl, new Read(x0, 64), Expr.C(4, 64), 64), 64), Expr.C((ulong)layout.ClassVtable, 64), 64), 64))],
            [virtualStub + 8] = [new Call(virtualStub + 8, CallKind.TailIndirect, new Read(x3, 64))],

            // 2. 接口调用器桩（读 ClassInterfaceOffsets + 调 InterfaceLookup 后间接尾跳）
            [ifaceStub] = [new Assign(ifaceStub, x2, new Load(new Read(x0, 64), 64))],
            [ifaceStub + 4] = [new Assign(ifaceStub + 4, x19, new Load(new Binary(BinOp.Add, new Read(x2, 64), Expr.C((ulong)layout.ClassInterfaceOffsets, 64), 64), 64))],
            [ifaceStub + 8] = [new Call(ifaceStub + 8, CallKind.Direct, Expr.C(ifaceLookup, 64))],
            [ifaceStub + 12] = [new Call(ifaceStub + 12, CallKind.TailIndirect, new Load(new Read(x19, 64), 64))],

            // 3. 反例桩：含全局引用 / 含未知直接调用 / 已有托管注册入口
            [globalStub] = [new Assign(globalStub, x2, new Load(new Read(x1, 64), 64))],
            [globalStub + 4] = [new Assign(globalStub + 4, x3, new Load(new Binary(BinOp.Add, new Read(x2, 64), Expr.C((ulong)layout.ClassVtable, 64), 64), 64))],
            [globalStub + 8] = [new Call(globalStub + 8, CallKind.TailIndirect, new Read(x3, 64))],
            [unknownCallStub] = [new Call(unknownCallStub, CallKind.Direct, Expr.C(otherCallee, 64))],
            [unknownCallStub + 4] = [new Call(unknownCallStub + 4, CallKind.TailIndirect, new Read(x0, 64))],
            [registeredStub] = [new Assign(registeredStub, x2, new Load(new Read(x1, 64), 64))],
            [registeredStub + 4] = [new Assign(registeredStub + 4, x3, new Load(new Binary(BinOp.Add, new Read(x2, 64), Expr.C((ulong)layout.ClassVtable, 64), 64), 64))],
            [registeredStub + 8] = [new Call(registeredStub + 8, CallKind.TailIndirect, new Read(x3, 64))],
            [callerNeg] = [new Call(callerNeg, CallKind.Direct, Expr.C(globalStub, 64))],
            [callerNeg + 4] = [new Call(callerNeg + 4, CallKind.Direct, Expr.C(unknownCallStub, 64))],
            [callerNeg + 8] = [new Call(callerNeg + 8, CallKind.Direct, Expr.C(registeredStub, 64))],
            [callerNeg + 12] = [new Return(callerNeg + 12)],
        };
        var machine = new StubMachine(program, (start, _) => start == globalStub);
        var model = new ProgramModel
        {
            Image = map.Image, MetadataVersion = 31, Assemblies = [], Types = [], Methods = [],
            Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var regOwner = new TypeDef
        {
            Index = 0, Assembly = "a.dll", Namespace = "N", Name = "T", Token = 1,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var regMethod = new MethodDef
        {
            Index = 0, Owner = regOwner,
            Name = "M", Token = 0x06000001, Attributes = MethodAttributes.Public, ImplAttributes = MethodImplAttributes.IL,
            Slot = -1, ReturnType = new PrimitiveRef("void"), Address = registeredStub,
        };
        var regEntry = new CodeEntry(registeredStub, EntryKind.Method, new MethodRef(regMethod, [], []), 0, null);
        var facts = new BaseFacts
        {
            Model = model, Code = map, Machine = machine, RuntimeLayout = layout,
            Abi = new ManagedAbi(new StubLayouts(), layout),
            Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
            {
                [ifaceLookup] = new(ifaceLookup, HelperKind.InterfaceLookup, null, "test", 1),
            }),
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0,
                Entries = [regEntry],
                ByAddress = new Dictionary<ulong, CodeEntry[]> { [registeredStub] = [regEntry] },
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        };
        var lifter = new FunctionLifter(facts) { InlinesClosures = true };

        var directLifted = lifter.Lift(callerDirect, null, null, simplify: true, promoteFrameSlots: false);
        var directCalls = directLifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        check.True(directLifted.Succeeded
            && !directCalls.Any(c => c.Target is Const t && (t.Value == virtualStub || t.Value == ifaceStub))
            && directCalls.Count(c => c.Kind == CallKind.Indirect) == 2
            && directCalls.Any(c => c.Target is Const t && t.Value == ifaceLookup),
            "语义内联未注册的虚调用器与接口调用器桩并展开为间接调用");

        var tailLifted = lifter.Lift(callerTail, null, null, simplify: true, promoteFrameSlots: false);
        var tailCalls = tailLifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        check.True(tailLifted.Succeeded
            && !tailCalls.Any(c => c.Target is Const t && t.Value == virtualStub)
            && tailCalls.Any(c => c.Kind == CallKind.TailIndirect),
            "尾调用虚调用器桩时内联并保持尾派发语义");

        var negLifted = lifter.Lift(callerNeg, null, null, simplify: true, promoteFrameSlots: false);
        var negTargets = negLifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>()
            .Select(c => (c.Target as Const)?.Value ?? 0).ToHashSet();
        check.True(negLifted.Succeeded && negTargets.Contains(globalStub) && negTargets.Contains(unknownCallStub) && negTargets.Contains(registeredStub),
            "反例：含全局数据引用、未知直接调用或已注册入口时不误内联");
    }

    /// <summary>提升需要的事实只有签名与运行时函数的身份，另有跳到另一个函数的入口按转到的那个算。</summary>
    private sealed class ExpansionFacts(ICodeMap code, IMachine machine, Dictionary<ulong, CallSignature> signatures, Dictionary<ulong, HelperKind> kinds, Dictionary<ulong, HelperKind> reached) : IFunctionFacts
    {
        public ICodeMap Code => code;
        public IMachine Machine => machine;
        public ImageDocument Image => code.Image;
        public RuntimeStructLayout RuntimeLayout { get; } = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        public IExceptionContract Exceptions => machine.Exceptions;
        public bool PromoteFrameSlots => false;
        public bool CheckForm => false;
        public CallSignature? ResolveSignature(ulong target) => signatures.GetValueOrDefault(target);
        public HelperKind HelperKindAt(ulong address) => kinds.GetValueOrDefault(address);
        public HelperKind HelperReachedAt(ulong address) => reached.GetValueOrDefault(address, HelperKindAt(address));
        public int SharedFieldTemplateWidth(ulong address) => 0;
        public MethodDef[] InternalCallImplementationsAt(ulong address) => [];
        public bool IsInternalCallImplementation(ulong address) => false;
    }

    /// <summary>没有身份的函数能不能展开到调用处：闭包、codegen 内联成员函数的外提副本。</summary>
    private static void ExpandedBodyCases(Assertions check)
    {
        const ulong caller = 0x1000, target = 0x2000, callee = 0x3000, wrapper = 0x4000, barrier = 0x5000, other = 0x6000;
        var (x0, x1, x2) = (Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2));
        Call To(ulong address, CallKind kind = CallKind.Direct) => new(0, kind, Expr.C(address, 64));
        // 调用者把栈上捕获区的地址交给它。每条语句占四个字节；size 是登记的函数大小，默认比小函数展开的上限大。返回调用者里剩下的直接调用。
        ulong[] Remaining(Dictionary<ulong, Stmt[]> bodies, Dictionary<ulong, CallSignature> signatures, uint size = 0x80, HelperKind behind = HelperKind.WriteBarrier)
        {
            var program = new Dictionary<ulong, Stmt[]>();
            foreach (var (start, body) in bodies.Append(new(caller, [new Assign(0, x0, new Binary(BinOp.Add, new Read(Arm64Machine.CreateConvention().StackPointer, 64), Expr.C(0x10, 64), 64)), To(target), new Return(0)])))
                for (var i = 0; i < body.Length; i++)
                    program[start + (ulong)i * 4] = [body[i] switch { Assign a => a with { Address = start + (ulong)i * 4 }, Call c => c with { Address = start + (ulong)i * 4 }, Store s => s with { Address = start + (ulong)i * 4 }, var r => new Return(start + (ulong)i * 4) }];
            var functions = bodies.Select(b => new CodeFunction(b.Key, b.Key + (b.Key == target ? size : (ulong)b.Value.Length * 4), CodeRegion.Runtime, BoundaryEvidence.Reference)).Append(new(caller, caller + 12, CodeRegion.Managed, BoundaryEvidence.EhFrame)).ToArray();
            var facts = new ExpansionFacts(new StubCodeMap(MinimalImage(), [], functions), new StubMachine(program), signatures, new() { [barrier] = HelperKind.WriteBarrier }, new() { [wrapper] = behind });
            var lifted = new FunctionLifter(facts) { InlinesClosures = true }.Lift(caller, null, null, simplify: true, promoteFrameSlots: false);
            check.True(lifted.Succeeded, $"展开用例提升成功（{string.Join("; ", lifted.Errors)}）");
            return [.. lifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Select(c => ((Const)c.Target).Value)];
        }

        // 闭包取出捕获的对象调用一个方法。机器码相同的几个方法共用那个地址，签名列着并集：第二个实参不一定真的读。
        Dictionary<ulong, Stmt[]> Captured(params Stmt[] body) => new() { [target] = [new Assign(0, x0, new Load(new Read(x0, 64), 64)), To(callee), new Return(0)], [callee] = body };
        var union = new Dictionary<ulong, CallSignature> { [callee] = new([new(x0, 64), new(x1, 64)], [x0], "合并的签名") };
        var unread = Remaining(Captured(new Assign(0, x0, new Load(new Read(x0, 64), 64)), new Return(0)), union);
        check.True(unread is [callee], $"被调方的机器码不读那个寄存器：函数只读捕获的内容，是闭包，展开（{string.Join(" ", unread.Select(t => $"{t:x}"))}）");
        check.True(Remaining(Captured(new Assign(0, x0, new Load(new Read(x1, 64), 64)), new Return(0)), union) is [target], "反例：被调方真的读它，那就是这个函数的第二个实参，不是闭包");
        check.True(Remaining(Captured(new Return(0)), union) is [callee], "被调方是空函数时一样：调用照旧留着，它可以是源码里对基类空方法的调用");

        // 经包着一层的写屏障写字段。
        Dictionary<ulong, Stmt[]> Setting(ulong through) => new() { [target] = [new Store(0, new Read(x0, 64), new Read(x1, 64)), To(through), new Return(0)], [wrapper] = [To(barrier, CallKind.Tail)], [other] = [new Assign(0, x2, new Load(new Read(x0, 64), 64)), To(other), new Return(0)] };
        check.True(Remaining(Setting(wrapper), []) is [wrapper] or [barrier], "写字段之后转到写屏障的跳板：是内联成员函数的外提副本，展开");
        check.True(Remaining(Setting(other), []) is [target], "反例：调用的是来历不明的函数，不展开");
        check.True(Remaining(Setting(wrapper), [], size: 0x200) is [target], "反例：太大的函数不是外提的成员函数");
    }

    private static void SmallHelperExpansionCases(Assertions check)
    {
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var x0 = Storage.Gpr(0);
        var x1 = Storage.Gpr(1);
        var x2 = Storage.Gpr(2);
        var x3 = Storage.Gpr(3);
        var x19 = Storage.Gpr(19);
        var sp = Arm64Machine.CreateConvention().StackPointer;

        const ulong caller = 0x1000;
        const ulong leafAdd = 0x2000;
        const ulong outerNested = 0x2100;
        const ulong innerNested = 0x2140;
        const ulong indirectStub = 0x2200;
        const ulong indirectCallStub = 0x2220;
        const ulong indirectTailStub = 0x2240;
        const ulong tooBig = 0x2300;
        const ulong selfRec = 0x2400;
        const ulong mutualA = 0x2500;
        const ulong mutualB = 0x2540;
        const ulong stackHelper = 0x2600;
        const ulong callerStack = 0x1100;
        const ulong callerStack2 = 0x1140;
        const ulong outerStack2 = 0x2640;
        const ulong innerStack2 = 0x2680;
        const ulong chain0 = 0x2700;
        const ulong chain1 = 0x2720;
        const ulong chain2 = 0x2740;
        const ulong chain3 = 0x2760;
        const ulong chain4 = 0x2780;
        const ulong callerChain = 0x1200;
        const ulong callerReg = 0x1300;
        const ulong outerReg = 0x2800;
        const ulong innerReg = 0x2840;

        var functions = new[]
        {
            new CodeFunction(caller, caller + 44, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(callerStack, callerStack + 24, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(callerStack2, callerStack2 + 24, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(callerChain, callerChain + 8, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(callerReg, callerReg + 12, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(leafAdd, leafAdd + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(outerNested, outerNested + 12, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(innerNested, innerNested + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(indirectStub, indirectStub + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(indirectCallStub, indirectCallStub + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(indirectTailStub, indirectTailStub + 4, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(tooBig, tooBig + 100, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(selfRec, selfRec + 12, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(mutualA, mutualA + 12, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(mutualB, mutualB + 12, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(stackHelper, stackHelper + 20, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(outerStack2, outerStack2 + 20, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(innerStack2, innerStack2 + 16, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(chain0, chain0 + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(chain1, chain1 + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(chain2, chain2 + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(chain3, chain3 + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(chain4, chain4 + 8, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(outerReg, outerReg + 16, CodeRegion.Runtime, BoundaryEvidence.Reference),
            new CodeFunction(innerReg, innerReg + 12, CodeRegion.Runtime, BoundaryEvidence.Reference),
        };
        var map = new StubCodeMap(MinimalImage(), [], functions);
        var program = new Dictionary<ulong, Stmt[]>
        {
            // 调用点覆盖：可展开叶函数、嵌套两层、间接跳转、间接调用、间接尾调、超上限、自递归、互递归
            [caller] = [new Call(caller, CallKind.Direct, Expr.C(leafAdd, 64))],
            [caller + 4] = [new Call(caller + 4, CallKind.Direct, Expr.C(outerNested, 64))],
            [caller + 8] = [new Call(caller + 8, CallKind.Direct, Expr.C(indirectStub, 64))],
            [caller + 12] = [new Call(caller + 12, CallKind.Direct, Expr.C(tooBig, 64))],
            [caller + 16] = [new Call(caller + 16, CallKind.Direct, Expr.C(selfRec, 64))],
            [caller + 20] = [new Call(caller + 20, CallKind.Direct, Expr.C(mutualA, 64))],
            [caller + 24] = [new Call(caller + 24, CallKind.Direct, Expr.C(indirectCallStub, 64))],
            [caller + 28] = [new Call(caller + 28, CallKind.Direct, Expr.C(indirectTailStub, 64))],
            [caller + 32] = [new Return(caller + 32)],

            [leafAdd] = [new Assign(leafAdd, x0, new Binary(BinOp.Add, new Read(x0, 64), new Read(x1, 64), 64))],
            [leafAdd + 4] = [new Return(leafAdd + 4)],

            [outerNested] = [new Call(outerNested, CallKind.Direct, Expr.C(innerNested, 64))],
            [outerNested + 4] = [new Assign(outerNested + 4, x0, new Binary(BinOp.Xor, new Read(x0, 64), Expr.C(1, 64), 64))],
            [outerNested + 8] = [new Return(outerNested + 8)],
            [innerNested] = [new Assign(innerNested, x0, new Load(new Binary(BinOp.Add, new Read(x0, 64), Expr.C(8, 64), 64), 64))],
            [innerNested + 4] = [new Return(innerNested + 4)],

            [indirectStub] = [new IndirectJump(indirectStub, new Read(x0, 64)) { Targets = [indirectStub] }],
            [indirectCallStub] =
            [
                new Call(indirectCallStub, CallKind.Indirect, new Read(x0, 64)),
                new Return(indirectCallStub + 4),
            ],
            [indirectTailStub] = [new Call(indirectTailStub, CallKind.TailIndirect, new Read(x0, 64))],
            [tooBig] = [new Assign(tooBig, x0, Expr.C(1, 64))],
            [tooBig + 4] = [new Return(tooBig + 4)],

            [selfRec] = [new Branch(selfRec, new Compare(Cond.Eq, new Read(x0, 64), Expr.C(0, 64)), selfRec + 8, selfRec + 4)],
            [selfRec + 4] = [new Call(selfRec + 4, CallKind.Direct, Expr.C(selfRec, 64))],
            [selfRec + 8] = [new Return(selfRec + 8)],

            [mutualA] = [new Branch(mutualA, new Compare(Cond.Eq, new Read(x0, 64), Expr.C(0, 64)), mutualA + 8, mutualA + 4)],
            [mutualA + 4] = [new Call(mutualA + 4, CallKind.Direct, Expr.C(mutualB, 64))],
            [mutualA + 8] = [new Return(mutualA + 8)],
            [mutualB] = [new Branch(mutualB, new Compare(Cond.Eq, new Read(x0, 64), Expr.C(0, 64)), mutualB + 8, mutualB + 4)],
            [mutualB + 4] = [new Call(mutualB + 4, CallKind.Direct, Expr.C(mutualA, 64))],
            [mutualB + 8] = [new Return(mutualB + 8)],

            // 深度超限链（5 层：chain0 -> chain1 -> chain2 -> chain3 -> chain4）
            [callerChain] = [new Call(callerChain, CallKind.Direct, Expr.C(chain0, 64))],
            [callerChain + 4] = [new Return(callerChain + 4)],
            [chain0] = [new Call(chain0, CallKind.Direct, Expr.C(chain1, 64))],
            [chain0 + 4] = [new Return(chain0 + 4)],
            [chain1] = [new Call(chain1, CallKind.Direct, Expr.C(chain2, 64))],
            [chain1 + 4] = [new Return(chain1 + 4)],
            [chain2] = [new Call(chain2, CallKind.Direct, Expr.C(chain3, 64))],
            [chain2 + 4] = [new Return(chain2 + 4)],
            [chain3] = [new Call(chain3, CallKind.Direct, Expr.C(chain4, 64))],
            [chain3 + 4] = [new Return(chain3 + 4)],
            [chain4] = [new Assign(chain4, x0, Expr.C(7, 64))],
            [chain4 + 4] = [new Return(chain4 + 4)],

            // 单层栈帧隔离（被调不恢复 sp，不隔离时调用方返回后读到的槽偏移会被冲移 -0x20 与被调相撞）
            [callerStack] = [new Assign(callerStack, sp, new Binary(BinOp.Sub, new Read(sp, 64), Expr.C(0x40, 64), 64))],
            [callerStack + 4] = [new Store(callerStack + 4, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), Expr.C(42, 64))],
            [callerStack + 8] = [new Call(callerStack + 8, CallKind.Direct, Expr.C(stackHelper, 64))],
            [callerStack + 12] = [new Assign(callerStack + 12, x2, new Load(new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), 64))],
            [callerStack + 16] = [new Assign(callerStack + 16, sp, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x40, 64), 64))],
            [callerStack + 20] = [new Return(callerStack + 20)],

            [stackHelper] = [new Assign(stackHelper, sp, new Binary(BinOp.Sub, new Read(sp, 64), Expr.C(0x20, 64), 64))],
            [stackHelper + 4] = [new Store(stackHelper + 4, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), Expr.C(99, 64))],
            [stackHelper + 8] = [new Assign(stackHelper + 8, x0, new Load(new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), 64))],
            [stackHelper + 12] = [new Return(stackHelper + 12)],

            // 两层嵌套栈帧隔离（外层与内层均不恢复 sp）
            [callerStack2] = [new Assign(callerStack2, sp, new Binary(BinOp.Sub, new Read(sp, 64), Expr.C(0x40, 64), 64))],
            [callerStack2 + 4] = [new Store(callerStack2 + 4, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), Expr.C(11, 64))],
            [callerStack2 + 8] = [new Call(callerStack2 + 8, CallKind.Direct, Expr.C(outerStack2, 64))],
            [callerStack2 + 12] = [new Assign(callerStack2 + 12, x3, new Load(new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), 64))],
            [callerStack2 + 16] = [new Assign(callerStack2 + 16, sp, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x40, 64), 64))],
            [callerStack2 + 20] = [new Return(callerStack2 + 20)],

            [outerStack2] = [new Assign(outerStack2, sp, new Binary(BinOp.Sub, new Read(sp, 64), Expr.C(0x20, 64), 64))],
            [outerStack2 + 4] = [new Store(outerStack2 + 4, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), Expr.C(22, 64))],
            [outerStack2 + 8] = [new Call(outerStack2 + 8, CallKind.Direct, Expr.C(innerStack2, 64))],
            [outerStack2 + 12] = [new Assign(outerStack2 + 12, x2, new Load(new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), 64))],
            [outerStack2 + 16] = [new Return(outerStack2 + 16)],

            [innerStack2] = [new Assign(innerStack2, sp, new Binary(BinOp.Sub, new Read(sp, 64), Expr.C(0x20, 64), 64))],
            [innerStack2 + 4] = [new Store(innerStack2 + 4, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), Expr.C(33, 64))],
            [innerStack2 + 8] = [new Assign(innerStack2 + 8, x0, new Load(new Binary(BinOp.Add, new Read(sp, 64), Expr.C(0x10, 64), 64), 64))],
            [innerStack2 + 12] = [new Return(innerStack2 + 12)],

            // 两层展开时保留寄存器初值：外层改写 x19=20 后调内层，内层改写 x19=30 前读取的 x19 必须是 20 而非最外层的 10
            [callerReg] = [new Assign(callerReg, x19, Expr.C(10, 64))],
            [callerReg + 4] = [new Call(callerReg + 4, CallKind.Direct, Expr.C(outerReg, 64))],
            [callerReg + 8] = [new Return(callerReg + 8)],

            [outerReg] = [new Assign(outerReg, x19, Expr.C(20, 64))],
            [outerReg + 4] = [new Call(outerReg + 4, CallKind.Direct, Expr.C(innerReg, 64))],
            [outerReg + 8] = [new Assign(outerReg + 8, x2, new Read(x19, 64))],
            [outerReg + 12] = [new Return(outerReg + 12)],

            [innerReg] = [new Assign(innerReg, x0, new Read(x19, 64))],
            [innerReg + 4] = [new Assign(innerReg + 4, x19, Expr.C(30, 64))],
            [innerReg + 8] = [new Return(innerReg + 8)],
        };

        var machine = new StubMachine(program);
        var model = new ProgramModel
        {
            Image = map.Image, MetadataVersion = 31, Assemblies = [], Types = [], Methods = [],
            Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var facts = new BaseFacts
        {
            Model = model, Code = map, Machine = machine, RuntimeLayout = layout,
            Abi = new ManagedAbi(new StubLayouts(), layout),
            Helpers = HelperDirectory.Empty,
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [],
                ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        };
        var lifter = new FunctionLifter(facts) { InlinesClosures = true };

        var lifted = lifter.Lift(caller, null, null, simplify: true, promoteFrameSlots: false);
        var allStmts = lifted.Function.Blocks.SelectMany(b => b.Statements).ToArray();
        var targets = allStmts.OfType<Call>()
            .Select(c => (c.Target as Const)?.Value ?? 0).ToHashSet();
        check.True(lifted.Succeeded
            && !targets.Contains(leafAdd)
            && !targets.Contains(outerNested)
            && !targets.Contains(innerNested),
            "可展开的叶函数与两层嵌套小函数均已展开");
        check.True(targets.Contains(indirectStub) && !allStmts.Any(s => s.Address == indirectStub),
            "反例：带间接跳转的小函数不展开");
        check.True(targets.Contains(indirectCallStub) && !allStmts.Any(s => s.Address == indirectCallStub),
            "反例：带间接调用的小函数不展开");
        check.True(targets.Contains(indirectTailStub) && !allStmts.Any(s => s.Address == indirectTailStub),
            "反例：带间接尾调的小函数不展开");
        check.True(targets.Contains(tooBig), "反例：超过大小上限的小函数不展开");
        check.True(targets.Contains(selfRec)
            && !allStmts.Any(s => s.Address is selfRec or selfRec + 4 or selfRec + 8),
            "反例：自递归小函数不展开（无内联块）");
        check.True(targets.Contains(mutualA)
            && !allStmts.Any(s => s.Address is mutualA or mutualA + 4 or mutualA + 8 or mutualB or mutualB + 4 or mutualB + 8),
            "反例：互递归小函数不展开（无内联块）");

        var chainLifted = lifter.Lift(callerChain, null, null, simplify: true, promoteFrameSlots: false);
        var chainTargets = chainLifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>()
            .Select(c => (c.Target as Const)?.Value ?? 0).ToHashSet();
        check.True(chainLifted.Succeeded && chainTargets.Contains(chain0), "反例：嵌套深度超过上限的小函数链不展开");

        var stackLifted = lifter.Lift(callerStack, new Read(x2, 64), null, simplify: true, promoteFrameSlots: false);
        var stackStmts = stackLifted.Function.Blocks.SelectMany(b => b.Statements).ToArray();
        var stackCalls = stackStmts.OfType<Call>().ToArray();
        var stores = stackStmts.OfType<Store>().ToArray();
        var callerStore = stores.FirstOrDefault(s => s.Value is Const { Value: 42 });
        var calleeStore = stores.FirstOrDefault(s => s.Value is Const { Value: 99 });
        var callerLoad = stackStmts.OfType<Define>().FirstOrDefault(d => d.Address == callerStack + 12);
        check.True(stackLifted.Succeeded
            && !stackCalls.Any(c => c.Target is Const t && t.Value == stackHelper)
            && callerStore?.Target is FrameAddress cf
            && calleeStore?.Target is FrameAddress sf
            && callerLoad?.Value is Load { Address: FrameAddress cl }
            && cf.Offset == -0x30
            && sf.Offset == -0x50
            && cl.Offset == -0x30,
            "单层非平衡栈帧隔离：被调写自己的私有帧，调用方同偏移槽读写均保持 -0x30");

        var stack2Lifted = lifter.Lift(callerStack2, new Binary(BinOp.Add, new Read(x2, 64), new Read(x3, 64), 64), null, simplify: true, promoteFrameSlots: false);
        var stack2Stmts = stack2Lifted.Function.Blocks.SelectMany(b => b.Statements).ToArray();
        var stack2Calls = stack2Stmts.OfType<Call>().ToArray();
        var stores2 = stack2Stmts.OfType<Store>().ToArray();
        var s1 = stores2.FirstOrDefault(s => s.Value is Const { Value: 11 });
        var s2 = stores2.FirstOrDefault(s => s.Value is Const { Value: 22 });
        var s3 = stores2.FirstOrDefault(s => s.Value is Const { Value: 33 });
        var outerLoad2 = stack2Stmts.OfType<Define>().FirstOrDefault(d => d.Address == outerStack2 + 12);
        var callerLoad2 = stack2Stmts.OfType<Define>().FirstOrDefault(d => d.Address == callerStack2 + 12);
        check.True(stack2Lifted.Succeeded
            && !stack2Calls.Any(c => c.Target is Const t && (t.Value == outerStack2 || t.Value == innerStack2))
            && s1?.Target is FrameAddress f1
            && s2?.Target is FrameAddress f2
            && s3?.Target is FrameAddress f3
            && outerLoad2?.Value is Load { Address: FrameAddress ol2 }
            && callerLoad2?.Value is Load { Address: FrameAddress cl2 }
            && f1.Offset == -0x30
            && f2.Offset == -0x50
            && f3.Offset == -0x70
            && ol2.Offset == -0x50
            && cl2.Offset == -0x30,
            "两层嵌套非平衡栈帧隔离：三层帧槽各自独立且外层与调用方读回各自原偏移");

        var regLifted = lifter.Lift(callerReg, new Read(x0, 64), null, simplify: true, promoteFrameSlots: false);
        var regCalls = regLifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        var regReturn = regLifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Return>().SingleOrDefault();
        var regDefs = regLifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        Expr UnwrapDef(Expr e)
        {
            for (var i = 0; i < 8 && e is Use u && regDefs.TryGetValue(u.Variable, out var next); i++) e = next;
            return e;
        }
        check.True(regLifted.Succeeded
            && !regCalls.Any(c => c.Target is Const t && (t.Value == outerReg || t.Value == innerReg))
            && regReturn?.Value is { } rv
            && UnwrapDef(rv) is Const { Value: 20 },
            "两层展开时内层改名的保留寄存器初值取外层改名后的当前值而非最外层调用方值");
    }

    /// <summary>托管代码不直接调用的 helper 不在目录里，要到问起时才认得出。</summary>
    private sealed class OnDemandDirectory(IReadOnlyDictionary<ulong, RuntimeHelper> listed, RuntimeHelper inner) : IHelperDirectory
    {
        public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers => listed;
        public RuntimeHelper? At(ulong address) => listed.GetValueOrDefault(address);
        public RuntimeHelper? FrozenAt(ulong address) => At(address);
        public RuntimeHelper? InternalCall(ulong address) => At(address) ?? (address == inner.Address ? inner : null);
    }

    /// <summary>运行时里的小函数：公开导出、模板内部调用的 helper、经 MethodInfo 的 invoker_method 转调的包装。</summary>
    private static void TemplateExpansionCases(Assertions check)
    {
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var (x0, x1) = (Storage.Gpr(0), Storage.Gpr(1));
        const ulong caller = 0x1000, exportLeaf = 0x2000, exportCaller = 0x2100, invoker = 0x2200, stranger = 0x2300, template = 0x2400, unknown = 0x2500, inner = 0x3000, nameless = 0x3100;
        (ulong Start, ulong Size)[] runtime = [(exportLeaf, 8), (exportCaller, 8), (invoker, 8), (stranger, 8), (template, 8), (unknown, 8), (inner, 200), (nameless, 200)];
        var map = new StubCodeMap(MinimalImage(), [], [new CodeFunction(caller, caller + 28, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            .. runtime.Select(r => new CodeFunction(r.Start, r.Start + r.Size, CodeRegion.Runtime, BoundaryEvidence.Reference))]);
        Stmt[] Through(ulong at, int offset) => [new Call(at, CallKind.Indirect, new Load(new Binary(BinOp.Add, new Read(x1, 64), Expr.C((ulong)offset, 64), 64), 64))];
        ulong[] called = [exportLeaf, exportCaller, invoker, stranger, template, unknown];
        var program = new Dictionary<ulong, Stmt[]>
        {
            [caller + 24] = [new Return(caller + 24)],
            [exportLeaf] = [new Assign(exportLeaf, x0, Expr.C(0, 64))], [exportLeaf + 4] = [new Return(exportLeaf + 4)],
            [exportCaller] = [new Call(exportCaller, CallKind.Direct, Expr.C(exportLeaf, 64))], [exportCaller + 4] = [new Return(exportCaller + 4)],
            [invoker] = Through(invoker, layout.MethodInvoker), [invoker + 4] = [new Return(invoker + 4)],
            [stranger] = Through(stranger, layout.MethodInvoker + 8), [stranger + 4] = [new Return(stranger + 4)],
            [template] = [new Call(template, CallKind.Direct, Expr.C(inner, 64))], [template + 4] = [new Return(template + 4)],
            [unknown] = [new Call(unknown, CallKind.Direct, Expr.C(nameless, 64))], [unknown + 4] = [new Return(unknown + 4)],
            [inner] = [new Return(inner)], [nameless] = [new Return(nameless)],
        };
        for (var k = 0; k < called.Length; k++) program[caller + (ulong)k * 4] = [new Call(caller + (ulong)k * 4, CallKind.Direct, Expr.C(called[k], 64))];
        var facts = new BaseFacts
        {
            Model = new ProgramModel
            {
                Image = map.Image, MetadataVersion = 31, Assemblies = [], Types = [], Methods = [], Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
                Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
            },
            Code = map, Machine = new StubMachine(program), RuntimeLayout = layout, Abi = new ManagedAbi(new StubLayouts(), layout),
            Helpers = new OnDemandDirectory(new[] { exportLeaf, exportCaller }.ToDictionary(a => a, a => new RuntimeHelper(a, HelperKind.Export, "test", "test", 1)), new(inner, HelperKind.ClassInit, null, "test", 0)),
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(), Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        };
        var lifted = new FunctionLifter(facts) { InlinesClosures = true }.Lift(caller, null, null, simplify: true, promoteFrameSlots: false);
        var kept = lifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Select(c => (c.Target as Const)?.Value ?? 0).ToHashSet();
        check.True(lifted.Succeeded && !kept.Contains(exportLeaf) && kept.Contains(exportCaller), "自己不调用别的函数的公开导出展开在调用处；反例：还调用别的函数的不展开");
        check.True(!kept.Contains(invoker) && kept.Contains(stranger), "经 MethodInfo 的 invoker_method 转调的包装展开；反例：转调的是别的字段");
        check.True(!kept.Contains(template) && kept.Contains(inner) && kept.Contains(unknown), "模板里调用的 helper 到问起时才认得出，模板照样展开；反例：认不出的不展开");
        // 模板展开之后，对内层 helper 的调用同样要认得出身份和签名。
        var program31 = new ProgramFacts(facts);
        Call Direct(ulong target) => new(0, CallKind.Direct, Expr.C(target, 64));
        check.True(new IdiomRewriter(program31).HelperOf(Direct(inner))?.Kind == HelperKind.ClassInit && new IdiomRewriter(program31).HelperOf(Direct(nameless)) is null, "展开之后露出来的 helper 按需取得身份；反例：认不出的没有身份");
        check.True(((ICallFacts)program31).ResolveSignature(inner) is not null && ((ICallFacts)program31).ResolveSignature(nameless) is null, "展开之后露出来的 helper 按需取得签名；反例：认不出的没有签名");
    }

    private static void SplitArmInterfaceSlotZeroAndBridgeCases(Assertions check)
    {
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        const ulong lookup = 0x44a6d4;
        var baseFacts = SlotFacts(lookup, 0x8100, 0x8108, 0x8110);
        var facts = baseFacts with
        {
            Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
            {
                [lookup] = new(lookup, HelperKind.InterfaceLookup, null, "test", 1),
            }),
        };
        var obj = new Variable(Storage.Gpr(1), 0);
        var iface = new Variable(Storage.Gpr(2), 0);
        var offset = new Variable(Storage.Temp(1), 1);
        var lookupRet = new Variable(Storage.Gpr(0), 1);
        var slowRes = new Variable(Storage.Gpr(0), 2);
        var hitRes = new Variable(Storage.Gpr(0), 3);
        var mergedRes = new Variable(Storage.Gpr(0), 4);

        var entry = new Block(0) { End = 4 };
        var head = new Block(4) { End = 0x10 };
        var slowCall = new Block(0x10) { End = 0x20 };
        var slowBridge = new Block(0x20) { End = 0x24 };
        var hitCall = new Block(0x24) { End = 0x34 };
        var hitBridge = new Block(0x34) { End = 0x38 };
        var merge = new Block(0x38) { End = 0x40 };

        entry.Statements.Add(new Jump(0, 4));
        // 命中臂的条件与偏移取自接收者的接口表的同一项
        Expr listed = new Load(new Binary(BinOp.Add, new Load(new Use(obj, 64), 64), Expr.C((ulong)layout.ClassInterfaceOffsets, 64), 64), 64);
        var found = new Compare(Cond.Ne, new Load(listed, 64), new Use(iface, 64));
        var listedOffset = new Define(0x24, offset, new Ir.Convert(ConvKind.SignExtend, new Load(new Binary(BinOp.Add, listed, Expr.C(8, 64), 64), 32), 64));
        head.Statements.Add(new Branch(8, found, 0x10, 0x24));
        hitCall.Statements.Add(listedOffset);
        slowCall.Statements.Add(new Call(0x10, CallKind.Direct, Expr.C(lookup, 64))
        {
            Arguments = [new Use(obj, 64), new Use(iface, 64), Expr.C(0, 32)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)],
            Results = [Storage.Gpr(0)],
            Defines = [lookupRet],
        });
        slowCall.Statements.Add(new Call(0x18, CallKind.Indirect, new Load(new Use(lookupRet, 64), 64))
        {
            Arguments = [new Use(obj, 64), new Load(new Binary(BinOp.Add, new Use(lookupRet, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64), 64), 64)],
            Results = [Storage.Gpr(0)],
            Defines = [slowRes],
        });
        slowBridge.Statements.Add(new Jump(0x20, 0x38));

        var klass = new Load(new Use(obj, 64), 64);
        var slotPtr = new Binary(BinOp.Add,
            new Binary(BinOp.Add, klass, new Binary(BinOp.Shl, new Use(offset, 64), Expr.C(4, 64), 64), 64),
            Expr.C((ulong)layout.ClassVtable, 64), 64);
        hitCall.Statements.Add(new Call(0x28, CallKind.Indirect, new Load(slotPtr, 64))
        {
            Arguments = [new Use(obj, 64), new Load(new Binary(BinOp.Add, slotPtr, Expr.C((ulong)layout.VirtualInvokeDataMethod, 64), 64), 64)],
            Results = [Storage.Gpr(0)],
            Defines = [hitRes],
        });
        hitBridge.Statements.Add(new Jump(0x34, 0x38));

        merge.Statements.Add(new Phi(0x38, mergedRes, [slowRes, hitRes]));
        merge.Statements.Add(new Return(0x3c) { Value = new Use(mergedRes, 64) });

        MachineFunction.AddEdge(entry, head);
        MachineFunction.AddEdge(head, slowCall);
        MachineFunction.AddEdge(head, hitCall);
        MachineFunction.AddEdge(slowCall, slowBridge);
        MachineFunction.AddEdge(hitCall, hitBridge);
        MachineFunction.AddEdge(slowBridge, merge);
        MachineFunction.AddEdge(hitBridge, merge);

        var fn = new MachineFunction
        {
            Entry = 0,
            Range = new CodeFunction(0, 0x40, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            Blocks = [entry, head, slowCall, slowBridge, hitCall, hitBridge, merge],
        };
        fn.Renumber();
        var wrapped = new ProgramFacts(facts);
        var state = new IdiomState(new IdiomRewriter(wrapped), fn);
        check.True(state.InterfaceDispatch(), "双臂尾派发支持零号槽位与调用后纯跳转续接块桥接");
        state.Cleanup();
        var calls = fn.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        check.True(calls.Any(c => c.Op is { Kind: OpKind.InterfaceInvokeData, Operand: System.Runtime.CompilerServices.ITuple { Length: 2 } pair } && pair[1] is 0)
            && calls.Count(c => c.Kind == CallKind.Indirect) == 1,
            "零号槽位双臂派发折叠为一次 InterfaceInvokeData 与一次间接调用");
    }

    private static void StaticCrtImportAndExceptionHelperSymbolCases(Assertions check)
    {
        var tsv = Path.Combine(Path.GetTempPath(), "cpp2cs-crt-syms-" + Guid.NewGuid().ToString("N") + ".tsv");
        try
        {
            File.WriteAllText(tsv, string.Join("\n",
                "0x00\t16\tG\tmemset",
                "0x10\t16\tG\tmemcpy",
                "0x20\t16\tG\tmodf",
                "0x30\t16\tG\til2cpp_codegen_get_invalid_cast_exception",
                "0x40\t16\tG\til2cpp::vm::Exception::RaiseNullReferenceException",
                "0x50\t16\tG\tcustom_unmapped_helper",
                "0x60\t16\tG\tsqrt") + "\n");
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
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(68), 5);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(80), 0x2000);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(88), 0x2000);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(96), 120);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(104), 0x100);
            var image = ImageDocument.Parse(bytes, tsv);
            var map = new StubCodeMap(image, null,
                new CodeFunction(0x2000, 0x2010, CodeRegion.Managed, BoundaryEvidence.EhFrame),
                new CodeFunction(0x2010, 0x2020, CodeRegion.Managed, BoundaryEvidence.EhFrame),
                new CodeFunction(0x2020, 0x2030, CodeRegion.Managed, BoundaryEvidence.EhFrame),
                new CodeFunction(0x2030, 0x2040, CodeRegion.Managed, BoundaryEvidence.EhFrame),
                new CodeFunction(0x2040, 0x2050, CodeRegion.Managed, BoundaryEvidence.EhFrame),
                new CodeFunction(0x2050, 0x2060, CodeRegion.Managed, BoundaryEvidence.EhFrame),
                new CodeFunction(0x2060, 0x2070, CodeRegion.Managed, BoundaryEvidence.EhFrame));
            var provider = new SymbolHelperProvider(map, isRegistered: _ => false);
            var identified = provider.Identify(new Dictionary<ulong, int>
            {
                [0x2000] = 1, [0x2010] = 1, [0x2020] = 1, [0x2030] = 1, [0x2040] = 1, [0x2050] = 1, [0x2060] = 1,
            });
            check.True(identified[0x2000] is { Kind: HelperKind.Import, Detail: "memset" }
                && identified[0x2010] is { Kind: HelperKind.Import, Detail: "memcpy" }
                && identified[0x2020] is { Kind: HelperKind.Import, Detail: "modf" },
                "静态链接的标准 CRT 内存与 modf 函数按符号映射为 Import helper");
            check.Equal(HelperKind.Unknown, identified[0x2060].Kind,
                "反例：映像不含 libm.so 依赖时不将静态数学函数抢占为 Import helper，保留给 InternalCall 绑定");
            check.True(identified[0x2030] is { Kind: HelperKind.GetException, Detail: "System.InvalidCastException" }
                && identified[0x2040] is { Kind: HelperKind.Throw, Detail: "System.NullReferenceException" },
                "VM 异常抛出与 InvalidCast 获取函数按符号映射为对应 helper");
            check.Equal(HelperKind.Unknown, identified[0x2050].Kind, "反例：未在规则表中的符号保持 Unknown");
        }
        finally
        {
            if (File.Exists(tsv)) File.Delete(tsv);
        }
    }

    private static void ReadOnlyStringSectionCases(Assertions check)
    {
        const ulong imageBase = 0x180000000UL;
        var bytes = new byte[0x3000];
        var s = bytes.AsSpan();
        bytes[0] = (byte)'M'; bytes[1] = (byte)'Z';
        BinaryPrimitives.WriteUInt32LittleEndian(s[60..], 64);
        BinaryPrimitives.WriteUInt32LittleEndian(s[64..], 0x4550);
        BinaryPrimitives.WriteUInt16LittleEndian(s[68..], 0x8664);
        BinaryPrimitives.WriteUInt16LittleEndian(s[70..], 2);
        BinaryPrimitives.WriteUInt16LittleEndian(s[84..], 112);
        var opt = 88;
        BinaryPrimitives.WriteUInt16LittleEndian(s[opt..], 0x20b);
        BinaryPrimitives.WriteUInt64LittleEndian(s[(opt + 24)..], imageBase);
        BinaryPrimitives.WriteUInt32LittleEndian(s[(opt + 32)..], 0x1000);
        BinaryPrimitives.WriteUInt32LittleEndian(s[(opt + 36)..], 0x200);
        BinaryPrimitives.WriteUInt32LittleEndian(s[(opt + 56)..], 0x3000);
        BinaryPrimitives.WriteUInt32LittleEndian(s[(opt + 60)..], 0x400);
        var sec = opt + 112;
        void WriteSection(int index, string name, uint rva, uint offset, uint characteristics)
        {
            var span = bytes.AsSpan(sec + index * 40);
            System.Text.Encoding.ASCII.GetBytes(name).CopyTo(span);
            BinaryPrimitives.WriteUInt32LittleEndian(span[8..], 0x1000);
            BinaryPrimitives.WriteUInt32LittleEndian(span[12..], rva);
            BinaryPrimitives.WriteUInt32LittleEndian(span[16..], 0x1000);
            BinaryPrimitives.WriteUInt32LittleEndian(span[20..], offset);
            BinaryPrimitives.WriteUInt32LittleEndian(span[36..], characteristics);
        }
        WriteSection(0, ".rdata", 0x1000, 0x1000, 0x40000040);
        WriteSection(1, ".data", 0x2000, 0x2000, 0xC0000040);
        System.Text.Encoding.ASCII.GetBytes("System.Array::Clear\0").CopyTo(s[0x1000..]);
        System.Text.Encoding.ASCII.GetBytes("System.Writable::Bad\0").CopyTo(s[0x2000..]);
        var image = ImageDocument.Parse(bytes);
        check.Equal("System.Array::Clear", ImageStrings.CString(image, imageBase + 0x1000),
            "PE 只读数据节 .rdata 中的 C 字符串可正常读取");
        check.True(ImageStrings.CString(image, imageBase + 0x2000) is null,
            "反例：可写数据节 .data 中的字符串不被视为只读 C 字符串");
    }

    private static ImageDocument ExportImage(string name, ulong address)
    {
        const int shoff = 0x180, shstrtabOffset = 0x300, dynstrOffset = 0x400, dynsymOffset = 0x500;
        var strings = new List<byte> { 0 };
        var nameOffset = 1;
        strings.AddRange(System.Text.Encoding.ASCII.GetBytes(name));
        strings.Add(0);
        var shNames = new List<byte> { 0 };
        uint AddName(string text)
        {
            var offset = (uint)shNames.Count;
            shNames.AddRange(System.Text.Encoding.ASCII.GetBytes(text));
            shNames.Add(0);
            return offset;
        }
        var dynstrName = AddName(".dynstr");
        var dynsymName = AddName(".dynsym");
        var shstrtabName = AddName(".shstrtab");
        var bytes = new byte[0x800];
        var b = bytes.AsSpan();
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(b[16..], 3);
        BinaryPrimitives.WriteUInt16LittleEndian(b[18..], 183);
        BinaryPrimitives.WriteUInt32LittleEndian(b[20..], 1);
        BinaryPrimitives.WriteUInt64LittleEndian(b[32..], 64);
        BinaryPrimitives.WriteUInt64LittleEndian(b[40..], shoff);
        BinaryPrimitives.WriteUInt16LittleEndian(b[52..], 64);
        BinaryPrimitives.WriteUInt16LittleEndian(b[54..], 56);
        BinaryPrimitives.WriteUInt16LittleEndian(b[56..], 1);
        BinaryPrimitives.WriteUInt16LittleEndian(b[58..], 64);
        BinaryPrimitives.WriteUInt16LittleEndian(b[60..], 4);
        BinaryPrimitives.WriteUInt16LittleEndian(b[62..], 3);
        BinaryPrimitives.WriteUInt32LittleEndian(b[64..], 1);
        BinaryPrimitives.WriteUInt32LittleEndian(b[68..], 4);
        BinaryPrimitives.WriteUInt64LittleEndian(b[96..], (ulong)bytes.Length);
        BinaryPrimitives.WriteUInt64LittleEndian(b[104..], (ulong)bytes.Length);
        BinaryPrimitives.WriteUInt64LittleEndian(b[112..], 0x1000);
        strings.ToArray().CopyTo(bytes, dynstrOffset);
        shNames.ToArray().CopyTo(bytes, shstrtabOffset);
        var sym = dynsymOffset + 24;
        BinaryPrimitives.WriteUInt32LittleEndian(b[sym..], (uint)nameOffset);
        bytes[sym + 4] = 0x12;
        BinaryPrimitives.WriteUInt16LittleEndian(b[(sym + 6)..], 1);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(sym + 8)..], address);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(sym + 16)..], 4);
        BinaryPrimitives.WriteUInt32LittleEndian(b[(shoff + 64)..], dynstrName);
        BinaryPrimitives.WriteUInt32LittleEndian(b[(shoff + 64 + 4)..], 3);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 64 + 8)..], 2);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 64 + 16)..], dynstrOffset);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 64 + 24)..], dynstrOffset);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 64 + 32)..], (ulong)strings.Count);
        BinaryPrimitives.WriteUInt32LittleEndian(b[(shoff + 128)..], dynsymName);
        BinaryPrimitives.WriteUInt32LittleEndian(b[(shoff + 128 + 4)..], 11);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 128 + 8)..], 2);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 128 + 16)..], dynsymOffset);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 128 + 24)..], dynsymOffset);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 128 + 32)..], 48);
        BinaryPrimitives.WriteUInt32LittleEndian(b[(shoff + 128 + 40)..], 1);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 128 + 56)..], 24);
        BinaryPrimitives.WriteUInt32LittleEndian(b[(shoff + 192)..], shstrtabName);
        BinaryPrimitives.WriteUInt32LittleEndian(b[(shoff + 192 + 4)..], 3);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 192 + 16)..], shstrtabOffset);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 192 + 24)..], shstrtabOffset);
        BinaryPrimitives.WriteUInt64LittleEndian(b[(shoff + 192 + 32)..], (ulong)shNames.Count);
        return ImageDocument.Parse(bytes);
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

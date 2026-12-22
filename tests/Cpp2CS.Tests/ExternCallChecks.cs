using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Reflection;
using Cpp2CS.Calls;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Lowering;

namespace Cpp2CS.Tests;

/// <summary>InternalCall 声明与内联 extern 解析包装折回的正反例。</summary>
internal static class ExternCallChecks
{
    private const ulong ResolveIcall = 0x44a684;
    private const ulong ResolvePInvoke = 0x44ad3c;
    private const ulong CacheSlot = 0x600;
    private const ulong PInvokeSlot = 0x608;
    private const ulong StringAddress = 0x400;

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
        public StubCodeMap(ImageDocument image, params CodeFunction[] list)
        {
            Image = image;
            functions = list.ToDictionary(f => f.Start);
            indices = list.Select((f, i) => (f.Start, i)).ToDictionary(p => p.Start, p => p.i);
        }
        public ImageDocument Image { get; }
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
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => At(address)?.Region ?? CodeRegion.Other;
    }

    private sealed class StubScan : ICodeScan
    {
        private readonly Dictionary<int, CodeRef[]> refs;
        private readonly Dictionary<int, FunctionShape> shapes = [];
        public StubScan(ICodeMap map, Dictionary<ulong, CodeRef[]> byStart)
        {
            Map = map;
            refs = byStart.ToDictionary(p => map.EntryIndex(p.Key), p => p.Value);
        }
        public ICodeMap Map { get; }
        public IReadOnlyList<CodeRef> All => refs.Values.SelectMany(r => r).ToArray();
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => refs.TryGetValue(function, out var list) ? list : [];
        public FunctionShape ShapeOf(int function) => shapes.GetValueOrDefault(function, new FunctionShape(0, 0, 1, 0));
    }

    private sealed class StubMachine : IMachine
    {
        private readonly ImageDocument image;
        public StubMachine(ImageDocument image) => this.image = image;
        public Architecture Architecture => Architecture.Arm64;
        public ImageDocument Image => image;
        public CallingConvention Convention { get; } = Arm64Machine.CreateConvention();
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;
        public int Lift(ulong address, List<Stmt> output) => 0;
    }

    private sealed class ModelFixture
    {
        public required ProgramModel Model { get; init; }
        public required TypeDef Owner { get; init; }
        public required TypeDef Int32 { get; init; }
        public required TypeDef String { get; init; }
        public required MethodDef Target { get; init; }
        public required MethodDef InstanceTarget { get; init; }
        public required MethodDef DuplicateA { get; init; }
        public required MethodDef DuplicateB { get; init; }
        public required MethodDef PInvokeTarget { get; init; }
        public required MethodDef PInvokeStringTarget { get; init; }
        public required MethodDef PlainMethod { get; init; }
    }

    private static ModelFixture BuildModel()
    {
        var image = TestImage("Tests.ExternOwner::Target(System.Int32)");
        var types = new List<TypeDef>();
        TypeDef AddType(string assembly, string @namespace, string name, bool valueType, TypeAttributes attributes)
        {
            var type = new TypeDef
            {
                Index = types.Count, Assembly = assembly, Namespace = @namespace, Name = name, Token = 0,
                Attributes = attributes, IsValueType = valueType, IsEnum = false,
            };
            types.Add(type);
            return type;
        }
        var corlib = new List<TypeDef>();
        string[] primitives =
        [
            "Void", "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64",
            "Single", "Double", "IntPtr", "UIntPtr", "TypedReference", "RuntimeTypeHandle", "RuntimeFieldHandle", "RuntimeMethodHandle",
        ];
        foreach (var name in primitives)
            corlib.Add(AddType("mscorlib.dll", "System", name, true, TypeAttributes.Public | TypeAttributes.Sealed));
        var obj = AddType("mscorlib.dll", "System", "Object", false, TypeAttributes.Public);
        var str = AddType("mscorlib.dll", "System", "String", false, TypeAttributes.Public | TypeAttributes.Sealed);
        corlib.Add(obj);
        corlib.Add(str);
        var owner = AddType("Tests.dll", "Tests", "ExternOwner", false, TypeAttributes.Public);
        var int32 = types[Array.FindIndex(primitives, n => n == "Int32")];
        var intRef = new DefinitionRef(int32, []);
        var voidRef = new PrimitiveRef("void");
        var methods = new List<MethodDef>();
        MethodDef Method(string name, MethodAttributes attributes, MethodImplAttributes impl, TypeRef returnType, params ParameterDef[] parameters)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = (uint)(0x06000001 + methods.Count),
                Attributes = attributes, ImplAttributes = impl, Slot = -1, ReturnType = returnType, Address = 0x9000 + (ulong)methods.Count * 0x10,
            };
            method.Parameters = parameters;
            methods.Add(method);
            return method;
        }
        ParameterDef IntParam(string name = "value") => new(name, intRef, ParameterAttributes.None, null, false);
        var target = Method("Target", MethodAttributes.Public | MethodAttributes.Static, MethodImplAttributes.InternalCall, intRef, IntParam());
        var instance = Method("InstanceTarget", MethodAttributes.Public, MethodImplAttributes.InternalCall, intRef, IntParam());
        var dupA = Method("Dup", MethodAttributes.Public | MethodAttributes.Static, MethodImplAttributes.InternalCall, voidRef, IntParam());
        var dupB = Method("Dup", MethodAttributes.Public | MethodAttributes.Static, MethodImplAttributes.InternalCall, voidRef, IntParam("other"), IntParam("second"));
        var pinvoke = Method("PInvokeTarget", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.PinvokeImpl, MethodImplAttributes.PreserveSig, intRef, IntParam());
        var pinvokeString = Method("PInvokeString", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.PinvokeImpl, MethodImplAttributes.PreserveSig, intRef, new ParameterDef("text", new DefinitionRef(str, []), ParameterAttributes.None, null, false));
        var plain = Method("Plain", MethodAttributes.Public | MethodAttributes.Static, 0, voidRef);
        owner.Methods = methods;
        var mscorlib = new AssemblyDef
        {
            Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new(4, 0, 0, 0), Culture = "", PublicKey = [], Types = corlib,
        };
        var tests = new AssemblyDef
        {
            Name = "Tests.dll", AssemblyName = "Tests", Version = new(1, 0, 0, 0), Culture = "", PublicKey = [], Types = [owner],
        };
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = 31, Assemblies = [mscorlib, tests], Types = types, Methods = methods,
            Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        return new()
        {
            Model = model, Owner = owner, Int32 = int32, String = str, Target = target, InstanceTarget = instance,
            DuplicateA = dupA, DuplicateB = dupB, PInvokeTarget = pinvoke, PInvokeStringTarget = pinvokeString, PlainMethod = plain,
        };
    }

    public static void Run(Assertions check)
    {
        var fixture = BuildModel();
        InternalCallDeclarationCases(check, fixture);
        InternalCallWrapperCases(check, fixture);
        InternalCallRejectCases(check, fixture);
        PlatformInvokeCases(check, fixture);
        PartialRegisterMetadataGuardCases(check, fixture);
        SummaryAndTopLevelCachesIsolated(check, fixture);
    }

    private static void SummaryAndTopLevelCachesIsolated(Assertions check, ModelFixture fixture)
    {
        var facts = Facts(fixture.Model, fixture.Model.Image);
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var targetRef = MethodRef.Open(fixture.Target);
        var req = new MethodRequest(targetRef, fixture.Target.Address, RecoveryMode.Instance);
        var topSentinel = new MethodRecoveryResult(targetRef, fixture.Target.Address, null, [new(fixture.Target.Address, "top-sentinel")]);
        var sumSentinel = new MethodRecoveryResult(targetRef, fixture.Target.Address, null, [new(fixture.Target.Address, "sum-sentinel")]);

        // 顶层缓存结果不得被摘要路径读到，摘要也不得覆盖顶层缓存。
        var topCache = new ConcurrentDictionary<MethodRequest, MethodRecoveryResult> { [req] = topSentinel };
        var sumCache = new ConcurrentDictionary<MethodRequest, MethodRecoveryResult>();
        var d1 = new MethodDecompiler(facts, types, topCache, sumCache);
        var gotSum = d1.Summary(targetRef);
        check.True(gotSum is { Declaration: RuntimeDeclarationKind.InternalCall } && sumCache.ContainsKey(req),
            "摘要路径不得读取顶层缓存，且应只写入摘要缓存");
        check.True(ReferenceEquals(topCache[req], topSentinel), "摘要路径不得覆盖顶层缓存");
        check.True(ReferenceEquals(d1.Template(targetRef), gotSum), "Template 应从摘要缓存读取");

        // 摘要缓存结果不得被顶层 Recover 读到。
        topCache.Clear();
        sumCache[req] = sumSentinel;
        var d2 = new MethodDecompiler(facts, types, topCache, sumCache);
        var gotTop = d2.Recover(targetRef, fixture.Target.Address);
        check.True(gotTop is { Declaration: RuntimeDeclarationKind.InternalCall } && topCache.ContainsKey(req),
            "顶层 Recover 不得读取摘要缓存，且应只写入顶层缓存");
        check.True(ReferenceEquals(sumCache[req], sumSentinel), "顶层 Recover 不得覆盖摘要缓存");
        check.True(ReferenceEquals(d2.Template(targetRef), sumSentinel), "Template 不得返回顶层缓存结果");
    }

    private static void InternalCallDeclarationCases(Assertions check, ModelFixture fixture)
    {
        var facts = Facts(fixture.Model, fixture.Model.Image);
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var decompiler = new MethodDecompiler(facts, types);
        var declared = decompiler.Recover(MethodRef.Open(fixture.Target), fixture.Target.Address);
        check.True(declared is { Declaration: RuntimeDeclarationKind.InternalCall, Body: null, Holes.Count: 0, PlatformImport: null },
            "InternalCall 方法直接恢复成内部调用声明");
    }

    private static void InternalCallWrapperCases(Assertions check, ModelFixture fixture)
    {
        var facts = Facts(fixture.Model, fixture.Model.Image, helpers: ResolveHelpers());
        var (state, merge) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, instance: false, twoBlock: false);
        check.True(state.ExternCalls(), "静态 InternalCall 包装折回");
        check.True(state.Result.Errors.Count == 0, $"静态 InternalCall 折回后 SSA 有效：{string.Join("；", state.Result.Errors)}");
        var call = merge.Statements.OfType<Call>().Single();
        check.True(call is { Kind: CallKind.Direct, Resolved: not null, Op: null }
            && call.Resolved.Equals(MethodRef.Open(fixture.Target))
            && call.Target is Symbol { Kind: SymbolKind.Method, Value: MethodRef method } && method.Equals(MethodRef.Open(fixture.Target)),
            "静态 InternalCall 折回为指向元数据方法的直接调用");
        check.True(call.Sources.SequenceEqual([Storage.Gpr(0)]), "静态 InternalCall 折回保留真实实参并丢掉解析目标所在寄存器");
        var shape = new CallShapes(facts, facts.Abi, (_, _) => false).Of(call);
        check.True(shape.Signature is { MethodInfo: null }
            && shape.Signature.Arguments.SelectMany(a => a.Pieces).Select(p => p.Register).SequenceEqual([Storage.Gpr(0)]),
            "InternalCall 外部调用签名不含隐藏 MethodInfo 尾参");
        check.True(!BodyBuilder.VirtualCall(call.Resolved!, null, false, false, null), "静态 InternalCall 调用不写成 callvirt");

        var instanceImage = TestImage("Tests.ExternOwner::InstanceTarget(System.Int32)");
        var instanceFacts = Facts(Copy(fixture.Model, image: instanceImage), instanceImage, helpers: ResolveHelpers());
        var (instanceState, instanceMerge) = BuildWrapper(instanceFacts, CacheSlot, StringAddress, fixture.InstanceTarget, CallKind.TailIndirect, instance: true, twoBlock: true);
        check.True(instanceState.ExternCalls(), "实例 InternalCall 尾包装折回");
        check.True(instanceState.Result.Errors.Count == 0, $"实例 InternalCall 折回后 SSA 有效：{string.Join("；", instanceState.Result.Errors)}");
        var tail = instanceMerge.Statements.OfType<Call>().Single();
        check.True(tail is { Kind: CallKind.Tail, Resolved: not null } && tail.Resolved.Equals(MethodRef.Open(fixture.InstanceTarget)),
            "尾间接 InternalCall 包装折回为尾直接调用");
        var instanceShape = new CallShapes(instanceFacts, instanceFacts.Abi, (_, _) => false).Of(tail);
        check.True(instanceShape.Signature is { MethodInfo: null, This: not null }
            && instanceShape.Signature.Arguments.SelectMany(a => a.Pieces).Select(p => p.Register).SequenceEqual([Storage.Gpr(0), Storage.Gpr(1)]),
            "实例 InternalCall 签名保留接收者与参数、去掉隐藏 MethodInfo");
        var receiver = new LocalValue(new Variable(Storage.Temp(50), 1), new DefinitionRef(fixture.Owner, []), 64);
        check.True(!BodyBuilder.VirtualCall(tail.Resolved!, receiver, false, false, null), "实例非虚 InternalCall 调用不写成 callvirt");
    }

    private static void InternalCallRejectCases(Assertions check, ModelFixture fixture)
    {
        var facts = Facts(fixture.Model, fixture.Model.Image, helpers: ResolveHelpers());
        // 名字匹配 0 个。
        var missingImage = TestImage("Tests.ExternOwner::Missing(System.Int32)");
        var missingFacts = Facts(Copy(fixture.Model, image: missingImage), missingImage, helpers: ResolveHelpers());
        var (missingState, missingMerge) = BuildWrapper(missingFacts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false);
        check.True(!missingState.ExternCalls()
            && missingMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "内部调用名匹配不到方法时不折回");

        // 名字匹配多个（无参数列表时按类型与方法名匹配到两个重载）。
        var dupImage = TestImage("Tests.ExternOwner::Dup");
        var dupFacts = Facts(Copy(fixture.Model, image: dupImage), dupImage, helpers: ResolveHelpers());
        var (dupState, dupMerge) = BuildWrapper(dupFacts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false);
        check.True(!dupState.ExternCalls()
            && dupMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "内部调用名匹配多个方法时不折回");

        // 慢路径分支多一个写入其他全局地址的副作用。
        var (sideState, sideMerge) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false,
            extra: new Store(0x130, Expr.C(0x700, 64), Expr.C(1, 64)));
        check.True(!sideState.ExternCalls()
            && sideMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "解析分支里有其他副作用时不折回");
    }

    /// <summary>静态链接的导入可以直接跳转，没有可供还原库名的 PInvokeArguments。</summary>
    internal static void PlatformInvokeDescriptors(Assertions check, ProgramFacts facts)
    {
        var image = TestImage("native\0entry");
        var effects = new CallMemoryEffects(new CallShapes(facts, facts.Abi, (_, _) => false).Of, facts.Abi);
        NativeImport? Read(ulong length, bool descriptor = true)
        {
            var block = new Block(0);
            if (descriptor)
            {
                block.Statements.AddRange([
                    new Store(0, new FrameAddress(-48), Expr.C(StringAddress, 64)),
                    new Store(4, new FrameAddress(-40), Expr.C(6, 64)),
                    new Store(8, new FrameAddress(-32), Expr.C(StringAddress + 7, 64)),
                    new Store(12, new FrameAddress(-24), Expr.C(length, 64)),
                    new Store(16, new FrameAddress(-16), Expr.C(1, 32)),
                    new Store(20, new FrameAddress(-12), Expr.C(0, 32)),
                    new Store(24, new FrameAddress(-4), Expr.C(1, 8)),
                ]);
            }
            block.Statements.Add(new Call(28, descriptor ? CallKind.Direct : CallKind.Tail, Expr.C(64, 64))
                { Arguments = [descriptor ? new FrameAddress(-48) : Expr.C(0, 64)] });
            var function = new MachineFunction { Entry = 0, Range = new(0, 32, CodeRegion.Managed, default), Blocks = [block] };
            return PlatformInvokeStub.Read(function, image, effects);
        }
        check.True(Read(5) is { Library: "native", EntryPoint: "entry", ExactSpelling: true,
            CallingConvention: System.Runtime.InteropServices.CallingConvention.Cdecl, CharSet: System.Runtime.InteropServices.CharSet.Ansi },
            "从解析桩的完整描述符读取导入信息");
        check.True(Read(4) is null, "入口长度与内容不符时拒绝描述符");
        check.True(Read(5, descriptor: false) is null, "直接转发不推断导入描述符");
    }

    private static void PlatformInvokeCases(Assertions check, ModelFixture fixture)
    {
        var image = TestImage("Tests.ExternOwner::PInvokeTarget(System.Int32)", writableAddress: PInvokeSlot);
        var model = Copy(fixture.Model, image: image);
        var owners = new PInvokeCacheSlots(new Dictionary<ulong, MethodDef> { [CacheSlot] = fixture.PInvokeTarget });
        var facts = Facts(model, image, pInvokes: owners);
        var (state, merge) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.PInvokeTarget, CallKind.Indirect, false, false, pingvoke: true);
        check.True(state.ExternCalls(), "P/Invoke 独占缓存槽包装折回");
        var call = merge.Statements.OfType<Call>().Single();
        check.True(call is { Kind: CallKind.Direct, Resolved: not null } && call.Resolved.Equals(MethodRef.Open(fixture.PInvokeTarget)),
            "P/Invoke 包装折回为指向元数据方法的直接调用");
        check.True(new CallShapes(facts, facts.Abi, (_, _) => false).Of(call).Signature is { MethodInfo: null },
            "P/Invoke 外部调用签名不含隐藏 MethodInfo 尾参");

        // 无归属。
        var (noneState, noneMerge) = BuildWrapper(Facts(model, image), CacheSlot, StringAddress, fixture.PInvokeTarget, CallKind.Indirect, false, false, pingvoke: true);
        check.True(!noneState.ExternCalls()
            && noneMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "P/Invoke 缓存槽没有归属时不折回");

        // 有符号参数的 P/Invoke 需要封送转换。
        var stringOwners = new PInvokeCacheSlots(new Dictionary<ulong, MethodDef> { [CacheSlot] = fixture.PInvokeStringTarget });
        var (stringState, stringMerge) = BuildWrapper(Facts(model, image, pInvokes: stringOwners), CacheSlot, StringAddress, fixture.PInvokeStringTarget, CallKind.Indirect, false, false, pingvoke: true);
        check.True(!stringState.ExternCalls()
            && stringMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "P/Invoke 签名含需要封送的类型时不折回");

        // 两个 P/Invoke 入口桩写入同一槽：槽不归属，Build 不登记。
        var map = new StubCodeMap(image, new CodeFunction(0x5000, 0x5040, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(0x5040, 0x5080, CodeRegion.Managed, BoundaryEvidence.EhFrame));
        var scan = new StubScan(map, new Dictionary<ulong, CodeRef[]>
        {
            [0x5000] = [new CodeRef(0x5004, PInvokeSlot, RefKind.Store, 8)],
            [0x5040] = [new CodeRef(0x5044, PInvokeSlot, RefKind.Store, 8)],
        });
        var pinvokeA = new MethodDef
        {
            Index = 100, Owner = fixture.Owner, Name = "A", Token = 0, Address = 0x5000,
            Attributes = MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.PinvokeImpl,
            ImplAttributes = MethodImplAttributes.PreserveSig, Slot = -1, ReturnType = new PrimitiveRef("void"),
        };
        var pinvokeB = new MethodDef
        {
            Index = 101, Owner = fixture.Owner, Name = "B", Token = 0, Address = 0x5040,
            Attributes = MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.PinvokeImpl,
            ImplAttributes = MethodImplAttributes.PreserveSig, Slot = -1, ReturnType = new PrimitiveRef("void"),
        };
        var buildModel = Copy(model, methods: [.. model.Methods, pinvokeA, pinvokeB]);
        var built = PInvokeCacheSlots.Build(buildModel, map, scan);
        check.True(built.OwnerOf(PInvokeSlot) is null, "多个 P/Invoke 入口桩写入同一缓存槽时不归属");
        var singleMap = new StubCodeMap(image, new CodeFunction(0x5000, 0x5040, CodeRegion.Managed, BoundaryEvidence.EhFrame));
        var singleScan = new StubScan(singleMap, new Dictionary<ulong, CodeRef[]>
        {
            [0x5000] = [new CodeRef(0x5004, PInvokeSlot, RefKind.Store, 8)],
        });
        check.True(PInvokeCacheSlots.Build(buildModel, singleMap, singleScan).OwnerOf(PInvokeSlot) == pinvokeA,
            "P/Invoke 入口桩独占写入的缓存槽归属该入口方法");
    }

    private static HelperDirectory ResolveHelpers() => new(new Dictionary<ulong, RuntimeHelper>
    {
        [ResolveIcall] = new RuntimeHelper(ResolveIcall, HelperKind.ResolveIcall, null, "test", 1),
    });

    private static void PartialRegisterMetadataGuardCases(Assertions check, ModelFixture fixture)
    {
        const ulong initHelper = 0x4500;
        const ulong flag = 0x600;
        const ulong usageSlot = 0x700;
        var image = TestImage("Tests.ExternOwner::Target(System.Int32)", writableAddress: flag);
        var model = Copy(fixture.Model, image);
        var helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
        {
            [initHelper] = new RuntimeHelper(initHelper, HelperKind.InitMetadata, null, "test", 1),
        });
        var usages = new UsageSlots
        {
            Slots = new Dictionary<ulong, UsageSlot>
            {
                [usageSlot] = new(usageSlot, new Usage(UsageKind.StringLiteral, 1, "s0"), 0, 0),
            },
            UnreferencedDecodable = new Dictionary<ulong, Usage>(),
            SlotAddressBeforeCall = new Dictionary<ulong, int>(),
        };
        var facts = Facts(model, image, helpers, usages: usages);
        MachineFunction BuildGuard(bool narrowObservation, bool cleanStores)
        {
            var head = new Block(0x100) { End = 0x110 };
            var slow = new Block(0x110) { End = 0x120 };
            var merge = new Block(0x120) { End = 0x138 };
            var flagRead = new Variable(Storage.Gpr(1), 1);
            var slowReg = new Variable(Storage.Gpr(1), 2);
            var mergedReg = new Variable(Storage.Gpr(1), 3);
            head.Statements.Add(new Define(0x100, flagRead, new Ir.Convert(ConvKind.ZeroExtend, new Load(Expr.C(flag, 64), 8), 64)));
            head.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Ir.Convert(ConvKind.Truncate, new Use(flagRead, 64), 8), Expr.C(0, 8)), merge.Start, slow.Start));
            slow.Statements.Add(new Call(0x110, CallKind.Direct, Expr.C(initHelper, 64)) { Arguments = [Expr.C(usageSlot, 64)] });
            slow.Statements.Add(new Define(0x114, slowReg, new Insert(new Unknown("r1 被调用破坏", 64), Expr.C(1, 8), 0)));
            slow.Statements.Add(new Store(0x118, Expr.C(flag, 64), new Ir.Convert(ConvKind.Truncate, new Use(slowReg, 64), 8)));
            slow.Statements.Add(new Jump(0x11c, merge.Start));
            merge.Statements.Add(new Phi(0x120, mergedReg, [flagRead, slowReg]));
            if (!cleanStores)
                merge.Statements.Add(new Store(0x124, Expr.C(flag, 64), Expr.C(2, 8)));
            var observed = narrowObservation
                ? (Expr)new Ir.Convert(ConvKind.Truncate, new Use(mergedReg, 64), 8)
                : new Use(mergedReg, 64);
            merge.Statements.Add(new Return(0x128) { Value = observed });
            var function = new MachineFunction { Entry = head.Start, Range = new(head.Start, 0x138, CodeRegion.Managed, default), Blocks = [head, slow, merge] };
            MachineFunction.AddEdge(head, merge);
            MachineFunction.AddEdge(head, slow);
            MachineFunction.AddEdge(slow, merge);
            function.Renumber();
            return function;
        }
        var okFn = BuildGuard(narrowObservation: true, cleanStores: true);
        var okState = new IdiomState(new IdiomRewriter(facts), okFn);
        check.True(okState.GuardFlagValues(), "含高位未知的低字节写常量在守卫节内化简为 1:8");
        check.True(okState.OnceGuards(), "部分寄存器写 1 置位守卫且合并 φ 仅被截断观察低 8 位时可折叠");

        var wideLeakFn = BuildGuard(narrowObservation: false, cleanStores: true);
        var wideState = new IdiomState(new IdiomRewriter(facts), wideLeakFn);
        wideState.GuardFlagValues();
        check.True(!wideState.OnceGuards(), "反例：合并 φ 被 64 位完整观察而暴露未定义高位时不得折叠守卫");

        var dirtyFlagFn = BuildGuard(narrowObservation: true, cleanStores: false);
        var dirtyState = new IdiomState(new IdiomRewriter(facts), dirtyFlagFn);
        dirtyState.GuardFlagValues();
        check.True(!dirtyState.OnceGuards(), "反例：同一守卫标志存在非 1 写入时不得把快路径等价为 1:8");
    }

    private static ProgramFacts Facts(ProgramModel model, ImageDocument image, IHelperDirectory? helpers = null, PInvokeCacheSlots? pInvokes = null, UsageSlots? usages = null)
    {
        var map = new StubCodeMap(image);
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var abi = new ManagedAbi(new StubLayouts(), layout);
        return new ProgramFacts(new BaseFacts
        {
            Model = model, Code = map, Scan = new StubScan(map, new Dictionary<ulong, CodeRef[]>()),
            Machine = new StubMachine(image), Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                Rgctx = new Dictionary<(string Image, uint Token), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
            Usages = usages ?? new UsageSlots
            {
                Slots = new Dictionary<ulong, UsageSlot>(),
                UnreferencedDecodable = new Dictionary<ulong, Usage>(),
                SlotAddressBeforeCall = new Dictionary<ulong, int>(),
            },
            Helpers = helpers ?? HelperDirectory.Empty, PInvokeCaches = pInvokes ?? PInvokeCacheSlots.Empty,
            Layouts = new FieldLayouts(model), Abi = abi, RuntimeLayout = layout,
            Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
        });
    }

    private static ProgramModel Copy(ProgramModel model, ImageDocument? image = null, IReadOnlyList<MethodDef>? methods = null) => new()
    {
        Image = image ?? model.Image, MetadataVersion = model.MetadataVersion, Assemblies = model.Assemblies, Types = model.Types,
        Methods = methods ?? model.Methods, Fields = model.Fields, RuntimeTypes = model.RuntimeTypes, MethodSpecs = model.MethodSpecs,
        FieldRefs = model.FieldRefs, StringLiterals = model.StringLiterals, Code = model.Code,
    };

    private static (IdiomState State, Block Merge) BuildWrapper(ProgramFacts facts, ulong slot, ulong cstrAddress, MethodDef target,
        CallKind kind, bool instance, bool twoBlock, bool pingvoke = false, Stmt? extra = null)
    {
        var head = new Block(0x100) { End = 0x110 };
        var slow1 = new Block(0x110) { End = 0x120 };
        var slow2 = twoBlock ? new Block(0x120) { End = 0x130 } : slow1;
        var merge = new Block(0x140) { End = 0x160 };
        var load = new Variable(Storage.Temp(1), 1);
        var resolved = new Variable(Storage.Gpr(0), 1);
        var targetVar = new Variable(Storage.Temp(2), 1);
        head.Statements.Add(new Define(0x100, load, new Load(Expr.C(slot, 64), 64)));
        head.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(load, 64), Expr.C(0, 64)), merge.Start, slow1.Start));
        slow1.Statements.Add(new Call(0x110, CallKind.Direct, Expr.C(pingvoke ? ResolvePInvoke : ResolveIcall, 64))
        {
            Arguments = pingvoke ? [] : [Expr.C(cstrAddress, 64)], Sources = pingvoke ? [] : [Storage.Gpr(0)],
            Results = [Storage.Gpr(0)], Defines = [resolved],
        });
        if (twoBlock)
        {
            slow1.Statements.Add(new Jump(0x118, slow2.Start));
            slow2.Statements.Add(new Store(0x120, Expr.C(slot, 64), new Use(resolved, 64)));
            if (extra is not null) slow2.Statements.Add(extra);
            slow2.Statements.Add(new Jump(0x128, merge.Start));
        }
        else
        {
            slow1.Statements.Add(new Store(0x114, Expr.C(slot, 64), new Use(resolved, 64)));
            if (extra is not null) slow1.Statements.Add(extra);
            slow1.Statements.Add(new Jump(0x11c, merge.Start));
        }
        merge.Statements.Add(new Phi(0x140, targetVar, [load, resolved]));
        var resultVar = new Variable(Storage.Temp(3), 1);
        var sources = instance ? new[] { Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(8) } : new[] { Storage.Gpr(0), Storage.Gpr(8) };
        var arguments = instance
            ? new Expr[] { Expr.C(1, 64), Expr.C(2, 64), new Use(targetVar, 64) }
            : new Expr[] { Expr.C(7, 64), new Use(targetVar, 64) };
        merge.Statements.Add(new Call(0x148, kind, new Use(targetVar, 64))
        {
            Arguments = arguments, Sources = sources, Results = [Storage.Gpr(0)], Defines = [resultVar],
        });
        merge.Statements.Add(new Return(0x150));
        var blocks = twoBlock ? new List<Block> { head, slow1, slow2, merge } : new List<Block> { head, slow1, merge };
        var function = new MachineFunction
        {
            Entry = head.Start, Range = new CodeFunction(head.Start, merge.End, CodeRegion.Managed, BoundaryEvidence.EhFrame), Blocks = blocks,
        };
        MachineFunction.AddEdge(head, merge);
        MachineFunction.AddEdge(head, slow1);
        if (twoBlock)
        {
            MachineFunction.AddEdge(slow1, slow2);
            MachineFunction.AddEdge(slow2, merge);
        }
        else MachineFunction.AddEdge(slow1, merge);
        function.Renumber();
        var state = new IdiomState(new IdiomRewriter(facts), function);
        return (state, merge);
    }

    private static ImageDocument TestImage(string rodata, ulong? writableAddress = null)
    {
        const int shoff = 0x180, shstrtabOffset = 0x300;
        var names = new List<string>();
        string Intern(string name)
        {
            if (!names.Contains(name)) names.Add(name);
            return name;
        }
        var sections = new List<(string Name, uint Type, ulong Flags, ulong Address, ulong Offset, ulong Size)>
        {
            ("", 0, 0, 0, 0, 0),
            (Intern(".rodata"), 1, 2, StringAddress, StringAddress, (ulong)rodata.Length + 1),
        };
        if (writableAddress is { } writable)
            sections.Add((Intern(".bss"), 8, 3, writable, 0, 8));
        sections.Add((Intern(".shstrtab"), 3, 0, 0, shstrtabOffset, 0));
        var table = new List<byte>();
        var offsets = new Dictionary<string, uint>();
        foreach (var name in names)
        {
            offsets[name] = (uint)table.Count;
            table.AddRange(System.Text.Encoding.ASCII.GetBytes(name));
            table.Add(0);
        }
        if (table.Count == 0) table.Add(0);
        var shstrtab = table.ToArray();
        sections[^1] = (sections[^1].Name, 3, 0, 0, shstrtabOffset, (ulong)shstrtab.Length);
        var length = Math.Max(0x800, (int)StringAddress + rodata.Length + 0x100);
        var bytes = new byte[length];
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(16), 3);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(18), 183);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(20), 1);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(32), 64);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(40), shoff);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(52), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(54), 56);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(56), 1);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(58), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(60), (ushort)sections.Count);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(62), (ushort)(sections.Count - 1));
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(64), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(68), 4);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(72), 0);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(80), 0);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(88), 0);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(96), (ulong)length);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(104), (ulong)length);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(112), 0x1000);
        System.Text.Encoding.ASCII.GetBytes(rodata, bytes.AsSpan((int)StringAddress));
        shstrtab.CopyTo(bytes, shstrtabOffset);
        for (var i = 0; i < sections.Count; i++)
        {
            var p = shoff + i * 64;
            var section = sections[i];
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(p), section.Name.Length == 0 ? 0u : offsets[section.Name]);
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(p + 4), section.Type);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 8), section.Flags);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 16), section.Address);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 24), section.Offset);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 32), section.Size);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 48), 1);
        }
        return ImageDocument.Parse(bytes);
    }
}

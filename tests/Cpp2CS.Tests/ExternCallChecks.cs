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
    internal const ulong StringAddress = 0x400;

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
        var image = TestImage("Tests.ExternOwner::Target(System.Int32)", writableAddress: CacheSlot);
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
        WholeTable(check, fixture);
        InternalCallNameSpelling(check, fixture);
        PlatformInvokeCases(check, fixture);
        EnumeratedUnbox(check, fixture);
        PartialRegisterMetadataGuardCases(check, fixture);
        DominatingEqualityGuardCases(check, fixture);
        SummaryAndTopLevelCachesIsolated(check, fixture);
        ClearingHelper(check, fixture);
        BatchSharesFinishedResults(check, fixture);
    }

    /// <summary>
    /// foreach (E e in Enum.GetValues(typeof(E)))：元素的类型检查一定通过，但拆箱成什么类型只有这个检查说明，不能先把检查折掉。
    /// </summary>
    private static void EnumeratedUnbox(Assertions check, ModelFixture fixture)
    {
        var next = fixture.Model.Types.Count;
        TypeDef Type(string name, bool isEnum = false) => new()
        {
            Index = next++, Assembly = "mscorlib.dll", Namespace = "System", Name = name, Token = 0, Attributes = TypeAttributes.Public, IsValueType = isEnum, IsEnum = isEnum,
        };
        var (enums, array, reflected, color) = (Type("Enum"), Type("Array"), Type("Type"), Type("Color", isEnum: true));
        var (obj, handle) = (fixture.Model.Types.First(t => t.Name == "Object"), fixture.Model.Types.First(t => t.Name == "RuntimeTypeHandle"));
        var methods = new List<MethodDef>();
        Call Invoke(TypeDef owner, string name, bool isStatic, TypeDef returns, TypeDef parameter, Variable result, params Expr[] arguments)
        {
            var method = new MethodDef
            {
                Index = fixture.Model.Methods.Count + methods.Count, Owner = owner, Name = name, Token = (uint)(0x06000100 + methods.Count), ImplAttributes = 0, Slot = -1,
                Attributes = MethodAttributes.Public | (isStatic ? MethodAttributes.Static : 0), ReturnType = new DefinitionRef(returns, []), Address = 0xa000 + (ulong)methods.Count * 0x10,
            };
            method.Parameters = [new("value", new DefinitionRef(parameter, []), ParameterAttributes.None, null, false)];
            methods.Add(method);
            return new Call(method.Address, CallKind.Direct, Expr.C(method.Address, 64))
            {
                Arguments = arguments, Sources = [.. arguments.Select((_, i) => Storage.Gpr(i))], Results = [Storage.Gpr(0)], Defines = [result],
            };
        }
        var (type, values, element, unboxed) = (new Variable(Storage.Gpr(0), 1), new Variable(Storage.Gpr(0), 2), new Variable(Storage.Gpr(0), 3), new Variable(Storage.Gpr(0), 4));
        Expr Element(Expr klass) => new Load(new Binary(BinOp.Add, klass, Expr.C((ulong)RuntimeLayoutTable.Get(TargetAbi.Itanium).ClassElementClass, 64), 64), 64);
        var block = new Block(0x100)
        {
            End = 0x200,
            Statements =
            [
                Invoke(reflected, "GetTypeFromHandle", true, reflected, handle, type, new Symbol(SymbolKind.Type, new DefinitionRef(color, []))),
                Invoke(enums, "GetValues", true, array, reflected, values, new Use(type, 64)),
                Invoke(array, "GetValue", false, obj, fixture.Int32, element, new Use(values, 64), Expr.C(0, 64)),
                new Call(0x140, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
                    Arguments = [new Compare(Cond.Ne, Element(new Load(new Use(element, 64), 64)), Element(new Symbol(SymbolKind.Class, new DefinitionRef(color, []))))],
                },
                new Call(0x148, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Unbox, null), Arguments = [new Use(element, 64)], Results = [Storage.Gpr(0)], Defines = [unboxed] },
                new Return(0x150) { Value = new Ir.Convert(ConvKind.ZeroExtend, new Load(new Use(unboxed, 64), 32), 64) },
            ],
        };
        var function = new MachineFunction { Entry = block.Start, Range = new CodeFunction(block.Start, block.End, CodeRegion.Managed, BoundaryEvidence.EhFrame), Blocks = [block] };
        function.Renumber();
        var facts = Facts(Copy(fixture.Model, methods: [.. fixture.Model.Methods, .. methods]), fixture.Model.Image,
            entries: methods.ToDictionary(m => m.Address, m => new[] { new CodeEntry(m.Address, EntryKind.Method, MethodRef.Open(m), m.Index, null) }));
        new IdiomRewriter(facts).Run(function);
        var operations = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Where(c => c.Op is not null).ToArray();
        check.True(operations is [{ Op: { Kind: OpKind.Unbox, Operand: DefinitionRef operand }, Arguments.Length: 2 }] && operand.Definition == color,
            $"遍历枚举的各个值再拆箱：拆箱的类型取自前面的检查 {string.Join("；", operations.Select(o => o.ToString()))}");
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

    /// <summary>并行恢复之后补算依赖和重证用的恢复器，接着用各线程已完成的结果，不从头再算。</summary>
    private static void BatchSharesFinishedResults(Assertions check, ModelFixture fixture)
    {
        var facts = Facts(fixture.Model, fixture.Model.Image);
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var target = MethodRef.Open(fixture.Target);
        foreach (var guarded in new[] { false, true })
        {
            var (finished, summaryFinished) = (new ConcurrentDictionary<MethodRequest, MethodRecoveryResult>(), new ConcurrentDictionary<MethodRequest, MethodRecoveryResult>());
            MethodDecompiler Create() => new(facts, types, finished, summaryFinished);
            var guard = guarded ? new Cpp2CS.Pipeline.MethodGuard(Create, _ => { }) : null;
            var batch = Cpp2CS.Pipeline.RecoveryStage.RecoverMethods([new(target, fixture.Target.Address)], Create, 2, _ => { }, guard);
            check.True(finished.Count == 1 && ReferenceEquals(batch.Recovery.Recover(target, fixture.Target.Address), batch.Targets[0]),
                $"返回的恢复器接着用并行恢复时已完成的结果{(guarded ? "（逐方法保护）" : "")}");
        }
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
        check.True(state.Extern(), "静态 InternalCall 包装折回");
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

        var instanceImage = TestImage("Tests.ExternOwner::InstanceTarget(System.Int32)", writableAddress: CacheSlot);
        var instanceFacts = Facts(Copy(fixture.Model, image: instanceImage), instanceImage, helpers: ResolveHelpers());
        var (instanceState, instanceMerge) = BuildWrapper(instanceFacts, CacheSlot, StringAddress, fixture.InstanceTarget, CallKind.TailIndirect, instance: true, twoBlock: true);
        check.True(instanceState.Extern(), "实例 InternalCall 尾包装折回");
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
        var missingImage = TestImage("Tests.ExternOwner::Missing(System.Int32)", writableAddress: CacheSlot);
        var missingFacts = Facts(Copy(fixture.Model, image: missingImage), missingImage, helpers: ResolveHelpers());
        var (missingState, missingMerge) = BuildWrapper(missingFacts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false);
        check.True(!missingState.Extern()
            && missingMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "内部调用名匹配不到方法时不折回");

        // 名字匹配多个（无参数列表时按类型与方法名匹配到两个重载）。
        var dupImage = TestImage("Tests.ExternOwner::Dup", writableAddress: CacheSlot);
        var dupFacts = Facts(Copy(fixture.Model, image: dupImage), dupImage, helpers: ResolveHelpers());
        var (dupState, dupMerge) = BuildWrapper(dupFacts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false);
        check.True(!dupState.Extern()
            && dupMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "内部调用名匹配多个方法时不折回");

        // 慢路径分支多一个写入其他全局地址的副作用。
        var (sideState, sideMerge) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false,
            extra: new Store(0x130, Expr.C(0x700, 64), Expr.C(1, 64)));
        check.True(!sideState.Extern()
            && sideMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "解析分支里有其他副作用时不折回");

        // 函数指针本身是签名里的实参：不是对解析结果的调用。
        var (passedState, passedMerge) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false);
        var passing = passedMerge.Statements.OfType<Call>().Single();
        passedMerge.Statements[passedMerge.Statements.IndexOf(passing)] = passing with { Arguments = [passing.Target, passing.Target] };
        check.True(!passedState.Extern() && passedMerge.Statements.OfType<Call>().Any(c => c is { Kind: CallKind.Indirect, Resolved: null }),
            "函数指针同时是签名里的实参时不折回");

        // 同一个缓存槽在展开的循环里填两次。
        var (twiceState, twiceMerge) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false);
        var (again, other) = (new Variable(Storage.Gpr(0), 9), new Variable(Storage.Temp(9), 9));
        twiceMerge.Statements.InsertRange(twiceMerge.Statements.Count - 1, [
            new Call(0x149, CallKind.Direct, Expr.C(ResolveIcall, 64)) { Arguments = [Expr.C(StringAddress, 64)], Sources = [Storage.Gpr(0)], Results = [Storage.Gpr(0)], Defines = [again] },
            new Store(0x14a, Expr.C(CacheSlot, 64), new Use(again, 64)),
            new Call(0x14b, CallKind.Indirect, new Load(Expr.C(CacheSlot, 64), 64)) { Arguments = [Expr.C(7, 64)], Sources = [Storage.Gpr(0)], Results = [Storage.Gpr(0)], Defines = [other] }]);
        check.True(twiceState.Extern() && twiceState.function.Blocks.SelectMany(b => b.Statements).OfType<Call>().All(c => c.Resolved is not null)
            && !twiceState.function.Blocks.SelectMany(b => b.Statements).Any(s => s is Store), "同一个缓存槽填两次时两处调用都折回，解析和写缓存都去掉");
    }

    /// <summary>
    /// 走整张规则表：折成直接调用的规则排在删快路径之前，第一轮先折慢臂，快臂还在读缓存槽；快臂删去之后，解析和写回也要去掉。
    /// </summary>
    private static void WholeTable(Assertions check, ModelFixture fixture)
    {
        var facts = Facts(fixture.Model, fixture.Model.Image, helpers: ResolveHelpers());
        void Folded(IdiomState state, string name)
        {
            var result = state.owner.Run(state.function);
            var statements = state.function.Blocks.SelectMany(b => b.Statements).ToArray();
            check.True(result.Errors.Count == 0 && statements.OfType<Call>().ToArray() is [{ Op: null, Resolved: { } resolved }] && resolved.Equals(MethodRef.Open(fixture.Target))
                && !statements.Any(s => s is Store or Branch) && !statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).Any(e => e is Load),
                $"走整张规则表，{name}：只剩一次直接调用，解析、写回和读缓存槽都去掉 {string.Join("；", result.Errors)}");
        }

        Folded(BuildWrapper(facts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false).State, "合流之后调用一次");

        // 合流之后重新读缓存槽再调用。
        var (reloading, reloaded) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.Target, CallKind.Indirect, false, false);
        var (again, called) = (new Variable(Storage.Temp(4), 1), reloaded.Statements.OfType<Call>().Single());
        reloaded.Statements.RemoveAt(0);
        reloaded.Statements[0] = called with { Target = new Use(again, 64), Arguments = [Expr.C(7, 64), new Use(again, 64)] };
        reloaded.Statements.Insert(0, new Define(0x144, again, new Load(Expr.C(CacheSlot, 64), 64)));
        Folded(reloading, "合流之后重新读缓存槽");

        Folded(Tails(), "两臂各自尾跳");
        // 守卫到后来才认得出时，折叠先于删快路径：第一轮只能折慢臂，解析和写回留着，快臂删去之后再去掉。
        var late = Tails();
        check.True(late.ExternCalls() && late.All.Any(s => s is Store) && late.CompleteArms(), "两臂各自尾跳，快臂还在时只折慢臂，解析和写回留着");
        late.Cleanup();
        check.True(late.ExternCalls() && late.All.OfType<Call>().ToArray() is [{ Resolved: not null }] && !late.All.Any(s => s is Store), "快臂删去之后再折一轮，解析和写回都去掉");

        IdiomState Tails()
        {
            var (tails, fast) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.Target, CallKind.TailIndirect, false, false);
            var (tail, head, slow) = (fast.Statements.OfType<Call>().Single(), tails.function.Blocks[0], tails.function.Blocks[1]);
            Call To(ulong at, Expr pointer) => tail with { Address = at, Target = pointer, Arguments = [Expr.C(7, 64), pointer], Results = [], Defines = [] };
            fast.Statements.Clear();
            fast.Statements.Add(To(0x148, new Use(((Define)head.Statements[0]).Target, 64)));
            slow.Statements[^1] = To(0x11c, new Use(((Call)slow.Statements[0]).Defines[0], 64));
            MachineFunction.RemoveEdge(slow, fast);
            tails.function.Renumber();
            return tails;
        }
    }

    /// <summary>解析名里嵌套类型用“/”分隔，泛型保留参数个数。</summary>
    private static void InternalCallNameSpelling(Assertions check, ModelFixture fixture)
    {
        TypeDef Type(int index, string @namespace, string name, TypeDef? outer = null) => new()
        {
            Index = index, Assembly = "Tests.dll", Namespace = @namespace, Name = name, Token = 0, DeclaringType = outer,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var mode = Type(900, "", "Mode", fixture.Owner);
        var list = Type(901, "Tests", "List`1");
        // 命名空间恰好与外层类型同名的顶层类型，不是嵌套类型。
        var lookalike = Type(902, "Tests.ExternOwner", "Mode");
        MethodDef Method(TypeDef owner, params TypeRef[] parameters) => new()
        {
            Index = 900, Owner = owner, Name = "Spelled", Token = 0x06000900, Address = 0x9900, Slot = -1,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = MethodImplAttributes.InternalCall,
            ReturnType = new DefinitionRef(fixture.Int32, []),
            Parameters = [.. parameters.Select((type, i) => new ParameterDef($"p{i}", type, ParameterAttributes.None, null, false))],
        };
        var int32 = new DefinitionRef(fixture.Int32, []);
        (string Name, string Text, MethodDef Target, bool Folded)[] cases =
        [
            ("嵌套类型的 ref 参数", "Tests.ExternOwner::Spelled(Tests.ExternOwner/Mode&)", Method(fixture.Owner, new ByRefRef(new DefinitionRef(mode, []))), true),
            ("泛型实例参数", "Tests.ExternOwner::Spelled(Tests.List`1<System.Int32>)", Method(fixture.Owner, new DefinitionRef(list, [int32])), true),
            ("声明在嵌套类型里的方法", "Tests.ExternOwner/Mode::Spelled(System.Int32)", Method(mode, int32), true),
            ("参数是同名的顶层类型", "Tests.ExternOwner::Spelled(Tests.ExternOwner/Mode&)", Method(fixture.Owner, new ByRefRef(new DefinitionRef(lookalike, []))), false),
            ("声明在同名的顶层类型里的方法", "Tests.ExternOwner/Mode::Spelled(System.Int32)", Method(lookalike, int32), false),
        ];
        foreach (var (name, text, target, folded) in cases)
        {
            var image = TestImage(text, writableAddress: CacheSlot);
            var facts = Facts(Copy(fixture.Model, image: image, methods: [.. fixture.Model.Methods, target]), image, helpers: ResolveHelpers());
            var (state, merge) = BuildWrapper(facts, CacheSlot, StringAddress, target, CallKind.Indirect, false, false);
            check.Equal(folded, state.Extern(), $"内部调用解析名的写法：{name}");
            check.Equal(folded ? MethodRef.Open(target) : null, merge.Statements.OfType<Call>().Single().Resolved, $"内部调用解析名指向的方法：{name}");
        }
    }

    /// <summary>静态链接的导入可以直接跳转，没有可供还原库名的 PInvokeArguments。</summary>
    internal static void PlatformInvokeDescriptors(Assertions check, ProgramFacts facts)
    {
        var (narrow, paths) = (TestImage("native\0entry"), TestImage("n\0a\0t\0i\0v\0e\0\0\0entry"));
        var effects = new CallMemoryEffects(new CallShapes(facts, facts.Abi, (_, _) => false).Of, facts.Abi);
        NativeImport? Read(ulong length, bool descriptor = true, bool wide = false, ulong library = 6)
        {
            var image = wide ? paths : narrow;
            var block = new Block(0);
            if (descriptor)
            {
                block.Statements.AddRange([
                    new Store(0, new FrameAddress(-48), Expr.C(StringAddress, 64)),
                    new Store(4, new FrameAddress(-40), Expr.C(library, 64)),
                    new Store(8, new FrameAddress(-32), Expr.C(StringAddress + (wide ? 14u : 7u), 64)),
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
        check.True(Read(5, wide: true) is { Library: "native", EntryPoint: "entry" }, "库名是 UTF-16 时照样读出");
        check.True(Read(5, wide: true, library: 5) is null && Read(5, wide: true, library: 12) is null, "反例：UTF-16 库名的长度按字符算，对不上就拒绝");
        check.True(Read(4) is null, "入口长度与内容不符时拒绝描述符");
        check.True(Read(5, descriptor: false) is null, "直接转发不推断导入描述符");
    }

    private static void PlatformInvokeCases(Assertions check, ModelFixture fixture)
    {
        var image = TestImage("Tests.ExternOwner::PInvokeTarget(System.Int32)", writableAddress: CacheSlot);
        var model = Copy(fixture.Model, image: image);
        var owners = new PInvokeCacheSlots(new Dictionary<ulong, MethodDef> { [CacheSlot] = fixture.PInvokeTarget });
        var facts = Facts(model, image, pInvokes: owners);
        var (state, merge) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.PInvokeTarget, CallKind.Indirect, false, false, pingvoke: true);
        check.True(state.Extern(), "P/Invoke 独占缓存槽包装折回");
        var call = merge.Statements.OfType<Call>().Single();
        check.True(call is { Kind: CallKind.Direct, Resolved: not null } && call.Resolved.Equals(MethodRef.Open(fixture.PInvokeTarget)),
            "P/Invoke 包装折回为指向元数据方法的直接调用");
        check.True(new CallShapes(facts, facts.Abi, (_, _) => false).Of(call).Signature is { MethodInfo: null },
            "P/Invoke 外部调用签名不含隐藏 MethodInfo 尾参");

        // 桩与普通方法被折成同一段代码时，同一地址登记了两个方法，读的是哪个由调用方说明。
        bool Folds(MethodDef subject)
        {
            var (read, _) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.PInvokeTarget, CallKind.Indirect, false, false, pingvoke: true);
            var entries = new[] { fixture.Target, fixture.PInvokeTarget }.Select((m, k) => new CodeEntry(read.function.Entry, EntryKind.Method, MethodRef.Open(m), k, null)).ToArray();
            new IdiomRewriter(Facts(model, image, pInvokes: owners, entries: new() { [read.function.Entry] = entries })).Run(read.function, MethodRef.Open(subject));
            return read.function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Any(c => c.Resolved is not null);
        }
        check.True(Folds(fixture.Target) && !Folds(fixture.PInvokeTarget), "桩与普通方法是同一段代码：当普通方法读时折成调用，当 P/Invoke 方法读时就是它自己的实现");

        // 解析函数按约定还写了浮点返回寄存器，残值被带进之后的调用。
        var (leftState, leftMerge) = BuildWrapper(facts, CacheSlot, StringAddress, fixture.PInvokeTarget, CallKind.Indirect, false, false, pingvoke: true);
        var left = new Variable(Storage.Vec(0), 1);
        foreach (var block in leftState.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call { Kind: CallKind.Direct } resolver) block.Statements[i] = resolver with { Results = [.. resolver.Results, Storage.Vec(0)], Defines = [.. resolver.Defines, left] };
                else if (block.Statements[i] is Call { Kind: CallKind.Indirect } called) block.Statements[i] = called with { Arguments = [.. called.Arguments, new Use(left, 128)], Sources = [.. called.Sources, Storage.Vec(0)] };
        check.True(leftState.Extern() && leftMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Direct, Resolved: not null }
            && leftState.All.OfType<Define>().Any(d => d.Target == left && d.Value is Unknown { Kind: UnknownKind.Clobbered }) && Cpp2CS.Machine.Ssa.Lowering.Cleanup(leftState.function).Count == 0,
            "解析函数留在别的返回寄存器里的残值换成未定义值，之后的调用仍有定义可引用");

        // 无归属。
        var (noneState, noneMerge) = BuildWrapper(Facts(model, image), CacheSlot, StringAddress, fixture.PInvokeTarget, CallKind.Indirect, false, false, pingvoke: true);
        check.True(!noneState.Extern()
            && noneMerge.Statements.OfType<Call>().Single() is { Kind: CallKind.Indirect, Resolved: null },
            "P/Invoke 缓存槽没有归属时不折回");

        // 有符号参数的 P/Invoke 需要封送转换。
        var stringOwners = new PInvokeCacheSlots(new Dictionary<ulong, MethodDef> { [CacheSlot] = fixture.PInvokeStringTarget });
        var (stringState, stringMerge) = BuildWrapper(Facts(model, image, pInvokes: stringOwners), CacheSlot, StringAddress, fixture.PInvokeStringTarget, CallKind.Indirect, false, false, pingvoke: true);
        check.True(!stringState.Extern()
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
        // 桩内联进了普通方法，那里也写同一个槽。
        MethodDef? Owner(MethodDef[] stubs, params CodeRef[][] writes) => PInvokeCacheSlots.Build(Copy(model, methods: [.. model.Methods, .. stubs]), map,
            new StubScan(map, new Dictionary<ulong, CodeRef[]> { [0x5000] = writes[0], [0x5040] = writes[1] })).OwnerOf(PInvokeSlot);
        CodeRef Write(ulong at, ulong slot) => new(at, slot, RefKind.Store, 8);
        check.True(Owner([pinvokeA], [Write(0x5004, PInvokeSlot)], [Write(0x5044, PInvokeSlot)]) == pinvokeA, "桩内联进普通方法之后几个函数写同一个槽：归入口桩的方法");
        check.True(Owner([pinvokeA, pinvokeB], [Write(0x5004, PInvokeSlot), Write(0x5008, CacheSlot)], [Write(0x5044, CacheSlot)]) is null, "反例：一个入口桩写了几个槽，分不出哪个是函数指针");
        var ordinary = new MethodDef { Index = 100, Owner = fixture.Owner, Name = "C", Token = 0, Address = 0x5000, Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1, ReturnType = new PrimitiveRef("void") };
        check.True(Owner([ordinary], [Write(0x5004, PInvokeSlot)], [Write(0x5044, PInvokeSlot)]) is null, "反例：写它的都是普通方法");
    }

    /// <summary>两个实参的清零写成 memset(指针, 0, 长度)，之后与别的清零同样处理。</summary>
    private static void ClearingHelper(Assertions check, ModelFixture fixture)
    {
        var helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper> { [0x700] = new(0x700, HelperKind.Import, "bzero", "test", 1) });
        var (start, length) = (new Variable(Storage.Gpr(0), 0), new Variable(Storage.Gpr(1), 0));
        var call = new Call(0x10, CallKind.Direct, Expr.C(0x700, 64)) { Arguments = [new Use(start, 64), new Use(length, 64)], Sources = [start.Storage, length.Storage] };
        var block = new Block(0) { End = 0x20, Statements = [call, new Return(0x14)] };
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x20, CodeRegion.Managed, default), Blocks = [block] };
        var facts = Facts(fixture.Model, fixture.Model.Image, helpers);
        var state = new IdiomState(new IdiomRewriter(facts), function) { defs = new IdiomRewriter.Defs(function, facts.RuntimeLayout) };
        check.True(state.Direct(block, 0, call) is { Op: { Kind: OpKind.Import, Operand: "memset" }, Arguments: [Use { Variable: var to }, Const { Value: 0 }, Use { Variable: var size }], Sources: [] }
            && to == start && size == length, "两个实参的清零写成 memset(指针, 0, 长度)");
    }

    /// <summary>惰性解析先由完整臂留下解析的一臂，再折成对方法的直接调用。</summary>
    private static bool Extern(this IdiomState state)
    {
        state.CompleteArms();
        state.Cleanup();
        return state.ExternCalls();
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
        MachineFunction BuildGuard(bool cleanStores)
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
            var observed = new Ir.Convert(ConvKind.Truncate, new Use(mergedReg, 64), 8);
            merge.Statements.Add(new Return(0x128) { Value = observed });
            var function = new MachineFunction { Entry = head.Start, Range = new(head.Start, 0x138, CodeRegion.Managed, default), Blocks = [head, slow, merge] };
            MachineFunction.AddEdge(head, merge);
            MachineFunction.AddEdge(head, slow);
            MachineFunction.AddEdge(slow, merge);
            function.Renumber();
            return function;
        }
        var okFn = BuildGuard(cleanStores: true);
        var okState = new IdiomState(new IdiomRewriter(facts), okFn);
        check.True(okState.CompleteArms(), "写标志的 1 只占寄存器低 8 位时认得出");

        var dirtyFlagFn = BuildGuard(cleanStores: false);
        var dirtyState = new IdiomState(new IdiomRewriter(facts), dirtyFlagFn);
        check.True(!dirtyState.CompleteArms(), "反例：同一字节还写过 1 以外的值，不是初始化标志");

        var otherSlot = flag + 0x10;
        var extraHelper = initHelper + 0x40;
        var extraHelpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
        {
            [initHelper] = new RuntimeHelper(initHelper, HelperKind.InitMetadata, null, "test", 1),
            [extraHelper] = new RuntimeHelper(extraHelper, HelperKind.ClassInit, null, "extra", 1),
        });
        var extraFacts = Facts(model, image, extraHelpers, usages: usages);
        var noUsageFacts = Facts(model, image, extraHelpers, usages: new UsageSlots
        {
            Slots = new Dictionary<ulong, UsageSlot>(),
            UnreferencedDecodable = new Dictionary<ulong, Usage>(),
            SlotAddressBeforeCall = new Dictionary<ulong, int>(),
        });
        var nonGuardImage = TestImage("Tests.ExternOwner::Target(System.Int32)", writableAddress: 0);
        var nonGuardFacts = Facts(Copy(fixture.Model, nonGuardImage), nonGuardImage, extraHelpers, usages: usages);

        MachineFunction BuildMergeGuard(bool extraStore = false, bool extraCall = false, bool midMove = false)
        {
            var head = new Block(0x200) { End = 0x210 };
            var slow = new Block(0x210) { End = 0x228 };
            var merge = new Block(0x228) { End = 0x240 };

            var inR0 = new Variable(Storage.Gpr(0), 0);
            var inR1 = new Variable(Storage.Gpr(1), 0);
            var inR2 = new Variable(Storage.Gpr(2), 0);
            var keptR3 = new Variable(Storage.Gpr(3), 1);
            var slowR0 = new Variable(Storage.Gpr(0), 1);
            var mergedR0 = new Variable(Storage.Gpr(0), 2);
            var outR0 = new Variable(Storage.Gpr(0), 4);

            var flagLoad = new Load(Expr.C(flag, 64), 8);
            var branch = new Branch(0x208, new Compare(Cond.Ne, flagLoad, Expr.C(0, 8)), merge.Start, slow.Start);
            if (midMove) head.Statements.Add(new Define(0x204, keptR3, new Use(inR2, 64)));
            head.Statements.Add(branch);

            slow.Statements.Add(new Call(0x210, CallKind.Direct, Expr.C(initHelper, 64))
                { Arguments = [Expr.C(usageSlot, 64)], Defines = [slowR0], Results = [Storage.Gpr(0)] });
            if (extraStore) slow.Statements.Add(new Store(0x214, Expr.C(otherSlot, 64), Expr.C(7, 64)));
            if (extraCall) slow.Statements.Add(new Call(0x218, CallKind.Direct, Expr.C(extraHelper, 64)) { Arguments = [Expr.C(usageSlot, 64)] });
            slow.Statements.Add(new Store(0x21c, Expr.C(flag, 64), Expr.C(1, 8)));
            slow.Statements.Add(new Jump(0x220, merge.Start));

            merge.Statements.Add(new Phi(0x228, mergedR0, [inR0, slowR0]));
            var body = midMove ? (Expr)new Compare(Cond.Sge, new Use(keptR3, 32), Expr.C(0, 32)) : new Use(inR1, 1);
            merge.Statements.Add(new Define(0x244, outR0, new Insert(new Use(mergedR0, 64), new Ir.Convert(ConvKind.ZeroExtend, body, 8), 0)));
            merge.Statements.Add(new Return(0x248) { Pieces = [new ReturnPiece(0, new Use(outR0, 8))] });

            var blocks = new List<Block> { head, slow, merge };
            var function = new MachineFunction { Entry = head.Start, Range = new(head.Start, 0x280, CodeRegion.Managed, default), Blocks = blocks };
            MachineFunction.AddEdge(head, merge);
            MachineFunction.AddEdge(head, slow);
            MachineFunction.AddEdge(slow, merge);
            function.Renumber();
            return function;
        }

        var extraStoreFn = BuildMergeGuard(extraStore: true);
        check.True(!new IdiomState(new IdiomRewriter(extraFacts), extraStoreFn).CompleteArms(), "反例：初始化臂多出对其他内存的写入时不得折叠");

        var extraCallFn = BuildMergeGuard(extraCall: true);
        check.True(!new IdiomState(new IdiomRewriter(extraFacts), extraCallFn).CompleteArms(), "反例：初始化臂多出其他调用时不得折叠");

        var nonPrivateGuardFn = BuildMergeGuard();
        check.True(!new IdiomState(new IdiomRewriter(nonGuardFacts), nonPrivateGuardFn).CompleteArms(), "反例：守卫不在私有守卫节时不得折叠");

        var unknownSlotFn = BuildMergeGuard();
        check.True(!new IdiomState(new IdiomRewriter(noUsageFacts), unknownSlotFn).CompleteArms(), "反例：初始化槽位不在元数据槽表时不得折叠");

        var midMoveFn = BuildMergeGuard(midMove: true);
        var midMoveState = new IdiomState(new IdiomRewriter(extraFacts), midMoveFn);
        check.True(midMoveState.CompleteArms(), "比较与跳转之间夹着程序指令时仍可折叠守卫");
        check.True(midMoveFn.Blocks[0].Statements.Any(s => s is Define { Target.Version: 1 } d && d.Target.Storage == Storage.Gpr(3)),
            "折叠守卫后比较与跳转之间夹着的程序指令必须保留");
    }

    private static void DominatingEqualityGuardCases(Assertions check, ModelFixture fixture)
    {
        const ulong initHelper = 0x4500;
        const ulong classInitHelper = 0x4540;
        const ulong flag = 0x600;
        const ulong usageSlot = 0x700;
        var image = TestImage("Tests.ExternOwner::Target(System.Int32)", writableAddress: flag);
        var model = Copy(fixture.Model, image);
        var helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
        {
            [initHelper] = new RuntimeHelper(initHelper, HelperKind.InitMetadata, null, "test", 1),
            [classInitHelper] = new RuntimeHelper(classInitHelper, HelperKind.ClassInit, null, "class", 1),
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
        var classRef = new DefinitionRef(fixture.Owner, []);
        var cctorOffset = (ulong)facts.RuntimeLayout.ClassCctorFinishedOrNoCctor;

        static MachineFunction MakeGraph(List<Block> blocks, params (Block From, Block To)[] edges)
        {
            var end = blocks.Max(b => b.End);
            var fn = new MachineFunction { Entry = blocks[0].Start, Range = new(blocks[0].Start, end, CodeRegion.Managed, default), Blocks = blocks };
            foreach (var (from, to) in edges) MachineFunction.AddEdge(from, to);
            fn.Renumber();
            return fn;
        }

        void AddMetaGuard(Block head, Block slow, Block merge, Expr cmpOther, Expr storeValue)
        {
            var flagLoad = new Load(Expr.C(flag, 64), 8);
            head.Statements.Add(new Branch(head.Start + 8, new Compare(Cond.Ne, flagLoad, cmpOther), merge.Start, slow.Start));
            slow.Statements.Add(new Call(slow.Start, CallKind.Direct, Expr.C(initHelper, 64)) { Arguments = [Expr.C(usageSlot, 64)] });
            slow.Statements.Add(new Store(slow.Start + 4, Expr.C(flag, 64), storeValue));
            slow.Statements.Add(new Jump(slow.Start + 8, merge.Start));
            merge.Statements.Add(new Return(merge.Start));
        }

        // 1. 正例：唯一前驱 + 支配 + 8 位对 8 位（等于 0），以及 32 位等于 1 对低 8 位（写入 1）。
        {
            var entry = new Block(0x100) { End = 0x110 };
            var head = new Block(0x110) { End = 0x120 };
            var other = new Block(0x120) { End = 0x130 };
            var slow = new Block(0x130) { End = 0x140 };
            var merge = new Block(0x140) { End = 0x150 };
            var v = new Variable(Storage.Gpr(0), 1);
            entry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(v, 8), Expr.C(0, 8)), other.Start, head.Start));
            other.Statements.Add(new Return(0x120));
            AddMetaGuard(head, slow, merge, new Use(v, 8), Expr.C(1, 8));
            var fn = MakeGraph([entry, other, head, slow, merge], (entry, other), (entry, head), (head, merge), (head, slow), (slow, merge));
            var eq = DominatingEqualities.TryCreate(fn)!;
            check.True(eq.TryConstant(new Use(v, 8), head, out var c0) && c0 == 0, "查询正例：唯一前驱支配边上的低 8 位等于 0");
            check.True(!eq.TryConstant(new Use(v, 32), head, out _), "查询反例：只证明低 8 位时读 32 位不适用");
            check.True(!eq.TryConstant(new Binary(BinOp.Add, new Use(v, 8), Expr.C(1, 8), 8), head, out _), "查询反例：经过运算后不适用");
            check.True(new IdiomState(new IdiomRewriter(facts), fn).CompleteArms(), "守卫正例：支配边证明低 8 位为 0 时折叠元数据守卫");
        }

        // 2. 正例：32 位等于 1，写回低 8 位为 1；反例：证明等于 1 但比较需要 0；证明等于 0 但写回需要 1。
        {
            var entry = new Block(0x100) { End = 0x110 };
            var head = new Block(0x110) { End = 0x120 };
            var other = new Block(0x120) { End = 0x130 };
            var slow = new Block(0x130) { End = 0x140 };
            var merge = new Block(0x140) { End = 0x150 };
            var v = new Variable(Storage.Gpr(1), 1);
            entry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(v, 32), Expr.C(1, 32)), other.Start, head.Start));
            other.Statements.Add(new Return(0x120));
            AddMetaGuard(head, slow, merge, Expr.C(0, 8), new Use(v, 8));
            var fn = MakeGraph([entry, other, head, slow, merge], (entry, other), (entry, head), (head, merge), (head, slow), (slow, merge));
            var eq = DominatingEqualities.TryCreate(fn)!;
            check.True(eq.TryConstant(new Use(v, 8), slow, out var c1) && c1 == 1, "查询正例：证明 32 位等于 1 时子位段低 8 位等于 1");
            check.True(new IdiomState(new IdiomRewriter(facts), fn).CompleteArms(), "守卫正例：支配边证明写回守卫的值为 1 时折叠");

            var wrongCmpHead = new Block(0x110) { End = 0x120 };
            var wrongCmpSlow = new Block(0x130) { End = 0x140 };
            var wrongCmpMerge = new Block(0x140) { End = 0x150 };
            var wrongCmpEntry = new Block(0x100) { End = 0x110 };
            var wrongCmpOther = new Block(0x120) { End = 0x130 };
            wrongCmpEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(v, 32), Expr.C(1, 32)), wrongCmpOther.Start, wrongCmpHead.Start));
            wrongCmpOther.Statements.Add(new Return(0x120));
            AddMetaGuard(wrongCmpHead, wrongCmpSlow, wrongCmpMerge, new Use(v, 8), Expr.C(1, 8));
            var wrongCmpFn = MakeGraph([wrongCmpEntry, wrongCmpOther, wrongCmpHead, wrongCmpSlow, wrongCmpMerge],
                (wrongCmpEntry, wrongCmpOther), (wrongCmpEntry, wrongCmpHead), (wrongCmpHead, wrongCmpMerge), (wrongCmpHead, wrongCmpSlow), (wrongCmpSlow, wrongCmpMerge));
            check.True(!new IdiomState(new IdiomRewriter(facts), wrongCmpFn).CompleteArms(), "守卫反例：证明等于 1 时不得当作比较值 0 折叠");

            var wrongStoreHead = new Block(0x110) { End = 0x120 };
            var wrongStoreSlow = new Block(0x130) { End = 0x140 };
            var wrongStoreMerge = new Block(0x140) { End = 0x150 };
            var wrongStoreEntry = new Block(0x100) { End = 0x110 };
            var wrongStoreOther = new Block(0x120) { End = 0x130 };
            wrongStoreEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(v, 32), Expr.C(0, 32)), wrongStoreOther.Start, wrongStoreHead.Start));
            wrongStoreOther.Statements.Add(new Return(0x120));
            AddMetaGuard(wrongStoreHead, wrongStoreSlow, wrongStoreMerge, Expr.C(0, 8), new Use(v, 8));
            var wrongStoreFn = MakeGraph([wrongStoreEntry, wrongStoreOther, wrongStoreHead, wrongStoreSlow, wrongStoreMerge],
                (wrongStoreEntry, wrongStoreOther), (wrongStoreEntry, wrongStoreHead), (wrongStoreHead, wrongStoreMerge), (wrongStoreHead, wrongStoreSlow), (wrongStoreSlow, wrongStoreMerge));
            check.True(!new IdiomState(new IdiomRewriter(facts), wrongStoreFn).CompleteArms(), "守卫反例：证明等于 0 时不得当作写回值 1 折叠");
        }

        // 寄存器在支配边上已知等于 known，标志与 other 比较，写回 stored。寄存器自身的内容也来自一次读取。
        bool Folds(ulong known, Func<Variable, Expr> other, Func<Variable, Expr> stored, bool dominated = true, bool ofClass = false, Cond cond = Cond.Ne, ulong away = 0, bool joined = false)
        {
            var (entry, head, side, slow, merge) = (new Block(0x100) { End = 0x110 }, new Block(0x110) { End = 0x120 }, new Block(0x120) { End = 0x130 }, new Block(0x130) { End = 0x140 }, new Block(0x140) { End = 0x150 });
            var v = new Variable(Storage.Gpr(0), 1);
            entry.Statements.Add(new Define(0x100, v, new Ir.Convert(ConvKind.ZeroExtend, new Load(new Use(new Variable(Storage.Gpr(3), 0), 64), 32), 64)));
            entry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(v, 32), Expr.C(known, 32)), side.Start, head.Start));
            if (dominated) side.Statements.Add(new Return(0x120));
            else side.Statements.Add(new Jump(0x120, head.Start));
            var read = new Variable(Storage.Temp(40), 1);
            Expr source = ofClass ? new Load(new Binary(BinOp.Add, new Symbol(SymbolKind.Class, classRef), Expr.C(cctorOffset + away, 64), 64), 32) : new Load(Expr.C(flag, 64), 8);
            head.Statements.Add(new Define(0x110, read, source));
            var (taken, fallthrough) = cond == Cond.Ne ? (merge, slow) : (slow, merge);
            head.Statements.Add(new Branch(0x118, new Compare(cond, new Use(read, source.Width), other(v)), taken.Start, fallthrough.Start));
            if (ofClass) slow.Statements.Add(new Call(0x130, CallKind.Direct, Expr.C(classInitHelper, 64)) { Op = new RuntimeOp(OpKind.RunClassConstructor, classRef), Arguments = [new Symbol(SymbolKind.Class, classRef)] });
            else slow.Statements.AddRange([new Call(0x130, CallKind.Direct, Expr.C(initHelper, 64)) { Arguments = [Expr.C(usageSlot, 64)] }, new Store(0x134, Expr.C(flag, 64), stored(v))]);
            slow.Statements.Add(new Jump(0x138, merge.Start));
            if (joined)
            {
                // 合流处观察标志：快路径复用读到的标志，只有它从不写成别的值时才等于 1。
                var seen = new Variable(Storage.Temp(41), 1);
                merge.Statements.Add(new Phi(0x140, seen, [read, new Variable(Storage.Temp(42), 1)]));
                slow.Statements.Insert(0, new Define(0x130, new Variable(Storage.Temp(42), 1), Expr.C(1, 8)));
                merge.Statements.Add(new Return(0x144) { Value = new Use(seen, 8) });
            }
            else merge.Statements.Add(new Return(0x140));
            var edges = new List<(Block, Block)> { (entry, side), (entry, head), (head, taken), (head, fallthrough), (slow, merge) };
            if (!dominated) edges.Add((side, head));
            return new IdiomState(new IdiomRewriter(facts), MakeGraph([entry, side, head, slow, merge], [.. edges])).CompleteArms();
        }
        Expr One(Variable v) => Expr.C(1, 8);
        Expr Less(Variable v) => new Binary(BinOp.Add, new Use(v, 8), Expr.C(0xff, 8), 8);
        check.True(Folds(0, v => new Use(v, 32), One, ofClass: true) && Folds(0, v => new Use(v, 8), One), "守卫正例：标志与已知为 0 的寄存器比较，寄存器自身也来自一次读取");
        check.True(!Folds(0, v => new Use(v, 32), One, dominated: false, ofClass: true) && !Folds(5, v => new Use(v, 32), One, ofClass: true),
            "守卫反例：寄存器不一定为 0，或已知为别的值时，不当作守卫");
        check.True(Folds(1, v => new Use(v, 8), One, cond: Cond.Ne) is false && Folds(1, v => new Binary(BinOp.Add, new Use(v, 8), Expr.C(0xff, 8), 8), One), "守卫正例：比较的一侧由已知的寄存器算出 0");
        check.True(Folds(2, _ => Expr.C(0, 8), Less) && Folds(1, _ => Expr.C(0, 8), v => new Use(v, 8)), "守卫正例：写回的 1 由已知的寄存器算出");
        check.True(Folds(0, _ => Expr.C(0, 32), One, ofClass: true) && !Folds(0, _ => Expr.C(0, 32), One, ofClass: true, away: 4), "守卫反例：读的不是静态构造完成标志");
        check.True(Folds(2, _ => Expr.C(0, 8), Less, joined: true) && !Folds(3, _ => Expr.C(0, 8), Less, joined: true), "守卫正例：合流处观察标志时，由已知的寄存器算出的写回同样算写 1");
        check.True(!Folds(3, _ => Expr.C(0, 8), Less) && !Folds(2, _ => Expr.C(0, 8), Less, dominated: false), "守卫反例：写回的值算出来不是 1，或寄存器的值未知");

        // 3. 反例：目的块有两个前驱；使用点不被目的块支配；同分支两出口相同。
        {
            var entry = new Block(0x100) { End = 0x110 };
            var alt = new Block(0x110) { End = 0x120 };
            var head = new Block(0x120) { End = 0x130 };
            var slow = new Block(0x130) { End = 0x140 };
            var merge = new Block(0x140) { End = 0x150 };
            var v = new Variable(Storage.Gpr(0), 1);
            entry.Statements.Add(new Branch(0x108, new Compare(Cond.Eq, new Use(v, 8), Expr.C(0, 8)), head.Start, alt.Start));
            alt.Statements.Add(new Jump(0x114, head.Start));
            AddMetaGuard(head, slow, merge, new Use(v, 8), Expr.C(1, 8));
            var twoPredFn = MakeGraph([entry, alt, head, slow, merge], (entry, head), (entry, alt), (alt, head), (head, merge), (head, slow), (slow, merge));
            check.True(!DominatingEqualities.TryCreate(twoPredFn)!.TryConstant(new Use(v, 8), head, out _), "查询反例：目的块有两个前驱时不成立");
            check.True(!new IdiomState(new IdiomRewriter(facts), twoPredFn).CompleteArms(), "守卫反例：目的块有两个前驱时不得折叠");

            var ndEntry = new Block(0x100) { End = 0x110 };
            var ndScope = new Block(0x110) { End = 0x120 };
            var ndAlt = new Block(0x120) { End = 0x130 };
            var ndHead = new Block(0x130) { End = 0x140 };
            var ndSlow = new Block(0x140) { End = 0x150 };
            var ndMerge = new Block(0x150) { End = 0x160 };
            ndEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Eq, new Use(v, 8), Expr.C(0, 8)), ndScope.Start, ndAlt.Start));
            ndScope.Statements.Add(new Jump(0x114, ndHead.Start));
            ndAlt.Statements.Add(new Jump(0x124, ndHead.Start));
            AddMetaGuard(ndHead, ndSlow, ndMerge, new Use(v, 8), Expr.C(1, 8));
            var nonDomFn = MakeGraph([ndEntry, ndScope, ndAlt, ndHead, ndSlow, ndMerge],
                (ndEntry, ndScope), (ndEntry, ndAlt), (ndScope, ndHead), (ndAlt, ndHead), (ndHead, ndMerge), (ndHead, ndSlow), (ndSlow, ndMerge));
            check.True(!DominatingEqualities.TryCreate(nonDomFn)!.TryConstant(new Use(v, 8), ndHead, out _), "查询反例：使用点不被目的块支配时不成立");
            check.True(!new IdiomState(new IdiomRewriter(facts), nonDomFn).CompleteArms(), "守卫反例：使用点不被目的块支配时不得折叠");

            var sameEntry = new Block(0x100) { End = 0x110 };
            var sameHead = new Block(0x110) { End = 0x120 };
            var sameSlow = new Block(0x120) { End = 0x130 };
            var sameMerge = new Block(0x130) { End = 0x140 };
            sameEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Eq, new Use(v, 8), Expr.C(0, 8)), sameHead.Start, sameHead.Start));
            AddMetaGuard(sameHead, sameSlow, sameMerge, new Use(v, 8), Expr.C(1, 8));
            var sameTargetFn = MakeGraph([sameEntry, sameHead, sameSlow, sameMerge],
                (sameEntry, sameHead), (sameHead, sameMerge), (sameHead, sameSlow), (sameSlow, sameMerge));
            check.True(!DominatingEqualities.TryCreate(sameTargetFn)!.TryConstant(new Use(v, 8), sameHead, out _), "查询反例：同分支两目的块相同时不成立");
        }

        // 4. 反例：读的是合流出来的另一个变量；循环回边经 φ 换新值。
        {
            var entry = new Block(0x100) { End = 0x110 };
            var left = new Block(0x110) { End = 0x120 };
            var right = new Block(0x120) { End = 0x130 };
            var head = new Block(0x130) { End = 0x140 };
            var slow = new Block(0x140) { End = 0x150 };
            var merge = new Block(0x150) { End = 0x160 };
            var v1 = new Variable(Storage.Gpr(0), 1);
            var v2 = new Variable(Storage.Gpr(0), 2);
            var vp = new Variable(Storage.Gpr(0), 3);
            entry.Statements.Add(new Branch(0x108, new Compare(Cond.Eq, new Use(v1, 8), Expr.C(0, 8)), left.Start, right.Start));
            left.Statements.Add(new Jump(0x114, head.Start));
            right.Statements.Add(new Jump(0x124, head.Start));
            head.Statements.Add(new Phi(0x130, vp, [v1, v2]));
            AddMetaGuard(head, slow, merge, new Use(vp, 8), Expr.C(1, 8));
            var phiFn = MakeGraph([entry, left, right, head, slow, merge],
                (entry, left), (entry, right), (left, head), (right, head), (head, merge), (head, slow), (slow, merge));
            check.True(!DominatingEqualities.TryCreate(phiFn)!.TryConstant(new Use(vp, 8), head, out _), "查询反例：合流新变量不继承分支事实");
            check.True(!new IdiomState(new IdiomRewriter(facts), phiFn).CompleteArms(), "守卫反例：比较对象是合流新变量时不得折叠");

            var lEntry = new Block(0x100) { End = 0x110 };
            var lInit = new Block(0x110) { End = 0x120 };
            var lOther = new Block(0x120) { End = 0x130 };
            var lHead = new Block(0x130) { End = 0x140 };
            var lSlow = new Block(0x140) { End = 0x150 };
            var lMerge = new Block(0x150) { End = 0x160 };
            var l0 = new Variable(Storage.Gpr(2), 1);
            var lNext = new Variable(Storage.Gpr(2), 2);
            var lPhi = new Variable(Storage.Gpr(2), 3);
            lEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Eq, new Use(l0, 8), Expr.C(0, 8)), lInit.Start, lOther.Start));
            lOther.Statements.Add(new Return(0x120));
            lInit.Statements.Add(new Jump(0x114, lHead.Start));
            lHead.Statements.Add(new Phi(0x130, lPhi, [l0, lNext]));
            var lLoad = new Load(Expr.C(flag, 64), 8);
            lHead.Statements.Add(new Branch(0x138, new Compare(Cond.Ne, lLoad, new Use(lPhi, 8)), lMerge.Start, lSlow.Start));
            lSlow.Statements.Add(new Call(0x140, CallKind.Direct, Expr.C(initHelper, 64)) { Arguments = [Expr.C(usageSlot, 64)] });
            lSlow.Statements.Add(new Store(0x144, Expr.C(flag, 64), Expr.C(1, 8)));
            lSlow.Statements.Add(new Jump(0x148, lMerge.Start));
            lMerge.Statements.Add(new Define(0x150, lNext, new Binary(BinOp.Add, new Use(lPhi, 8), Expr.C(1, 8), 8)));
            lMerge.Statements.Add(new Branch(0x158, new Compare(Cond.Ult, new Use(lNext, 8), Expr.C(4, 8)), lHead.Start, lOther.Start));
            var loopFn = MakeGraph([lEntry, lOther, lInit, lHead, lSlow, lMerge],
                (lEntry, lInit), (lEntry, lOther), (lInit, lHead), (lHead, lMerge), (lHead, lSlow), (lSlow, lMerge), (lMerge, lHead), (lMerge, lOther));
            check.True(!DominatingEqualities.TryCreate(loopFn)!.TryConstant(new Use(lPhi, 8), lHead, out _), "查询反例：循环回边经 φ 换新值时不成立");
            check.True(!new IdiomState(new IdiomRewriter(facts), loopFn).CompleteArms(), "守卫反例：循环内经 φ 换新值时不得折叠");
        }

        // 5. 否定条件：取对的边成立，取错的边拒绝。
        {
            var entry = new Block(0x100) { End = 0x110 };
            var ok = new Block(0x110) { End = 0x120 };
            var bad = new Block(0x120) { End = 0x130 };
            var okSlow = new Block(0x130) { End = 0x140 };
            var okMerge = new Block(0x140) { End = 0x150 };
            var v = new Variable(Storage.Gpr(0), 1);
            entry.Statements.Add(new Branch(0x108, new Not(new Compare(Cond.Eq, new Use(v, 8), Expr.C(0, 8))), bad.Start, ok.Start));
            bad.Statements.Add(new Return(0x120));
            AddMetaGuard(ok, okSlow, okMerge, new Use(v, 8), Expr.C(1, 8));
            var okFn = MakeGraph([entry, bad, ok, okSlow, okMerge], (entry, bad), (entry, ok), (ok, okMerge), (ok, okSlow), (okSlow, okMerge));
            var eq = DominatingEqualities.TryCreate(okFn)!;
            check.True(eq.TryConstant(new Use(v, 8), ok, out var val) && val == 0, "查询正例：否定条件在假边上成立");
            check.True(!eq.TryConstant(new Use(v, 8), bad, out _), "查询反例：否定条件在真边上不成立");
            check.True(new IdiomState(new IdiomRewriter(facts), okFn).CompleteArms(), "守卫正例：否定条件取对边时折叠");

            var bEntry = new Block(0x100) { End = 0x110 };
            var bOk = new Block(0x110) { End = 0x120 };
            var bBad = new Block(0x120) { End = 0x130 };
            var bSlow = new Block(0x130) { End = 0x140 };
            var bMerge = new Block(0x140) { End = 0x150 };
            bEntry.Statements.Add(new Branch(0x108, new Not(new Compare(Cond.Eq, new Use(v, 8), Expr.C(0, 8))), bBad.Start, bOk.Start));
            bOk.Statements.Add(new Return(0x110));
            AddMetaGuard(bBad, bSlow, bMerge, new Use(v, 8), Expr.C(1, 8));
            var badFn = MakeGraph([bEntry, bBad, bOk, bSlow, bMerge], (bEntry, bBad), (bEntry, bOk), (bBad, bMerge), (bBad, bSlow), (bSlow, bMerge));
            check.True(!new IdiomState(new IdiomRewriter(facts), badFn).CompleteArms(), "守卫反例：否定条件取错边时不得折叠");
        }

        // 6. 类构造守卫：32 位对 32 位成立；只证明低 8 位时 32 位拒绝；多重定义变量拒绝。
        {
            MachineFunction BuildCctorGuard(int provedWidth)
            {
                var entry = new Block(0x100) { End = 0x110 };
                var other = new Block(0x110) { End = 0x120 };
                var head = new Block(0x120) { End = 0x130 };
                var slow = new Block(0x130) { End = 0x140 };
                var merge = new Block(0x140) { End = 0x150 };
                var v = new Variable(Storage.Gpr(0), 1);
                entry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(v, provedWidth), Expr.C(0, provedWidth)), other.Start, head.Start));
                other.Statements.Add(new Return(0x110));
                var cctorLoad = new Load(new Binary(BinOp.Add, new Symbol(SymbolKind.Class, classRef), Expr.C(cctorOffset, 64), 64), 32);
                head.Statements.Add(new Branch(0x128, new Compare(Cond.Ne, cctorLoad, new Use(v, 32)), merge.Start, slow.Start));
                slow.Statements.Add(new Call(0x130, CallKind.Direct, Expr.C(classInitHelper, 64)) { Arguments = [new Symbol(SymbolKind.Class, classRef)] });
                slow.Statements.Add(new Jump(0x138, merge.Start));
                merge.Statements.Add(new Return(0x140));
                return MakeGraph([entry, other, head, slow, merge], (entry, other), (entry, head), (head, merge), (head, slow), (slow, merge));
            }
            check.True(new IdiomState(new IdiomRewriter(facts), BuildCctorGuard(32)).CompleteArms(), "类构造守卫正例：支配边证明 32 位为 0 时折叠");
            check.True(!new IdiomState(new IdiomRewriter(facts), BuildCctorGuard(8)).CompleteArms(), "类构造守卫反例：只证明低 8 位为 0 时 32 位比较不得折叠");

            var dupEntry = new Block(0x100) { End = 0x110 };
            var dupOther = new Block(0x110) { End = 0x120 };
            var dupHead = new Block(0x120) { End = 0x130 };
            var dupSlow = new Block(0x130) { End = 0x140 };
            var dupMerge = new Block(0x140) { End = 0x150 };
            var dupV = new Variable(Storage.Gpr(0), 1);
            dupEntry.Statements.Add(new Define(0x100, dupV, Expr.C(0, 64)));
            dupEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(dupV, 8), Expr.C(0, 8)), dupOther.Start, dupHead.Start));
            dupOther.Statements.Add(new Return(0x110));
            dupHead.Statements.Add(new Define(0x120, dupV, Expr.C(5, 64)));
            AddMetaGuard(dupHead, dupSlow, dupMerge, new Use(dupV, 8), Expr.C(1, 8));
            var dupFn = MakeGraph([dupEntry, dupOther, dupHead, dupSlow, dupMerge], (dupEntry, dupOther), (dupEntry, dupHead), (dupHead, dupMerge), (dupHead, dupSlow), (dupSlow, dupMerge));
            check.True(!DominatingEqualities.TryCreate(dupFn)!.TryConstant(new Use(dupV, 8), dupHead, out _), "查询反例：多重定义变量不成立");
        }

        // 7. 慢路径改写写回守卫变量及纯别名链；有序访存重复定义；入口块作用域；常量高位超出位段。
        {
            var ovEntry = new Block(0x100) { End = 0x110 };
            var ovOther = new Block(0x110) { End = 0x120 };
            var ovHead = new Block(0x120) { End = 0x130 };
            var ovSlow = new Block(0x130) { End = 0x140 };
            var ovMerge = new Block(0x140) { End = 0x150 };
            var ov = new Variable(Storage.Gpr(3), 1);
            ovEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(ov, 32), Expr.C(1, 32)), ovOther.Start, ovHead.Start));
            ovOther.Statements.Add(new Return(0x110));
            ovSlow.Statements.Add(new Define(0x130, ov, Expr.C(0, 8)));
            AddMetaGuard(ovHead, ovSlow, ovMerge, Expr.C(0, 8), new Use(ov, 8));
            var ovFn = MakeGraph([ovEntry, ovOther, ovHead, ovSlow, ovMerge], (ovEntry, ovOther), (ovEntry, ovHead), (ovHead, ovMerge), (ovHead, ovSlow), (ovSlow, ovMerge));
            new IdiomState(new IdiomRewriter(facts), ovFn).CompleteArms();
            check.True(ovHead.Statements[^1] is Branch, "守卫反例：慢路径改写写回守卫的变量时不得沿用入口等于 1 的事实");

            var alEntry = new Block(0x100) { End = 0x110 };
            var alOther = new Block(0x110) { End = 0x120 };
            var alHead = new Block(0x120) { End = 0x130 };
            var alSlow = new Block(0x130) { End = 0x140 };
            var alMerge = new Block(0x140) { End = 0x150 };
            var src = new Variable(Storage.Gpr(4), 1);
            var mid = new Variable(Storage.Gpr(5), 1);
            var alias = new Variable(Storage.Gpr(6), 1);
            alEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(src, 32), Expr.C(1, 32)), alOther.Start, alHead.Start));
            alOther.Statements.Add(new Return(0x110));
            alHead.Statements.Add(new Define(0x120, mid, new Use(src, 32)));
            alHead.Statements.Add(new Define(0x124, alias, new Ir.Convert(ConvKind.Truncate, new Use(mid, 32), 8)));
            alSlow.Statements.Add(new Define(0x130, src, Expr.C(0, 32)));
            AddMetaGuard(alHead, alSlow, alMerge, Expr.C(0, 8), new Use(alias, 8));
            var alFn = MakeGraph([alEntry, alOther, alHead, alSlow, alMerge], (alEntry, alOther), (alEntry, alHead), (alHead, alMerge), (alHead, alSlow), (alSlow, alMerge));
            var alEq = DominatingEqualities.TryCreate(alFn)!;
            check.True(alEq.TouchesOverwritten(new Use(alias, 8), new Dictionary<Variable, Expr> { [mid] = Expr.C(0, 32) }),
                "查询反例：纯别名链中间变量被改写时必须判定为受影响");
            new IdiomState(new IdiomRewriter(facts), alFn).CompleteArms();
            check.True(alHead.Statements[^1] is Branch,
                "守卫反例：慢路径改写纯别名链源变量时不得沿用入口等于 1 的事实");

            var oaEntry = new Block(0x100) { End = 0x110 };
            var oaOther = new Block(0x110) { End = 0x120 };
            var oaHead = new Block(0x120) { End = 0x130 };
            var oaV = new Variable(Storage.Gpr(0), 1);
            oaEntry.Statements.Add(new Define(0x100, oaV, Expr.C(0, 32)));
            oaEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(oaV, 8), Expr.C(0, 8)), oaOther.Start, oaHead.Start));
            oaOther.Statements.Add(new Return(0x110));
            oaHead.Statements.Add(new OrderedAccess(0x120, Expr.C(0x800, 64), 32, MemoryOrder.AcquireRCsc, null, Storage.Gpr(0)) { Defined = oaV });
            oaHead.Statements.Add(new Return(0x128));
            var oaFn = MakeGraph([oaEntry, oaOther, oaHead], (oaEntry, oaOther), (oaEntry, oaHead));
            check.True(!DominatingEqualities.TryCreate(oaFn)!.TryConstant(new Use(oaV, 8), oaHead, out _),
                "查询反例：OrderedAccess.Defined 计入重复定义时不成立");

            var entHead = new Block(0x100) { End = 0x110 };
            var entOther = new Block(0x110) { End = 0x120 };
            var entV = new Variable(Storage.Gpr(0), 1);
            entHead.Statements.Add(new Branch(0x108, new Compare(Cond.Eq, new Use(entV, 8), Expr.C(0, 8)), entHead.Start, entOther.Start));
            entOther.Statements.Add(new Return(0x110));
            var entFn = MakeGraph([entHead, entOther], (entHead, entHead), (entHead, entOther));
            check.True(!DominatingEqualities.TryCreate(entFn)!.TryConstant(new Use(entV, 8), entHead, out _),
                "查询反例：事实作用块为函数入口块时不登记");

            var hiEntry = new Block(0x100) { End = 0x110 };
            var hiOther = new Block(0x110) { End = 0x120 };
            var hiHead = new Block(0x120) { End = 0x130 };
            var hiV = new Variable(Storage.Gpr(0), 1);
            hiEntry.Statements.Add(new Branch(0x108, new Compare(Cond.Ne, new Use(hiV, 8), Expr.C(0x100, 32)), hiOther.Start, hiHead.Start));
            hiOther.Statements.Add(new Return(0x110));
            hiHead.Statements.Add(new Return(0x120));
            var hiFn = MakeGraph([hiEntry, hiOther, hiHead], (hiEntry, hiOther), (hiEntry, hiHead));
            check.True(!DominatingEqualities.TryCreate(hiFn)!.TryConstant(new Use(hiV, 8), hiHead, out _),
                "查询反例：比较常量高位超出被比较位段时不登记");
        }
    }

    private static ProgramFacts Facts(ProgramModel model, ImageDocument image, IHelperDirectory? helpers = null, PInvokeCacheSlots? pInvokes = null, UsageSlots? usages = null, Dictionary<ulong, CodeEntry[]>? entries = null)
    {
        var map = new StubCodeMap(image);
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var abi = new ManagedAbi(new StubLayouts(), layout);
        return new ProgramFacts(new BaseFacts
        {
            Model = model, Code = map, Scan = new StubScan(map, new Dictionary<ulong, CodeRef[]>()),
            Machine = new StubMachine(image), Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = entries ?? new Dictionary<ulong, CodeEntry[]>(),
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

    internal static ImageDocument TestImage(string rodata, ulong? writableAddress = null, uint writableType = 8)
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
            sections.Add((Intern(writableType == 8 ? ".bss" : ".data"), writableType, 3, writable, 0, 16));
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

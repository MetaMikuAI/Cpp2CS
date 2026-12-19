using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Judge.Execution;
using Cpp2CS.Model;

namespace Cpp2CS.Judge;

/// <summary>
/// 独立的 Microsoft x64 调用约定（Win64 ABI，Microsoft Learn "x64 Calling Convention"）分类器。
/// 只共享字段布局事实（<see cref="FieldLayouts"/>），不引用也不调用前端的 Win64ManagedAbi；
/// 与前端分类在 <see cref="Execution.StructAbi.Signature"/> 中逐项核对，任何不一致直接报“对照器错误 ABI”。
/// </summary>
internal sealed class Win64Classifier(FieldLayouts layouts) : INativeAbiClassifier
{
    private const int ShadowSpaceBytes = 32;
    private static readonly Storage ReturnInt = Storage.Gpr(0); // RAX
    private static readonly Storage ReturnFloat = Storage.Vec(0); // XMM0
    private static readonly Storage[] IntArgRegs = [Storage.Gpr(1), Storage.Gpr(2), Storage.Gpr(8), Storage.Gpr(9)]; // RCX, RDX, R8, R9
    private static readonly Storage[] FloatArgRegs = [Storage.Vec(0), Storage.Vec(1), Storage.Vec(2), Storage.Vec(3)]; // XMM0..XMM3

    internal sealed class Cursor
    {
        public int Slot;
        public int StackBytes;
    }

    private readonly Dictionary<TypeRef, NativeAbiShape> cache = new();
    private readonly Dictionary<TypeRef, NativeAbiLeaf[]> leafCache = new();

    private static NativeAbiShape Pointer => NativeAbiTypes.Pointer;

    private static bool IsByValueAggregateSize(int size) => size is 1 or 2 or 4 or 8;

    public NativeAbiShape Describe(TypeRef type)
    {
        if (cache.TryGetValue(type, out var old)) return old;
        NativeAbiShape result;
        switch (type)
        {
            case PrimitiveRef { Name: "void" }: result = new(NativeAbiKind.Void, 0, 1); break;
            case ByRefRef or PointerRef or ArrayRef: result = Pointer; break;
            case DefinitionRef d when NativeAbiTypes.Primitive(d) is { } p: result = p; break;
            case DefinitionRef { Definition.IsValueType: false }: result = Pointer; break;
            case DefinitionRef d when FieldLayouts.IsFullyShared(d): throw new NotSupportedException($"共享占位类型 {type}");
            case DefinitionRef { Definition.IsEnum: true } d:
                result = Describe(d.Definition.Fields.Single(f => !f.IsStatic).Type.Substitute(d.Arguments, [])); break;
            case DefinitionRef d:
            {
                var layout = layouts.Of(d) ?? throw new NotSupportedException($"布局未知 {type}");
                // Microsoft x64 没有 HFA；聚合体一律按字节长度（1/2/4/8 字节按整数值，其余按调用方副本指针）分类。
                result = new(NativeAbiKind.Aggregate, layout.ValueSize, layout.MinimumAlignment);
                break;
            }
            default: throw new NotSupportedException($"未知语言映射 {type}");
        }
        if (result.Kind != NativeAbiKind.Void && (result.Size <= 0 || result.Alignment <= 0))
            throw new NotSupportedException($"无效布局 {type}");
        cache[type] = result;
        return result;
    }

    public NativeAbiLeaf[] Leaves(TypeRef type)
    {
        if (leafCache.TryGetValue(type, out var old)) return old;
        return leafCache[type] = NativeAbiTypes.CollectLeaves(type, layouts, Describe);
    }

    public NativeAbiSignature Classify(MethodRef method)
    {
        var state = new Cursor();
        var retShape = Describe(method.Method.ReturnType.Substitute(method.TypeArguments, method.MethodArguments));
        // Microsoft x64：IL2CPP 托管方法生成为 C 自由函数；非 1/2/4/8 字节聚合返回时，隐藏返回缓冲区指针占第 0 槽（RCX），
        // 其余全部实参（含 __this 与 MethodInfo*）整体顺延一位，且被调方须在 RAX 返回同一缓冲区指针。
        NativeAbiLocation? result;
        if (retShape.Kind == NativeAbiKind.Void)
        {
            result = null;
        }
        else if (retShape.Kind == NativeAbiKind.Float)
        {
            result = new(retShape, Indirect: false, [new(ReturnFloat, retShape.FloatWidth, 0)]);
        }
        else if (retShape.Kind == NativeAbiKind.Aggregate && !IsByValueAggregateSize(retShape.Size))
        {
            var slot0 = state.Slot++;
            result = new(retShape, Indirect: true, [new(IntArgRegs[slot0], 64, 0)]);
        }
        else
        {
            result = new(retShape, Indirect: false, [new(ReturnInt, retShape.Size * 8, 0)]);
        }

        NativeAbiLocation? self = method.Method.IsStatic ? null : Allocate(Pointer, state);
        var args = method.Method.Parameters
            .Select(p => Allocate(Describe(p.Type.Substitute(method.TypeArguments, method.MethodArguments)), state))
            .ToArray();
        var info = Allocate(Pointer, state);
        return new(self, args, info, result, state.StackBytes);
    }

    public static NativeAbiLocation Allocate(NativeAbiShape shape, Cursor state)
    {
        if (shape.Kind == NativeAbiKind.Void) throw new NotSupportedException("void 参数");
        var slot = state.Slot++;
        var indirect = shape.Kind == NativeAbiKind.Aggregate && !IsByValueAggregateSize(shape.Size);
        if (slot < 4)
        {
            if (shape.Kind == NativeAbiKind.Float)
                return new(shape, Indirect: false, [new(FloatArgRegs[slot], shape.FloatWidth, 0)]);
            var width = indirect ? 64 : shape.Size * 8;
            return new(shape, indirect, [new(IntArgRegs[slot], width, 0)]);
        }
        var offset = ShadowSpaceBytes + (slot - 4) * 8;
        state.StackBytes = offset + 8;
        return new(shape, indirect, [], offset);
    }

    [Command("win64-abi-unit", "独立 Microsoft x64 规范边界检查", Gate = Gate.Unit)]
    public static int Check()
    {
        var a = new Assertions();
        RuntimeLayout.CheckOffsets(a);
        var state = new Cursor();
        var s0 = Allocate(new(NativeAbiKind.Float, 4, 4, 32), state);
        a.Equal(Storage.Vec(0), s0.Pieces[0].Register, "槽 0 标量 float 走 XMM0");
        var s1 = Allocate(new(NativeAbiKind.Integer, 4, 4), state);
        a.Equal(Storage.Gpr(2), s1.Pieces[0].Register, "按位置共享槽：槽 1 整数走 RDX 而非 RCX");
        var s2 = Allocate(new(NativeAbiKind.Aggregate, 8, 4), state);
        a.True(!s2.Indirect && s2.Pieces[0].Register == Storage.Gpr(8) && s2.Pieces[0].Width == 64, "8 字节聚合按值走整数寄存器 R8");
        var s3 = Allocate(new(NativeAbiKind.Aggregate, 12, 4), state);
        a.True(s3.Indirect && s3.Pieces[0].Register == Storage.Gpr(9) && s3.Pieces[0].Width == 64, "12 字节聚合按引用指针走 R9");
        var s4 = Allocate(new(NativeAbiKind.Aggregate, 16, 8), state);
        a.True(s4.Indirect && s4.StackOffset == 32 && state.StackBytes == 40, "槽 4 落在调用前 SP+0x20 处，副本指针占 8 字节");
        var s5 = Allocate(Pointer, state);
        a.True(!s5.Indirect && s5.StackOffset == 40 && state.StackBytes == 48, "槽 5 落在调用前 SP+0x28");

        var owner = new TypeDef
        {
            Index = 0, Assembly = "mscorlib.dll", Namespace = "System", Name = "Object", Token = 0x02000001,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var spanOwner = new TypeDef
        {
            Index = 1, Assembly = "mscorlib.dll", Namespace = "System", Name = "DateTimeFormat", Token = 0x02000002,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var derived = new TypeDef
        {
            Index = 2, Assembly = "mscorlib.dll", Namespace = "Tests", Name = "Sample", Token = 0x02000003,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var invalidFormat = new MethodDef
        {
            Index = 0, Owner = spanOwner, Name = "InvalidFormatForLocal", Token = 0x06000001,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1,
        };
        var objectCtor = new MethodDef
        {
            Index = 1, Owner = owner, Name = ".ctor", Token = 0x06000002,
            Attributes = MethodAttributes.Public, ImplAttributes = 0, Slot = -1,
        };
        var derivedCtor = new MethodDef
        {
            Index = 2, Owner = derived, Name = ".ctor", Token = 0x06000003,
            Attributes = MethodAttributes.Public, ImplAttributes = 0, Slot = -1,
        };
        var folded = new[] { new MethodRef(invalidFormat, [], []), new MethodRef(objectCtor, [], []) };
        var expectedCtor = new MethodRef(derivedCtor, [], []);
        a.Equal(objectCtor, NativeMachine.SelectFoldedCallee(folded, expectedCtor)?.Method,
            "多候选 ICF 入口匹配同性质实例无参构造函数而非无关静态函数");
        a.Equal(invalidFormat, NativeMachine.SelectFoldedCallee([folded[0]], expectedCtor)?.Method,
            "反例：折叠入口中不存在实例无参构造函数时不得伪造期待被调方");
        a.True(NativeMachine.MatchesPendingRange(0x710000000000, 0x710000000000, 16)
            && NativeMachine.MatchesPendingRange(0x710000000008, 0x710000000000, 16)
            && !NativeMachine.MatchesPendingRange(0x700000000100, 0x710000000000, 16),
            "间接实参指针触发预分配提交，反例：对象头值不误命中预分配区间");
        var sharedMarker = new TypeDef
        {
            Index = 3, Assembly = "mscorlib.dll", Namespace = "Unity.IL2CPP.Metadata", Name = "__Il2CppFullySharedGenericType",
            Token = 0x02000004, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var sharedStruct = new TypeDef
        {
            Index = 4, Assembly = "mscorlib.dll", Namespace = "Unity.IL2CPP.Metadata", Name = "__Il2CppFullySharedGenericStructType",
            Token = 0x02000005, Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        };
        a.True(SharedTypes.IsVariableSized(new DefinitionRef(sharedMarker, []))
            && SharedTypes.IsVariableSized(new DefinitionRef(sharedStruct, [])),
            "完全共享泛型标记属于可变大小类型");
        a.True(!SharedTypes.IsVariableSized(new DefinitionRef(owner, []))
            && !SharedTypes.IsVariableSized(new GenericParameterRef("T", false, 0)),
            "反例：普通引用类型与非共享泛型参数不被误判为可变大小类型");

        CheckFh4AndUnwinder(a);
        return a.Finish("独立 Microsoft x64 边界检查");
    }

    private static void CheckFh4AndUnwinder(Assertions a)
    {
        a.Equal(0u, IndependentFh4.DecodeCompressedUInt32([0x00], out var c1), "FH4 压缩整数 1 字节 0");
        a.Equal(1, c1, "FH4 压缩整数 1 字节消费长度");
        a.Equal(25u, IndependentFh4.DecodeCompressedUInt32([0x32], out _), "FH4 压缩整数 1 字节 25");
        a.Equal(0x1234u, IndependentFh4.DecodeCompressedUInt32([0x0F, 0x34, 0x12, 0x00, 0x00], out var c5), "FH4 压缩整数 5 字节");
        a.Equal(5, c5, "FH4 压缩整数 5 字节消费长度");
        var badCompressed = false;
        try { _ = IndependentFh4.DecodeCompressedUInt32([0x1F, 0, 0, 0, 0], out _); }
        catch (InvalidDataException) { badCompressed = true; }
        a.True(badCompressed, "反例：非法 FH4 5 字节前缀抛出 InvalidDataException");

        var fh4 = new Fh4FuncInfo(
            0x180667C9Cul,
            0x38,
            null,
            null,
            [
                new Fh4UnwindAction(0, -1, 1, 0x180002990ul, 40u),
                new Fh4UnwindAction(1, 0, 0, null, null),
            ],
            [
                new Fh4IpState(0x18015B8FDul, -1, 0x18015B8E0ul),
                new Fh4IpState(0x18015B984ul, 1, 0x18015B8E0ul),
                new Fh4IpState(0x18015B9A3ul, -1, 0x18015B8E0ul),
            ],
            [new Fh4TryBlock(1, 1, 2, [new Fh4Handler(0x17, 8, 0x1807014F0ul, IndependentFh4.WrapperTypeName, 32u, 0x1804EB7F0ul, [0x18015B9B4ul])])],
            [0x18015B8E0ul]);
        a.Equal(-1, fh4.StateFromIp(0x18015B8E5ul, 0x18015B8E0ul), "StateFromIp 首项之前为 -1");
        a.Equal(1, fh4.StateFromIp(0x18015B990ul, 0x18015B8E0ul), "StateFromIp 命中活跃区间状态 1");
        a.Equal(-1, fh4.StateFromIp(0x18015B9AAul, 0x18015B8E0ul), "StateFromIp 越过末尾恢复 -1");
        a.True(Win64Unwinder.IsStateProtected(fh4, 0) && Win64Unwinder.IsStateProtected(fh4, 1) && !Win64Unwinder.IsStateProtected(fh4, -1),
            "cleanup 状态 0 与 try 状态 1 均受异常保护，状态 -1 不受保护");

        var separated = fh4 with
        {
            Header = 0x3A,
            IpStates =
            [
                new Fh4IpState(0x180200010ul, 0, 0x180200000ul),
                new Fh4IpState(0x180300010ul, 1, 0x180300000ul),
            ],
        };
        a.Equal(1, separated.StateFromIp(0x180300020ul, 0x180300000ul), "分离 IP 表按当前段起始地址过滤状态");

        a.True(IndependentFh4.IsGsCookieOffset(0x28u) && !IndependentFh4.IsGsCookieOffset(0u) && !IndependentFh4.IsGsCookieOffset(0x200_000u),
            "仅 GS 检查与零/过大偏移的区分");

        var dummyUnwind = new PeUnwindInfo(0x180600000ul, 1, 3, 6, 0, 0, [], false, 0x18012A180ul, 0x180600020ul, null);
        var rootRf = new PeRuntimeFunction(0x18015B8E0ul, 0x18015B9ECul, 0x18015B8E0ul, dummyUnwind);
        var rootFn = new PeRootFunction(rootRf, [], PeHandlerKind.Fh4, "FH4", fh4);
        var ex = new Win64NativeException(0x720000001000ul, 0x710000001000ul, IndependentFh4.WrapperTypeName);
        var wrapperHandler = fh4.Tries[0].Handlers[0];
        var catchAllHandler = new Fh4Handler(0x10, 0x40, null, null, null, 0x1804EB7F0ul, [0x18015B9B4ul]);
        var foreignHandler = new Fh4Handler(0x13, 0, 0x180701500ul, ".?AUNativeThreadAbortException@@", null, 0x1804EB7F0ul, [0x18015B9B4ul]);
        var badAdjHandler = new Fh4Handler(0x13, 0x10, 0x1807014F0ul, IndependentFh4.WrapperTypeName, null, 0x1804EB7F0ul, [0x18015B9B4ul]);
        a.True(Win64Unwinder.MatchesHandler(wrapperHandler, ex, rootFn) && Win64Unwinder.MatchesHandler(catchAllHandler, ex, rootFn),
            "FH4 匹配包装异常与 catch(...) 处理体");
        a.True(!Win64Unwinder.MatchesHandler(foreignHandler, ex, rootFn), "反例：非托管异常描述符不匹配包装异常");
        var badAdj = false;
        try { _ = Win64Unwinder.MatchesHandler(badAdjHandler, ex, rootFn); }
        catch (Unsupported) { badAdj = true; }
        a.True(badAdj, "反例：未支持的 FH4 handler adjectives 触发 Unsupported");

        var steps = new Queue<Win64Unwinder.UnwindStep>();
        var ctx = new Win64Context();
        Win64Unwinder.EnqueueCleanupSteps(fh4, 1, -1, 0x7200000FF000ul, ctx, steps, rootFn.Root.Start);
        a.Equal(1, steps.Count, "从状态 1 展开到 -1 仅入队非零清理动作 state 0");

        var badChainFh4 = fh4 with { Actions = [new Fh4UnwindAction(0, 0, 1, 0x180002990ul, 40u)] };
        var cycleCaught = false;
        try { Win64Unwinder.EnqueueCleanupSteps(badChainFh4, 0, -1, 0x7200000FF000ul, ctx, new(), rootFn.Root.Start); }
        catch (InvalidDataException) { cycleCaught = true; }
        a.True(cycleCaught, "反例：FH4 展开表前驱未递减抛出 InvalidDataException");

        var badKindFh4 = fh4 with { Actions = [new Fh4UnwindAction(0, -1, 4, 0x180002990ul, null)] };
        var unknownKindCaught = false;
        try { Win64Unwinder.EnqueueCleanupSteps(badKindFh4, 0, -1, 0x7200000FF000ul, ctx, new(), rootFn.Root.Start); }
        catch (Unsupported) { unknownKindCaught = true; }
        a.True(unknownKindCaught, "反例：未知 FH4 清理动作种类触发 Unsupported");

        a.Equal(0x18015B9B4ul, Win64Unwinder.ResolveCatchContinuation(rootFn, wrapperHandler, 0), "catch 返回 0 取接续表第 0 项");
        a.Equal(0x18015B920ul, Win64Unwinder.ResolveCatchContinuation(rootFn, wrapperHandler, 0x18015B920ul), "catch 返回所属函数内直接接续地址");
        var badCont = false;
        try { _ = Win64Unwinder.ResolveCatchContinuation(rootFn, wrapperHandler, 0x180999999ul); }
        catch (InvalidDataException) { badCont = true; }
        a.True(badCont, "反例：catch 返回函数范围外地址抛出 InvalidDataException");
    }
}

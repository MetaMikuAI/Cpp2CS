using System.Buffers.Binary;
using System.Text;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>无符号 IR 语义 helper 识别的白盒正反例。</summary>
internal static class SemanticHelperProviderChecks
{
    private sealed class StubCodeMap(ImageDocument image, params CodeFunction[] list) : ICodeMap
    {
        private readonly Dictionary<ulong, CodeFunction> byStart = list.ToDictionary(f => f.Start);
        private readonly Dictionary<ulong, int> indices = list.Select((f, i) => (f.Start, i)).ToDictionary(p => p.Start, p => p.i);

        public ImageDocument Image => image;
        public IReadOnlyList<CodeFunction> Functions => list;
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => list.FirstOrDefault(f => f.Contains(address)) is { } fn ? indices[fn.Start] : -1;
        public CodeFunction? At(ulong address) => list.FirstOrDefault(f => f.Contains(address));
        public bool IsEntry(ulong address) => byStart.ContainsKey(address);
        public int EntryIndex(ulong address) => indices.GetValueOrDefault(address, -1);
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => At(address)?.Region ?? CodeRegion.Other;
    }

    private sealed class EmptyScan(ICodeMap map) : ICodeScan
    {
        public ICodeMap Map => map;
        public IReadOnlyList<CodeRef> All => [];
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => [];
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);
    }

    private sealed class StubX64Machine : IMachine
    {
        private readonly Dictionary<ulong, Stmt[]> program;
        public StubX64Machine(ImageDocument image, Dictionary<ulong, Stmt[]> program)
        {
            Image = image;
            this.program = program;
            Convention = X64Machine.CreateSysVConvention();
            Exceptions = new StandardExceptionContract(new ExceptionEntryAbi(Convention.IntegerResults[0], Convention.IntegerArguments[2]));
        }

        public Architecture Architecture => Architecture.X64;
        public ImageDocument Image { get; }
        public CallingConvention Convention { get; }
        public IExceptionContract Exceptions { get; }
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;

        public int Lift(ulong address, List<Stmt> output)
        {
            if (!program.TryGetValue(address, out var stmts)) return 0;
            output.AddRange(stmts);
            return 4;
        }
    }

    public static void Run(Assertions check)
    {
        InitMetadataAndFenceCases(check);
        WriteBarrierContractCases(check);
        ThinWrapperHeapRejectionCase(check);
        NullCheckAndExceptionClosureCases(check);
        LeafAndAtomicReferenceCases(check);
        MemoryFillThunkCases(check);
        ThreadStaticAndInitMethodRgctxCases(check);
    }

    private static void InitMetadataAndFenceCases(Assertions check)
    {
        var conv = X64Machine.CreateSysVConvention();
        var arg0 = conv.IntegerArguments[0];
        var ret = conv.IntegerResults[0];
        var image = BuildElfImage([]);

        // 0x2000: 含 LShr(..., 29) 与写 *arg0 的元数据槽解码实现（直接返回指针）。
        // 0x2010: void 包装：direct 调用 0x2020 (-> tail 0x2000)，随后 Fence(FullMemory) 与 Return。
        // 0x2030: 含同样解码逻辑但调用点前无解码槽引用（slotCalls == 0），反例不应识别为 InitMetadata。
        var saved = conv.PreservedIntegers[0];
        var program = new Dictionary<ulong, Stmt[]>
        {
            [0x2000] =
            [
                new Assign(0x2000, Storage.Temp(0), new Load(new Read(arg0, 64), 64)),
                new Assign(0x2004, Storage.Temp(1), new Binary(BinOp.LShr, new Read(Storage.Temp(0), 64), Expr.C(29, 64), 64)),
                new Store(0x2008, new Read(arg0, 64), new Read(Storage.Temp(1), 64)),
                new Assign(0x200c, ret, new Read(Storage.Temp(1), 64)),
                new Return(0x200e),
            ],
            [0x2010] =
            [
                new Call(0x2010, CallKind.Direct, Expr.C(0x2020, 64)),
                new Fence(0x2014, FenceKind.FullMemory, "mfence"),
                new Return(0x2018),
            ],
            [0x2020] =
            [
                new Call(0x2020, CallKind.Tail, Expr.C(0x2000, 64)),
            ],
            [0x2030] =
            [
                new Assign(0x2030, Storage.Temp(0), new Load(new Read(arg0, 64), 64)),
                new Assign(0x2034, Storage.Temp(1), new Binary(BinOp.LShr, new Read(Storage.Temp(0), 64), Expr.C(29, 64), 64)),
                new Store(0x2038, new Read(arg0, 64), new Read(Storage.Temp(1), 64)),
                new Assign(0x203c, ret, new Read(Storage.Temp(1), 64)),
                new Return(0x203e),
            ],
        };

        var map = new StubCodeMap(image,
            Fn(0x2000, 0x2010), Fn(0x2010, 0x201c), Fn(0x2020, 0x2024), Fn(0x2030, 0x2040));
        var provider = SemanticHelperProvider.Identify(
            new StubX64Machine(image, program),
            map,
            new EmptyScan(map),
            new Dictionary<ulong, int> { [0x2000] = 10, [0x2010] = 20, [0x2030] = 5 },
            new Dictionary<ulong, int> { [0x2000] = 10, [0x2010] = 20 },
            RuntimeLayoutTable.Get(TargetAbi.Itanium));

        var directInit = provider.At(0x2000);
        check.True(directInit is { Kind: HelperKind.InitMetadata, ReturnsInitializedMetadata: true },
            "直接返回解码结果的 InitMetadata 标记 ReturnsInitializedMetadata = true");

        var voidInit = provider.At(0x2010);
        check.True(voidInit is { Kind: HelperKind.InitMetadata, ReturnsInitializedMetadata: false },
            "先调两跳实现、再执行 FullMemory 屏障并返回的包装标记 ReturnsInitializedMetadata = false");

        var noSlot = provider.At(0x2030);
        check.True(noSlot is { Kind: HelperKind.Unknown },
            "反例：调用点前无元数据槽引用的令牌解码函数不识别为 InitMetadata");
    }

    private static void WriteBarrierContractCases(Assertions check)
    {
        var conv = X64Machine.CreateSysVConvention();
        var arg0 = conv.IntegerArguments[0];
        var arg1 = conv.IntegerArguments[1];
        var arg2 = conv.IntegerArguments[2];
        var image = BuildElfImage([("il2cpp_gc_wbarrier_set_field", 0x2100)]);

        // 0x2100 -> 0x2110 ([arg0]=arg1; tail 0x2120 卡表终端)
        // 0x2130: Il2CppCodeGenWriteBarrier (arg0 -> 0x2120)
        // 0x2140: Il2CppCodeGenWriteBarrierForClass (arg1 -> 0x2120)
        // 0x2150: il2cpp_codegen_wbarrier_set_field wrapper (arg1, arg2 -> 0x2110)
        var saved = conv.PreservedIntegers[0];
        var program = new Dictionary<ulong, Stmt[]>
        {
            [0x2100] = [new Call(0x2100, CallKind.Tail, Expr.C(0x2110, 64))],
            [0x2110] =
            [
                new Store(0x2110, new Read(arg0, 64), new Read(arg1, 64)),
                new Call(0x2114, CallKind.Tail, Expr.C(0x2120, 64)),
            ],
            [0x2120] = [new Return(0x2120)],
            [0x2130] = [new Call(0x2130, CallKind.Tail, Expr.C(0x2120, 64))],
            [0x2140] =
            [
                new Assign(0x2140, arg0, new Read(arg1, 64)),
                new Call(0x2144, CallKind.Tail, Expr.C(0x2120, 64)),
            ],
            [0x2150] =
            [
                new Assign(0x2150, arg0, new Read(arg1, 64)),
                new Assign(0x2154, arg1, new Read(arg2, 64)),
                new Call(0x2158, CallKind.Tail, Expr.C(0x2110, 64)),
            ],
        };

        var map = new StubCodeMap(image,
            Fn(0x2100, 0x2104), Fn(0x2110, 0x2118), Fn(0x2120, 0x2124),
            Fn(0x2130, 0x2134), Fn(0x2140, 0x2148), Fn(0x2150, 0x215c));
        var provider = SemanticHelperProvider.Identify(
            new StubX64Machine(image, program),
            map,
            new EmptyScan(map),
            new Dictionary<ulong, int> { [0x2130] = 5, [0x2140] = 5, [0x2150] = 5 },
            new Dictionary<ulong, int>(),
            RuntimeLayoutTable.Get(TargetAbi.Itanium));

        check.True(provider.At(0x2130) is { Kind: HelperKind.WriteBarrier, Barrier: { Destination: 0, StoredValue: null } },
            "纯通知写屏障精确还原 WriteBarrierContract(0, null)");
        check.True(provider.At(0x2140) is { Kind: HelperKind.WriteBarrier, Barrier: { Destination: 1, StoredValue: null } },
            "ForClass 写屏障转发 arg1 到卡表终端时契约 Destination = 1（而非 0）");
        check.True(provider.At(0x2150) is { Kind: HelperKind.WriteBarrier, Barrier: { Destination: 1, StoredValue: 2 } },
            "wbarrier_set_field (arg1, arg2) 写屏障精确还原 WriteBarrierContract(1, 2)");
    }

    private static void ThinWrapperHeapRejectionCase(Assertions check)
    {
        var conv = X64Machine.CreateSysVConvention();
        var arg0 = conv.IntegerArguments[0];
        var arg1 = conv.IntegerArguments[1];
        var ret = conv.IntegerResults[0];
        var image = BuildElfImage([("il2cpp_value_box", 0x2200)]);

        // 0x2210: 类似 Array::GetValueImpl，读取 [arg0] 并计算新参数后尾调 il2cpp_value_box，
        // 必须被瘦包装链拒绝，不能误标为 Box。
        var saved = conv.PreservedIntegers[0];
        var program = new Dictionary<ulong, Stmt[]>
        {
            [0x2200] = [new Return(0x2200)],
            [0x2210] =
            [
                new Assign(0x2210, Storage.Temp(0), new Load(new Read(arg0, 64), 64)),
                new Branch(0x2210, new Compare(Cond.Eq, new Read(Storage.Temp(0), 64), Expr.C(0, 64)), 0x2220, 0x2214),
            ],
            [0x2214] =
            [
                new Assign(0x2214, arg0, new Load(new Binary(BinOp.Add, new Read(Storage.Temp(0), 64), Expr.C(0x40, 64), 64), 64)),
                new Assign(0x2215, arg1, new Binary(BinOp.Add, new Read(arg0, 64), Expr.C(0x20, 64), 64)),
                new Call(0x2216, CallKind.Tail, Expr.C(0x2200, 64)),
            ],
            [0x2220] = [new Assign(0x2220, ret, Expr.C(0, 64)), new Return(0x2222)],
            // 0x2230 原样转发；0x2240 把首个实参换成固定的类再转过去。
            [0x2230] = [new Call(0x2230, CallKind.Tail, Expr.C(0x2200, 64))],
            [0x2240] = [new Assign(0x2240, arg0, Expr.C(0x5000, 64)), new Call(0x2244, CallKind.Tail, Expr.C(0x2200, 64))],
        };

        var map = new StubCodeMap(image, Fn(0x2200, 0x2204), Fn(0x2210, 0x2224), Fn(0x2230, 0x2234), Fn(0x2240, 0x2248));
        var provider = SemanticHelperProvider.Identify(
            new StubX64Machine(image, program),
            map,
            new EmptyScan(map),
            new Dictionary<ulong, int> { [0x2200] = 5, [0x2210] = 5, [0x2230] = 5, [0x2240] = 5 },
            new Dictionary<ulong, int>(),
            RuntimeLayoutTable.Get(TargetAbi.Itanium));

        check.True(provider.At(0x2200) is { Kind: HelperKind.Box }, "直接导出 il2cpp_value_box 识别为 Box");
        check.True(provider.At(0x2210) is { Kind: HelperKind.Unknown },
            "反例：读取输入字段并重算实参后调用 il2cpp_value_box 的内部调用不被瘦包装误判为 Box");
        check.True(provider.At(0x2230) is { Kind: HelperKind.Box }, "原样转发实参的跳板等于它转到的导出函数");
        check.True(provider.At(0x2240) is { Kind: HelperKind.Unknown }, "反例：转过去之前换掉了实参，做的是另一件事");
    }

    private static void NullCheckAndExceptionClosureCases(Assertions check)
    {
        var conv = X64Machine.CreateSysVConvention();
        var arg0 = conv.IntegerArguments[0];
        var arg1 = conv.IntegerArguments[1];
        var sp = conv.StackPointer;
        var ret = conv.IntegerResults[0];
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);

        var image = BuildElfImageWithImports(
            [("il2cpp_raise_exception", 0x2300, false)],
            ("System", 0x1000),
            ("NullReferenceException", 0x1020),
            ("OverflowException", 0x1040),
            ("TypeLoadException", 0x1060),
            ("InvalidCastException", 0x1080),
            ("__cxa_throw", 0x23f0, IsImport: true));

        // 0x2300: il2cpp_raise_exception -> 0x2304 raiseImpl (调用 __cxa_throw，不返回)
        // 0x2310: Throw(System.NullReferenceException)
        // 0x2320: NullCheck（在零分支包含帧槽保存 Store 后调用 0x2310）
        // 0x2330: GetException(System.OverflowException)（单块会返回包装调 0x2338）
        // 0x2340: InitRgctxFromCodegenSlow 反例（调用 0x2348 同时读取 MethodRgctxData 与 MethodGenericMethod，且深层含 TypeLoadException）
        // 0x2350: 深层 2 跳泄漏反例（如 Enum::get_value，自身 2 块且第 2 跳才含 TypeLoadException，不应判为 GetException）
        // 0x2360: 非空抛 InvalidCastException 的 NullCheck 反例
        var saved = conv.PreservedIntegers[0];
        var program = new Dictionary<ulong, Stmt[]>
        {
            [0x23f0] = [],
            [0x2300] = [new Call(0x2300, CallKind.Tail, Expr.C(0x2304, 64))],
            [0x2304] = [new Call(0x2304, CallKind.Direct, Expr.C(0x23f0, 64))],
            [0x2310] =
            [
                new Assign(0x2310, arg0, Expr.C(0x1000, 64)),
                new Assign(0x2312, arg1, Expr.C(0x1020, 64)),
                new Call(0x2314, CallKind.Direct, Expr.C(0x2338, 64)),
                new Assign(0x2316, arg0, new Read(ret, 64)),
                new Call(0x2318, CallKind.Direct, Expr.C(0x2304, 64)),
            ],
            [0x2320] =
            [
                new Branch(0x2320, new Compare(Cond.Eq, new Read(arg0, 64), Expr.C(0, 64)), 0x2328, 0x2324),
            ],
            [0x2324] = [new Return(0x2324)],
            [0x2328] =
            [
                new Assign(0x2328, Storage.Temp(0), new Binary(BinOp.Sub, new Read(sp, 64), Expr.C(8, 64), 64)),
                new Assign(0x2329, sp, new Read(Storage.Temp(0), 64)),
                new Store(0x232a, new Read(Storage.Temp(0), 64), new Read(arg0, 64)),
                new Call(0x232b, CallKind.Direct, Expr.C(0x2310, 64)),
            ],
            [0x2330] =
            [
                new Assign(0x2330, arg0, Expr.C(0x1000, 64)),
                new Assign(0x2332, arg1, Expr.C(0x1040, 64)),
                new Call(0x2334, CallKind.Tail, Expr.C(0x2338, 64)),
            ],
            [0x2338] = [new Assign(0x2338, ret, Expr.C(0x1234, 64)), new Return(0x233a)],
            [0x2340] =
            [
                new Call(0x2340, CallKind.Direct, Expr.C(0x2348, 64)),
                new Return(0x2344),
            ],
            [0x2348] =
            [
                new Assign(0x2348, Storage.Temp(0), new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.MethodRgctxData, 64), 64), 64)),
                new Assign(0x234a, Storage.Temp(1), new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.MethodGenericMethod, 64), 64), 64)),
                new Assign(0x234b, arg1, new Binary(BinOp.Add, new Read(Storage.Temp(0), 64), new Read(Storage.Temp(1), 64), 64)),
                new Call(0x234c, CallKind.Direct, Expr.C(0x2358, 64)),
                new Return(0x234e),
            ],
            [0x2350] =
            [
                new Call(0x2350, CallKind.Direct, Expr.C(0x2354, 64)),
                new Return(0x2352),
            ],
            [0x2354] =
            [
                new Call(0x2354, CallKind.Direct, Expr.C(0x2358, 64)),
                new Return(0x2356),
            ],
            [0x2358] =
            [
                new Assign(0x2358, arg0, Expr.C(0x1000, 64)),
                new Assign(0x235a, arg1, Expr.C(0x1060, 64)),
                new Call(0x235c, CallKind.Tail, Expr.C(0x2338, 64)),
            ],
            [0x2360] =
            [
                new Branch(0x2360, new Compare(Cond.Eq, new Read(arg0, 64), Expr.C(0, 64)), 0x2368, 0x2364),
            ],
            [0x2364] = [new Return(0x2364)],
            [0x2368] = [new Call(0x2368, CallKind.Direct, Expr.C(0x2370, 64))],
            [0x2370] =
            [
                new Assign(0x2370, arg0, Expr.C(0x1000, 64)),
                new Assign(0x2372, arg1, Expr.C(0x1080, 64)),
                new Call(0x2374, CallKind.Direct, Expr.C(0x2304, 64)),
            ],
        };

        var map = new StubCodeMap(image,
            new CodeFunction(0x23f0, 0x23f4, CodeRegion.Plt, BoundaryEvidence.EhFrame) { Import = "__cxa_throw" },
            Fn(0x2300, 0x2304), Fn(0x2304, 0x2308), Fn(0x2310, 0x231c), Fn(0x2320, 0x2330),
            Fn(0x2330, 0x2334), Fn(0x2338, 0x233c), Fn(0x2340, 0x2344), Fn(0x2348, 0x234c),
            Fn(0x2350, 0x2354), Fn(0x2354, 0x2358), Fn(0x2358, 0x235c),
            Fn(0x2360, 0x2370), Fn(0x2370, 0x2374));
        var provider = SemanticHelperProvider.Identify(
            new StubX64Machine(image, program),
            map,
            new EmptyScan(map),
            new Dictionary<ulong, int> { [0x2310] = 5, [0x2320] = 5, [0x2330] = 5, [0x2340] = 5, [0x2350] = 5, [0x2360] = 5 },
            new Dictionary<ulong, int>(),
            layout);

        check.True(provider.At(0x2310) is { Kind: HelperKind.Throw, Detail: "System.NullReferenceException" },
            "不返回且到达 il2cpp_raise_exception 的包装识别为 Throw(System.NullReferenceException)");
        check.True(provider.At(0x2320) is { Kind: HelperKind.NullCheck },
            $"零分支含栈帧溢出写后调用 Throw(NRE) 的 3 块检查函数识别为 NullCheck（实际：{provider.At(0x2320)}）");
        check.True(provider.At(0x2330) is { Kind: HelperKind.GetException, Detail: "System.OverflowException" },
            "会返回且 1 跳内构造 OverflowException 而不调用抛出终端识别为 GetException(System.OverflowException)");
        check.True(provider.At(0x2340) is { Kind: HelperKind.Unknown },
            "反例：触及 MethodRgctxData 与 MethodGenericMethod 的 RGCTX 慢路径不误标为 GetException");
        check.True(provider.At(0x2350) is { Kind: HelperKind.Unknown },
            "反例：仅在 2 跳深层才出现异常字符串的函数不误标为 GetException");
        check.True(provider.At(0x2360) is { Kind: HelperKind.Unknown },
            $"反例：零分支调用 InvalidCastException 而非 NullReferenceException 不识别为 NullCheck（实际：{provider.At(0x2360)}）");
    }

    private static void ThreadStaticAndInitMethodRgctxCases(Assertions check)
    {
        var conv = X64Machine.CreateSysVConvention();
        var arg0 = conv.IntegerArguments[0];
        var ret = conv.IntegerResults[0];
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var image = BuildElfImageWithImports(
            [],
            ("pthread_getspecific", 0x31f0, IsImport: true), ("GetLastError", 0x31e0, IsImport: true));

        // ThreadStaticData 正例：0x3000 读 [arg0 + ClassThreadStaticFieldsOffset] 后尾调 0x3010（pthread_getspecific + 高低 16 位两级加载）
        // ThreadStaticData 反例1：0x3020 尾调写非栈内存的 0x3030
        // ThreadStaticData 反例2：0x3040 读错偏移（ClassThreadStaticFieldsOffset - 4）
        // ThreadStaticData 正例：0x3050 尾调只有一级表、按整个编号取的 0x3060（2021.3 及以前）
        // ThreadStaticData 反例3：0x30b0 尾调的 0x30c0 取的不是自己那个编号
        // ThreadStaticData 反例4：0x3070 尾调修改第一个实参的跳板 0x3080 -> 0x3010
        // InitMethodRgctx 正例：0x3100 调 0x3110 并返回 arg0；0x3110 判 [arg0 + MethodRgctxData] == 0 且读 [arg0 + MethodGenericMethod]
        // InitMethodRgctx 正例2（多块包装）：0x3170 含 5 个块仍调用 0x3110 并返回 arg0
        // InitMethodRgctx 反例1：0x3120 调未读 MethodGenericMethod 的 0x3130
        // InitMethodRgctx 反例2：0x3140 不返回 arg0
        // InitMethodRgctx 反例3：0x3150 调读 ClassInitializationExceptionGCHandle 的 0x3160
        var saved = conv.PreservedIntegers[0];
        var program = new Dictionary<ulong, Stmt[]>
        {
            [0x31f0] = [],
            [0x3000] =
            [
                new Assign(0x3000, arg0, new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.ClassThreadStaticFieldsOffset, 64), 64), 32)),
                new Call(0x3004, CallKind.Tail, Expr.C(0x3010, 64)),
            ],
            [0x3010] =
            [
                new Assign(0x3010, Storage.Temp(0), new Binary(BinOp.LShr, new Read(arg0, 32), Expr.C(16, 32), 32)),
                new Assign(0x3012, Storage.Temp(1), new Binary(BinOp.And, new Read(arg0, 32), Expr.C(0xFFFF, 32), 32)),
                new Assign(0x3014, arg0, Expr.C(0, 64)),
                new Call(0x3016, CallKind.Direct, Expr.C(0x31f0, 64)),
                new Assign(0x3018, Storage.Temp(2), new Load(new Binary(BinOp.Add, new Read(ret, 64), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Read(Storage.Temp(0), 32), 64), Expr.C(3, 64), 64), 64), 64)),
                new Assign(0x301a, ret, new Load(new Binary(BinOp.Add, new Read(Storage.Temp(2), 64), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Read(Storage.Temp(1), 32), 64), Expr.C(3, 64), 64), 64), 64)),
                new Return(0x301c),
            ],
            [0x3020] =
            [
                new Assign(0x3020, arg0, new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.ClassThreadStaticFieldsOffset, 64), 64), 32)),
                new Call(0x3024, CallKind.Tail, Expr.C(0x3030, 64)),
            ],
            [0x3030] =
            [
                new Assign(0x3030, Storage.Temp(0), new Binary(BinOp.LShr, new Read(arg0, 32), Expr.C(16, 32), 32)),
                new Assign(0x3032, Storage.Temp(1), new Binary(BinOp.And, new Read(arg0, 32), Expr.C(0xFFFF, 32), 32)),
                new Call(0x3034, CallKind.Direct, Expr.C(0x31f0, 64)),
                new Assign(0x3036, Storage.Temp(2), new Load(new Binary(BinOp.Add, new Read(ret, 64), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Read(Storage.Temp(0), 32), 64), Expr.C(3, 64), 64), 64), 64)),
                new Store(0x3038, new Read(Storage.Temp(2), 64), Expr.C(0, 64)),
                new Assign(0x303a, ret, new Load(new Binary(BinOp.Add, new Read(Storage.Temp(2), 64), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Read(Storage.Temp(1), 32), 64), Expr.C(3, 64), 64), 64), 64)),
                new Return(0x303c),
            ],
            [0x3040] =
            [
                new Assign(0x3040, arg0, new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)(layout.ClassThreadStaticFieldsOffset - 4), 64), 64), 32)),
                new Call(0x3044, CallKind.Tail, Expr.C(0x3010, 64)),
            ],
            [0x3050] =
            [
                new Assign(0x3050, arg0, new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.ClassThreadStaticFieldsOffset, 64), 64), 32)),
                new Call(0x3054, CallKind.Tail, Expr.C(0x3060, 64)),
            ],
            [0x3060] =
            [
                new Assign(0x3060, Storage.Temp(0), new Ir.Convert(ConvKind.SignExtend, new Read(arg0, 32), 64)),
                new Call(0x3064, CallKind.Direct, Expr.C(0x31f0, 64)),
                new Assign(0x3068, Storage.Temp(1), new Load(new Binary(BinOp.Add, new Read(ret, 64), Expr.C(0x10, 64), 64), 64)),
                new Assign(0x306a, ret, new Load(new Binary(BinOp.Add, new Read(Storage.Temp(1), 64), new Binary(BinOp.Shl, new Read(Storage.Temp(0), 64), Expr.C(3, 64), 64), 64), 64)),
                new Return(0x306c),
            ],
            [0x31e0] = [],
            [0x30d0] =
            [
                new Assign(0x30d0, arg0, new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.ClassThreadStaticFieldsOffset, 64), 64), 32)),
                new Call(0x30d4, CallKind.Tail, Expr.C(0x30e0, 64)),
            ],
            [0x30e0] =
            [
                new Assign(0x30e0, Storage.Temp(0), new Ir.Convert(ConvKind.SignExtend, new Read(arg0, 32), 64)),
                new Call(0x30e4, CallKind.Direct, Expr.C(0x31f0, 64)),
                new Call(0x30e6, CallKind.Direct, Expr.C(0x31e0, 64)),
                new Assign(0x30e8, Storage.Temp(1), new Load(new Binary(BinOp.Add, new Read(ret, 64), Expr.C(0x10, 64), 64), 64)),
                new Assign(0x30ea, ret, new Load(new Binary(BinOp.Add, new Read(Storage.Temp(1), 64), new Binary(BinOp.Shl, new Read(Storage.Temp(0), 64), Expr.C(3, 64), 64), 64), 64)),
                new Return(0x30ec),
            ],
            [0x30b0] =
            [
                new Assign(0x30b0, arg0, new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.ClassThreadStaticFieldsOffset, 64), 64), 32)),
                new Call(0x30b4, CallKind.Tail, Expr.C(0x30c0, 64)),
            ],
            [0x30c0] =
            [
                new Assign(0x30c0, Storage.Temp(0), new Ir.Convert(ConvKind.SignExtend, new Binary(BinOp.Add, new Read(arg0, 32), Expr.C(1, 32), 32), 64)),
                new Call(0x30c4, CallKind.Direct, Expr.C(0x31f0, 64)),
                new Assign(0x30c8, Storage.Temp(1), new Load(new Binary(BinOp.Add, new Read(ret, 64), Expr.C(0x10, 64), 64), 64)),
                new Assign(0x30ca, ret, new Load(new Binary(BinOp.Add, new Read(Storage.Temp(1), 64), new Binary(BinOp.Shl, new Read(Storage.Temp(0), 64), Expr.C(3, 64), 64), 64), 64)),
                new Return(0x30cc),
            ],
            [0x3070] =
            [
                new Assign(0x3070, arg0, new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.ClassThreadStaticFieldsOffset, 64), 64), 32)),
                new Call(0x3074, CallKind.Tail, Expr.C(0x3080, 64)),
            ],
            [0x3080] =
            [
                new Assign(0x3080, arg0, new Binary(BinOp.Add, new Read(arg0, 32), Expr.C(4, 32), 32)),
                new Call(0x3084, CallKind.Tail, Expr.C(0x3010, 64)),
            ],
            [0x3090] =
            [
                new Assign(0x3090, arg0, new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.ClassThreadStaticFieldsOffset, 64), 64), 32)),
                new Jump(0x3094, 0x3098),
            ],
            [0x3098] =
            [
                new Call(0x3098, CallKind.Tail, Expr.C(0x3010, 64)),
            ],
            [0x3100] =
            [
                new Assign(0x3100, saved, new Read(arg0, 64)),
                new Call(0x3102, CallKind.Direct, Expr.C(0x3110, 64)),
                new Assign(0x3106, ret, new Read(saved, 64)),
                new Return(0x3108),
            ],
            [0x3110] =
            [
                new Assign(0x3110, Storage.Temp(0), new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.MethodRgctxData, 64), 64), 64)),
                new Branch(0x3110, new Compare(Cond.Ne, new Read(Storage.Temp(0), 64), Expr.C(0, 64)), 0x311c, 0x3114),
            ],
            [0x3114] =
            [
                new Assign(0x3114, Storage.Temp(1), new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.MethodGenericMethod, 64), 64), 64)),
                new Assign(0x3116, ret, new Read(Storage.Temp(1), 64)),
                new Return(0x3118),
            ],
            [0x311c] = [new Return(0x311c)],
            [0x3120] =
            [
                new Assign(0x3120, saved, new Read(arg0, 64)),
                new Call(0x3122, CallKind.Direct, Expr.C(0x3130, 64)),
                new Assign(0x3126, ret, new Read(saved, 64)),
                new Return(0x3128),
            ],
            [0x3130] =
            [
                new Assign(0x3130, Storage.Temp(0), new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.MethodRgctxData, 64), 64), 64)),
                new Branch(0x3130, new Compare(Cond.Ne, new Read(Storage.Temp(0), 64), Expr.C(0, 64)), 0x313c, 0x3134),
            ],
            [0x3134] = [new Return(0x3134)],
            [0x313c] = [new Return(0x313c)],
            [0x3140] =
            [
                new Call(0x3140, CallKind.Direct, Expr.C(0x3110, 64)),
                new Assign(0x3144, ret, Expr.C(0, 64)),
                new Return(0x3148),
            ],
            [0x3150] =
            [
                new Assign(0x3150, saved, new Read(arg0, 64)),
                new Call(0x3152, CallKind.Direct, Expr.C(0x3160, 64)),
                new Assign(0x3156, ret, new Read(saved, 64)),
                new Return(0x3158),
            ],
            [0x3160] =
            [
                new Assign(0x3160, Storage.Temp(0), new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.MethodRgctxData, 64), 64), 64)),
                new Assign(0x3162, Storage.Temp(1), new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.MethodGenericMethod, 64), 64), 64)),
                new Assign(0x3164, Storage.Temp(2), new Load(new Binary(BinOp.Add, new Read(arg0, 64), Expr.C((ulong)layout.ClassInitializationExceptionGCHandle, 64), 64), 64)),
                new Branch(0x3160, new Compare(Cond.Ne, new Read(Storage.Temp(0), 64), Expr.C(0, 64)), 0x316c, 0x3164),
            ],
            [0x3164] = [new Assign(0x3164, ret, new Read(Storage.Temp(2), 64)), new Return(0x3166)],
            [0x316c] = [new Assign(0x316c, ret, new Read(Storage.Temp(1), 64)), new Return(0x316e)],
            [0x3170] =
            [
                new Assign(0x3170, saved, new Read(arg0, 64)),
                new Branch(0x3170, new Compare(Cond.Eq, new Read(arg0, 64), Expr.C(0, 64)), 0x3174, 0x3178),
            ],
            [0x3174] = [new Jump(0x3174, 0x317c)],
            [0x3178] = [new Jump(0x3178, 0x317c)],
            [0x317c] =
            [
                new Call(0x317c, CallKind.Direct, Expr.C(0x3110, 64)),
                new Jump(0x3180, 0x3184),
            ],
            [0x3184] =
            [
                new Assign(0x3184, ret, new Read(saved, 64)),
                new Return(0x3186),
            ],
        };

        var map = new StubCodeMap(image,
            new CodeFunction(0x31f0, 0x31f4, CodeRegion.Plt, BoundaryEvidence.EhFrame) { Import = "pthread_getspecific" },
            new CodeFunction(0x31e0, 0x31e4, CodeRegion.Plt, BoundaryEvidence.EhFrame) { Import = "GetLastError" }, Fn(0x30d0, 0x30d8), Fn(0x30e0, 0x30f0),
            Fn(0x3000, 0x3008), Fn(0x3010, 0x3020), Fn(0x3020, 0x3028), Fn(0x3030, 0x3040),
            Fn(0x3040, 0x3048), Fn(0x3050, 0x3058), Fn(0x3060, 0x3070), Fn(0x30b0, 0x30b8), Fn(0x30c0, 0x30d0),
            Fn(0x3070, 0x3078), Fn(0x3080, 0x3088), Fn(0x3090, 0x30a0),
            new CodeFunction(0x3100, 0x310c, CodeRegion.Runtime, BoundaryEvidence.EhFrame),
            Fn(0x3110, 0x3120),
            new CodeFunction(0x3120, 0x312c, CodeRegion.Runtime, BoundaryEvidence.EhFrame),
            Fn(0x3130, 0x3140),
            new CodeFunction(0x3140, 0x314c, CodeRegion.Runtime, BoundaryEvidence.EhFrame),
            new CodeFunction(0x3150, 0x315c, CodeRegion.Runtime, BoundaryEvidence.EhFrame),
            Fn(0x3160, 0x3170),
            new CodeFunction(0x3170, 0x318c, CodeRegion.Runtime, BoundaryEvidence.EhFrame));

        var provider = SemanticHelperProvider.Identify(
            new StubX64Machine(image, program),
            map,
            new EmptyScan(map),
            new Dictionary<ulong, int>
            {
                [0x3000] = 5, [0x3020] = 1, [0x3040] = 1, [0x3050] = 1, [0x30b0] = 1, [0x30d0] = 1, [0x3070] = 1, [0x3090] = 1,
                [0x3100] = 5, [0x3120] = 1, [0x3140] = 1, [0x3150] = 1, [0x3170] = 1,
            },
            new Dictionary<ulong, int>(),
            layout);

        check.True(provider.At(0x3000) is { Kind: HelperKind.ThreadStaticData },
            "正例：读 ClassThreadStaticFieldsOffset 并按高低 16 位查询 pthread_getspecific 识别为 ThreadStaticData");
        check.True(provider.At(0x3020) is { Kind: HelperKind.Unknown },
            "反例：查询函数写非栈内存时不识别为 ThreadStaticData");
        check.True(provider.At(0x3040) is { Kind: HelperKind.Unknown },
            "反例：读取错偏移时不识别为 ThreadStaticData");
        check.True(provider.At(0x3050) is { Kind: HelperKind.ThreadStaticData },
            "正例：线程对象里只有一级表、按整个编号取的较早写法");
        check.True(provider.At(0x30b0) is { Kind: HelperKind.Unknown },
            "反例：取的不是类里记的那个编号时不识别为 ThreadStaticData");
        check.True(provider.At(0x30d0) is { Kind: HelperKind.Unknown },
            "反例：表不是从线程局部存储的值取来的");
        check.True(provider.At(0x3070) is { Kind: HelperKind.Unknown },
            "反例：中间尾跳板修改第一个实参时不识别为 ThreadStaticData");
        check.True(provider.At(0x3090) is { Kind: HelperKind.ThreadStaticData },
            "正例：多块包装函数仍识别为 ThreadStaticData");
        check.True(provider.At(0x3100) is { Kind: HelperKind.InitMethodRgctx },
            "正例：调用校验 MethodRgctxData 且读取 MethodGenericMethod 的初始化函数并返回 arg0 识别为 InitMethodRgctx");
        check.True(provider.At(0x3120) is { Kind: HelperKind.Unknown },
            "反例：被调函数未读取 MethodGenericMethod 时不识别为 InitMethodRgctx");
        check.True(provider.At(0x3140) is { Kind: HelperKind.Unknown },
            "反例：外层包装未返回 arg0 时不识别为 InitMethodRgctx");
        check.True(provider.At(0x3150) is { Kind: HelperKind.Unknown },
            "反例：被调函数读取 ClassInitializationExceptionGCHandle 时不识别为 InitMethodRgctx");
        check.True(provider.At(0x3170) is { Kind: HelperKind.InitMethodRgctx },
            "正例：超过 4 个块的包装函数仍识别为 InitMethodRgctx");
    }

    private static void LeafAndAtomicReferenceCases(Assertions check)
    {
        var conv = X64Machine.CreateSysVConvention();
        var arg0 = conv.IntegerArguments[0];
        var arg1 = conv.IntegerArguments[1];
        var arg2 = conv.IntegerArguments[2];
        var ret = conv.IntegerResults[0];
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var image = BuildElfImage([("il2cpp_gc_wbarrier_set_field", 0x2400)]);

        // 0x2400 -> 0x2404 ([arg0]=arg1; tail 0x2408 卡表终端)
        // 0x2410: MemoryBarrier (Fence + Return)
        // 0x2420 -> 0x2428: FieldAddress（读取 FieldOffset + FieldParent + ClassByvalArg+8）
        // 0x2440: CompareExchangeReference (OrderedAccess Stored=Select + cardMark)
        // 0x2450: ExchangeReference (OrderedAccess Stored=arg1 + cardMark)
        var baseAddr = new Binary(BinOp.Add, new Read(arg0, 64), new Cpp2CS.Ir.Convert(ConvKind.SignExtend, new Load(new Binary(BinOp.Add, new Read(arg1, 64), Expr.C((ulong)layout.FieldOffset, 64), 64), 32), 64), 64);
        var parentPtr = Storage.Temp(10);
        var byvalBits = new Load(new Binary(BinOp.Add, new Read(parentPtr, 64), Expr.C((ulong)(layout.ClassByvalArg + 8), 64), 64), 32);

        var saved = conv.PreservedIntegers[0];
        var program = new Dictionary<ulong, Stmt[]>
        {
            [0x2400] = [new Call(0x2400, CallKind.Tail, Expr.C(0x2404, 64))],
            [0x2404] =
            [
                new Store(0x2404, new Read(arg0, 64), new Read(arg1, 64)),
                new Call(0x2405, CallKind.Tail, Expr.C(0x2408, 64)),
            ],
            [0x2408] = [new Return(0x2408)],
            [0x2410] =
            [
                new Fence(0x2410, FenceKind.FullMemory, "lock or"),
                new Return(0x2414),
            ],
            [0x2420] = [new Call(0x2420, CallKind.Tail, Expr.C(0x2428, 64))],
            [0x2428] =
            [
                new Assign(0x2428, parentPtr, new Load(new Binary(BinOp.Add, new Read(arg1, 64), Expr.C((ulong)layout.FieldParent, 64), 64), 64)),
                new Assign(0x242a, Storage.Temp(11), baseAddr),
                new Assign(0x242c, ret, new Select(
                    new Compare(Cond.Sge, byvalBits, Expr.C(0, 32)),
                    new Read(Storage.Temp(11), 64),
                    new Binary(BinOp.Add, new Read(Storage.Temp(11), 64), Expr.C(unchecked((ulong)(-layout.ObjectHeaderSize)), 64), 64),
                    64)),
                new Return(0x242e),
            ],
            [0x2440] =
            [
                new OrderedAccess(0x2440, new Read(arg0, 64), 64, MemoryOrder.AcquireRCsc, null, Storage.Temp(20)),
                new OrderedAccess(0x2441, new Read(arg0, 64), 64, MemoryOrder.Release,
                    new Select(new Compare(Cond.Eq, new Read(arg2, 64), new Read(Storage.Temp(20), 64)), new Read(arg1, 64), new Read(Storage.Temp(20), 64), 64),
                    null),
                new Call(0x2444, CallKind.Direct, Expr.C(0x2408, 64)),
                new Return(0x2448),
            ],
            [0x2450] =
            [
                new OrderedAccess(0x2450, new Read(arg0, 64), 64, MemoryOrder.AcquireRCsc, null, Storage.Temp(21)),
                new OrderedAccess(0x2451, new Read(arg0, 64), 64, MemoryOrder.Release, new Read(arg1, 64), null),
                new Call(0x2454, CallKind.Direct, Expr.C(0x2408, 64)),
                new Return(0x2458),
            ],
            [0x2460] =
            [
                new OrderedAccess(0x2460, new Read(arg0, 64), 64, MemoryOrder.AcquireRCsc, null, Storage.Temp(22)),
                new OrderedAccess(0x2461, new Read(arg0, 64), 64, MemoryOrder.Release, new Read(arg1, 64), null),
                new Call(0x2464, CallKind.Tail, Expr.C(0x2408, 64)),
            ],
        };

        var map = new StubCodeMap(image,
            Fn(0x2400, 0x2404), Fn(0x2404, 0x2408), Fn(0x2408, 0x240c),
            Fn(0x2410, 0x2418), Fn(0x2420, 0x2424), Fn(0x2428, 0x2432),
            Fn(0x2440, 0x244c), Fn(0x2450, 0x245c), Fn(0x2460, 0x2468));
        var provider = SemanticHelperProvider.Identify(
            new StubX64Machine(image, program),
            map,
            new EmptyScan(map),
            new Dictionary<ulong, int> { [0x2410] = 5, [0x2420] = 5, [0x2440] = 5, [0x2450] = 5, [0x2460] = 5 },
            new Dictionary<ulong, int>(),
            layout);

        check.True(provider.At(0x2410) is { Kind: HelperKind.MemoryBarrier },
            "FullMemory 屏障 + Return 叶函数识别为 MemoryBarrier");
        check.True(provider.At(0x2420) is { Kind: HelperKind.FieldAddress },
            "透传包装到 FieldOffset/FieldParent/ClassByvalArg+8 叶计算函数识别为 FieldAddress");
        check.True(provider.At(0x2440) is { Kind: HelperKind.CompareExchangeReference },
            "Select 写回的有序访存 + 卡表通知识别为 CompareExchangeReference");
        check.True(provider.At(0x2450) is { Kind: HelperKind.ExchangeReference },
            "无条件写回的有序访存 + 卡表通知识别为 ExchangeReference");
        check.True(provider.At(0x2460) is { Kind: HelperKind.Unknown },
            "反例：尾调用卡表通知的原子交换（InternalCall 形态）不误标为 ExchangeReference");
    }

    /// <summary>瘦跳板转调 memset：三个实参原样转发的仍是 memset，(指针, 0, 长度) 是两个实参的清零，其余不下结论。</summary>
    private static void MemoryFillThunkCases(Assertions check)
    {
        var conv = X64Machine.CreateSysVConvention();
        var (arg0, arg1, arg2, ret) = (conv.IntegerArguments[0], conv.IntegerArguments[1], conv.IntegerArguments[2], conv.IntegerResults[0]);
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var image = BuildElfImage([("il2cpp_object_new", 0x2500)]);
        Stmt[] Thunk(ulong at, ulong target, Expr? value, Expr? size) =>
        [
            .. size is null ? Array.Empty<Stmt>() : [new Assign(at, arg2, size)],
            .. value is null ? Array.Empty<Stmt>() : [new Assign(at + 1, arg1, value)],
            new Call(at + 2, CallKind.Tail, Expr.C(target, 64)),
        ];
        var program = new Dictionary<ulong, Stmt[]>
        {
            // il2cpp_object_new：分配之后清零对象头以后的部分，memset 由此认出。
            [0x2500] =
            [
                new Call(0x2500, CallKind.Direct, Expr.C(0x2520, 64)),
                new Assign(0x2501, arg0, new Binary(BinOp.Add, new Read(ret, 64), Expr.C((ulong)layout.ObjectHeaderSize, 64), 64)),
                new Assign(0x2502, arg1, Expr.C(0, 64)),
                new Assign(0x2503, arg2, Expr.C(0x20, 64)),
                new Call(0x2504, CallKind.Direct, Expr.C(0x2510, 64)),
                new Return(0x2508),
            ],
            [0x2510] = [new Store(0x2510, new Read(arg0, 64), new Read(arg1, 64)), new Return(0x2514)],
            [0x2520] = [new Assign(0x2520, ret, new Load(new Read(arg0, 64), 64)), new Return(0x2524)],
            [0x2530] = Thunk(0x2530, 0x2510, Expr.C(0, 64), new Read(arg1, 64)),
            [0x2540] = Thunk(0x2540, 0x2510, null, null),
            [0x2550] = Thunk(0x2550, 0x2510, Expr.C(0, 64), Expr.C(0x10, 64)),
            [0x2560] = Thunk(0x2560, 0x2510, Expr.C(1, 64), new Read(arg1, 64)),
            [0x2570] = Thunk(0x2570, 0x2530, null, null),
        };
        var map = new StubCodeMap(image, [.. program.Keys.Order().Select(a => Fn(a, a + 12))]);
        var provider = SemanticHelperProvider.Identify(new StubX64Machine(image, program), map, new EmptyScan(map),
            new ulong[] { 0x2510, 0x2530, 0x2540, 0x2550, 0x2560, 0x2570 }.ToDictionary(a => a, _ => 5), new Dictionary<ulong, int>(), layout);
        string? Named(ulong address) => provider.At(address) is { Kind: HelperKind.Import, Detail: var name } ? name : null;
        check.True(Named(0x2510) == "memset" && Named(0x2540) == "memset", "memset 与原样转发三个实参的跳板");
        check.True(Named(0x2530) == "bzero" && Named(0x2570) == "bzero", "跳板把第二个实参当长度、填零转调 memset：两个实参的清零");
        check.True(Named(0x2550) is null, "反例：长度是跳板自己给的常量");
        check.True(Named(0x2560) is null, "反例：填的不是零");
    }

    private static CodeFunction Fn(ulong start, ulong end) =>
        new(start, end, CodeRegion.Runtime, BoundaryEvidence.EhFrame);

    private static ImageDocument BuildElfImage(
        (string Name, ulong Address)[] exports,
        params (string Text, uint Address)[] roStrings) =>
        BuildElfImageCore(exports.Select(e => (e.Name, e.Address, false)).ToArray(), roStrings);

    private static ImageDocument BuildElfImageWithImports(
        (string Name, ulong Address, bool IsImport)[] symbols,
        params object[] items)
    {
        var symList = symbols.ToList();
        var roList = new List<(string Text, uint Address)>();
        foreach (var item in items)
        {
            if (item is ValueTuple<string, int> ro) roList.Add((ro.Item1, (uint)ro.Item2));
            else if (item is ValueTuple<string, uint> rou) roList.Add(rou);
            else if (item is ValueTuple<string, int, bool> sym) symList.Add((sym.Item1, (ulong)sym.Item2, sym.Item3));
        }
        return BuildElfImageCore(symList.ToArray(), roList.ToArray());
    }

    private static ImageDocument BuildElfImageCore(
        (string Name, ulong Address, bool IsImport)[] symbols,
        (string Text, uint Address)[] roStrings)
    {
        const int shoff = 0x180, shstrtabOffset = 0x300, dynstrOffset = 0x400, dynsymOffset = 0x600, rodataOffset = 0x1000;
        var bytes = new byte[0x1400];
        var b = bytes.AsSpan();

        var strings = new List<byte> { 0 };
        var entries = new List<(uint NameOff, ulong Value, ushort Shndx, byte Info)>();
        foreach (var (name, addr, isImport) in symbols)
        {
            var off = (uint)strings.Count;
            strings.AddRange(Encoding.ASCII.GetBytes(name));
            strings.Add(0);
            entries.Add((off, isImport ? 0UL : addr, (ushort)(isImport ? 0 : 1), (byte)(isImport ? 0x12 : 0x12)));
        }

        var shNames = new List<byte> { 0 };
        uint AddShName(string text)
        {
            var off = (uint)shNames.Count;
            shNames.AddRange(Encoding.ASCII.GetBytes(text));
            shNames.Add(0);
            return off;
        }
        var rodataName = AddShName(".rodata");
        var dynstrName = AddShName(".dynstr");
        var dynsymName = AddShName(".dynsym");
        var shstrtabName = AddShName(".shstrtab");

        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(b[16..], 3); // ET_DYN
        BinaryPrimitives.WriteUInt16LittleEndian(b[18..], 62); // EM_X86_64
        BinaryPrimitives.WriteUInt32LittleEndian(b[20..], 1);
        BinaryPrimitives.WriteUInt64LittleEndian(b[32..], 64); // e_phoff
        BinaryPrimitives.WriteUInt64LittleEndian(b[40..], shoff);
        BinaryPrimitives.WriteUInt16LittleEndian(b[52..], 64); // e_ehsize
        BinaryPrimitives.WriteUInt16LittleEndian(b[54..], 56); // e_phentsize
        BinaryPrimitives.WriteUInt16LittleEndian(b[56..], 1); // e_phnum
        BinaryPrimitives.WriteUInt16LittleEndian(b[58..], 64); // e_shentsize
        BinaryPrimitives.WriteUInt16LittleEndian(b[60..], 5); // e_shnum
        BinaryPrimitives.WriteUInt16LittleEndian(b[62..], 4); // e_shstrndx

        // PT_LOAD covering [0, bytes.Length)
        BinaryPrimitives.WriteUInt32LittleEndian(b[64..], 1);
        BinaryPrimitives.WriteUInt32LittleEndian(b[68..], 5);
        BinaryPrimitives.WriteUInt64LittleEndian(b[96..], (ulong)bytes.Length);
        BinaryPrimitives.WriteUInt64LittleEndian(b[104..], (ulong)bytes.Length);
        BinaryPrimitives.WriteUInt64LittleEndian(b[112..], 0x1000);

        strings.ToArray().CopyTo(bytes, dynstrOffset);
        shNames.ToArray().CopyTo(bytes, shstrtabOffset);
        for (var i = 0; i < entries.Count; i++)
        {
            var sym = dynsymOffset + (i + 1) * 24;
            BinaryPrimitives.WriteUInt32LittleEndian(b[sym..], entries[i].NameOff);
            bytes[sym + 4] = entries[i].Info;
            BinaryPrimitives.WriteUInt16LittleEndian(b[(sym + 6)..], entries[i].Shndx);
            BinaryPrimitives.WriteUInt64LittleEndian(b[(sym + 8)..], entries[i].Value);
            BinaryPrimitives.WriteUInt64LittleEndian(b[(sym + 16)..], 4);
        }

        foreach (var (text, addr) in roStrings)
            Encoding.ASCII.GetBytes(text + "\0").CopyTo(b[(int)addr..]);

        void WriteSectionHeader(int index, uint shName, uint shType, ulong shFlags, ulong addr, ulong off, ulong size, uint link = 0, ulong entsize = 0)
        {
            var s = bytes.AsSpan(shoff + index * 64);
            BinaryPrimitives.WriteUInt32LittleEndian(s[0..], shName);
            BinaryPrimitives.WriteUInt32LittleEndian(s[4..], shType);
            BinaryPrimitives.WriteUInt64LittleEndian(s[8..], shFlags);
            BinaryPrimitives.WriteUInt64LittleEndian(s[16..], addr);
            BinaryPrimitives.WriteUInt64LittleEndian(s[24..], off);
            BinaryPrimitives.WriteUInt64LittleEndian(s[32..], size);
            BinaryPrimitives.WriteUInt32LittleEndian(s[40..], link);
            BinaryPrimitives.WriteUInt64LittleEndian(s[56..], entsize);
        }

        WriteSectionHeader(1, rodataName, 1, 2, rodataOffset, rodataOffset, 0x400);
        WriteSectionHeader(2, dynstrName, 3, 2, dynstrOffset, dynstrOffset, (ulong)strings.Count);
        WriteSectionHeader(3, dynsymName, 11, 2, dynsymOffset, dynsymOffset, (ulong)((entries.Count + 1) * 24), link: 2, entsize: 24);
        WriteSectionHeader(4, shstrtabName, 3, 0, 0, shstrtabOffset, (ulong)shNames.Count);

        return ImageDocument.Parse(bytes);
    }
}

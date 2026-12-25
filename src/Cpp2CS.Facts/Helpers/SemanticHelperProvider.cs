using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Collections.Frozen;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Facts;

/// <summary>
/// 剥离符号下的 IR 语义 helper 识别提供者（平台与指令集无关）：
/// 基于提升后的控制流与 SSA 表达式、公开 il2cpp_* 导出链、运行时结构布局、元数据槽位引用及只读 C 字符串，
/// 按“宁漏勿错、歧义即拒”原则将托管代码调用的辅助函数映射为 <see cref="HelperKind"/>、精确 C 原型与写屏障契约。
/// </summary>
public sealed class SemanticHelperProvider : IHelperIdentityProvider, IHelperDirectory
{
    private const int ClosureDepth = 4;
    private const int ClosureFunctionLimit = 48;
    private const int ClosureBlockLimit = 96;

    private static readonly (string Export, HelperKind Kind, HelperPrototype? Prototype)[] SemanticExports =
    [
        ("il2cpp_object_new", HelperKind.ObjectNew, null),
        ("il2cpp_array_new_specific", HelperKind.NewArray, new HelperPrototype(OpKind.NewArray, 2, true)),
        ("il2cpp_array_new_full", HelperKind.NewArrayFull, new HelperPrototype(OpKind.NewArray, 3, true)),
        ("il2cpp_value_box", HelperKind.Box, null),
        ("il2cpp_object_unbox", HelperKind.Unbox, new HelperPrototype(OpKind.Unbox, 1, true)),
        ("il2cpp_runtime_class_init", HelperKind.ClassInit, null),
        ("il2cpp_raise_exception", HelperKind.Raise, new HelperPrototype(OpKind.Throw, 1, false)),
        ("il2cpp_class_is_assignable_from", HelperKind.IsAssignableFrom, null),
        ("il2cpp_object_get_virtual_method", HelperKind.VirtualMethodLookup, null),
        ("il2cpp_string_new_len", HelperKind.StringNew, null),
        ("il2cpp_resolve_icall", HelperKind.ResolveIcall, null),
    ];

    private static readonly HashSet<string> ExceptionPlumbingImports =
    [
        "__cxa_begin_catch", "__cxa_end_catch", "_Unwind_Resume",
        "__clang_call_terminate", "_ZSt9terminatev", "terminate", "__std_terminate",
    ];

    private static readonly HashSet<string> TerminateImports =
    [
        "__clang_call_terminate", "_ZSt9terminatev", "terminate", "__std_terminate",
    ];

    private readonly IMachine machine;
    private readonly ICodeMap map;
    private readonly ICodeScan scan;
    private readonly RuntimeStructLayout layout;
    private readonly IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall;
    private readonly CallingConvention convention;
    private readonly CfgBuilder cfg;
    private readonly NoReturnOracle noReturn;
    private readonly ConservativeCallModel conservativeCalls;
    private readonly ImageSection? gotSection;
    private readonly ImageSection[] constantSections;
    private readonly Dictionary<Ir.Storage, int> argIndexByStorage;
    private readonly Ir.Storage? returnStorage;

    private readonly ConcurrentDictionary<ulong, MachineFunction?> liftedCache = new();
    private readonly Dictionary<ulong, string[]> exportsByAddress;
    private readonly Dictionary<ulong, (HelperKind Kind, string Export, HelperPrototype? Prototype, int Depth)> exportChains = new();

    private ulong? raiseImpl;
    private ulong? wrapperThrowInfo;
    private ulong? cxxThrowHelper;
    private ulong? resolveIcallImpl;
    private ulong? wbarrierSetFieldImpl;
    private ulong? cardMarkTerminal;
    private ulong? cardMarkInner;
    private ulong? interfaceSlowPath;
    private ulong? runtimeMemcpy;
    private ulong? runtimeMemset;

    private Dictionary<ulong, RuntimeHelper>? mutableHelpers = new();
    private FrozenDictionary<ulong, RuntimeHelper>? frozenHelpers;
    private readonly ConcurrentDictionary<ulong, RuntimeHelper> internalCalls = new();

    public string Name => "ir-semantic";
    public bool IsFrozen => frozenHelpers is not null;
    public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers => (IReadOnlyDictionary<ulong, RuntimeHelper>?)frozenHelpers ?? mutableHelpers!;

    public SemanticHelperProvider(
        IMachine machine,
        ICodeMap map,
        ICodeScan scan,
        RuntimeStructLayout layout,
        IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall)
    {
        this.machine = machine;
        this.map = map;
        this.scan = scan;
        this.layout = layout;
        this.slotAddressesBeforeCall = slotAddressesBeforeCall;
        convention = machine.Convention;
        cfg = new CfgBuilder(machine, map);
        noReturn = cfg.NoReturn;
        conservativeCalls = new ConservativeCallModel(convention);
        gotSection = map.Image.Section(".got");
        constantSections = map.Image.Sections
            .Where(s => !s.Writable && !s.Executable && s.Type == 1 && s.Name != ".got")
            .ToArray();
        argIndexByStorage = new Dictionary<Ir.Storage, int>();
        for (var i = 0; i < convention.IntegerArguments.Length; i++)
            argIndexByStorage[convention.IntegerArguments[i]] = i;
        returnStorage = convention.IntegerResults.Length > 0 ? convention.IntegerResults[0] : null;

        exportsByAddress = map.Image.Exports
            .GroupBy(p => p.Value)
            .ToDictionary(g => g.Key, g => g.Select(p => p.Key).OrderBy(n => n, StringComparer.Ordinal).ToArray());

        BuildExportChains();
        DiscoverDerivedTargets();
    }

    public static SemanticHelperProvider Identify(
        IMachine machine,
        ICodeMap map,
        ICodeScan scan,
        IReadOnlyDictionary<ulong, int> targets,
        IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall,
        RuntimeStructLayout layout)
    {
        var provider = new SemanticHelperProvider(machine, map, scan, layout, slotAddressesBeforeCall);
        provider.Identify(targets);
        return provider;
    }

    public RuntimeHelper? At(ulong address) => frozenHelpers is not null
        ? frozenHelpers.GetValueOrDefault(address)
        : mutableHelpers!.GetValueOrDefault(address);

    public RuntimeHelper? FrozenAt(ulong address) => frozenHelpers?.GetValueOrDefault(address);

    private readonly Lock classifying = new();

    public RuntimeHelper? InternalCall(ulong address)
    {
        if (internalCalls.TryGetValue(address, out var known)) return known;
        // 识别用到的提升缓存与“不返回”判定是各次识别共用的，恢复又在多个线程上同时进行。
        lock (classifying) return internalCalls.GetOrAdd(address, a => Classify(a, 0, slotAddressesBeforeCall.GetValueOrDefault(a)));
    }

    public bool IsNotificationOnlyBarrier(ulong address) =>
        (FrozenAt(address) ?? At(address) ?? InternalCall(address)) is { Kind: HelperKind.WriteBarrier, Barrier.StoredValue: null };

    public void Freeze()
    {
        if (frozenHelpers is not null) return;
        frozenHelpers = mutableHelpers!.ToFrozenDictionary();
        mutableHelpers = null;
    }

    public IReadOnlyDictionary<ulong, RuntimeHelper> Identify(IReadOnlyDictionary<ulong, int> callSites)
    {
        if (frozenHelpers is not null)
            throw new InvalidOperationException("helper 目录已冻结，禁止在事实阶段结束后写入。");
        var batch = new Dictionary<ulong, RuntimeHelper>(callSites.Count);
        foreach (var (target, count) in callSites)
        {
            var helper = Classify(target, count, slotAddressesBeforeCall.GetValueOrDefault(target));
            mutableHelpers![target] = helper;
            batch[target] = helper;
        }
        return batch;
    }

    // ───────── 初始化：导出链与关键终端发现 ─────────

    private void BuildExportChains()
    {
        var semantic = SemanticExports.ToDictionary(e => e.Export, e => (e.Kind, e.Prototype), StringComparer.Ordinal);
        foreach (var (name, address) in map.Image.Exports)
        {
            if (!semantic.TryGetValue(name, out var info)) continue;
            var depth = 0;
            foreach (var hop in ThinChain(address))
            {
                if (!exportChains.TryGetValue(hop, out var existing) || depth < existing.Depth)
                    exportChains[hop] = (info.Kind, name, info.Prototype, depth);
                depth++;
            }
        }
    }

    private void DiscoverDerivedTargets()
    {
        if (map.Image.Exports.TryGetValue("il2cpp_raise_exception", out var raiseExport))
        {
            var impl = ThinChain(raiseExport).Last();
            if (impl != raiseExport)
            {
                raiseImpl = impl;
                DiscoverRaiseThrowInfo(impl);
            }
        }

        if (map.Image.Exports.TryGetValue("il2cpp_resolve_icall", out var icallExport))
            resolveIcallImpl = ThinChain(icallExport).Last();

        if (map.Image.Exports.TryGetValue("il2cpp_gc_wbarrier_set_field", out var wbExport))
        {
            var wbImpl = ThinChain(wbExport).Last();
            if (wbImpl != wbExport && Lift(wbImpl) is { } wbFn && FindWriteBarrierTerminal(wbFn) is { } terminal)
            {
                wbarrierSetFieldImpl = wbImpl;
                cardMarkTerminal = terminal;
                cardMarkInner = ThinChain(terminal).Last();
            }
        }

        if (map.Image.Exports.TryGetValue("il2cpp_object_get_virtual_method", out var vmExport))
            interfaceSlowPath = FindInterfaceSlowPath(ThinChain(vmExport).Last());

        DiscoverCrtCopyAndFill();
    }

    private void DiscoverRaiseThrowInfo(ulong impl)
    {
        if (Lift(impl) is not { } fn) return;
        foreach (var call in AllCalls(fn))
        {
            if (call is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const callee }) continue;
            if (!IsCxxThrowFunction(callee.Value)) continue;
            cxxThrowHelper = callee.Value;
            if (call.Arguments.Length >= 2 && call.Arguments[1] is Const throwInfo)
                wrapperThrowInfo = throwInfo.Value;
            break;
        }
    }

    private ulong? FindWriteBarrierTerminal(MachineFunction fn)
    {
        // il2cpp_gc_wbarrier_set_field 实现内部先写 [arg0] = arg1，再尾调用卡表标记函数。
        var storesTarget = false;
        ulong? tailCallee = null;
        foreach (var block in fn.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is Store store && ArgIndex(store.Target) == 0 && ArgIndex(store.Value) == 1)
                    storesTarget = true;
                else if (stmt is Call { Kind: CallKind.Tail or CallKind.Direct, Target: Const target })
                    tailCallee = target.Value;
            }
        }
        return storesTarget ? tailCallee : null;
    }

    private ulong? FindInterfaceSlowPath(ulong vmImpl)
    {
        if (Lift(vmImpl) is not { } fn) return null;
        // 查找读取接口偏移表（ClassInterfaceOffsets）的循环块，并在未命中退出后的慢路径块中取直接调用。
        var offsetTableLoadBlocks = new HashSet<int>();
        foreach (var block in fn.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (HasLoadAtOffset(stmt, layout.ClassInterfaceOffsets))
                    offsetTableLoadBlocks.Add(block.Index);
            }
        }
        if (offsetTableLoadBlocks.Count == 0) return null;

        // 从循环或计数判断退出后进入的慢路径块，应仅做一次直接调用 (obj, iface, slot)。
        var candidates = new HashSet<ulong>();
        foreach (var bIdx in offsetTableLoadBlocks)
        {
            var block = fn.Blocks[bIdx];
            var searchBlocks = new HashSet<Block>();
            foreach (var pred in block.Predecessors)
                foreach (var succ in pred.NormalSuccessors)
                    searchBlocks.Add(succ);
            foreach (var succ in block.NormalSuccessors)
                searchBlocks.Add(succ);
            foreach (var cand in searchBlocks)
            {
                if (cand.Index == bIdx) continue;
                foreach (var stmt in cand.Statements)
                {
                    if (stmt is Call { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
                        && !cand.Statements.Any(s => s is Store store && !IsStackAddress(store.Target)))
                    {
                        // 慢路径块紧邻于接口查找失败之后，且传回第一个实参（obj）或第二个实参（klass）。
                        if (cand.Predecessors.Any(p => offsetTableLoadBlocks.Contains(p.Index)
                            || offsetTableLoadBlocks.Any(ob => fn.Blocks[ob].Predecessors.Contains(p))))
                            candidates.Add(target.Value);
                    }
                }
            }
        }
        if (candidates.Count == 1) return candidates.First();

        // 若计数检查在前驱块且有多个边，筛出首个参数是 arg0 且未在导出链中的直接调用目标。
        foreach (var block in fn.Blocks)
        {
            if (block.Predecessors.Any(p => offsetTableLoadBlocks.Contains(p.Index))
                || offsetTableLoadBlocks.Any(ob => block.Predecessors.Any(p => fn.Blocks[ob].NormalSuccessors.Contains(p) || p.NormalSuccessors.Contains(fn.Blocks[ob]))))
            {
                var directCalls = block.Statements.OfType<Call>()
                    .Where(c => c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const)
                    .ToArray();
                if (directCalls.Length == 1 && directCalls[0].Target is Const t && ArgIndex(directCalls[0].Arguments[0]) == 0
                    && !exportChains.ContainsKey(t.Value))
                    candidates.Add(t.Value);
            }
        }
        return candidates.Count == 1 ? candidates.First() : null;
    }

    private void DiscoverCrtCopyAndFill()
    {
        // 从 il2cpp_value_box 实现中定位 memcpy：(boxedObj + ObjectHeaderSize, valuePtr, size) 紧邻 cardMark 之前。
        if (map.Image.Exports.TryGetValue("il2cpp_value_box", out var boxExport))
        {
            var boxImpl = ThinChain(boxExport).Last();
            if (Lift(boxImpl) is { } boxFn)
            {
                var calls = AllCalls(boxFn).Where(c => c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const).ToList();
                for (var i = 0; i < calls.Count; i++)
                {
                    if (calls[i].Target is not Const callee) continue;
                    if (IsCardMarkTarget(callee.Value)) continue;
                    if (calls[i].Arguments.Length >= 3
                        && IsOffsetFromValue(calls[i].Arguments[0], layout.ObjectHeaderSize)
                        && i + 1 < calls.Count && calls[i + 1].Target is Const nextTarget && IsCardMarkTarget(nextTarget.Value)
                        && IsRuntimeLeafCopyOrFill(callee.Value, isFill: false))
                    {
                        runtimeMemcpy = callee.Value;
                        break;
                    }
                }
            }
        }

        // 从 il2cpp_object_new / il2cpp_array_new_specific 实现中定位 memset：(alloc + ObjectHeaderSize, 0, size)。
        foreach (var expName in new[] { "il2cpp_object_new", "il2cpp_array_new_specific" })
        {
            if (runtimeMemset is not null) break;
            if (!map.Image.Exports.TryGetValue(expName, out var expAddr)) continue;
            var impl = ThinChain(expAddr).Last();
            if (Lift(impl) is not { } fn) continue;
            foreach (var call in AllCalls(fn))
            {
                if (call is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const callee }) continue;
                if (call.Arguments.Length >= 3
                    && IsOffsetFromValue(call.Arguments[0], layout.ObjectHeaderSize)
                    && call.Arguments[1] is Const { Value: 0 }
                    && IsRuntimeLeafCopyOrFill(callee.Value, isFill: true))
                {
                    runtimeMemset = callee.Value;
                    break;
                }
            }
        }
    }

    private bool IsRuntimeLeafCopyOrFill(ulong address, bool isFill)
    {
        if (map.At(address) is not { Region: CodeRegion.Runtime } range || range.Start != address) return false;
        if (noReturn.IsNoReturn(address)) return false;
        if (Lift(address) is not { } fn) return false;

        // 仅允许叶函数或尾调/间接尾调自身跳转表切片（MSVC/CRT 高效拷贝分派）。
        var hasMemoryWrite = false;
        var hasMemoryRead = false;
        var hasForeignCall = false;
        foreach (var block in fn.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                switch (stmt)
                {
                    case Store:
                        hasMemoryWrite = true;
                        break;
                    case Call { Kind: CallKind.Direct }:
                        hasForeignCall = true;
                        break;
                    case Call { Kind: CallKind.Tail, Target: Const t } when map.RegionOf(t.Value) == CodeRegion.Managed:
                        hasForeignCall = true;
                        break;
                }
                foreach (var op in ExprMap.Operands(stmt))
                    foreach (var expr in ExprMap.Walk(op))
                        if (expr is Load) hasMemoryRead = true;
            }
        }
        return !hasForeignCall && hasMemoryWrite && (isFill || hasMemoryRead);
    }

    // ───────── 主分类入口（六层纯 IR 语义）─────────

    private RuntimeHelper Classify(ulong address, int sites, int slotCalls)
    {
        // 第 1 层：PLT 导入桩、PE IAT 间接尾跳、_CxxThrowException、Terminate、UnwindResume。
        if (ClassifyLayer1ImportAndAbi(address, sites) is { } l1)
            return l1;

        // 第 2 层：公开 il2cpp_* 导出链交汇、直接 il2cpp_* 导出、InterfaceLookup、WriteBarrier 契约、Raise 原型、ResolveIcall 包装。
        if (ClassifyLayer2ExportsAndCoreChains(address, sites) is { } l2)
            return l2;

        // 第 3 层：元数据槽惰性初始化（InitMetadata，精确区分 ReturnsInitializedMetadata）。
        if (ClassifyLayer3InitMetadata(address, sites, slotCalls) is { } l3)
            return l3;

        // 第 4 层：类初始化与类型初始化包装（ClassInit / InitializedTypeInfo）。
        if (ClassifyLayer4ClassAndTypeInit(address, sites) is { } l4)
            return l4;

        // 第 5 层：异常构造、抛出、判空与重抛（Throw / GetException / NullCheck / Rethrow）。
        if (ClassifyLayer5Exceptions(address, sites) is { } l5)
            return l5;

        // 第 6 层：高频核心语义与运行时叶函数（MemoryBarrier / IsInst / FieldAddress / GenericHasValue / 原子引用交换 / UnboxAny / ConstrainedCall / ExecutingAssembly / memcpy / memset）。
        if (ClassifyLayer6LeafAndCore(address, sites) is { } l6)
            return l6;

        // 通用非语义 il2cpp_* 直接导出（须置于语义异常构造等识别之后，避免遮蔽 il2cpp_get_exception_*）。
        if (exportsByAddress.TryGetValue(address, out var exports)
            && exports.FirstOrDefault(e => e.StartsWith("il2cpp_", StringComparison.Ordinal)) is { } genericExport)
        {
            return new RuntimeHelper(address, HelperKind.Export, genericExport, $"直接导出 {genericExport}", sites);
        }

        return new RuntimeHelper(address, HelperKind.Unknown, null, "没有符合的 IR 语义特征", sites);
    }

    private RuntimeHelper? ClassifyLayer1ImportAndAbi(ulong address, int sites)
    {
        var fnRange = map.At(address);
        if (fnRange is { Region: CodeRegion.Plt } stub && stub.Start == address)
        {
            return stub.Import is not null
                ? new RuntimeHelper(address, HelperKind.Import, stub.Import, "导入桩", sites)
                : new RuntimeHelper(address, HelperKind.Unknown, null, "无符号导入桩", sites);
        }

        var fn = Lift(address);
        if (fn is null) return null;

        // 单块 PE IAT 间接尾跳：TailIndirect(Load(Const iatSlot))。
        if (fn.Blocks.Count == 1)
        {
            var calls = fn.Blocks[0].Statements.OfType<Call>().ToArray();
            if (calls is [{ Kind: CallKind.TailIndirect, Target: Load { Address: Const slot } }]
                && map.Image.Imports.TryGetValue(slot.Value, out var iatName))
            {
                return new RuntimeHelper(address, HelperKind.Import, StripVersion(iatName), $"IAT 尾调导入 {iatName}", sites);
            }
        }

        // 不返回且以 0xE06D7363 调用 RaiseException 的 MSVC C++ 异常抛出运行时函数。
        if (noReturn.IsNoReturn(address) && IsCxxThrowFunction(address))
            return new RuntimeHelper(address, HelperKind.Import, "_CxxThrowException", "不返回且调用 RaiseException(0xE06D7363)", sites);

        // Terminate：不返回、短小、依次调用 __cxa_begin_catch 与 terminate/_ZSt9terminatev（或直接调用 std::terminate）。
        if (noReturn.IsNoReturn(address) && IsTerminateHelper(fn))
            return new RuntimeHelper(address, HelperKind.Terminate, null, "不返回并调用 C++ 终止导入", sites);

        // UnwindResume：不返回且引用 libunwind 的 "_Unwind_Resume" 诊断字符串并终止。
        if (noReturn.IsNoReturn(address) && IsUnwindResumeHelper(fn))
            return new RuntimeHelper(address, HelperKind.UnwindResume, null, "不返回且含 _Unwind_Resume 展开终端语义", sites);

        return null;
    }

    private RuntimeHelper? ClassifyLayer2ExportsAndCoreChains(ulong address, int sites)
    {
        var chain = ThinChain(address).ToArray();

        // WriteBarrier 精确契约识别（须优先于通用导出链，以区分 ForClass / wbarrier_set_field / CodeGenWriteBarrier）。
        if (ClassifyWriteBarrier(address, chain, sites) is { } wb)
            return wb;

        // InterfaceLookup（il2cpp_object_get_virtual_method 接口偏移扫描失败后的慢路径）。
        if (interfaceSlowPath is { } slow && chain.Contains(slow))
            return new RuntimeHelper(address, HelperKind.InterfaceLookup, null,
                $"il2cpp_object_get_virtual_method 接口表未命中后的慢路径 0x{slow:x}", sites);

        // Raise（含清除堆栈后调用 raiseImpl 的 2 参包装与 1 参导出包装）。
        if (ClassifyRaise(address, chain, sites) is { } raise)
            return raise;

        // ResolveIcall（导出链直接交汇，或调用 resolveIcallImpl 判空后抛出 MissingMethodException 的包装）。
        if (ClassifyResolveIcall(address, chain, sites) is { } icall)
            return icall;

        // 其余公开 il2cpp_* 导出链交汇。
        foreach (var hop in chain)
        {
            if (exportChains.TryGetValue(hop, out var exp))
            {
                // 途中换掉实参的函数是另一个操作：取默认类再转到 il2cpp_object_new 的函数不是“按实参创建对象”。
                if (!KeepsArguments(chain, hop, exp.Prototype?.ParameterCount ?? 1)) break;
                var proto = exp.Prototype;
                if (exp.Kind == HelperKind.NewArrayFull && address != map.Image.Exports.GetValueOrDefault(exp.Export))
                    proto = InferArrayNewFullPrototype(address, exp.Prototype);
                return new RuntimeHelper(address, exp.Kind, null,
                    $"IR 瘦包装链 {FormatChain(chain, hop)} 与导出 {exp.Export} 相交", sites)
                {
                    Prototype = proto,
                };
            }
        }

        return null;
    }

    private RuntimeHelper? ClassifyWriteBarrier(ulong address, ulong[] chain, int sites)
    {
        if (cardMarkTerminal is null) return null;

        // 1. 经 il2cpp_gc_wbarrier_set_field 实现的写屏障（写引用 + 卡表通知）。
        if (wbarrierSetFieldImpl is { } setImpl)
        {
            if (address == setImpl)
            {
                return new RuntimeHelper(address, HelperKind.WriteBarrier, null,
                    "写目标槽并尾调 GC 卡表终端", sites)
                { Barrier = new WriteBarrierContract(0, 1) };
            }
            if (ThinForwardArgs(address, setImpl) is { } fwd && fwd.Length >= 2)
            {
                if (fwd[0] == 1 && fwd[1] == 2)
                    return new RuntimeHelper(address, HelperKind.WriteBarrier, null,
                        $"转发 (arg1, arg2) 到 wbarrier_set_field 实现 0x{setImpl:x}", sites)
                    { Barrier = new WriteBarrierContract(1, 2) };
                if (fwd[0] == 0 && fwd[1] == 1)
                    return new RuntimeHelper(address, HelperKind.WriteBarrier, null,
                        $"转发 (arg0, arg1) 到 wbarrier_set_field 实现 0x{setImpl:x}", sites)
                    { Barrier = new WriteBarrierContract(0, 1) };
            }
        }

        // 2. 纯卡表通知写屏障（Il2CppCodeGenWriteBarrier / Il2CppCodeGenWriteBarrierForClass）。
        if (IsCardMarkTarget(address))
        {
            return new RuntimeHelper(address, HelperKind.WriteBarrier, null,
                "GC 卡表通知终端", sites)
            { Barrier = new WriteBarrierContract(0, null) };
        }

        if (chain.Length >= 2 && IsCardMarkTarget(chain[^1]))
        {
            // 看入口到首个转发调用中哪一个整数形参被传给了卡表终端的首个参数。
            if (ThinForwardArgs(address, chain[1]) is { } fwd && fwd.Length >= 1)
            {
                if (fwd[0] == 0)
                    return new RuntimeHelper(address, HelperKind.WriteBarrier, null,
                        $"转发 arg0 到 GC 卡表通知终端 0x{cardMarkTerminal.Value:x}", sites)
                    { Barrier = new WriteBarrierContract(0, null) };
                if (fwd[0] == 1)
                    return new RuntimeHelper(address, HelperKind.WriteBarrier, null,
                        $"转发 arg1 到 GC 卡表通知终端 0x{cardMarkTerminal.Value:x}", sites)
                    { Barrier = new WriteBarrierContract(1, null) };
            }
        }

        return null;
    }

    private RuntimeHelper? ClassifyRaise(ulong address, ulong[] chain, int sites)
    {
        if (raiseImpl is not { } rImpl || !noReturn.IsNoReturn(address)) return null;

        // 直接位于 il2cpp_raise_exception 导出链上。
        if (chain.Contains(rImpl))
        {
            var argCount = InferRaiseParamCount(address, rImpl);
            return new RuntimeHelper(address, HelperKind.Raise, null,
                $"与 il2cpp_raise_exception 实现 0x{rImpl:x} 瘦包装链相交", sites)
            { Prototype = new HelperPrototype(OpKind.Throw, argCount, false) };
        }

        // il2cpp_codegen_raise_exception：不返回，不含 System.*Exception 构造串，只清零堆栈槽后直接调用 raiseImpl。
        if (noReturn.IsNoReturn(address) && Lift(address) is { } fn && fn.Blocks.Count <= 4)
        {
            var calls = AllCalls(fn).Where(c => !IsLandingPadCall(fn, c)).ToArray();
            if (calls.Length >= 1 && calls[^1] is { Kind: CallKind.Direct or CallKind.Tail, Target: Const lastTarget } lastCall
                && lastTarget.Value == rImpl)
            {
                var allPrecedingAreZeroStores = calls[..^1].All(c =>
                    c is { Kind: CallKind.Direct, Target: Const helper } && IsZeroFieldLeaf(helper.Value));
                var noExceptionStrings = CollectExceptionNamesInFunction(fn).Count == 0;
                if (allPrecedingAreZeroStores && noExceptionStrings)
                {
                    var argCount = InferRaiseParamCountFromCall(lastCall);
                    return new RuntimeHelper(address, HelperKind.Raise, null,
                        $"清除异常堆栈信息后调用 il2cpp_raise_exception 实现 0x{rImpl:x}", sites)
                    { Prototype = new HelperPrototype(OpKind.Throw, argCount, false) };
                }
            }
        }

        return null;
    }

    private RuntimeHelper? ClassifyResolveIcall(ulong address, ulong[] chain, int sites)
    {
        if (resolveIcallImpl is not { } icallImpl) return null;
        if (chain.Contains(icallImpl))
        {
            return new RuntimeHelper(address, HelperKind.ResolveIcall, null,
                $"与 il2cpp_resolve_icall 实现 0x{icallImpl:x} 相交", sites);
        }

        // 条件抛出包装（il2cpp_codegen_resolve_icall）：调用 resolveIcallImpl(arg0)，非空直接返回结果，为空则抛出 MissingMethodException。
        if (!noReturn.IsNoReturn(address) && Lift(address) is { } fn && fn.Blocks.Count is >= 3 and <= 5)
        {
            var entryCalls = fn.Blocks[0].Statements.OfType<Call>()
                .Where(c => c.Kind is CallKind.Direct && c.Target is Const t && t.Value == icallImpl)
                .ToArray();
            if (entryCalls.Length == 1 && ArgIndex(entryCalls[0].Arguments[0]) == 0)
            {
                var closureNames = CollectExceptionNamesInClosure(address);
                if (closureNames.Count == 1 && closureNames.First() == "System.MissingMethodException")
                {
                    return new RuntimeHelper(address, HelperKind.ResolveIcall, null,
                        $"调用 il2cpp_resolve_icall 实现 0x{icallImpl:x}，空结果时抛出 MissingMethodException", sites);
                }
            }
        }

        return null;
    }

    private RuntimeHelper? ClassifyLayer3InitMetadata(ulong address, int sites, int slotCalls)
    {
        if (slotCalls <= 0) return null;
        var fn = Lift(address);
        if (fn is null) return null;

        // 1. 候选自身直接包含令牌解码并写回 *arg0，或经 1-2 跳瘦包装到达含令牌解码的实现。
        var impl = FindTokenDecodeImpl(address, 2);
        if (impl is null) return null;

        // 区分 ReturnsInitializedMetadata：
        // 若当前包装先 Direct 调用实现、再执行内存屏障 (Fence(FullMemory)) 并 Return，则属于 void 版本（false）；
        // 若直接 Tail 调用实现或本身返回解码后指针，则返回已初始化元数据（true）。
        var returnsInitialized = !IsDirectCallFollowedByFenceReturn(fn, impl.Value);
        return new RuntimeHelper(address, HelperKind.InitMetadata, null,
            $"调用点前含已解码元数据槽位地址（{slotCalls} 次），且实现 0x{impl.Value:x} 含右移 29 位令牌解码并写回 *arg0",
            sites)
        {
            ReturnsInitializedMetadata = returnsInitialized,
        };
    }

    private RuntimeHelper? ClassifyLayer4ClassAndTypeInit(ulong address, int sites)
    {
        var fn = Lift(address);
        if (fn is null) return null;

        // 排除读取 MethodGenericMethod / MethodRgctxData 的泛型方法初始化函数（先认 InitMethodRgctx，不误认作 ClassInit/InitializedTypeInfo）。
        if (IsInitMethodRgctxHelper(address, fn, out var initRgctxCallee))
        {
            return new RuntimeHelper(address, HelperKind.InitMethodRgctx, null,
                $"调用 0x{initRgctxCallee:x}（读取 MethodInfo+0x{layout.MethodRgctxData:x} 与 +0x{layout.MethodGenericMethod:x}）后返回 arg0", sites);
        }

        if (AnyStatementMatches(fn, s => HasLoadAtOffset(s, layout.MethodGenericMethod) || HasLoadAtOffset(s, layout.MethodRgctxData)))
            return null;

        // 1. 内联类初始化包装：读 ClassCctorFinishedOrNoCctor，== 0 时调用已知 ClassInit，不返回 arg0。
        if (AnyStatementMatches(fn, s => HasLoadAtOffset(s, layout.ClassCctorFinishedOrNoCctor))
            && fn.Blocks.Count <= 4
            && !ReturnsArg0OnAnyExit(fn))
        {
            var calls = AllCalls(fn).Where(c => c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const).ToArray();
            if (calls.Length == 1 && calls[0].Target is Const t && ArgIndex(calls[0].Arguments[0]) == 0
                && (exportChains.TryGetValue(t.Value, out var exp) && exp.Kind == HelperKind.ClassInit
                    || IsKnownKind(t.Value, HelperKind.ClassInit)))
            {
                return new RuntimeHelper(address, HelperKind.ClassInit, null,
                    $"读取 Il2CppClass+0x{layout.ClassCctorFinishedOrNoCctor:x}，未完成静态构造时调用 ClassInit 0x{t.Value:x}", sites);
            }
        }

        // 2. InitFromCodegenSlow：入口块直接调用 Class::Init(arg0)，之后读 ClassInitializationExceptionGCHandle，
        //    无异常时返回 arg0，有异常时抛出（不返回）。
        if (fn.Blocks.Count is >= 3 and <= 8
            && AnyStatementMatches(fn, s => HasLoadAtOffset(s, layout.ClassInitializationExceptionGCHandle))
            && !AnyStatementMatches(fn, s => HasLoadAtOffset(s, layout.ClassCctorStarted) || HasLoadAtOffset(s, layout.ClassCctorFinishedOrNoCctor))
            && ReturnsArg0OnSomeExit(fn))
        {
            var entryCalls = fn.Blocks[0].Statements.OfType<Call>()
                .Where(c => c.Kind == CallKind.Direct && c.Target is Const)
                .ToArray();
            var hasRaise = AllCalls(fn).Any(c => c.Target is Const ct && (ct.Value == raiseImpl || noReturn.IsNoReturn(ct.Value)));
            if (entryCalls.Length == 1 && ArgIndex(entryCalls[0].Arguments[0]) == 0 && hasRaise)
            {
                return new RuntimeHelper(address, HelperKind.InitializedTypeInfo, null,
                    $"调用类初始化后检查 Il2CppClass+0x{layout.ClassInitializationExceptionGCHandle:x}，无异常时返回 arg0", sites);
            }
        }

        // 3. InitializedTypeInfo 内联快速路径包装：读 ClassBitflags1，未初始化时调用 InitFromCodegenSlow / InitializedTypeInfo，否则直接返回 arg0。
        if (fn.Blocks.Count <= 4
            && AnyStatementMatches(fn, s => HasLoadAtOffset(s, layout.ClassBitflags1))
            && ReturnsArg0OnSomeExit(fn))
        {
            var calls = AllCalls(fn).Where(c => c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const).ToArray();
            if (calls.Length == 1 && calls[0].Target is Const t && ArgIndex(calls[0].Arguments[0]) == 0)
            {
                if (IsInitializedTypeInfoSlow(t.Value))
                    return new RuntimeHelper(address, HelperKind.InitializedTypeInfo, null,
                        $"检查 Il2CppClass+0x{layout.ClassBitflags1:x} 初始化位，未就绪时转入 0x{t.Value:x}，就绪直接返回 arg0", sites);
            }
        }

        return null;
    }

    private RuntimeHelper? ClassifyLayer5Exceptions(ulong address, int sites)
    {
        var fn = Lift(address);
        if (fn is null) return null;

        // 1. Rethrow：不返回、非 raiseImpl、无 System.*Exception 串、直接包装异常对象后经 _CxxThrowException 或 __cxa_throw 抛出。
        if (noReturn.IsNoReturn(address) && IsRethrowHelper(address, fn))
        {
            return new RuntimeHelper(address, HelperKind.Rethrow, null,
                "不返回、无堆栈重置地以 Il2CppExceptionWrapper 包装重抛托管异常", sites);
        }

        // 2. NullCheck：精确 3 块 IR 形态（判 arg0 == 0，非空立即返回，空则调用 Throw(NullReferenceException)）。
        if (!noReturn.IsNoReturn(address) && IsNullCheckHelper(fn, out var throwTarget))
        {
            return new RuntimeHelper(address, HelperKind.NullCheck, null,
                $"仅判 arg0 == 0：为空调用 0x{throwTarget:x} 抛出 System.NullReferenceException，否则立即返回", sites);
        }

        // 3. Throw / GetException：仅限有限异常构造闭包的 C 字符串语义分析（排除涉及 RGCTX 初始化的慢路径）。
        if (fn.Blocks.Count > 24) return null;
        var isNoRet = noReturn.IsNoReturn(address);
        var names = CollectExceptionNamesInClosure(address, isNoRet ? ClosureDepth : 1);
        if (names.Count == 1)
        {
            var excName = names.First();
            if (isNoRet && ReachesRaiseOrCxxThrowInClosure(address))
            {
                return new RuntimeHelper(address, HelperKind.Throw, excName,
                    $"不返回且闭包内以 C 字符串构造 {excName} 并到达异常抛出终端", sites);
            }
            if (!isNoRet && fn.Blocks.Count <= 3 && !HasBackEdge(fn) && !ReachesManagedRaiseInClosure(address, 2))
            {
                return new RuntimeHelper(address, HelperKind.GetException, excName,
                    $"会返回、无循环且在直接/1跳闭包内以 C 字符串构造 {excName} 而不调用托管抛出入口", sites);
            }
        }

        return null;
    }

    private RuntimeHelper? ClassifyLayer6LeafAndCore(ulong address, int sites)
    {
        var fn = Lift(address);
        if (fn is null) return null;

        var chain = ThinChain(address).ToArray();
        var chainLast = chain[^1];
        var leafFn = chainLast != address ? Lift(chainLast) ?? fn : fn;

        // 1. MemoryBarrier：单块无调用、含 Fence(FullMemory) 后直接返回（或其瘦包装）。
        if (IsMemoryBarrierBody(leafFn))
        {
            return new RuntimeHelper(address, HelperKind.MemoryBarrier, null,
                "函数体仅含全内存屏障语义指令后返回", sites);
        }

        // 2. IsInst（常规路径或 IsInstSealed；允许参数 (0, 1) 原样透传的瘦跳板）。
        if ((chainLast == address || ThinChainPreservesArgs(chain, 2))
            && IsIsInstHelper(leafFn, out var isInstReason))
        {
            return new RuntimeHelper(address, HelperKind.IsInst, null, isInstReason, sites);
        }

        // 3. FieldAddress：2 参叶函数读取 FieldOffset + FieldParent 与 ClassByvalArg，计算字段地址。
        if ((chainLast == address || ThinChainPreservesArgs(chain, 2))
            && IsFieldAddressHelper(leafFn))
        {
            return new RuntimeHelper(address, HelperKind.FieldAddress, null,
                $"叶函数读取 FieldInfo+0x{layout.FieldOffset:x} 与 FieldInfo+0x{layout.FieldParent:x}，按值类型位扣除对象头返回字段地址", sites);
        }

        // 4. GenericHasValue：叶函数检查 ClassByvalArg、ClassGenericClass 与 ClassBitflags1(nullable) 并读取对象/值标志。
        if ((chainLast == address || ThinChainPreservesArgs(chain, 2))
            && IsGenericHasValueHelper(leafFn))
        {
            return new RuntimeHelper(address, HelperKind.GenericHasValue, null,
                $"叶函数按 ClassByvalArg+0x{layout.ClassByvalArg:x}、ClassGenericClass+0x{layout.ClassGenericClass:x} 与 ClassBitflags1+0x{layout.ClassBitflags1:x} 检查泛型实参非空性", sites);
        }

        // 5. CompareExchangeReference / ExchangeReference：原子 CAS/XCHG 有序访存 + 调用卡表 WriteBarrier。
        if (IsAtomicReferenceBarrierHelper(fn, out var isCompareExchange))
        {
            return isCompareExchange
                ? new RuntimeHelper(address, HelperKind.CompareExchangeReference, null,
                    "包含原子比较交换有序访存并调用 GC 写屏障", sites)
                : new RuntimeHelper(address, HelperKind.ExchangeReference, null,
                    "包含原子交换有序访存并调用 GC 写屏障", sites);
        }

        // 6. UnboxAny：读 ClassByvalArg+8 与 ClassBitflags1(nullable)，结合 IsInst 与 Unbox 拆箱或抛异常。
        if (IsUnboxAnyHelper(fn))
        {
            return new RuntimeHelper(address, HelperKind.UnboxAny, null,
                $"结合 ClassByvalArg+0x{layout.ClassByvalArg + 8:x}、ClassBitflags1+0x{layout.ClassBitflags1:x}、IsInst 与 Unbox 实现 unbox.any", sites);
        }

        // 7. ConstrainedCall：读 ClassByvalArg+8 与 MethodKlass，按值/引用分派并经 MethodInvoker 间接调用。
        if (IsConstrainedCallHelper(fn))
        {
            return new RuntimeHelper(address, HelperKind.ConstrainedCall, null,
                $"检查 ClassByvalArg+0x{layout.ClassByvalArg + 8:x} 与 MethodKlass+0x{layout.MethodKlass:x} 后按 Box/解引用路径经 MethodInvoker 间接调用", sites);
        }

        // 8. ExecutingAssembly：单块读取 MethodKlass -> ClassImage -> ImageAssembly 并尾调加载。
        if (IsExecutingAssemblyHelper(fn))
        {
            return new RuntimeHelper(address, HelperKind.ExecutingAssembly, null,
                $"读取 MethodKlass+0x{layout.MethodKlass:x} → ClassImage+0x{layout.ClassImage:x} → ImageAssembly+0x{layout.ImageAssembly:x} 获取调用方程序集", sites);
        }

        // 9. ThreadStaticData（v31 双级索引）：读 [arg0 + ClassThreadStaticFieldsOffset] 后调 TlsGetValue/pthread_getspecific，
        //    按 (idx >> 16) 与 (idx & 0xffff) 两级解引用返回线程静态块指针。
        if (IsThreadStaticDataHelper(address, fn, out var tsLookup))
        {
            return new RuntimeHelper(address, HelperKind.ThreadStaticData, null,
                $"读取 Il2CppClass+0x{layout.ClassThreadStaticFieldsOffset:x} 并经 0x{tsLookup:x} 按高低 16 位查询线程静态数据块", sites);
        }

        // 10. 静态 CRT memcpy / memset（由 il2cpp_value_box / il2cpp_object_new 语义锚定且经叶函数校验）。瘦跳板须把三个实参原样转发。
        if (runtimeMemcpy is { } memcpyAddr && (address == memcpyAddr || chainLast == memcpyAddr && ThinChainPreservesArgs(chain, 3))
            && IsRuntimeLeafCopyOrFill(chainLast, isFill: false))
        {
            return new RuntimeHelper(address, HelperKind.Import, "memcpy",
                $"由 il2cpp_value_box 载荷拷贝路径锚定且经运行时叶函数校验 (0x{memcpyAddr:x})", sites);
        }
        if (runtimeMemset is { } memsetAddr && (address == memsetAddr || chainLast == memsetAddr)
            && IsRuntimeLeafCopyOrFill(chainLast, isFill: true))
        {
            if (address != memsetAddr && !ThinChainPreservesArgs(chain, 3))
                return ForwardsZeroFill(chain) ? new RuntimeHelper(address, HelperKind.Import, "bzero",
                    $"瘦跳板以 (指针, 0, 长度) 转调 memset (0x{memsetAddr:x})", sites) : null;
            return new RuntimeHelper(address, HelperKind.Import, "memset",
                $"由 il2cpp_object_new 清零路径锚定且经运行时叶函数校验 (0x{memsetAddr:x})", sites);
        }

        return null;
    }

    // ───────── 细粒度语义谓词 ─────────

    private bool IsCxxThrowFunction(ulong address)
    {
        if (Lift(address) is not { } fn) return false;
        foreach (var call in AllCalls(fn))
        {
            if (call is { Kind: CallKind.Indirect or CallKind.TailIndirect, Target: Load { Address: Const slot } }
                && map.Image.Imports.TryGetValue(slot.Value, out var imp)
                && StripVersion(imp) == "RaiseException"
                && call.Arguments.Length >= 1
                && call.Arguments[0] is Const { Value: 0xE06D7363 })
            {
                return true;
            }
        }
        return false;
    }

    private bool IsTerminateHelper(MachineFunction fn)
    {
        if (fn.Blocks.Count > 3) return false;
        var calls = AllCalls(fn).ToArray();
        if (calls.Length is < 1 or > 2) return false;
        var names = calls.Select(c => ImportNameOf(c.Target)).ToArray();
        if (names.Any(n => n is null)) return false;
        return names.Length == 1
            ? TerminateImports.Contains(names[0]!)
            : names[0] == "__cxa_begin_catch" && TerminateImports.Contains(names[1]!);
    }

    private bool IsUnwindResumeHelper(MachineFunction fn)
    {
        var hasUnwindString = false;
        var hasAbortOrRaise = false;
        foreach (var block in fn.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is Call { Target: Const t } && ImportNameOf(t) is "abort" or "_ZSt9terminatev")
                    hasAbortOrRaise = true;
                foreach (var op in ExprMap.Operands(stmt))
                {
                    foreach (var expr in ExprMap.Walk(op))
                    {
                        if (expr is Const c && ImageStrings.CString(map.Image, c.Value) is { } s
                            && s.Contains("_Unwind_Resume", StringComparison.Ordinal))
                            hasUnwindString = true;
                    }
                }
            }
        }
        return hasUnwindString && hasAbortOrRaise;
    }

    private bool IsCardMarkTarget(ulong address)
    {
        if (cardMarkTerminal is not { } term) return false;
        if (address == term || address == cardMarkInner) return true;
        var chain = ThinChain(address).ToArray();
        return chain.Length >= 2 && chain[^1] == term && ThinChainPreservesArgs(chain, 1);
    }

    private bool IsKnownKind(ulong address, HelperKind kind)
    {
        if (mutableHelpers is not null && mutableHelpers.TryGetValue(address, out var h))
            return h.Kind == kind;
        if (frozenHelpers is not null && frozenHelpers.TryGetValue(address, out var fh))
            return fh.Kind == kind;
        return exportChains.TryGetValue(address, out var exp) && exp.Kind == kind;
    }

    private bool IsInitializedTypeInfoSlow(ulong address)
    {
        if (IsKnownKind(address, HelperKind.InitializedTypeInfo)) return true;
        if (Lift(address) is not { } fn) return false;
        if (fn.Blocks.Count is < 3 or > 8) return false;
        if (!AnyStatementMatches(fn, s => HasLoadAtOffset(s, layout.ClassInitializationExceptionGCHandle))) return false;
        if (AnyStatementMatches(fn, s => HasLoadAtOffset(s, layout.MethodGenericMethod) || HasLoadAtOffset(s, layout.MethodRgctxData)
            || HasLoadAtOffset(s, layout.ClassCctorStarted) || HasLoadAtOffset(s, layout.ClassCctorFinishedOrNoCctor)))
            return false;
        return ReturnsArg0OnSomeExit(fn)
            && fn.Blocks[0].Statements.OfType<Call>().Count(c => c.Kind == CallKind.Direct && c.Target is Const) == 1;
    }

    private bool IsZeroFieldLeaf(ulong address)
    {
        if (Lift(address) is not { } fn || fn.Blocks.Count != 1) return false;
        var stmts = fn.Blocks[0].Statements;
        return stmts.Count == 2
            && stmts[0] is Store { Value: Const { Value: 0 } } s && ArgIndex(s.Target) == 0
            && stmts[1] is Return;
    }

    private int InferRaiseParamCount(ulong address, ulong rImpl)
    {
        if (address == rImpl) return 2;
        if (Lift(address) is not { } fn) return 1;
        var call = AllCalls(fn).FirstOrDefault(c => c.Target is Const ct && ct.Value == rImpl);
        return call is not null ? InferRaiseParamCountFromCall(call) : 1;
    }

    private int InferRaiseParamCountFromCall(Call call)
    {
        if (call.Arguments.Length >= 2 && ArgIndex(call.Arguments[1]) == 1)
            return 2;
        return 1;
    }

    private HelperPrototype? InferArrayNewFullPrototype(ulong address, HelperPrototype? defaultProto)
    {
        if (Lift(address) is not { } fn) return defaultProto;
        var call = AllCalls(fn).FirstOrDefault(c => c.Kind is CallKind.Direct or CallKind.Tail);
        if (call is not null && call.Arguments.Length >= 3 && call.Arguments[2] is Const { Value: 0 })
            return new HelperPrototype(OpKind.NewArray, 2, true);
        return defaultProto;
    }

    private ulong? FindTokenDecodeImpl(ulong address, int maxHops)
    {
        var current = address;
        var seen = new HashSet<ulong>();
        for (var hop = 0; hop <= maxHops && seen.Add(current); hop++)
        {
            if (Lift(current) is not { } fn) return null;
            if (HasTokenDecodeAndSlotWrite(fn)) return current;

            // 只允许沿着无循环、单次非异常调用的瘦包装继续向内追。
            var calls = AllCalls(fn).Where(c => !IsLandingPadCall(fn, c) && c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const).ToArray();
            if (calls.Length != 1 || calls[0].Target is not Const next) return null;
            if (HasBackEdge(fn)) return null;
            current = next.Value;
        }
        return null;
    }

    private bool HasTokenDecodeAndSlotWrite(MachineFunction fn)
    {
        var hasShift29 = false;
        var hasWriteToArg0 = false;
        foreach (var block in fn.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is Store store && ArgIndex(store.Target) == 0)
                    hasWriteToArg0 = true;
                foreach (var op in ExprMap.Operands(stmt))
                {
                    foreach (var expr in ExprMap.Walk(op))
                    {
                        if (expr is Binary { Op: BinOp.LShr, Right: Const { Value: 29 } }
                            or Extract { Low: 29, Width: 3 })
                            hasShift29 = true;
                    }
                }
            }
        }
        return hasShift29 && hasWriteToArg0;
    }

    private bool IsDirectCallFollowedByFenceReturn(MachineFunction fn, ulong impl)
    {
        if (fn.Blocks.Count != 1) return false;
        var stmts = fn.Blocks[0].Statements;
        var sawDirectImpl = false;
        var sawFence = false;
        foreach (var stmt in stmts)
        {
            if (stmt is Call { Kind: CallKind.Direct, Target: Const t }
                && (t.Value == impl || ThinChain(t.Value).Contains(impl)))
                sawDirectImpl = true;
            else if (sawDirectImpl && stmt is Fence { Kind: FenceKind.FullMemory })
                sawFence = true;
            else if (sawDirectImpl && sawFence && stmt is Return)
                return true;
        }
        return false;
    }

    private bool IsRethrowHelper(ulong address, MachineFunction fn)
    {
        if (raiseImpl is { } rImpl && address == rImpl) return false;
        if (CollectExceptionNamesInClosure(address).Count > 0) return false;

        // 允许直接实现或 1 跳薄包装。
        var implFn = fn;
        var singleCall = AllCalls(fn).Where(c => !IsLandingPadCall(fn, c)).ToArray();
        if (singleCall.Length == 1 && singleCall[0] is { Kind: CallKind.Direct or CallKind.Tail, Target: Const next }
            && next.Value != raiseImpl && !IsCxxThrowFunction(next.Value) && ImportNameOf(next) is null)
        {
            if (Lift(next.Value) is { } inner) implFn = inner;
        }

        var calls = AllCalls(implFn).Where(c => !IsLandingPadCall(implFn, c)).ToArray();
        if (calls.Length == 0) return false;

        // ELF Itanium 形态：__cxa_allocate_exception(8) + 写入 arg0 + __cxa_throw(_, rtti(Il2CppExceptionWrapper), _)。
        if (calls.Length == 2
            && ImportNameOf(calls[0].Target) == "__cxa_allocate_exception"
            && ImportNameOf(calls[1].Target) == "__cxa_throw"
            && calls[1].Arguments.Length >= 2 && calls[1].Arguments[1] is Const rtti
            && HasIl2CppExceptionWrapperRtti(rtti.Value))
        {
            return AnyStatementMatches(implFn, s => s is Store store && ArgIndex(store.Value) == 0);
        }

        // PE Win64 形态：将 arg0 写入栈槽（直接或经单条 Store 叶函数），然后调用 _CxxThrowException(&slot, wrapperThrowInfo)。
        if (cxxThrowHelper is { } cxx && calls[^1] is { Kind: CallKind.Direct or CallKind.Tail, Target: Const t } cxxCall
            && t.Value == cxx && calls.Length <= 2)
        {
            var matchesWrapper = wrapperThrowInfo is null
                || (cxxCall.Arguments.Length >= 2 && cxxCall.Arguments[1] is Const ti && ti.Value == wrapperThrowInfo.Value);
            if (!matchesWrapper) return false;
            if (calls.Length == 1)
                return AnyStatementMatches(implFn, s => s is Store store && ArgIndex(store.Value) == 0);
            if (calls[0] is { Kind: CallKind.Direct, Target: Const helper } && calls[0].Arguments.Length >= 2
                && ArgIndex(calls[0].Arguments[1]) == 0 && Lift(helper.Value) is { } hFn && hFn.Blocks.Count == 1
                && hFn.Blocks[0].Statements.OfType<Store>().Any(s => ArgIndex(s.Target) == 0 && ArgIndex(s.Value) == 1))
                return true;
        }

        return false;
    }

    private bool HasIl2CppExceptionWrapperRtti(ulong typeInfo)
    {
        if (map.Image.ReadPointer(typeInfo + 8) is not { } namePtr) return false;
        return ImageStrings.CString(map.Image, namePtr) is { } name
            && name.Contains("Il2CppExceptionWrapper", StringComparison.Ordinal);
    }

    private bool IsNullCheckHelper(MachineFunction fn, out ulong throwTarget)
    {
        throwTarget = 0;
        if (fn.Blocks.Count != 3) return false;
        if (fn.Blocks[0].Statements.LastOrDefault() is not Branch branch) return false;
        if (AllCalls(fn).Count() != 1) return false;
        if (AnyStatementMatches(fn, s => s is Store store && !IsStackAddress(store.Target))) return false;

        // 入口条件必须仅判定 arg0 == 0 或 arg0 != 0。
        if (!IsArg0ZeroTest(branch.Condition, out var jumpWhenZero)) return false;
        var zeroBranch = jumpWhenZero ? fn.Blocks[0].Successors[0] : fn.Blocks[0].Successors[1];
        var nonZeroBranch = jumpWhenZero ? fn.Blocks[0].Successors[1] : fn.Blocks[0].Successors[0];

        var nonStackNonZero = nonZeroBranch.Statements.Where(s => s is not Store st || !IsStackAddress(st.Target)).ToArray();
        if (nonStackNonZero.Length != 1 || nonStackNonZero[0] is not Return) return false;
        var nonStackZero = zeroBranch.Statements.Where(s => s is not Store st || !IsStackAddress(st.Target)).ToArray();
        if (nonStackZero.Length != 1 || nonStackZero[0] is not Call { Target: Const callee }) return false;
        if (!noReturn.IsNoReturn(callee.Value)) return false;

        var names = CollectExceptionNamesInClosure(callee.Value);
        if (names.Count == 1 && names.First() == "System.NullReferenceException")
        {
            throwTarget = callee.Value;
            return true;
        }
        return false;
    }

    private bool IsArg0ZeroTest(Expr cond, out bool trueWhenZero)
    {
        trueWhenZero = false;
        switch (cond)
        {
            case Compare { Cond: Cond.Eq, Left: var l, Right: Const { Value: 0 } } when ArgIndex(l) == 0:
                trueWhenZero = true;
                return true;
            case Compare { Cond: Cond.Ne, Left: var l, Right: Const { Value: 0 } } when ArgIndex(l) == 0:
                trueWhenZero = false;
                return true;
            default:
                return false;
        }
    }

    private static bool IsMemoryBarrierBody(MachineFunction fn)
    {
        if (fn.Blocks.Count != 1) return false;
        var sawFence = false;
        foreach (var stmt in fn.Blocks[0].Statements)
        {
            switch (stmt)
            {
                case Fence { Kind: FenceKind.FullMemory }:
                    sawFence = true;
                    break;
                case Return:
                    return sawFence;
                case Nop:
                    break;
                default:
                    return false;
            }
        }
        return false;
    }

    private bool IsIsInstHelper(MachineFunction fn, out string reason)
    {
        reason = "";
        if (noReturn.IsNoReturn(fn.Entry)) return false;

        // 检查入口块前几步是否判 arg0 == 0（空对象直接返回 0）。
        var checksArg0Null = fn.Blocks.Any(b => b.Statements.OfType<Branch>()
            .Any(br => IsArg0ZeroTest(br.Condition, out _)));
        if (!checksArg0Null) return false;

        var loadsKlass = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 64, Address: var addr } && IsOffsetFromArg(addr, 0, layout.ObjectKlass)));
        if (!loadsKlass) return false;

        var calls = AllCalls(fn).ToArray();
        // 形态 A：常规 IsInst，读取 [arg0 + ObjectKlass] 后调用 IsAssignableFrom(arg1, klass) 并返回 arg0 或 0。
        if (calls.Any(c => c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const t
            && IsKnownKind(t.Value, HelperKind.IsAssignableFrom)))
        {
            var isAssignableCall = calls.First(c => c.Target is Const t && IsKnownKind(t.Value, HelperKind.IsAssignableFrom));
            if (isAssignableCall.Arguments.Length >= 2 && ArgIndex(isAssignableCall.Arguments[0]) == 1)
            {
                reason = $"判 arg0 == 0 后读取 [arg0+0x{layout.ObjectKlass:x}] 并调用 IsAssignableFrom";
                return true;
            }
        }

        // 形态 B：IsInstSealed 叶函数，无任何调用，仅比对 [arg0 + ObjectKlass] == arg1 并返回 arg0 或 0。
        if (calls.Length == 0 && fn.Blocks.Count <= 4)
        {
            var defs = CollectDefines(fn);
            if (AllReturnsAreZeroOrArg0(fn)
                    && AnyStatementMatches(fn, s => s is Branch br && ComparesObjectKlassWithArg1(br.Condition, defs))
                || AllReturnsSelectObjectKlassEqArg1(fn, defs))
            {
                reason = $"叶函数判 arg0 == 0 且比对 [arg0+0x{layout.ObjectKlass:x}] == arg1，成立返回 arg0 否则返回 0";
                return true;
            }
        }

        return false;
    }

    private static Dictionary<Variable, Expr> CollectDefines(MachineFunction fn)
    {
        var defs = new Dictionary<Variable, Expr>();
        foreach (var block in fn.Blocks)
            foreach (var stmt in block.Statements)
                if (stmt is Define d) defs[d.Target] = d.Value;
        return defs;
    }

    private bool ComparesObjectKlassWithArg1(Expr cond, Dictionary<Variable, Expr> defs)
    {
        var c = UnwrapDefines(cond, defs, 4);
        if (c is TestFlags { Code: FlagCondition.Eq or FlagCondition.Ne, FlagsValue: var fl }
            && UnwrapDefines(fl, defs, 4) is Flags { Kind: FlagKind.Sub, Left: var flL, Right: { } flR })
        {
            return IsKlassVsArg1Pair(flL, flR, defs);
        }
        return c is Compare { Cond: Cond.Eq or Cond.Ne, Left: var l, Right: var r }
            && IsKlassVsArg1Pair(l, r, defs);
    }

    private bool IsKlassVsArg1Pair(Expr l, Expr r, Dictionary<Variable, Expr> defs)
    {
        var lu = UnwrapDefines(l, defs, 4);
        var ru = UnwrapDefines(r, defs, 4);
        return (lu is Load { Width: 64, Address: var a1 } && IsOffsetFromArg(UnwrapDefines(a1, defs, 4), 0, layout.ObjectKlass) && ArgIndex(ru) == 1)
            || (ru is Load { Width: 64, Address: var a2 } && IsOffsetFromArg(UnwrapDefines(a2, defs, 4), 0, layout.ObjectKlass) && ArgIndex(lu) == 1);
    }

    private static Expr UnwrapDefines(Expr expr, Dictionary<Variable, Expr> defs, int maxDepth)
    {
        for (var i = 0; i < maxDepth && expr is Use u && defs.TryGetValue(u.Variable, out var dv); i++)
            expr = dv;
        return expr;
    }

    private bool AllReturnsSelectObjectKlassEqArg1(MachineFunction fn, Dictionary<Variable, Expr> defs)
    {
        var returns = fn.Blocks.SelectMany(b => b.Statements).OfType<Return>().ToArray();
        if (returns.Length == 0) return false;
        var phis = new Dictionary<Variable, Phi>();
        foreach (var block in fn.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is Phi p) phis[p.Target] = p;
            }
        }

        var hasSelect = false;
        foreach (var ret in returns)
        {
            if (ret.Value is null) return false;
            var leaves = new List<Expr>();
            ExpandPhiLeaves(ret.Value, defs, phis, new HashSet<Variable>(), leaves);
            if (leaves.Count == 0) return false;
            foreach (var leaf in leaves)
            {
                if (leaf is Const { Value: 0 }) continue;
                if (leaf is Select sel && ComparesObjectKlassWithArg1(sel.Condition, defs))
                {
                    var t = UnwrapDefines(sel.True, defs, 4);
                    var f = UnwrapDefines(sel.False, defs, 4);
                    if (ArgIndex(t) == 0 && f is Const { Value: 0 }
                        || ArgIndex(f) == 0 && t is Const { Value: 0 })
                    {
                        hasSelect = true;
                        continue;
                    }
                }
                return false;
            }
        }
        return hasSelect;
    }

    private static void ExpandPhiLeaves(
        Expr expr,
        Dictionary<Variable, Expr> defs,
        Dictionary<Variable, Phi> phis,
        HashSet<Variable> visiting,
        List<Expr> leaves)
    {
        if (expr is Use use)
        {
            if (!visiting.Add(use.Variable)) return;
            if (defs.TryGetValue(use.Variable, out var defExpr))
                ExpandPhiLeaves(defExpr, defs, phis, visiting, leaves);
            else if (phis.TryGetValue(use.Variable, out var phi))
                foreach (var src in phi.Sources)
                    ExpandPhiLeaves(new Use(src, src.Width), defs, phis, visiting, leaves);
            else
                leaves.Add(expr);
            visiting.Remove(use.Variable);
            return;
        }
        leaves.Add(expr);
    }

    private bool AllReturnsAreZeroOrArg0(MachineFunction fn)
    {
        var returns = fn.Blocks.SelectMany(b => b.Statements).OfType<Return>().ToArray();
        return returns.Length > 0
            && returns.Any(r => r.Value is Const { Value: 0 })
            && returns.Any(r => r.Value is { } v && ArgIndex(v) == 0)
            && returns.All(r => r.Value is Const { Value: 0 } || (r.Value is { } v && ArgIndex(v) == 0));
    }

    private bool IsFieldAddressHelper(MachineFunction fn)
    {
        if (fn.Blocks.Count != 1 || AllCalls(fn).Any()) return false;
        if (AnyStatementMatches(fn, s => s is Store)) return false;

        var readsOffset = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 32, Address: var a } && IsOffsetFromArg(a, 1, layout.FieldOffset)));
        var readsParent = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 64, Address: var a } && IsOffsetFromArg(a, 1, layout.FieldParent)));
        if (!readsOffset || !readsParent) return false;

        var readsByvalBits = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 32, Address: Binary { Op: BinOp.Add, Right: Const c } }
                && c.Value == (ulong)(layout.ClassByvalArg + 8)));
        if (!readsByvalBits) return false;

        if (fn.Blocks[0].Statements.LastOrDefault() is not Return { Value: { } retVal }) return false;
        var defs = CollectDefines(fn);
        var hasArg0 = false;
        var hasHeaderAdjust = false;
        var visited = new HashSet<Variable>();
        void ScanReturnValue(Expr e, int depth)
        {
            if (depth > 12) return;
            foreach (var sub in ExprMap.Walk(e))
            {
                if (ArgIndex(sub) == 0) hasArg0 = true;
                if (sub is Const c && (c.Value == (ulong)(-layout.ObjectHeaderSize) || c.Value == (ulong)layout.ObjectHeaderSize))
                    hasHeaderAdjust = true;
                if (sub is Use u && defs.TryGetValue(u.Variable, out var dv) && visited.Add(u.Variable))
                    ScanReturnValue(dv, depth + 1);
            }
        }
        ScanReturnValue(retVal, 0);
        return hasArg0 && hasHeaderAdjust;
    }

    private bool IsGenericHasValueHelper(MachineFunction fn)
    {
        if (fn.Blocks.Count is < 2 or > 8 || AllCalls(fn).Any()) return false;
        if (AnyStatementMatches(fn, s => s is Store store && !IsStackAddress(store.Target))) return false;

        var readsByval = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 32, Address: var a } && IsOffsetFromArg(a, 0, layout.ClassByvalArg + 8)));
        var readsGeneric = AnyStatementMatches(fn, s => HasLoadAtOffset(s, layout.ClassGenericClass)
            && ExprMap.Operands(s).SelectMany(ExprMap.Walk).Any(e => e is Load { Address: var a } && IsOffsetFromArg(a, 0, layout.ClassGenericClass)));
        var readsBitflags = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 8, Address: var a } && IsOffsetFromArg(a, 0, layout.ClassBitflags1)));
        var readsArg1 = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Address: var a } && ArgIndex(a) == 1));
        return readsByval && readsGeneric && readsBitflags && readsArg1;
    }

    private bool IsAtomicReferenceBarrierHelper(MachineFunction fn, out bool isCompareExchange)
    {
        isCompareExchange = false;
        if (fn.Blocks.Count > 4) return false;
        var ordered = fn.Blocks.SelectMany(b => b.Statements).OfType<OrderedAccess>().ToArray();
        if (!ordered.Any(o => o.Stored is not null)) return false;
        var calls = AllCalls(fn).ToArray();
        if (calls.Length != 1 || calls[0] is not { Kind: CallKind.Direct, Target: Const t } || !IsCardMarkTarget(t.Value))
            return false;

        isCompareExchange = ordered.Any(o => o.Stored is Select);
        return true;
    }

    private bool IsUnboxAnyHelper(MachineFunction fn)
    {
        if (noReturn.IsNoReturn(fn.Entry) || fn.Blocks.Count is < 6 or > 32) return false;
        var readsByvalBits = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 32, Address: var a } && IsOffsetFromArg(a, 1, layout.ClassByvalArg + 8)));
        var readsNullableBit = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 8 or 16 or 32, Address: var a } && IsOffsetFromArg(a, 1, layout.ClassBitflags1)));
        var storesArg2 = AnyStatementMatches(fn, s => s is Store st && ArgIndex(st.Target) == 2);
        if (!readsByvalBits || !readsNullableBit || !storesArg2) return false;

        var calls = AllCalls(fn).Where(c => c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const).ToArray();
        var callsUnbox = calls.Any(c => c.Target is Const t && IsKnownKind(t.Value, HelperKind.Unbox));
        var callsIsInst = calls.Any(c => c.Target is Const t && (IsKnownKind(t.Value, HelperKind.IsInst)
            || (Lift(t.Value) is { } cf && IsIsInstHelper(cf, out _))));
        return callsUnbox && callsIsInst;
    }

    private bool IsConstrainedCallHelper(MachineFunction fn)
    {
        if (noReturn.IsNoReturn(fn.Entry) || fn.Blocks.Count is < 8 or > 32) return false;
        var readsByvalBits = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 32, Address: var a } && IsOffsetFromArg(a, 0, layout.ClassByvalArg + 8)));
        var readsMethodKlass = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load { Width: 64, Address: var a } && IsOffsetFromArg(a, 1, layout.MethodKlass)));
        var hasInvokerIndirectCall = AllCalls(fn).Any(c => c.Kind is CallKind.Indirect or CallKind.TailIndirect);
        if (!readsByvalBits || !readsMethodKlass || !hasInvokerIndirectCall) return false;

        return AllCalls(fn).Any(c => c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const t
            && IsKnownKind(t.Value, HelperKind.Box));
    }

    private bool IsInitMethodRgctxHelper(ulong address, MachineFunction fn, out ulong inflateTarget)
    {
        inflateTarget = 0;
        if (map.RegionOf(address) != CodeRegion.Runtime || noReturn.IsNoReturn(address)) return false;
        if (AnyStatementMatches(fn, s => s is Store st && !IsStackAddress(st.Target))) return false;
        if (!ReturnsArg0OnAllExits(fn)) return false;
        var calls = AllCalls(fn).Where(c => !IsLandingPadCall(fn, c)).ToArray();
        if (calls.Length != 1 || calls[0] is not { Kind: CallKind.Direct, Target: Const callee } call) return false;
        if (call.Arguments.Length < 1 || ArgIndex(call.Arguments[0]) != 0) return false;
        if (Lift(callee.Value) is not { } inner) return false;
        if (AnyStatementMatches(inner, s => HasLoadAtOffset(s, layout.ClassInitializationExceptionGCHandle))) return false;

        var defs = CollectDefines(inner);
        var readsRgctx = false;
        var readsGenericMethod = false;
        var comparesRgctxNull = false;
        foreach (var block in inner.Blocks)
            foreach (var stmt in block.Statements)
            {
                if (stmt is Branch br && IsZeroTestOfMethodField(br.Condition, layout.MethodRgctxData, defs))
                    comparesRgctxNull = true;
                foreach (var op in ExprMap.Operands(stmt))
                    foreach (var expr in ExprMap.Walk(op))
                    {
                        if (expr is Load { Width: 64, Address: var addr })
                        {
                            var a = UnwrapDefines(addr, defs, 6);
                            if (IsOffsetFromArg(a, 0, layout.MethodRgctxData)) readsRgctx = true;
                            if (IsOffsetFromArg(a, 0, layout.MethodGenericMethod)) readsGenericMethod = true;
                        }
                    }
            }
        if (!readsRgctx || !readsGenericMethod || !comparesRgctxNull) return false;
        inflateTarget = callee.Value;
        return true;
    }

    private bool IsZeroTestOfMethodField(Expr cond, int offset, Dictionary<Variable, Expr> defs)
    {
        var c = UnwrapDefines(cond, defs, 6);
        Expr? lhs = null;
        switch (c)
        {
            case Compare { Cond: Cond.Eq or Cond.Ne, Left: var l, Right: Const { Value: 0 } }:
                lhs = l;
                break;
            case TestFlags { Code: FlagCondition.Eq or FlagCondition.Ne, FlagsValue: var fl }
                when UnwrapDefines(fl, defs, 6) is Flags { Kind: FlagKind.Logic, Left: var flL, Right: var flR }
                    && (flR is null || Equals(UnwrapDefines(flL, defs, 6), UnwrapDefines(flR, defs, 6))):
                lhs = flL;
                break;
            case TestFlags { Code: FlagCondition.Eq or FlagCondition.Ne, FlagsValue: var fl }
                when UnwrapDefines(fl, defs, 6) is Flags { Kind: FlagKind.Sub, Left: var flL, Right: Const { Value: 0 } }:
                lhs = flL;
                break;
        }
        if (lhs is null) return false;
        return UnwrapDefines(lhs, defs, 6) is Load { Width: 64, Address: var addr }
            && IsOffsetFromArg(UnwrapDefines(addr, defs, 6), 0, offset);
    }

    private bool IsThreadStaticDataHelper(ulong address, MachineFunction fn, out ulong lookupTarget)
    {
        lookupTarget = 0;
        if (noReturn.IsNoReturn(address)) return false;
        if (AnyStatementMatches(fn, s => s is Store st && !IsStackAddress(st.Target))) return false;
        var calls = AllCalls(fn).Where(c => !IsLandingPadCall(fn, c)).ToArray();
        if (calls.Length != 1 || calls[0] is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const next } call)
            return false;
        if (call.Arguments.Length < 1) return false;
        var defs = CollectDefines(fn);
        var argExpr = StripIntWrap(UnwrapDefines(call.Arguments[0], defs, 6));
        if (argExpr is not Load { Width: 32, Address: var offAddr }
            || !IsOffsetFromArg(UnwrapDefines(offAddr, defs, 6), 0, layout.ClassThreadStaticFieldsOffset))
            return false;

        var resolvedLookup = ResolveThreadStaticLookup(next.Value);
        if (resolvedLookup == 0 || Lift(resolvedLookup) is not { } lookupFn || noReturn.IsNoReturn(resolvedLookup)) return false;
        if (AnyStatementMatches(lookupFn, s => s is Store st && !IsStackAddress(st.Target))) return false;

        var lookupCalls = AllCalls(lookupFn).Where(c => !IsLandingPadCall(lookupFn, c)).ToArray();
        Variable? tlsVar = null;
        var tlsCallCount = 0;
        foreach (var lc in lookupCalls)
        {
            var imp = ImportNameOf(lc.Target);
            if (imp is "TlsGetValue" or "pthread_getspecific")
            {
                tlsCallCount++;
                tlsVar = lc.Defines.FirstOrDefault();
            }
            else if (imp is not "GetLastError")
            {
                return false;
            }
        }
        if (tlsCallCount != 1 || tlsVar is null) return false;

        var returns = lookupFn.Blocks.SelectMany(b => b.Statements).OfType<Return>().ToArray();
        if (returns.Length == 0) return false;
        var ldefs = CollectDefines(lookupFn);
        foreach (var ret in returns)
        {
            if (ret.Value is null) return false;
            var rVal = UnwrapDefines(ret.Value, ldefs, 8);
            if (rVal is not Load { Width: 64, Address: var outerAddr }) return false;
            if (!TrySplitScaled8(UnwrapDefines(outerAddr, ldefs, 8), ldefs, out var outerBase, out var lowIdx)) return false;
            // 较早的运行时只有一级：线程对象里的一张表，按整个编号取。
            if (ArgIndex(StripIntWrap(UnwrapDefines(lowIdx, ldefs, 8))) == 0 && ReachedFrom(outerBase, tlsVar)) continue;
            if (!IsLowWord16OfArg0(lowIdx, ldefs)) return false;
            if (UnwrapDefines(outerBase, ldefs, 8) is not Load { Width: 64, Address: var innerAddr }) return false;
            if (!TrySplitScaled8(UnwrapDefines(innerAddr, ldefs, 8), ldefs, out var innerBase, out var highIdx)) return false;
            if (!IsHighWord16OfArg0(highIdx, ldefs)) return false;
            if (UnwrapDefines(innerBase, ldefs, 8) is not Use tlsUse || tlsUse.Variable != tlsVar) return false;
        }
        lookupTarget = resolvedLookup;
        return true;

        // 从线程局部存储的值出发，只经过固定偏移的读取。
        bool ReachedFrom(Expr value, Variable origin) => UnwrapDefines(value, ldefs, 8) switch
        {
            Use use => use.Variable == origin,
            Load { Width: 64 } load => ReachedFrom(UnwrapDefines(load.Address, ldefs, 8) is Binary { Op: BinOp.Add, Left: var inner, Right: Const } ? inner : load.Address, origin),
            _ => false,
        };
    }

    private ulong ResolveThreadStaticLookup(ulong start)
    {
        var cur = start;
        var seen = new HashSet<ulong>();
        for (var hop = 0; hop < 4 && seen.Add(cur); hop++)
        {
            if (map.At(cur) is not { } range || range.Start != cur || range.Region == CodeRegion.Plt)
                return 0;
            if (Lift(cur) is not { } fn) return 0;
            var calls = AllCalls(fn).Where(c => !IsLandingPadCall(fn, c)).ToArray();
            if (fn.Blocks.Count == 1 && calls is [{ Kind: CallKind.Tail, Target: Const next } tail] && map.At(next.Value)?.Region != CodeRegion.Plt)
            {
                var tdefs = CollectDefines(fn);
                if (tail.Arguments.Length < 1 || ArgIndex(UnwrapDefines(tail.Arguments[0], tdefs, 6)) != 0)
                    return 0;
                cur = next.Value;
                continue;
            }
            return cur;
        }
        return 0;
    }

    private static Expr StripIntWrap(Expr expr) => expr switch
    {
        Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate, Operand: var inner } => StripIntWrap(inner),
        Extract { Low: 0, Width: 32, Operand: var inner } => StripIntWrap(inner),
        _ => expr,
    };

    private static Expr StripIntWrapAndDefines(Expr expr, Dictionary<Variable, Expr> defs, int maxDepth = 8)
    {
        var cur = expr;
        for (var i = 0; i < maxDepth; i++)
        {
            var next = StripIntWrap(cur);
            if (next is Use u && defs.TryGetValue(u.Variable, out var dv))
            {
                cur = dv;
                continue;
            }
            if (ReferenceEquals(next, cur)) return cur;
            cur = next;
        }
        return cur;
    }

    private static bool TrySplitScaled8(Expr addr, Dictionary<Variable, Expr> defs, out Expr baseExpr, out Expr indexExpr)
    {
        baseExpr = null!;
        indexExpr = null!;
        if (addr is not Binary { Op: BinOp.Add, Left: var l, Right: var r }) return false;
        var lu = UnwrapDefines(l, defs, 6);
        var ru = UnwrapDefines(r, defs, 6);
        if (IsScaledBy8(ru, out var ri)) { baseExpr = lu; indexExpr = ri; return true; }
        if (IsScaledBy8(lu, out var li)) { baseExpr = ru; indexExpr = li; return true; }
        return false;
    }

    private static bool IsScaledBy8(Expr e, out Expr index)
    {
        index = null!;
        switch (e)
        {
            case Binary { Op: BinOp.Shl, Left: var l, Right: Const { Value: 3 } }:
                index = l;
                return true;
            default:
                return false;
        }
    }

    private bool IsHighWord16OfArg0(Expr expr, Dictionary<Variable, Expr> defs)
    {
        var e = StripIntWrapAndDefines(expr, defs);
        return e switch
        {
            Binary { Op: BinOp.LShr, Left: var l, Right: Const { Value: 16 } } => ArgIndex(StripIntWrapAndDefines(l, defs)) == 0,
            Extract { Low: 16, Width: 16, Operand: var inner } => ArgIndex(StripIntWrapAndDefines(inner, defs)) == 0,
            _ => false,
        };
    }

    private bool IsLowWord16OfArg0(Expr expr, Dictionary<Variable, Expr> defs)
    {
        var e = UnwrapDefines(expr, defs, 8);
        return e switch
        {
            Use { Width: 16 } low => ArgIndex(low) == 0,
            Ir.Convert { Kind: ConvKind.ZeroExtend, Operand: var z } => IsLowWord16OfArg0(z, defs),
            Ir.Convert { Kind: ConvKind.Truncate, Width: 16, Operand: var inner } => ArgIndex(StripIntWrapAndDefines(inner, defs)) == 0,
            _ => false,
        };
    }

    private bool ReturnsArg0OnAllExits(MachineFunction fn)
    {
        var returns = fn.Blocks.SelectMany(b => b.Statements).OfType<Return>().ToArray();
        return returns.Length > 0 && returns.All(r => r.Value is { } v && ArgIndex(v) == 0);
    }

    private bool IsExecutingAssemblyHelper(MachineFunction fn)
    {
        if (fn.Blocks.Count != 1) return false;
        if (AnyStatementMatches(fn, s => s is Store st && !IsStackAddress(st.Target))) return false;
        var calls = AllCalls(fn).ToArray();
        if (calls.Length != 1 || calls[0] is not { Kind: CallKind.Tail, Target: Const } tailCall) return false;

        // 依次解引用 MethodKlass -> ClassImage -> ImageAssembly 并将结果作为尾调首参。
        var defs = fn.Blocks[0].Statements.OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        Expr Unwrap(Expr e) => e is Use u && defs.TryGetValue(u.Variable, out var dv) ? Unwrap(dv) : e;

        if (tailCall.Arguments.Length < 1) return false;
        if (Unwrap(tailCall.Arguments[0]) is not Load { Width: 64, Address: var asmAddr }) return false;
        if (!IsOffsetFromNested(asmAddr, layout.ImageAssembly, out var imageExpr)) return false;
        if (Unwrap(imageExpr) is not Load { Width: 64, Address: var imgAddr }) return false;
        if (!IsOffsetFromNested(imgAddr, layout.ClassImage, out var klassExpr)) return false;
        return Unwrap(klassExpr) is Load { Width: 64, Address: var mkAddr } && IsOffsetFromArg(mkAddr, 0, layout.MethodKlass);
    }

    private static bool IsOffsetFromNested(Expr addr, int offset, out Expr baseExpr)
    {
        if (offset == 0)
        {
            baseExpr = addr;
            return true;
        }
        if (addr is Binary { Op: BinOp.Add, Left: var l, Right: Const c } && c.Value == (ulong)offset)
        {
            baseExpr = l;
            return true;
        }
        baseExpr = null!;
        return false;
    }

    // ───────── 瘦包装链与有限调用闭包 ─────────

    private IEnumerable<ulong> ThinChain(ulong address)
    {
        var seen = new HashSet<ulong>();
        var current = address;
        for (var i = 0; i < 6 && seen.Add(current); i++)
        {
            yield return current;
            if (ThinTarget(current) is not { } next) yield break;
            current = next;
        }
    }

    private bool ThinChainPreservesArgs(ulong[] chain, int argCount)
    {
        for (var i = 0; i + 1 < chain.Length; i++)
        {
            if (ThinForwardArgs(chain[i], chain[i + 1]) is not { } fwd || fwd.Length < argCount)
                return false;
            for (var a = 0; a < argCount; a++)
            {
                if (fwd[a] != a) return false;
            }
        }
        return true;
    }

    /// <summary>瘦跳板的最后一跳是 memset(第一个实参, 0, 第二个实参)，之前各跳原样转发这两个实参：il2cpp_codegen_initobj(指针, 长度)。</summary>
    private bool ForwardsZeroFill(ulong[] chain) => chain.Length >= 2 && ThinChainPreservesArgs(chain[..^1], 2)
        && ThinForwardArgs(chain[^2], chain[^1]) is [0, -1, 1, ..] && Lift(chain[^2]) is { } last
        && AllCalls(last).Single(c => !IsLandingPadCall(last, c)).Arguments[1] is Const { Value: 0 };

    private ulong? ThinTarget(ulong address)
    {
        if (map.At(address) is not { } range || range.Start != address || range.Region == CodeRegion.Plt)
            return null;
        if (Lift(address) is not { } fn || fn.Blocks.Count > 8 || HasBackEdge(fn))
            return null;

        // 含 Fence、条件分支（可能绕过被调函数）、原子访问或陷阱者不视为纯转发瘦跳板。
        if (AnyStatementMatches(fn, s => s is Fence or Branch or OrderedAccess or IndirectJump or Trap))
            return null;
        if (AnyStatementMatches(fn, s => s is Store st && !IsStackAddress(st.Target)))
            return null;

        var calls = AllCalls(fn).Where(c => !IsLandingPadCall(fn, c)).ToArray();
        if (calls.Length != 1) return null;
        if (calls[0] is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const callee } call)
            return null;

        // 若包含分支或非栈/非常量内存读取，要求首个实参原样透传或为常量，防止如 Array::GetValueImpl 误交汇 Box。
        var hasHeapLoad = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
            .Any(e => e is Load load && !IsStackAddress(load.Address) && load.Address is not Const));
        if ((fn.Blocks.Count > 1 || hasHeapLoad)
            && call.Arguments.Length >= 1
            && ArgIndex(call.Arguments[0]) is null
            && call.Arguments[0] is not Const)
        {
            return null;
        }

        return callee.Value;
    }

    /// <summary>从链首到 hop 的每一步都把前 count 个实参原样传下去；形状太复杂、看不出怎么传的不算换掉。</summary>
    private bool KeepsArguments(ulong[] chain, ulong hop, int count)
    {
        for (var i = 0; i + 1 < chain.Length && chain[i] != hop; i++)
            if (ThinCall(chain[i], chain[i + 1]) is var (function, call))
            {
                // 换宽度不算换掉：长度按 32 位传进来，扩展之后传下去。
                var definitions = CollectDefines(function);
                for (var k = 0; k < Math.Min(count, call.Arguments.Length); k++)
                    if (ArgIndex(StripIntWrapAndDefines(call.Arguments[k], definitions)) != k) return false;
            }
        return true;
    }

    private int[]? ThinForwardArgs(ulong address, ulong expectedCallee) => ThinCall(address, expectedCallee)?.Call.Arguments.Select(a => ArgIndex(a) ?? -1).ToArray();

    /// <summary>除了调用 expectedCallee 之外没有别的效果的函数，以及那次调用。</summary>
    private (MachineFunction Function, Call Call)? ThinCall(ulong address, ulong expectedCallee)
    {
        if (Lift(address) is not { } fn || fn.Blocks.Count > 8 || HasBackEdge(fn)) return null;
        if (AnyStatementMatches(fn, s => s is Fence or Branch or OrderedAccess or IndirectJump or Trap)) return null;
        if (AnyStatementMatches(fn, s => s is Store st && !IsStackAddress(st.Target))) return null;

        var calls = AllCalls(fn).Where(c => !IsLandingPadCall(fn, c)).ToArray();
        if (calls.Length != 1 || calls[0] is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const target } call)
            return null;
        return target.Value == expectedCallee ? (fn, call) : null;
    }

    private List<ulong> CollectClosure(ulong address, int maxDepth = ClosureDepth)
    {
        var result = new List<ulong>();
        var seen = new HashSet<ulong> { address };
        var frontier = new List<ulong> { address };
        for (var depth = 0; depth <= maxDepth && frontier.Count > 0 && result.Count < ClosureFunctionLimit; depth++)
        {
            var next = new List<ulong>();
            foreach (var f in frontier)
            {
                if (result.Count >= ClosureFunctionLimit) break;
                if (map.At(f) is not { } range || range.Start != f || range.Region == CodeRegion.Plt) continue;
                var fn = Lift(f);
                if (fn is null || fn.Blocks.Count > ClosureBlockLimit) continue;
                result.Add(f);
                foreach (var call in AllCalls(fn))
                {
                    if (call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
                        && seen.Add(target.Value))
                    {
                        next.Add(target.Value);
                    }
                }
            }
            frontier = next;
        }
        return result;
    }

    private HashSet<string> CollectExceptionNamesInClosure(ulong address, int maxDepth = ClosureDepth)
    {
        var closure = CollectClosure(address, maxDepth);
        foreach (var f in closure)
        {
            if (Lift(f) is not { } fn) continue;
            // 排除同时访问 arg0 的 MethodRgctxData 与 MethodGenericMethod 的泛型方法 RGCTX 初始化慢路径。
            var readsRgctx = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
                .Any(e => e is Load { Address: var a } && IsOffsetFromArg(a, 0, layout.MethodRgctxData)));
            var readsGenericMethod = AnyStatementMatches(fn, s => ExprMap.Operands(s).SelectMany(ExprMap.Walk)
                .Any(e => e is Load { Address: var a } && IsOffsetFromArg(a, 0, layout.MethodGenericMethod)));
            if (readsRgctx && readsGenericMethod)
                return [];
        }

        var names = new HashSet<string>(StringComparer.Ordinal);
        foreach (var f in closure)
        {
            if (Lift(f) is not { } fn) continue;
            foreach (var name in CollectExceptionNamesInFunction(fn))
                names.Add(name);
        }
        return names;
    }

    private HashSet<string> CollectExceptionNamesInFunction(MachineFunction fn)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        string? ns = null;
        string? exc = null;
        foreach (var block in fn.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is Call call)
                {
                    string? callNs = null, callExc = null;
                    foreach (var arg in call.Arguments)
                    {
                        if (arg is Const c && ImageStrings.CString(map.Image, c.Value) is { } s)
                        {
                            if (s == "System") callNs = s;
                            else if (IsExceptionTypeString(s)) callExc ??= s;
                        }
                    }
                    if (callNs is not null && callExc is not null)
                    {
                        names.Add($"{callNs}.{callExc}");
                        continue;
                    }
                }

                foreach (var op in ExprMap.Operands(stmt))
                {
                    foreach (var expr in ExprMap.Walk(op))
                    {
                        if (expr is Const c && ImageStrings.CString(map.Image, c.Value) is { } s)
                        {
                            if (s == "System") ns = s;
                            else if (IsExceptionTypeString(s)) exc ??= s;
                        }
                    }
                }
            }
        }
        if (ns is not null && exc is not null)
            names.Add($"{ns}.{exc}");
        return names;
    }

    private static bool IsExceptionTypeString(string s) =>
        s.EndsWith("Exception", StringComparison.Ordinal) && s.Length > "Exception".Length && s.All(char.IsAsciiLetterOrDigit);

    private bool ReachesManagedRaiseInClosure(ulong address, int maxDepth)
    {
        foreach (var f in CollectClosure(address, maxDepth))
        {
            if (f == raiseImpl) return true;
            if (Lift(f) is not { } fn) continue;
            foreach (var call in AllCalls(fn))
            {
                if (call is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }) continue;
                if (target.Value == raiseImpl) return true;
                if (fn.Blocks.Count <= 6 && (target.Value == cxxThrowHelper || ImportNameOf(target) is "__cxa_throw" or "_CxxThrowException"))
                    return true;
            }
        }
        return false;
    }

    private bool ReachesRaiseOrCxxThrowInClosure(ulong address)
    {
        foreach (var f in CollectClosure(address))
        {
            if (f == raiseImpl || f == cxxThrowHelper) return true;
            if (Lift(f) is not { } fn) continue;
            foreach (var call in AllCalls(fn))
            {
                if (call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
                {
                    if (target.Value == raiseImpl || target.Value == cxxThrowHelper) return true;
                    if (ImportNameOf(target) is "__cxa_throw" or "_CxxThrowException" or "RaiseException") return true;
                }
                else if (call is { Kind: CallKind.Indirect or CallKind.TailIndirect, Target: Load { Address: Const slot } }
                    && map.Image.Imports.TryGetValue(slot.Value, out var imp)
                    && StripVersion(imp) is "RaiseException" or "_CxxThrowException")
                {
                    return true;
                }
            }
        }
        return false;
    }

    // ───────── IR 提升与通用辅助 ─────────

    private MachineFunction? Lift(ulong address) => liftedCache.GetOrAdd(address, LiftCore);

    private MachineFunction? LiftCore(ulong address)
    {
        if (map.At(address) is not { } range || range.Start != address || range.Region == CodeRegion.Plt)
            return null;
        var fn = cfg.Build(address);
        if (fn.Blocks.Count == 0 || fn.Problems.Count > 0)
            return null;
        var dom = Dominators.Compute(fn);
        var retExpr = returnStorage is { } ret ? new Read(ret, ret.Width) : null;
        SsaBuilder.PrepareCalls(fn, conservativeCalls, retExpr, convention.StackPointer);
        SsaBuilder.Build(fn, dom, s => s.Bank is Bank.Gpr or Bank.Vec or Bank.Flags or Bank.Temp, conservativeCalls, convention.StackPointer);
        do
        {
            Propagate.Run(fn, dom, convention.StackPointer);
        }
        while (FoldConstantMemory(fn));
        return fn;
    }

    private bool FoldConstantMemory(MachineFunction function)
    {
        var changed = false;
        Expr? Fold1(Expr e)
        {
            if (e is not Load { Address: Const address } load || ConstantAt(address.Value, load.Width) is not { } value)
                return null;
            changed = true;
            return Expr.C(value, load.Width);
        }
        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var stmt = block.Statements[i];
                if (!ExprMap.Operands(stmt).SelectMany(ExprMap.Walk).Any(e => e is Load { Address: Const })) continue;
                block.Statements[i] = ExprMap.MapOperands(stmt, e => Fold.Simplify(ExprMap.Map(e, Fold1)));
            }
        }
        return changed;
    }

    private ulong? ConstantAt(ulong address, int width)
    {
        var image = map.Image;
        if (gotSection is not null && gotSection.Contains(address))
            return width == 64 && (address & 7) == 0 ? image.RelocatedPointer(address) : null;
        if (width is not (8 or 16 or 32 or 64)) return null;
        foreach (var section in constantSections)
        {
            if (!section.Contains(address) || address + (ulong)(width / 8) > section.Address + section.Size) continue;
            for (var a = address & ~7UL; a < address + (ulong)(width / 8); a += 8)
                if (image.RelocatedPointer(a) is not null) return null;
            var bytes = image.ReadUpTo(address, width / 8);
            if (bytes.Length != width / 8) return null;
            return width switch
            {
                8 => bytes[0],
                16 => BinaryPrimitives.ReadUInt16LittleEndian(bytes),
                32 => BinaryPrimitives.ReadUInt32LittleEndian(bytes),
                _ => BinaryPrimitives.ReadUInt64LittleEndian(bytes),
            };
        }
        return null;
    }

    private int? ArgIndex(Expr expr) => expr switch
    {
        Use { Variable: { Version: 0 } v } when argIndexByStorage.TryGetValue(v.Storage, out var idx) => idx,
        Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate, Operand: var inner } => ArgIndex(inner),
        _ => null,
    };

    private bool ReturnsArg0OnSomeExit(MachineFunction fn) =>
        fn.Blocks.SelectMany(b => b.Statements).OfType<Return>()
            .Any(r => r.Value is { } v && ArgIndex(v) == 0);

    private bool ReturnsArg0OnAnyExit(MachineFunction fn) =>
        fn.Blocks.SelectMany(b => b.Statements).OfType<Return>()
            .Any(r => r.Value is { } v && ArgIndex(v) == 0);

    private bool IsOffsetFromArg(Expr addr, int argIdx, int offset) => offset == 0
        ? ArgIndex(addr) == argIdx
        : addr is Binary { Op: BinOp.Add, Left: var l, Right: Const c } && c.Value == (ulong)offset && ArgIndex(l) == argIdx;

    private static bool IsOffsetFromValue(Expr addr, int offset) => offset != 0
        && addr is Binary { Op: BinOp.Add, Right: Const c } && c.Value == (ulong)offset;

    private static bool IsStackAddress(Expr addr) => addr switch
    {
        FrameAddress => true,
        Binary { Op: BinOp.Add or BinOp.Sub, Left: var l } => IsStackAddress(l),
        _ => false,
    };

    private static bool HasLoadAtOffset(Stmt stmt, int offset) =>
        ExprMap.Operands(stmt).SelectMany(ExprMap.Walk).Any(e => e is Load { Address: Binary { Op: BinOp.Add, Right: Const c } } && c.Value == (ulong)offset);

    private static bool AnyStatementMatches(MachineFunction fn, Func<Stmt, bool> predicate) =>
        fn.Blocks.Any(b => b.Statements.Any(predicate));

    private static IEnumerable<Call> AllCalls(MachineFunction fn) =>
        fn.Blocks.SelectMany(b => b.Statements).OfType<Call>();

    private bool IsLandingPadCall(MachineFunction fn, Call call)
    {
        if (call.Target is not Const target) return false;
        if (ImportNameOf(target) is { } name && ExceptionPlumbingImports.Contains(name))
            return true;
        return fn.Blocks.Any(b => b.IsLandingPad && b.Statements.Contains(call));
    }

    private string? ImportNameOf(Expr target)
    {
        if (target is Const c && map.At(c.Value) is { Region: CodeRegion.Plt, Import: { } pltName })
            return StripVersion(pltName);
        if (target is Load { Address: Const slot } && map.Image.Imports.TryGetValue(slot.Value, out var iatName))
            return StripVersion(iatName);
        return null;
    }

    private static string StripVersion(string name)
    {
        var at = name.IndexOf('@');
        return at > 0 ? name[..at] : name;
    }

    private static bool HasBackEdge(MachineFunction fn) =>
        fn.Blocks.Any(b => b.NormalSuccessors.Any(s => s.Index <= b.Index));

    private static string FormatChain(ulong[] chain, ulong stop) =>
        string.Join(" → ", chain.TakeWhile(h => h != stop).Append(stop).Select(h => $"0x{h:x}"));
}

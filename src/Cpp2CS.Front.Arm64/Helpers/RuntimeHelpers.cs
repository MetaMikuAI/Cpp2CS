using System.Collections.Concurrent;
using System.Collections.Frozen;

namespace Cpp2CS.Front.Arm64;

/// <summary>
/// 识别托管代码（il2cpp 节）调用的非托管目标（W6 提供者实现）。依据只用代码与符号事实，不读调试信息：
/// 1. PLT 导入名；
/// 2. il2cpp_* 导出：从导出与候选各自沿“细跳板”（首条为 B，或至多 8 条且只有一次调用的包装）前进，链路相交即同一实现；
/// 3. 异常：闭包内有函数以 ("System", "XxxException") C 字符串构造异常；若同时到达 Raise 则为 Throw，否则 GetException。
///    Throw 还要求函数本身不返回（没有 ret，也不以 B/BR 跳到会返回的函数）：会返回的是条件抛出（判空、越界、类型检查、icall 解析），
///    其中只认精确形态 "cbz x0 → 抛出 NRE；ret"（未内联的判空，NullCheck），其余记为 Unknown；
/// 4. 元数据槽位初始化：调用点以 X0 传槽地址，包装、完整解码发布函数和分派表均与独立具名实现核对。
/// 识别不出的目标保持 Unknown 并按调用点数排序报告，不按启发式强行命名。
/// </summary>
public sealed partial class RuntimeHelpers : IHelperIdentityProvider, IHelperDirectory
{
    private const int ThinLimit = 8;
    private const int ClosureDepth = 4;
    private const int ClosureFunctionLimit = 96;
    private const int ExceptionWrapperLimit = 24;

    private static readonly (string Export, HelperKind Kind)[] ExportKinds =
    [
        ("il2cpp_object_new", HelperKind.ObjectNew),
        ("il2cpp_array_new_specific", HelperKind.NewArray),
        ("il2cpp_array_new_full", HelperKind.NewArrayFull),
        ("il2cpp_value_box", HelperKind.Box),
        ("il2cpp_object_unbox", HelperKind.Unbox),
        ("il2cpp_runtime_class_init", HelperKind.ClassInit),
        ("il2cpp_raise_exception", HelperKind.Raise),
        ("il2cpp_gc_wbarrier_set_field", HelperKind.WriteBarrier),
        ("il2cpp_class_is_assignable_from", HelperKind.IsAssignableFrom),
        ("il2cpp_object_get_virtual_method", HelperKind.VirtualMethodLookup),
        ("il2cpp_string_new_len", HelperKind.StringNew),
    ];

    private readonly CodeMap map;
    private readonly CodeScan scan;
    private readonly RuntimeStructLayout layout;
    private readonly IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall;
    private readonly Func<ulong, bool>? isRegistered;
    private readonly Dictionary<ulong, (HelperKind Kind, string Export, int Depth)> exportChains = new();
    private Dictionary<ulong, RuntimeHelper>? mutableHelpers = new();
    private FrozenDictionary<ulong, RuntimeHelper>? frozenHelpers;
    private readonly ConcurrentDictionary<ulong, RuntimeHelper> internalCalls = new();
    private readonly ConcurrentDictionary<ulong, bool> importResolvers = new();
    private bool initialized;

    public string Name => "arm64-structural";
    public bool IsFrozen => frozenHelpers is not null;
    public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers => (IReadOnlyDictionary<ulong, RuntimeHelper>?)frozenHelpers ?? mutableHelpers!;

    public RuntimeHelpers(CodeMap map, CodeScan scan, RuntimeStructLayout layout,
        IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall, Func<ulong, bool>? isRegistered = null)
    {
        this.map = map;
        this.scan = scan;
        this.layout = layout;
        this.slotAddressesBeforeCall = slotAddressesBeforeCall;
        this.isRegistered = isRegistered;
        staticFieldsOffset = FindStaticFieldsOffset();
    }

    public RuntimeHelper? At(ulong address)
    {
        if (Helpers.TryGetValue(address, out var known)) return known;
        if (!initialized || isRegistered is null || isRegistered(address)) return null;
        if (map.At(address) is not { } fn || fn.Start != address) return null;
        return InternalCall(address);
    }

    /// <summary>冻结对外可见的 helper 目录；冻结后禁止再写入，只读供并行恢复查询。</summary>
    public void Freeze()
    {
        if (frozenHelpers is not null) return;
        EnsureInitialized();
        frozenHelpers = mutableHelpers!.ToFrozenDictionary();
        mutableHelpers = null;
    }

    /// <summary>运行时模板内部的调用也沿导出链和指令形态识别，不要求它被托管函数直接调用；结果仅存私有缓存，不改写对外可见的 <see cref="Helpers"/>。</summary>
    public RuntimeHelper InternalCall(ulong address)
    {
        EnsureInitialized();
        return internalCalls.GetOrAdd(address, a => WithPrototype(Classify(a, 0)));
    }

    public IReadOnlyDictionary<ulong, RuntimeHelper> Identify(IReadOnlyDictionary<ulong, int> callSites)
    {
        if (frozenHelpers is not null)
            throw new InvalidOperationException("helper 目录已冻结，禁止在事实阶段结束后写入。");
        EnsureInitialized();
        var batch = new Dictionary<ulong, RuntimeHelper>(callSites.Count);
        foreach (var (target, count) in callSites)
        {
            var helper = WithPrototype(Classify(target, count));
            mutableHelpers![target] = helper;
            batch[target] = helper;
        }
        return batch;
    }

    /// <summary>
    /// targets：托管代码调用的、没有托管所有者的目标及调用点数；slotAddressesBeforeCall：目标 → BL 前实际将已知元数据槽地址写入 X0 的次数。
    /// </summary>
    public static RuntimeHelpers Identify(CodeMap map, CodeScan scan, RuntimeStructLayout layout,
        IReadOnlyDictionary<ulong, int> targets, IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall,
        Func<ulong, bool>? isRegistered = null)
    {
        var result = new RuntimeHelpers(map, scan, layout, slotAddressesBeforeCall, isRegistered);
        result.Identify(targets);
        return result;
    }

    private void EnsureInitialized()
    {
        if (initialized) return;
        initialized = true;
        CardMark = FindCardMark();
        BuildExportChains();
        classLayoutInitializer = FindClassLayoutInitializer();
        (interfaceSlowPath, genericVirtualResolver) = DispatchTargets();
        FindMetadataDecoders(slotAddressesBeforeCall.Keys);
    }

    private RuntimeHelper WithPrototype(RuntimeHelper helper) =>
        helper.Kind is HelperKind.NewArray or HelperKind.NewArrayFull or HelperKind.Unbox or HelperKind.Raise
            ? helper with { Prototype = ExportPrototype(helper) }
            : helper;

    // 与导出链相交只证明目标实现有关联。包装可能补参数或变更其含义，先核实调用入口。
    private HelperPrototype? ExportPrototype(RuntimeHelper helper)
    {
        var export = helper.Kind switch
        {
            HelperKind.NewArray => "il2cpp_array_new_specific",
            HelperKind.NewArrayFull => "il2cpp_array_new_full",
            HelperKind.Unbox => "il2cpp_object_unbox",
            _ => "il2cpp_raise_exception",
        };
        if (!map.Image.Exports.TryGetValue(export, out var address)) return null;
        if (DirectBody(address) is not { } api || DirectBody(helper.Address) is not { } entry) return null;
        ulong? Branch(ulong pc, bool call) => map.Word(pc) is { } w && (call ? A64.IsBl(w) : A64.IsB(w))
            ? DirectBody(A64.Imm26Target(w, pc)) : null;
        switch (helper.Kind)
        {
            case HelperKind.NewArray:
                // ArrayNewSpecific 将标量长度收窄为 uint32，再尾调同一数组分配实现。
                return entry == api || map.Word(entry) == 0x2a0103e1 && Branch(entry + 4, false) == api ? new(OpKind.NewArray, 2, true) : null;
            case HelperKind.NewArrayFull:
                if (entry == api) return new(OpKind.NewArray, 3, true);
                // GenArrayNew(klass, lengths) 在跳板内写入 NULL lower_bounds。
                return map.Word(entry) == 0xaa1f03e2 && Branch(entry + 4, false) == api ? new(OpKind.NewArray, 2, true) : null;
            case HelperKind.Unbox:
                // il2cpp_object_unbox(obj) 返回盒内地址，不接收期望类。
                return entry == api ? new(OpKind.Unbox, 1, true) : null;
            default:
                if (entry == api) return new(OpKind.Throw, 1, false);
                // 导出 API 转入 VM Raise(ex, NULL)；codegen Raise 在同一实现之前清空 ex 的栈记录并转传 x1。
                if (RaiseImplementation(api) is not { } vm) return null;
                return entry == vm || map.Word(entry) == 0xf81f0ffe && map.Word(entry + 4) == 0xa903fc1f && Branch(entry + 8, true) == vm
                    ? new(OpKind.Throw, 2, false) : null;
        }
    }

    private void BuildExportChains()
    {
        var exports = map.Image.Exports;
        var semantic = ExportKinds.ToDictionary(e => e.Export, e => e.Kind);
        foreach (var (name, address) in exports)
        {
            if (!name.StartsWith("il2cpp_", StringComparison.Ordinal)) continue;
            var kind = semantic.GetValueOrDefault(name, HelperKind.Export);
            var depth = 0;
            foreach (var hop in Chain(address))
            {
                // 语义导出优先于一般导出；同为语义导出时取离导出更近者
                if (!exportChains.TryGetValue(hop, out var existing) || (existing.Kind == HelperKind.Export && kind != HelperKind.Export)
                    || (existing.Kind != HelperKind.Export && kind != HelperKind.Export && depth < existing.Depth))
                    exportChains[hop] = (kind, name, depth);
                depth++;
            }
        }
    }

    /// <summary>沿细跳板前进：入口即 B，或至多 ThinLimit 条且恰有一次调用/尾调用、无其他引用的包装。</summary>
    private IEnumerable<ulong> Chain(ulong address)
    {
        var seen = new HashSet<ulong>();
        var current = address;
        for (var i = 0; i < 6 && seen.Add(current); i++)
        {
            yield return current;
            if (Thin(current) is not { } next) yield break;
            current = next;
        }
    }

    private ulong? Thin(ulong address)
    {
        // 导出跳板可以没有独立的展开表入口，首条无条件跳转仍给出完整的目标证据。
        if (map.Word(address) is { } first && A64.IsB(first)) return A64.Imm26Target(first, address);
        var index = map.EntryIndex(address);
        if (index < 0) return null;
        var function = map.Functions[index];
        if (function.Size > ThinLimit * 4) return null;
        // 导出 API 外层常有 catch(...) 落地块，其中的 __cxa_begin_catch/__cxa_end_catch/terminate 不算包装的调用
        var refs = scan.Of(index).ToArray().Where(r => !IsExceptionPlumbing(r.Target)).ToArray();
        return refs.Length == 1 && refs[0].Kind is RefKind.Call or RefKind.TailCall ? refs[0].Target : null;
    }

    private bool IsExceptionPlumbing(ulong target) =>
        map.At(target) is { Region: CodeRegion.Plt, Import: { } name } && (name.StartsWith("__cxa_", StringComparison.Ordinal) || name.Contains("terminate", StringComparison.Ordinal));

    private string? ImportAt(ulong target) => map.At(target) is { Region: CodeRegion.Plt, Import: var name } ? name : null;

    /// <summary>函数内的指令字（勘误补丁已还原）。</summary>
    private IEnumerable<(ulong Pc, uint Word)> Words(ulong address, int limit)
    {
        var function = map.At(address);
        if (function is null) yield break;
        for (var pc = function.Start; pc < function.End && pc < function.Start + (ulong)limit * 4; pc += 4)
            if (map.Word(pc) is { } w) yield return (pc, w);
    }

    private IEnumerable<ulong> CallsOf(ulong address)
    {
        var index = map.EntryIndex(address);
        if (index < 0) return [];
        return scan.Of(index).ToArray().Where(r => r.Kind is RefKind.Call or RefKind.TailCall).Select(r => r.Target);
    }

    private HelperKind KindAt(ulong address)
    {
        foreach (var hop in Chain(address))
            if (exportChains.TryGetValue(hop, out var e)) return e.Kind;
        return HelperKind.Unknown;
    }

    // GenericMethod::GetGenericVirtualMethod(slot,requested) 将 slot 定义、class_inst、requested.method_inst
    // 组成三指针键并传给 GetMethod(key,true)。只归零该 BL 的重定位，指令、两个分支、返回和其他字节均需匹配。
    private bool GenericMethodKey(ulong entry) => GenericMethodKey(entry, map.Image, map.At, map.Word);

    internal static bool GenericMethodKey(ulong entry, ImageDocument image, Func<ulong, CodeFunction?> rangeAt, Func<ulong, uint?> wordAt)
    {
        return MatchRuntimeBody(entry, 72, [56], "8C8BC166B331D1BCEFE1ABA7B4DF7F32430CEF5A15D414386D8463E8DFA5F853",
            image, rangeAt, wordAt) is [var lookup]
            && lookup != entry;
    }

    // 仅归零已经验证为 BL 的重定位；返回每个真实被调目标供具体契约独立验证。
    private ulong[]? MatchRuntimeBody(ulong entry, int size, ReadOnlySpan<int> offsets, string digest) =>
        MatchRuntimeBody(entry, size, offsets, digest, map.Image, map.At, map.Word);

    private static ulong[]? MatchRuntimeBody(ulong entry, int size, ReadOnlySpan<int> offsets, string digest,
        ImageDocument image, Func<ulong, CodeFunction?> rangeAt, Func<ulong, uint?> wordAt)
    {
        if (rangeAt(entry) is not { Region: CodeRegion.Runtime, ExceptionRegions.Length: 0 } body || body.Start != entry
            || body.Size != (ulong)size || image.HasStartupWrite(entry, size)) return null;
        var bytes = image.ReadUpTo(entry, size).ToArray();
        if (bytes.Length != size) return null;
        var targets = new ulong[offsets.Length];
        for (var i = 0; i < offsets.Length; i++)
        {
            var pc = entry + (ulong)offsets[i];
            if (wordAt(pc) is not { } call || !A64.IsBl(call)) return null;
            var target = A64.Imm26Target(call, pc);
            if (rangeAt(target) is not { Region: CodeRegion.Runtime } callee || callee.Start != target) return null;
            targets[i] = target;
            bytes.AsSpan(offsets[i], 4).Clear();
        }
        return System.Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(bytes)) == digest ? targets : null;
    }

    // 只穿过首条就是无条件跳转的入口，保证进入目标时仍使用原实参。
    public ulong? DirectBody(ulong entry)
    {
        var seen = new HashSet<ulong>();
        while (seen.Add(entry) && map.Word(entry) is { } word)
        {
            if (!A64.IsB(word)) return entry;
            entry = A64.Imm26Target(word, entry);
        }
        return null;
    }

    /// <summary>结构规则：只依赖精确偏移与固定指令序列，命中的都写明依据。</summary>
    private (HelperKind Kind, string? Detail, string Evidence)? Structural(ulong target, ulong[] chain)
    {
        var body = chain[^1];
        var words = Words(body, 64).Select(x => x.Word).ToArray();
        if (words is [A64.DmbIsh, var ret] && A64.IsRet(ret)) return (HelperKind.MemoryBarrier, null, "函数体为 dmb ish; ret");
        if (genericVirtualResolver is { } resolver && DirectBody(target) == resolver)
            return (HelperKind.GenericVirtualResolver, null, "有名虚方法查询的泛型尾调用目标，按两个 MethodInfo 组装方法实例");
        if (interfaceSlowPath is { } slow && DirectBody(target) == slow)
            return (HelperKind.InterfaceLookup, null, $"具名虚方法查询的同一对象、接口与 ushort 槽：空表/扫描耗尽调用 0x{slow:x}；返回值与快路径的 VirtualInvokeData 合流并提供 MethodInfo");
        var calls = CallsOf(body).ToArray();
        if (calls.Length == 3 && DirectBody(target) == body && ReferencePredicate(body))
            return (HelperKind.ReferenceOrContainsReferences, null, "从 MethodInfo 读取唯一方法实参，引用返回 true；值类型初始化布局后取 has_references");
        if (ExecutingAssemblyBody(target))
            return (HelperKind.ExecutingAssembly, null,
                $"读取 MethodInfo+0x{layout.MethodKlass:x} klass、Il2CppClass+0x{layout.ClassImage:x} image、Il2CppImage+0x{layout.ImageAssembly:x} assembly 后尾调用取反射对象");
        if (map.At(body) is { ExceptionRegions.Length: 0 } valueRange && valueRange.Start == body
            && valueRange.Size == 60 && GenericHasValueBody(words))
            return (HelperKind.GenericHasValue, null, "完整函数按 byval_arg 值类型位、generic_class 和 nullabletype 位检查引用或 Nullable.hasValue");
        if (map.At(body) is { ExceptionRegions.Length: 0 } constrainedRange && constrainedRange.Start == body)
        {
            var longer = Words(body, 72).Select(x => x.Word).ToArray();
            if (ConstrainedCallBody(longer))
                return (HelperKind.ConstrainedCall, null, "按 byval_arg 值类型位分支：引用经 objBuffer 取对象并查找虚方法，值类型按声明类判断直接调用或装箱到 boxBuffer，最后尾调用 invoker_method");
            if (DirectBody(target) == body && UnboxAnyBody(longer))
                return (HelperKind.UnboxAny, null, "按 byval_arg 值类型位分支：引用做实例检查后写入 storage，值类型比较 element_class 后取盒内地址，Nullable 写入 storage");
        }
        if (map.At(body) is { ExceptionRegions.Length: 0 } range && range.Start == body
            && CheckedByteArrayBody(words) && calls is [var bounds] && bounds != target
            && InternalCall(bounds) is { Kind: HelperKind.Throw, Detail: "System.IndexOutOfRangeException" })
            return (HelperKind.ReadByteArray, null, "完整函数按数组长度检查下标，越界时抛出 IndexOutOfRangeException，否则读取一个字节并返回");
        // ARM64 引用 CAS：独占读写重试、完整屏障、GC 写屏障，最后返回交换前的引用。
        if (words is [0xa9bf4ffe, 0xc85ffc08, 0xeb02011f, 0x540000a1, 0xc809fc01, 0x35ffff89,
            0x52800029, 0x14000003, 0xd5033f5f, 0x2a1f03e9, 0xd5033bbf, 0x7100013f, 0x9a881053,
            var barrierCall, 0xaa1303e0, 0xa8c14ffe, 0xd65f03c0]
            && chain.SkipLast(1).All(hop => map.Word(hop) is { } jump && A64.IsB(jump))
            && A64.IsBl(barrierCall) && calls is [var writeBarrier] && BarrierAt(writeBarrier) is { Destination: 0, StoredValue: null })
            return (HelperKind.CompareExchangeReference, null, "ldaxr/stlxr 比较交换重试；dmb ish；GC 写屏障；返回旧引用");
        var imports = calls.Select(ImportAt).Where(n => n is not null).ToArray();
        // 证明传给 __cxa_throw 的就是入口 x0 指向的托管异常。RTTI 名或不返回本身不能说明异常的来源。
        if (RethrowsInput(body, words) && chain.SkipLast(1).All(ForwardsException))
            return (HelperKind.Rethrow, null, "以无析构回调的 Il2CppExceptionWrapper 重新抛出原实参 x0");
        if (words is [0xf81f0ffe, var begin, var terminate] && A64.IsBl(begin) && A64.IsBl(terminate)
            && imports is ["__cxa_begin_catch", var stop] && stop!.Contains("terminate", StringComparison.Ordinal) && DirectBody(target) == body)
            return (HelperKind.Terminate, null, "将入口 x0 交给 __cxa_begin_catch 后调用 std::terminate");
        if (DirectBody(target) == body && References(body, "_Unwind_Resume") && References(body, "_Unwind_Resume() can't return") && !CanReturn(body, 2))
            return (HelperKind.UnwindResume, null, "不返回的 libunwind 入口同时引用自身名与恢复展开失败的精确诊断");
        if (InitializesClassLayout(target))
            return (HelperKind.InitializedTypeInfo, null, $"同一 klass 传给具名用点确定的初始化实现 0x{classLayoutInitializer:x}；异常句柄非零时取异常重抛，正常返回原 klass");
        // cbz x0, ...（0xB4000000 | imm19 << 5 | Rt=0）出现在前 6 条：空对象直接返回
        if (calls.Length >= 1 && KindAt(calls[0]) == HelperKind.IsAssignableFrom && words.Take(6).Any(w => (w & 0xFF00001F) == 0xB4000000))
            return (HelperKind.IsInst, null, $"空对象直接返回，否则调用 is_assignable_from 实现 0x{calls[0]:x}");
        // parent 与 offset 必须来自 x1(FieldInfo)，使仅接受 x0(FieldInfo) 的静态字段访问器保留独立语义。
        if (map.At(body) is { Region: CodeRegion.Runtime, ExceptionRegions.Length: 0, Size: 32 } fieldBody && fieldBody.Start == body
            && words is [0xf9400828, 0xb9801829, 0xb9402908, 0x8b090009, 0xd100412a, 0x7100011f, 0x9a8aa120, 0xd65f03c0]
            && chain.All(h => h == body || map.Word(h) is { } word && A64.IsB(word)))
            return (HelperKind.FieldAddress, null, $"读取 FieldInfo+0x{layout.FieldOffset:x} offset 加到对象地址（值类型扣除对象头）");
        return null;
    }

    private ulong? interfaceSlowPath, genericVirtualResolver;

    /// <summary>ldr xA, [x0, #klass]; ldr xB, [xA, #image]; ldr x0, [xB, #assembly]; b 实现。</summary>
    private bool ExecutingAssemblyBody(ulong address)
    {
        if (map.Word(address) is not { } klass || map.Word(address + 4) is not { } image || map.Word(address + 8) is not { } assembly
            || map.Word(address + 12) is not { } tail) return false;
        static bool Load(uint w, int from, int offset) => A64.IsUnsignedOffsetAccess(w) && (w & 0x04000000) == 0 && !A64.IsStore(w)
            && A64.AccessSize(w) == 8 && A64.Rn(w) == from && (int)A64.AccessOffset(w) == offset;
        return Load(klass, 0, layout.MethodKlass) && Load(image, A64.Rd(klass), layout.ClassImage)
            && Load(assembly, A64.Rd(image), layout.ImageAssembly) && A64.Rd(assembly) == 0 && A64.IsB(tail);
    }

    private bool ForwardsException(ulong entry) => map.Word(entry) is { } first && (A64.IsB(first)
        || Words(entry, 3).Select(x => x.Word).ToArray() is [0xf81f0ffe, var call] && A64.IsBl(call));

    private bool RethrowsInput(ulong entry, uint[] words)
    {
        if (words is not [0xa9bf4ffe, 0xaa0003f3, 0x52800100, var alloc, var page, var offset, 0xaa1f03e2, 0xf9000013, var raise]
            || !A64.IsBl(alloc) || ImportAt(A64.Imm26Target(alloc, entry + 12)) != "__cxa_allocate_exception"
            || !A64.IsBl(raise) || ImportAt(A64.Imm26Target(raise, entry + 32)) != "__cxa_throw"
            || !A64.IsAdrp(page) || A64.Rd(page) != 1 || !A64.IsAddImmediate64(offset) || A64.Rd(offset) != 1 || A64.Rn(offset) != 1)
            return false;
        return ExceptionFacts.TypeName(map.Image, A64.AdrpPage(page, entry + 16) + A64.AddImmediate(offset)) == ExceptionFacts.WrapperName;
    }

    /// <summary>动态库解析器分别报告库和入口查找失败，并支持当前进程域中的动态符号。只穿过不改变实参的尾跳。</summary>
    public bool IsImportResolver(ulong entry) => importResolvers.GetOrAdd(entry, target => DirectBody(target) is { } body
        && References(body, "__InternalDynamic") && References(body, "Unable to load DLL '")
        && References(body, "Unable to find an entry point named '") && References(body, "'. Tried the following entry points: "));

    private bool References(ulong address, string text)
    {
        var index = map.EntryIndex(address);
        if (index < 0) return false;
        foreach (var r in scan.Of(index))
            if (r.Kind == RefKind.Address && CString(map.Image, r.Target) == text) return true;
        return false;
    }

    private RuntimeHelper Classify(ulong target, int calls)
    {
        var function = map.At(target);
        if (function?.Region == CodeRegion.Plt)
            return new(target, HelperKind.Import, function.Import, "PLT 导入", calls);
        foreach (var (name, address) in map.Image.Exports)
            if (address == target)
            {
                var kind = ExportKinds.FirstOrDefault(e => e.Export == name).Kind;
                if (kind == HelperKind.WriteBarrier) return BarrierHelper(name);
                return new(target, kind == HelperKind.Unknown ? HelperKind.Export : kind, name, "导出地址", calls);
            }

        var chain = Chain(target).ToArray();
        foreach (var hop in chain)
            if (exportChains.TryGetValue(hop, out var e))
            {
                if (e.Kind == HelperKind.WriteBarrier) return BarrierHelper(null);
                if (e.Kind == HelperKind.ClassInit)
                    return ClassConstructorEntry(target, map.Image.Exports[e.Export])
                        ? new(target, e.Kind, null, "原 x0 直达已知类构造实现，或经同一 klass 的完成位检查后尾调", calls)
                        : new(target, HelperKind.Unknown, null, "进入类构造实现前的实参、控制流或副作用未经证明", calls);
                return new(target, e.Kind, e.Kind == HelperKind.Export || e.Kind == HelperKind.VirtualMethodLookup ? e.Export : null,
                    $"跳板链 {string.Join(" → ", chain.TakeWhile(h => h != hop).Append(hop).Select(h => $"0x{h:x}"))} 与导出 {e.Export} 相交", calls);
            }
        // 没有独立展开表项的参数搬运跳板不在 Thin 的调用索引内。
        if (BarrierAt(target) is { } wrapper)
            return BarrierHelper(null, wrapper);
        foreach (var hop in chain.Skip(1))
            if (map.At(hop) is { Region: CodeRegion.Plt } plt)
                return new(target, HelperKind.Import, plt.Import, $"跳板链到达 PLT 导入 {plt.Import}", calls);

        if (Structural(target, chain) is { } structural)
            return new(target, structural.Kind, structural.Detail, structural.Evidence, calls);

        if (MetadataEntry(target) is { } metadata && metadataDecoders.Contains(metadata.Decoder))
            return new(target, HelperKind.InitMetadata, null, $"X0 槽地址；完整令牌解码与发布 0x{metadata.Decoder:x}；" +
                (metadata.Returns ? "尾跳返回已解析的值" : "返回前执行全内存屏障，void ABI"), calls) { ReturnsInitializedMetadata = metadata.Returns };

        var closure = Closure(target);
        var exceptions = function is { Size: <= ExceptionWrapperLimit * 4 } ? closure.Select(ExceptionName).Where(n => n is not null).Distinct().ToArray() : [];
        if (exceptions.Length == 1)
        {
            var raises = closure.Any(f => exportChains.TryGetValue(f, out var e) && e.Kind == HelperKind.Raise);
            if (raises && CanReturn(target, 2))
            {
                var head = Words(target, 2).Select(x => x.Word).ToArray();
                // cbz x0, 抛出路径；ret
                if (exceptions[0] == "System.NullReferenceException" && head is [var cbz, var ret] && (cbz & 0xFF00001F) == 0xB4000000 && A64.IsRet(ret))
                    return new(target, HelperKind.NullCheck, null, "cbz x0 → 抛出 NullReferenceException，否则 ret（未内联的判空）", calls);
                return new(target, HelperKind.Unknown, null,
                    $"闭包内以 C 字符串构造 {exceptions[0]} 并到达 il2cpp_raise_exception，但函数可以返回（条件抛出）", calls);
            }
            return new(target, raises ? HelperKind.Throw : HelperKind.GetException, exceptions[0],
                $"闭包内以 C 字符串 (\"System\", \"{exceptions[0]![7..]}\") 构造异常{(raises ? "并到达 il2cpp_raise_exception" : "")}", calls);
        }
        return new(target, HelperKind.Unknown, null,
            exceptions.Length > 1 ? $"闭包内有多个异常名：{string.Join("、", exceptions)}" : "没有可用证据", calls);

        RuntimeHelper BarrierHelper(string? name, WriteBarrierContract? proven = null)
        {
            if ((proven ?? BarrierAt(target)) is not { } barrier)
                return new(target, HelperKind.Unknown, null, "与 GC 导出链相交，但没有证明本入口的写入与通知语义", calls);
            var behavior = barrier.StoredValue is { } register ? $"*x{barrier.Destination} = x{register} 并通知 GC" : $"只通知 GC，位置来自 x{barrier.Destination}";
            return new(target, HelperKind.WriteBarrier, name, $"{behavior}；尾转移至已证位图实现 0x{CardMark:x}", calls)
                { Barrier = name is null ? barrier : barrier with { Receiver = 0 } };
        }
    }

    /// <summary>函数可能返回：含 ret 或 BR，或以 B 跳出自身范围到可能返回的函数（depth 用尽时按可能返回处理）。</summary>
    private bool CanReturn(ulong address, int depth)
    {
        if (map.At(address) is not { } function) return true;
        foreach (var (pc, word) in Words(address, 256))
        {
            if (A64.IsRet(word) || A64.IsBr(word)) return true;
            if (A64.IsB(word) && A64.Imm26Target(word, pc) is var target && !function.Contains(target) && (depth == 0 || CanReturn(target, depth - 1))) return true;
        }
        return false;
    }

    /// <summary>从 address 出发，经直接调用与尾调用可达的小函数集合（含自身），深度与规模受限。</summary>
    private List<ulong> Closure(ulong address)
    {
        var result = new List<ulong>();
        var seen = new HashSet<ulong> { address };
        var frontier = new List<ulong> { address };
        for (var depth = 0; depth <= ClosureDepth && frontier.Count > 0; depth++)
        {
            var next = new List<ulong>();
            foreach (var f in frontier)
            {
                var index = map.EntryIndex(f);
                if (index < 0) continue;
                result.Add(f);
                if (map.Functions[index].Size > ClosureFunctionLimit * 4) continue;
                foreach (var r in scan.Of(index))
                    if (r.Kind is RefKind.Call or RefKind.TailCall && seen.Add(r.Target)) next.Add(r.Target);
            }
            frontier = next;
        }
        return result;
    }

    private string? ExceptionName(ulong address)
    {
        var index = map.EntryIndex(address);
        if (index < 0) return null;
        string? ns = null, name = null;
        foreach (var r in scan.Of(index))
        {
            if (r.Kind != RefKind.Address) continue;
            var text = CString(map.Image, r.Target);
            if (text == "System") ns = text;
            else if (text is not null && text.EndsWith("Exception", StringComparison.Ordinal) && text.All(char.IsAsciiLetterOrDigit)) name ??= text;
        }
        return ns is not null && name is not null ? $"{ns}.{name}" : null;
    }

    internal static string? CString(ImageDocument image, ulong address) =>
        image.SectionAt(address)?.Name == ".rodata" ? image.ReadAsciiZ(address, 128) : null;
}

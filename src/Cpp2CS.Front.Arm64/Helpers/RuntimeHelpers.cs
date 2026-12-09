using System.Collections.Concurrent;

namespace Cpp2CS.Front.Arm64;

/// <summary>
/// ARM64 运行时辅助函数身份提供者（W6 实现）：识别托管代码调用的非托管目标。
/// 依据：PLT 导入、il2cpp_* 导出跳板链、固定结构与指纹、元数据槽位解码器、异常构造闭包。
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
    private readonly Dictionary<ulong, (HelperKind Kind, string Export, int Depth)> exportChains = new();
    private readonly ConcurrentDictionary<ulong, RuntimeHelper> helpers = new();
    private readonly ConcurrentDictionary<ulong, bool> importResolvers = new();
    private bool initialized;

    public string Name => "arm64-structural";
    public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers => helpers;

    public RuntimeHelpers(CodeMap map, CodeScan scan, RuntimeStructLayout layout, IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall)
    {
        this.map = map;
        this.scan = scan;
        this.layout = layout;
        this.slotAddressesBeforeCall = slotAddressesBeforeCall;
        staticFieldsOffset = FindStaticFieldsOffset();
    }

    public RuntimeHelper? At(ulong address) => helpers.GetValueOrDefault(address);

    /// <summary>运行时模板内部的调用也沿导出链和指令形态识别，不要求它被托管函数直接调用。</summary>
    public RuntimeHelper InternalCall(ulong address)
    {
        EnsureInitialized();
        return helpers.GetOrAdd(address, a => WithPrototype(Classify(a, 0)));
    }

    public IReadOnlyDictionary<ulong, RuntimeHelper> Identify(IReadOnlyDictionary<ulong, int> callSites)
    {
        EnsureInitialized();
        var batch = new Dictionary<ulong, RuntimeHelper>(callSites.Count);
        foreach (var (target, count) in callSites)
        {
            var helper = WithPrototype(Classify(target, count));
            helpers[target] = helper;
            batch[target] = helper;
        }
        return batch;
    }

    public static RuntimeHelpers Identify(CodeMap map, CodeScan scan, RuntimeStructLayout layout,
        IReadOnlyDictionary<ulong, int> targets, IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall)
    {
        var result = new RuntimeHelpers(map, scan, layout, slotAddressesBeforeCall);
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
                if (!exportChains.TryGetValue(hop, out var existing) || (existing.Kind == HelperKind.Export && kind != HelperKind.Export)
                    || (existing.Kind != HelperKind.Export && kind != HelperKind.Export && depth < existing.Depth))
                    exportChains[hop] = (kind, name, depth);
                depth++;
            }
        }
    }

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
        if (map.Word(address) is { } first && A64.IsB(first)) return A64.Imm26Target(first, address);
        var index = map.EntryIndex(address);
        if (index < 0) return null;
        var function = map.Functions[index];
        if (function.Size > ThinLimit * 4) return null;
        var refs = scan.Of(index).ToArray().Where(r => !IsExceptionPlumbing(r.Target)).ToArray();
        return refs.Length == 1 && refs[0].Kind is RefKind.Call or RefKind.TailCall ? refs[0].Target : null;
    }

    private bool IsExceptionPlumbing(ulong target) =>
        map.At(target) is { Region: CodeRegion.Plt, Import: { } name } && (name.StartsWith("__cxa_", StringComparison.Ordinal) || name.Contains("terminate", StringComparison.Ordinal));

    private string? ImportAt(ulong target) => map.At(target) is { Region: CodeRegion.Plt, Import: var name } ? name : null;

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

    private bool GenericMethodKey(ulong entry) => GenericMethodKey(entry, map.Image, map.At, map.Word);

    internal static bool GenericMethodKey(ulong entry, ImageDocument image, Func<ulong, CodeFunction?> rangeAt, Func<ulong, uint?> wordAt)
    {
        return MatchRuntimeBody(entry, 72, [56], "8C8BC166B331D1BCEFE1ABA7B4DF7F32430CEF5A15D414386D8463E8DFA5F853",
            image, rangeAt, wordAt) is [var lookup]
            && lookup != entry;
    }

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
            && CheckedByteArrayBody(words) && calls is [var bounds]
            && InternalCall(bounds) is { Kind: HelperKind.Throw, Detail: "System.IndexOutOfRangeException" })
            return (HelperKind.ReadByteArray, null, "完整函数按数组长度检查下标，越界时抛出 IndexOutOfRangeException，否则读取一个字节并返回");
        if (words is [0xa9bf4ffe, 0xc85ffc08, 0xeb02011f, 0x540000a1, 0xc809fc01, 0x35ffff89,
            0x52800029, 0x14000003, 0xd5033f5f, 0x2a1f03e9, 0xd5033bbf, 0x7100013f, 0x9a881053,
            var barrierCall, 0xaa1303e0, 0xa8c14ffe, 0xd65f03c0]
            && chain.SkipLast(1).All(hop => map.Word(hop) is { } jump && A64.IsB(jump))
            && A64.IsBl(barrierCall) && calls is [var writeBarrier] && BarrierAt(writeBarrier) is { Destination: 0, StoredValue: null })
            return (HelperKind.CompareExchangeReference, null, "ldaxr/stlxr 比较交换重试；dmb ish；GC 写屏障；返回旧引用");
        var imports = calls.Select(ImportAt).Where(n => n is not null).ToArray();
        if (RethrowsInput(body, words) && chain.SkipLast(1).All(ForwardsException))
            return (HelperKind.Rethrow, null, "以无析构回调的 Il2CppExceptionWrapper 重新抛出原实参 x0");
        if (words is [0xf81f0ffe, var begin, var terminate] && A64.IsBl(begin) && A64.IsBl(terminate)
            && imports is ["__cxa_begin_catch", var stop] && stop!.Contains("terminate", StringComparison.Ordinal) && DirectBody(target) == body)
            return (HelperKind.Terminate, null, "将入口 x0 交给 __cxa_begin_catch 后调用 std::terminate");
        if (DirectBody(target) == body && References(body, "_Unwind_Resume") && References(body, "_Unwind_Resume() can't return") && !CanReturn(body, 2))
            return (HelperKind.UnwindResume, null, "不返回的 libunwind 入口同时引用自身名与恢复展开失败的精确诊断");
        if (InitializesClassLayout(target))
            return (HelperKind.InitializedTypeInfo, null, $"同一 klass 传给具名用点确定的初始化实现 0x{classLayoutInitializer:x}；异常句柄非零时取异常重抛，正常返回原 klass");
        if (calls.Length >= 1 && KindAt(calls[0]) == HelperKind.IsAssignableFrom && words.Take(6).Any(w => (w & 0xFF00001F) == 0xB4000000))
            return (HelperKind.IsInst, null, $"空对象直接返回，否则调用 is_assignable_from 实现 0x{calls[0]:x}");
        if (map.At(body) is { Region: CodeRegion.Runtime, ExceptionRegions.Length: 0, Size: 32 } fieldBody && fieldBody.Start == body
            && words is [0xf9400828, 0xb9801829, 0xb9402908, 0x8b090009, 0xd100412a, 0x7100011f, 0x9a8aa120, 0xd65f03c0]
            && chain.All(h => h == body || map.Word(h) is { } word && A64.IsB(word)))
            return (HelperKind.FieldAddress, null, $"读取 FieldInfo+0x{layout.FieldOffset:x} offset 加到对象地址（值类型扣除对象头）");
        return null;
    }

    private ulong? interfaceSlowPath, genericVirtualResolver;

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

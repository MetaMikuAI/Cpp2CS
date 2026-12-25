using System.Collections.Concurrent;
using System.Collections.Frozen;
using Cpp2CS.Image;

namespace Cpp2CS.Facts;

/// <summary>
/// 识别托管代码（il2cpp 节）调用的非托管目标。依据只用代码与符号事实，不读调试信息：
/// 1. PLT 导入名；
/// 2. il2cpp_* 导出：从导出与候选各自沿“细跳板”（首条为 B，或至多 8 条且只有一次调用的包装）前进，链路相交即同一实现；
/// 3. 异常：闭包内有函数以 ("System", "XxxException") C 字符串构造异常；若同时到达 Raise 则为 Throw，否则 GetException。
///    Throw 还要求函数本身不返回（没有 ret，也不以 B/BR 跳到会返回的函数）：会返回的是条件抛出（判空、越界、类型检查、icall 解析），
///    其中只认精确形态 "cbz x0 → 抛出 NRE；ret"（未内联的判空，NullCheck），其余记为 Unknown；
/// 4. 元数据槽位初始化：闭包内有令牌解码（取位 29–31 的 UBFX/LSR #29）且调用点前紧邻 ADRP+ADD 构造已解码槽位地址。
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

    private readonly ICodeMap map;
    private readonly ICodeScan scan;
    private readonly RuntimeStructLayout layout;
    private readonly IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall;
    private readonly Dictionary<ulong, (HelperKind Kind, string Export, int Depth)> exportChains = new();
    private Dictionary<ulong, RuntimeHelper>? mutableHelpers = new();
    private FrozenDictionary<ulong, RuntimeHelper>? frozenHelpers;
    private readonly ConcurrentDictionary<ulong, RuntimeHelper> internalCalls = new();

    public string Name => "arm64-fingerprint";
    public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers => (IReadOnlyDictionary<ulong, RuntimeHelper>?)frozenHelpers ?? mutableHelpers!;

    public RuntimeHelpers(ICodeMap map, ICodeScan scan, RuntimeStructLayout layout, IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall)
    {
        this.map = map;
        this.scan = scan;
        this.layout = layout;
        this.slotAddressesBeforeCall = slotAddressesBeforeCall;
        BuildExportChains();
        interfaceSlowPath = InterfaceSlowPath();
        CardMark = FindCardMark();
    }

    public RuntimeHelper? At(ulong address) => frozenHelpers is not null
        ? frozenHelpers.GetValueOrDefault(address)
        : mutableHelpers!.GetValueOrDefault(address);

    public RuntimeHelper? FrozenAt(ulong address) => frozenHelpers?.GetValueOrDefault(address);

    /// <summary>冻结对外可见的 helper 目录；冻结后禁止再写入，只读供并行恢复查询。</summary>
    public void Freeze()
    {
        if (frozenHelpers is not null) return;
        frozenHelpers = mutableHelpers!.ToFrozenDictionary();
        mutableHelpers = null;
    }

    /// <summary>运行时模板内部的调用也沿导出链和指令形态识别，不要求它被托管函数直接调用；结果仅存私有缓存，不改写对外可见的 <see cref="Helpers"/>。</summary>
    public RuntimeHelper? InternalCall(ulong address) => internalCalls.GetOrAdd(address, a => Classify(a, 0, 0));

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

    /// <summary>
    /// targets：托管代码调用的、没有托管所有者的目标及调用点数；slotAddressesBeforeCall：目标 → 调用点前紧邻构造了已解码元数据槽位地址的次数。
    /// </summary>
    public static RuntimeHelpers Identify(ICodeMap map, ICodeScan scan, IReadOnlyDictionary<ulong, int> targets, IReadOnlyDictionary<ulong, int> slotAddressesBeforeCall, RuntimeStructLayout layout)
    {
        var result = new RuntimeHelpers(map, scan, layout, slotAddressesBeforeCall);
        result.Identify(targets);
        return result;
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
        // 导出 API 外层常有 catch(...) 落地块，其中的 __cxa_begin_catch/__cxa_end_catch/terminate 不算包装的调用，也不计入长度
        var all = scan.Of(index).ToArray();
        var refs = all.Where(r => !IsExceptionPlumbing(r.Target)).ToArray();
        if (function.Size > (ulong)(ThinLimit + all.Length - refs.Length) * 4) return null;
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

    /// <summary>无符号偏移读取 [Xn, #offset]（任意宽度）的指令是否出现在函数前 limit 条中。</summary>
    private bool LoadsOffset(ulong address, int offset, int limit = 24) =>
        Words(address, limit).Any(x => AccessesField(x.Word, offset) && !A64.IsStore(x.Word));

    /// <summary>以 sp 为基址的是栈上的槽，不是结构字段。</summary>
    private static bool AccessesField(uint word, int offset) => A64.IsUnsignedOffsetAccess(word) && A64.Rn(word) != 31 && (int)A64.AccessOffset(word) == offset;

    private bool StoresOffset(ulong address, int offset, int limit) =>
        Words(address, limit).Any(x => AccessesField(x.Word, offset) && A64.IsStore(x.Word));

    private int LoadCount(ulong address, int offset, int limit = 24) =>
        Words(address, limit).Count(x => AccessesField(x.Word, offset) && !A64.IsStore(x.Word));

    /// <summary>是否读取结构字段 offset：直接偏移读取，或先 add 基址加常量再读取该寄存器指向的位置。</summary>
    private bool LoadsField(ulong address, int offset, int limit = 24)
    {
        if (LoadsOffset(address, offset, limit)) return true;
        var bases = new HashSet<int>();
        foreach (var (_, word) in Words(address, limit))
        {
            if (A64.IsAddImmediate64(word) && A64.AddImmediate(word) == (ulong)offset) bases.Add(A64.Rd(word));
            else if (A64.IsUnsignedOffsetAccess(word) && !A64.IsStore(word) && (int)A64.AccessOffset(word) == 0 && bases.Contains(A64.Rn(word)))
                return true;
        }
        return false;
    }

    /// <summary>沿入口的细跳板链找到它所代表的导出名。</summary>
    private string? ExportName(ulong target)
    {
        foreach (var hop in Chain(target))
            if (exportChains.TryGetValue(hop, out var export)) return export.Export;
        return null;
    }

    private IEnumerable<ulong> CallsOf(ulong address)
    {
        var index = map.EntryIndex(address);
        if (index < 0) return [];
        return scan.Of(index).ToArray().Where(r => r.Kind is RefKind.Call or RefKind.TailCall).Select(r => r.Target);
    }

    /// <summary>沿 B/细包装到达的最终实现。</summary>
    private ulong Terminal(ulong address) => Chain(address).Last();

    private HelperKind KindAt(ulong address)
    {
        foreach (var hop in Chain(address))
            if (exportChains.TryGetValue(hop, out var e)) return e.Kind;
        return HelperKind.Unknown;
    }

    /// <summary>il2cpp_object_get_virtual_method 实现中，接口偏移扫描（interface_offsets_count、interfaceOffsets）失败后调用的慢路径。</summary>
    private ulong? InterfaceSlowPath()
    {
        if (!map.Image.Exports.TryGetValue("il2cpp_object_get_virtual_method", out var export)) return null;
        var body = Terminal(export);
        if (!LoadsOffset(body, layout.ClassInterfaceOffsetsCount, 40)) return null;
        // 扫描之前可能先调用别的函数判断是不是接口，所以取读到接口表之后的第一次调用。
        var table = Words(body, 40).FirstOrDefault(x => A64.IsUnsignedOffsetAccess(x.Word) && !A64.IsStore(x.Word) && (int)A64.AccessOffset(x.Word) == layout.ClassInterfaceOffsets).Pc;
        var index = map.EntryIndex(body);
        return table == 0 || index < 0 ? null
            : scan.Of(index).ToArray().Where(r => r.Kind is RefKind.Call or RefKind.TailCall && r.Site > table).OrderBy(r => r.Site).Select(r => (ulong?)r.Target).FirstOrDefault();
    }

    /// <summary>结构规则：只依赖精确偏移与固定指令序列，命中的都写明依据。</summary>
    private (HelperKind Kind, string? Detail, string Evidence)? Structural(ulong target, ulong[] chain)
    {
        var body = chain[^1];
        var words = Words(body, 64).Select(x => x.Word).ToArray();
        if (words is [0xD5033BBF, var ret] && A64.IsRet(ret)) return (HelperKind.MemoryBarrier, null, "函数体为 dmb ish; ret");
        if (interfaceSlowPath is { } slow && chain.Contains(slow))
            return (HelperKind.InterfaceLookup, null, $"il2cpp_object_get_virtual_method 在接口偏移扫描失败后调用 0x{slow:x}");
        var calls = CallsOf(body).ToArray();
        var head = chain.FirstOrDefault(h => map.Word(h) is not { } firstWord || !A64.IsB(firstWord), body);
        var headWords = Words(head, 16).Select(x => x.Word).ToArray();
        var headCalls = head == body ? calls : CallsOf(head).ToArray();
        if (headWords.Length <= 16 && LoadsOffset(head, layout.ClassBitflags1, 16)
            && !LoadsOffset(head, layout.MethodGenericMethod, 24)
            && headCalls is [var classInit] && Forwards(head, Own(head), conditional: true) && InternalCall(classInit) is { Kind: HelperKind.InitializedTypeInfo })
            return (HelperKind.InitializedTypeInfo, null,
                $"读取 Il2CppClass+0x{layout.ClassBitflags1:x} 的初始化位；未初始化时调用 0x{classInit:x} 完成类初始化，否则返回原参数");
        if (words.Length <= 24 && LoadsOffset(body, layout.MethodBitflags, 24)
            && LoadCount(body, layout.MethodGenericMethod, 32) >= 2 && calls is [var resolver] && CanReturn(body, 0))
            return (HelperKind.GenericVirtualResolver, null,
                $"MethodBitflags 判是否为泛型实例并读 MethodInfo+0x{layout.MethodGenericMethod:x} 的泛型方法上下文，调用 0x{resolver:x} 取封闭泛型方法");
        if (words.Length <= 24 && LoadsOffset(body, layout.MethodGenericMethod, 24)
            && LoadsField(body, layout.ClassBitflags1, 24)
            && calls.Any(c => InternalCall(c) is { Kind: HelperKind.InitializedTypeInfo })
            && CanReturn(body, 0))
            return (HelperKind.ReferenceOrContainsReferences, null,
                $"从 MethodInfo+0x{layout.MethodGenericMethod:x} 取泛型上下文的首个类型实参，引用类型或 Il2CppClass+0x{layout.ClassBitflags1:x} 的 has_references 位为真");
        if (ExecutingAssemblyBody(target))
            return (HelperKind.ExecutingAssembly, null,
                $"读取 MethodInfo+0x{layout.MethodKlass:x} klass、Il2CppClass+0x{layout.ClassImage:x} image、Il2CppImage+0x{layout.ImageAssembly:x} assembly 后尾调用取反射对象");
        if (map.At(body) is { ExceptionRegions.Length: 0 } valueRange && valueRange.Start == body
            && valueRange.Size == 60 && GenericHasValueBody(words, layout))
            return (HelperKind.GenericHasValue, null, "完整函数按 byval_arg 值类型位、generic_class 和 nullabletype 位检查引用或 Nullable.hasValue");
        if (map.At(body) is { ExceptionRegions.Length: 0 } constrainedRange && constrainedRange.Start == body)
        {
            var longer = Words(body, 72).Select(x => x.Word).ToArray();
            if (ConstrainedCallBody(longer, layout))
                return (HelperKind.ConstrainedCall, null, "按 byval_arg 值类型位分支：引用经 objBuffer 取对象并查找虚方法，值类型按声明类判断直接调用或装箱到 boxBuffer，最后尾调用 invoker_method");
            if (UnboxAnyBody(longer, layout))
                return (HelperKind.UnboxAny, null, "按 byval_arg 值类型位分支：引用做实例检查后写入 storage，值类型比较 element_class 后取盒内地址，Nullable 写入 storage");
        }
        if (map.At(body) is { ExceptionRegions.Length: 0 } range && range.Start == body
            && CheckedByteArrayBody(words, layout) && calls is [var bounds]
            && InternalCall(bounds) is { Kind: HelperKind.Throw, Detail: "System.IndexOutOfRangeException" })
            return (HelperKind.ReadByteArray, null, "完整函数按数组长度检查下标，越界时抛出 IndexOutOfRangeException，否则读取一个字节并返回");
        // ARM64 引用 CAS：独占读写重试、完整屏障、GC 写屏障，最后返回交换前的引用。
        if (words is [0xa9bf4ffe, 0xc85ffc08, 0xeb02011f, 0x540000a1, 0xc809fc01, 0x35ffff89,
            0x52800029, 0x14000003, 0xd5033f5f, 0x2a1f03e9, 0xd5033bbf, 0x7100013f, 0x9a881053,
            var barrierCall, 0xaa1303e0, 0xa8c14ffe, 0xd65f03c0]
            && A64.IsBl(barrierCall) && calls is [var writeBarrier] && KindAt(writeBarrier) == HelperKind.WriteBarrier)
            return (HelperKind.CompareExchangeReference, null, "ldaxr/stlxr 比较交换重试；dmb ish；GC 写屏障；返回旧引用");
        if (ReferenceExchange(body, map.Word, target => KindAt(target) == HelperKind.WriteBarrier) is var exchange and not HelperKind.Unknown)
            return (exchange, null, "对首参指向的位置做一次原子交换；GC 写屏障；返回旧引用");
        // ARM64 引用交换（il2cpp-codegen.h InterlockedExchangeImplRef）：独占读旧值、写新值重试、完整屏障、GC 写屏障，返回旧引用。
        if (words is [0xa9bf4ffe, 0xc85ffc13, 0xc808fc01, 0x35ffffc8, 0xd5033bbf,
            var exchangeBarrierCall, 0xaa1303e0, 0xa8c14ffe, 0xd65f03c0]
            && A64.IsBl(exchangeBarrierCall) && calls is [var exchangeBarrier] && KindAt(exchangeBarrier) == HelperKind.WriteBarrier)
            return (HelperKind.ExchangeReference, null, "ldaxr/stlxr 单次交换重试；dmb ish；GC 写屏障；返回旧引用");
        var imports = calls.Select(ImportAt).Where(n => n is not null).ToArray();
        // finally 的闭包也可能内联了同样的抛出序列（catch 里转抛），但它正常结束时要返回；重新抛出本身不返回。
        if (imports.Contains("__cxa_allocate_exception") && imports.Contains("__cxa_throw") && ThrowsIl2CppWrapper(body) && !CanReturn(body, 2))
            return (HelperKind.Rethrow, null, "以 __cxa_allocate_exception/__cxa_throw 抛出 typeinfo 名含 Il2CppExceptionWrapper 的 C++ 异常");
        if (words.Length <= 4 && imports.Length == 2 && imports[0] == "__cxa_begin_catch" && imports[1]!.Contains("terminate", StringComparison.Ordinal))
            return (HelperKind.Terminate, null, "__cxa_begin_catch 之后调用 std::terminate");
        if (References(body, "_Unwind_Resume")) return (HelperKind.UnwindResume, null, "函数引用 libunwind 字符串 \"_Unwind_Resume\"");
        // 包装规则看链上第一个不是单条 B 的函数本身：保存 x0，先调用一次实现，再检查/返回 x0（其后可能有抛出路径的其他调用）
        var wrapper = chain.FirstOrDefault(h => map.Word(h) is not { } w0 || !A64.IsB(w0), body);
        var wrapperWords = Words(wrapper, 64).Select(x => x.Word).ToArray();
        var wrapperCalls = CallsOf(wrapper).ToArray();
        if (wrapperWords.Length <= 32 && wrapperCalls.Length >= 1)
        {
            if (LoadsOffset(wrapper, layout.ClassInitializationExceptionGCHandle, 12)
                && LoadsField(wrapperCalls[0], layout.ClassBitflags1, 8))
                return (HelperKind.InitializedTypeInfo, null,
                    $"调用 0x{wrapperCalls[0]:x}（检查 Il2CppClass+0x{layout.ClassBitflags1:x} 的 initialized 位）后读取 +0x{layout.ClassInitializationExceptionGCHandle:x} initializationExceptionGCHandle");
            // 有的版本先加锁再看是否已经建好，读取的位置靠后，这时还要求建好之后写回同一个字段。
            if ((LoadsOffset(wrapperCalls[0], layout.MethodRgctxData, 4) && LoadsOffset(wrapperCalls[0], layout.MethodGenericMethod, 24)
                    || LoadsOffset(wrapperCalls[0], layout.MethodRgctxData, 64) && LoadsOffset(wrapperCalls[0], layout.MethodGenericMethod, 64) && StoresOffset(wrapperCalls[0], layout.MethodRgctxData, 64))
                && wrapperWords.Contains(0xAA1303E0u))   // mov x0, x19：返回原参数
                return (HelperKind.InitMethodRgctx, null,
                    $"调用 0x{wrapperCalls[0]:x}（读取 MethodInfo+0x{layout.MethodRgctxData:x} rgctx_data 与 +0x{layout.MethodGenericMethod:x} genericMethod）后返回原 MethodInfo");
        }
        // cbz x0, ...（0xB4000000 | imm19 << 5 | Rt=0）出现在前 6 条：空对象直接返回
        if (calls.Length >= 1 && KindAt(calls[0]) == HelperKind.IsAssignableFrom && words.Take(6).Any(w => (w & 0xFF00001F) == 0xB4000000))
            return (HelperKind.IsInst, null, $"空对象直接返回，否则调用 is_assignable_from 实现 0x{calls[0]:x}");
        if (words.Length <= 10 && LoadsOffset(body, layout.FieldParent, 4) && LoadsOffset(body, layout.FieldOffset, 4) && calls.Length == 0)
            return (HelperKind.FieldAddress, null, $"读取 FieldInfo+0x{layout.FieldOffset:x} offset 加到对象地址（值类型扣除对象头）");
        return null;
    }

    private ulong? interfaceSlowPath;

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

    /// <summary>函数中以 ADRP+ADD 取得的 typeinfo 对象，其名称指针（+8）指向含 Il2CppExceptionWrapper 的字符串。</summary>
    private bool ThrowsIl2CppWrapper(ulong address)
    {
        var index = map.EntryIndex(address);
        if (index < 0) return false;
        foreach (var r in scan.Of(index))
            if (r.Kind == RefKind.Address && map.Image.ReadPointer(r.Target + 8) is { } name && ImageStrings.CString(map.Image, name) is { } text
                && text.Contains("Il2CppExceptionWrapper", StringComparison.Ordinal))
                return true;
        return false;
    }

    private bool References(ulong address, string text)
    {
        var index = map.EntryIndex(address);
        if (index < 0) return false;
        foreach (var r in scan.Of(index))
            if (r.Kind == RefKind.Address && ImageStrings.CString(map.Image, r.Target) is { } s && s.Contains(text, StringComparison.Ordinal)) return true;
        return false;
    }

    /// <summary>
    /// 链首到 hop 的每一步都等于直接调用下一步。类初始化可以先看是不是已经做过，释放可以先判空；抛出之前可以先清掉异常对象里的旧堆栈。
    /// </summary>
    private bool Reaches(ulong[] chain, ulong hop, bool conditional = false, bool writes = false) => chain.TakeWhile(h => h != hop).All(h => Forwards(h, Own(h), conditional, writes));

    /// <summary>展开库可以静态链接进来，也可以从系统库导入，两种都是继续展开。</summary>
    private static RuntimeHelper Imported(ulong target, string? name, string evidence, int calls) =>
        name == "_Unwind_Resume" ? new(target, HelperKind.UnwindResume, null, evidence, calls) : new(target, HelperKind.Import, name, evidence, calls);

    private RuntimeHelper Classify(ulong target, int calls, int slotCalls)
    {
        var function = map.At(target);
        if (function?.Region == CodeRegion.Plt)
            return Imported(target, function.Import, "PLT 导入", calls);
        foreach (var (name, address) in map.Image.Exports)
            if (address == target)
            {
                var kind = ExportKinds.FirstOrDefault(e => e.Export == name).Kind;
                return new(target, kind == HelperKind.Unknown ? HelperKind.Export : kind, name, "导出地址", calls);
            }

        var chain = Chain(target).ToArray();
        // 途中换了实参、写了内存或改了返回值的函数是另一个操作，不能当作它转到的那个。
        foreach (var hop in chain)
            if (exportChains.TryGetValue(hop, out var e) && Reaches(chain, hop, conditional: e.Kind == HelperKind.ClassInit, writes: e.Kind == HelperKind.Raise))
                return new(target, e.Kind, e.Kind == HelperKind.Export || e.Kind == HelperKind.VirtualMethodLookup ? e.Export : null,
                    $"跳板链 {string.Join(" → ", chain.TakeWhile(h => h != hop).Append(hop).Select(h => $"0x{h:x}"))} 与导出 {e.Export} 相交", calls);
        foreach (var hop in chain.Skip(1))
            if (map.At(hop) is { Region: CodeRegion.Plt } plt && Reaches(chain, hop, conditional: plt.Import == "free"))
                return Imported(target, plt.Import, $"跳板链到达 PLT 导入 {plt.Import}", calls);

        if (Structural(target, chain) is { } structural)
            return new(target, structural.Kind, structural.Detail, structural.Evidence, calls);

        var closure = Closure(target);
        if (function is { Size: <= ExceptionWrapperLimit * 4 } && closure.Any(HasTokenDecode) && slotCalls * 2 > calls && (HasTokenDecode(target) || Forwards(target, Own(target), conditional: true)))
            return new(target, HelperKind.InitMetadata, null,
                $"闭包内有令牌解码（UBFX/LSR #29），{slotCalls}/{calls} 个调用点前紧邻构造已解码的元数据槽位地址", calls) { ReturnsInitializedMetadata = true };

        // 异常规则只用于小的包装函数：大函数的闭包会经由其中的抛出调用碰到异常名，那不代表它本身是抛出 helper。
        var exceptions = function is { Size: <= ExceptionWrapperLimit * 4 } ? closure.Select(ExceptionName).Where(n => n is not null).Distinct().ToArray() : [];
        if (exceptions.Length == 1)
        {
            var raises = closure.Any(f => exportChains.TryGetValue(f, out var e) && e.Kind == HelperKind.Raise);
            if (raises && exceptions[0] == "System.MissingMethodException" && CanReturn(target, 2)
                && Chain(target).Any(f => CallsOf(f).Any(c => ExportName(c) is "il2cpp_resolve_icall" or "il2cpp_codegen_resolve_icall")))
                return new(target, HelperKind.ResolveIcall, null,
                    "调用内部调用解析导出/函数，返回空时构造 MissingMethodException 并抛出", calls);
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

    private bool HasTokenDecode(ulong address)
    {
        var function = map.At(address);
        if (function is null || function.Size > ClosureFunctionLimit * 4 * 4) return false;
        for (var pc = function.Start; pc < function.End; pc += 4)
            if (map.Word(pc) is { } w && (w & 0xFFFFFC00) is 0xD35D7C00 or 0xD35DFC00 or 0x531D7C00) return true;
        return false;
    }

    /// <summary>函数内以 ADRP+ADD 构造的两个只读 C 字符串 "System" 与 "...Exception" → "System.XxxException"。</summary>
    private string? ExceptionName(ulong address)
    {
        var index = map.EntryIndex(address);
        if (index < 0) return null;
        string? ns = null, name = null;
        foreach (var r in scan.Of(index))
        {
            if (r.Kind != RefKind.Address) continue;
            var text = ImageStrings.CString(map.Image, r.Target);
            if (text == "System") ns = text;
            else if (text is not null && text.EndsWith("Exception", StringComparison.Ordinal) && text.All(char.IsAsciiLetterOrDigit)) name ??= text;
        }
        return ns is not null && name is not null ? $"{ns}.{name}" : null;
    }
}

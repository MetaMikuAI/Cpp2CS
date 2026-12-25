using System.Collections.Concurrent;
using System.Collections.Frozen;
using Cpp2CS.Image;

namespace Cpp2CS.Facts;

/// <summary>
/// helper 身份的符号提供者：读取映像旁侧符号表（<see cref="ImageDocument.DebugFunctionSymbols"/>）、
/// 导入桩与直接导出，按纯数据表将 IL2CPP 运行时辅助函数名映射为 <see cref="HelperKind"/>、精确 C 原型与写屏障契约。
/// 不含任何平台/编译器专有名称或字节指纹；ABI 专有异常展开/终止符号可由调用方经 <paramref name="abiSymbols"/> 注入。
/// </summary>
public sealed class SymbolHelperProvider : IHelperIdentityProvider, IHelperDirectory
{
    private enum OverloadRole : byte { Unique, CalleeOfOverload, CallerOfOverload }

    private sealed record HelperRule(
        string QualifiedName,
        HelperKind Kind,
        string? Detail = null,
        bool ReturnsInitializedMetadata = false,
        WriteBarrierContract? Barrier = null,
        HelperPrototype? Prototype = null,
        int? ParameterCount = null,
        string? FirstParameterType = null,
        OverloadRole Overload = OverloadRole.Unique)
    {
        public bool HasSignatureFilter => ParameterCount is not null || FirstParameterType is not null;

        public bool MatchesDecorated(DebugFunctionSymbol symbol) =>
            string.Equals(symbol.QualifiedName, QualifiedName, StringComparison.Ordinal)
            && (ParameterCount is null || symbol.ParameterCount == ParameterCount)
            && (FirstParameterType is null || string.Equals(symbol.FirstParameterType, FirstParameterType, StringComparison.Ordinal));
    }

    /// <summary>Itanium ELF ABI 的异常展开与终止符号映射。</summary>
    public static readonly IReadOnlyDictionary<string, HelperKind> ElfAbiSymbols =
        new Dictionary<string, HelperKind>(StringComparer.Ordinal)
        {
            ["__clang_call_terminate"] = HelperKind.Terminate,
            ["_Unwind_Resume"] = HelperKind.UnwindResume,
        };

    // 纯 IL2CPP 运行时函数名到 HelperKind 的数据表（出处：libil2cpp codegen 与 vm 头文件）。
    private static readonly HelperRule[] Rules =
    [
        new("il2cpp_codegen_resolve_icall", HelperKind.ResolveIcall),
        new("il2cpp_codegen_initialize_runtime_metadata", HelperKind.InitMetadata, ReturnsInitializedMetadata: false),
        new("il2cpp_codegen_initialize_runtime_metadata_inline", HelperKind.InitMetadata, ReturnsInitializedMetadata: true),
        new("il2cpp::vm::ClassInlines::InitFromCodegenSlow", HelperKind.InitializedTypeInfo, ParameterCount: 1, Overload: OverloadRole.CalleeOfOverload),
        new("InitializedTypeInfo", HelperKind.InitializedTypeInfo, ParameterCount: 1),
        new("il2cpp_codegen_runtime_class_init", HelperKind.ClassInit),
        new("il2cpp_codegen_runtime_class_init_inline", HelperKind.ClassInit),
        new("il2cpp_runtime_class_init", HelperKind.ClassInit),
        new("Il2CppCodeGenWriteBarrier", HelperKind.WriteBarrier, Barrier: new WriteBarrierContract(0, null)),
        new("Il2CppCodeGenWriteBarrierForClass", HelperKind.WriteBarrier, Barrier: new WriteBarrierContract(1, null)),
        new("Il2CppCodeGenWriteBarrierForType", HelperKind.WriteBarrier, Barrier: new WriteBarrierContract(1, null)),
        new("il2cpp::gc::GarbageCollector::SetWriteBarrier", HelperKind.WriteBarrier, Barrier: new WriteBarrierContract(0, null)),
        new("il2cpp_gc_wbarrier_set_field", HelperKind.WriteBarrier, Barrier: new WriteBarrierContract(1, 2)),
        new("il2cpp_codegen_object_new", HelperKind.ObjectNew),
        new("il2cpp_object_new", HelperKind.ObjectNew),
        new("il2cpp_codegen_raise_null_reference_exception", HelperKind.Throw, Detail: "System.NullReferenceException"),
        new("il2cpp_codegen_raise_index_out_of_range_exception", HelperKind.Throw, Detail: "System.IndexOutOfRangeException"),
        new("il2cpp_codegen_raise_divide_by_zero_exception", HelperKind.Throw, Detail: "System.DivideByZeroException"),
        new("il2cpp_codegen_raise_overflow_exception", HelperKind.Throw, Detail: "System.OverflowException"),
        new("il2cpp_codegen_raise_out_of_memory_exception", HelperKind.Throw, Detail: "System.OutOfMemoryException"),
        new("RaiseInvalidCastException", HelperKind.Throw, Detail: "System.InvalidCastException"),
        new("il2cpp_codegen_raise_invalid_cast_exception", HelperKind.Throw, Detail: "System.InvalidCastException"),
        new("il2cpp_codegen_raise_profile_exception", HelperKind.Throw, Detail: "System.NotSupportedException"),
        new("il2cpp::vm::RaiseOverflowException", HelperKind.Throw, Detail: "System.OverflowException"),
        new("il2cpp::vm::Exception::RaiseDivideByZeroException", HelperKind.Throw, Detail: "System.DivideByZeroException"),
        new("il2cpp::vm::Exception::RaiseIndexOutOfRangeException", HelperKind.Throw, Detail: "System.IndexOutOfRangeException"),
        new("il2cpp::vm::Exception::RaiseNullReferenceException", HelperKind.Throw, Detail: "System.NullReferenceException"),
        new("il2cpp::vm::Exception::RaiseOutOfMemoryException", HelperKind.Throw, Detail: "System.OutOfMemoryException"),
        new("il2cpp_codegen_raise_exception", HelperKind.Raise, Prototype: new HelperPrototype(OpKind.Throw, 2, false)),
        new("il2cpp_raise_exception", HelperKind.Raise, Prototype: new HelperPrototype(OpKind.Throw, 1, false)),
        new("il2cpp_codegen_rethrow_exception", HelperKind.Rethrow),
        new("il2cpp::utils::RethrowException", HelperKind.Rethrow),
        new("Box", HelperKind.Box, ParameterCount: 2),
        new("il2cpp_value_box", HelperKind.Box),
        new("Unbox_internal", HelperKind.Unbox, Prototype: new HelperPrototype(OpKind.Unbox, 1, true)),
        new("il2cpp_object_unbox", HelperKind.Unbox, Prototype: new HelperPrototype(OpKind.Unbox, 1, true)),
        new("UnBox_Any", HelperKind.UnboxAny),
        new("IsInst", HelperKind.IsInst, ParameterCount: 2),
        new("IsInstClass", HelperKind.IsInst, ParameterCount: 2),
        new("IsInstSealed", HelperKind.IsInst, ParameterCount: 2),
        new("il2cpp_codegen_class_is_assignable_from", HelperKind.IsAssignableFrom),
        new("il2cpp_class_is_assignable_from", HelperKind.IsAssignableFrom),
        new("il2cpp::vm::ClassInlines::GetInterfaceInvokeDataFromVTableSlowPath", HelperKind.InterfaceLookup, FirstParameterType: "Il2CppObject", Overload: OverloadRole.CallerOfOverload),
        new("SZArrayNew", HelperKind.NewArray, Prototype: new HelperPrototype(OpKind.NewArray, 2, true)),
        new("ArrayNewSpecific", HelperKind.NewArray, Prototype: new HelperPrototype(OpKind.NewArray, 2, true)),
        new("il2cpp_array_new_specific", HelperKind.NewArray, Prototype: new HelperPrototype(OpKind.NewArray, 2, true)),
        new("GenArrayNew", HelperKind.NewArrayFull, Prototype: new HelperPrototype(OpKind.NewArray, 2, true)),
        new("il2cpp_array_new_full", HelperKind.NewArrayFull, Prototype: new HelperPrototype(OpKind.NewArray, 3, true)),
        new("il2cpp_codegen_memory_barrier", HelperKind.MemoryBarrier),
        new("il2cpp::vm::Thread::FullMemoryBarrier", HelperKind.MemoryBarrier),
        new("il2cpp::icalls::mscorlib::System::Threading::Thread::MemoryBarrier", HelperKind.MemoryBarrier),
        new("il2cpp_codegen_get_instance_field_data_pointer", HelperKind.FieldAddress),
        new("NullCheck", HelperKind.NullCheck, ParameterCount: 1),
        new("il2cpp_codegen_get_array_type_mismatch_exception", HelperKind.GetException, Detail: "System.ArrayTypeMismatchException"),
        new("il2cpp_codegen_get_argument_exception", HelperKind.GetException, Detail: "System.ArgumentException"),
        new("il2cpp_codegen_get_argument_null_exception", HelperKind.GetException, Detail: "System.ArgumentNullException"),
        new("il2cpp_codegen_get_overflow_exception", HelperKind.GetException, Detail: "System.OverflowException"),
        new("il2cpp_codegen_get_invalid_cast_exception", HelperKind.GetException, Detail: "System.InvalidCastException"),
        new("il2cpp_codegen_get_not_supported_exception", HelperKind.GetException, Detail: "System.NotSupportedException"),
        new("il2cpp_codegen_would_box_to_non_null", HelperKind.GenericHasValue),
        new("il2cpp_codegen_runtime_constrained_call", HelperKind.ConstrainedCall),
        new("il2cpp::icalls::mscorlib::System::Threading::Interlocked::CompareExchange_T", HelperKind.CompareExchangeReference),
        new("il2cpp::icalls::mscorlib::System::Threading::Interlocked::ExchangePointer", HelperKind.ExchangeReference),
        new("il2cpp_codegen_get_generic_virtual_method_internal", HelperKind.GenericVirtualResolver),
        new("il2cpp_codegen_is_reference_or_contains_references", HelperKind.ReferenceOrContainsReferences),
        new("il2cpp::vm::ClassInlines::InitRgctxFromCodegenSlow", HelperKind.InitMethodRgctx, ParameterCount: 1),
        new("il2cpp_codegen_get_thread_static_data", HelperKind.ThreadStaticData),
        new("il2cpp_codegen_get_executing_assembly", HelperKind.ExecutingAssembly),
        new("il2cpp_object_get_virtual_method", HelperKind.VirtualMethodLookup),
        new("il2cpp_string_new_len", HelperKind.StringNew),
        new("il2cpp_codegen_memcpy", HelperKind.Import, Detail: "memcpy"),
        new("il2cpp_codegen_memmove", HelperKind.Import, Detail: "memmove"),
        new("il2cpp_codegen_memset", HelperKind.Import, Detail: "memset"),
        new("memcpy", HelperKind.Import, Detail: "memcpy"),
        new("memmove", HelperKind.Import, Detail: "memmove"),
        new("memset", HelperKind.Import, Detail: "memset"),
        new("bzero", HelperKind.Import, Detail: "bzero"),
        new("il2cpp_codegen_initobj", HelperKind.Import, Detail: "bzero"),
        new("modf", HelperKind.Import, Detail: "modf"),
    ];

    private static readonly ILookup<string, HelperRule> LibmRulesByName = MathImportRules()
        .Append(new HelperRule("sincosf", HelperKind.Import, Detail: "sincosf"))
        .ToLookup(r => r.QualifiedName, StringComparer.Ordinal);

    private static HelperRule[] MathImportRules()
    {
        string[] bases =
        [
            "sin", "cos", "tan", "asin", "acos", "atan",
            "exp", "exp2", "log", "log2", "log10", "logb",
            "sqrt", "cbrt", "fabs", "floor", "ceil", "round", "trunc",
            "fmod", "pow", "atan2", "hypot", "ldexp", "scalbn",
        ];
        var rules = new List<HelperRule>(bases.Length * 2);
        foreach (var name in bases)
        {
            rules.Add(new(name, HelperKind.Import, Detail: name));
            rules.Add(new(name + "f", HelperKind.Import, Detail: name + "f"));
        }
        return [.. rules];
    }

    private static readonly ILookup<string, HelperRule> RulesByName = Rules.ToLookup(r => r.QualifiedName, StringComparer.Ordinal);

    private readonly ICodeMap map;
    private readonly ICodeScan? scan;
    private readonly IReadOnlyDictionary<string, HelperKind> abiSymbols;
    private readonly Func<ulong, bool>? isRegistered;
    private readonly bool hasLibm;
    private readonly Dictionary<ulong, string[]> exportsByAddress;
    private readonly Dictionary<string, ulong[]> addressesByQualifiedName;
    private Dictionary<ulong, RuntimeHelper>? mutableHelpers = [];
    private FrozenDictionary<ulong, RuntimeHelper>? frozenHelpers;
    private readonly ConcurrentDictionary<ulong, RuntimeHelper> onDemand = new();

    public string Name => "symbol-table";
    public bool IsFrozen => frozenHelpers is not null;
    public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers => (IReadOnlyDictionary<ulong, RuntimeHelper>?)frozenHelpers ?? mutableHelpers!;

    public SymbolHelperProvider(
        ICodeMap map,
        IReadOnlyDictionary<string, HelperKind>? abiSymbols = null,
        ICodeScan? scan = null,
        Func<ulong, bool>? isRegistered = null)
    {
        this.map = map;
        this.scan = scan;
        this.abiSymbols = abiSymbols ?? ElfAbiSymbols;
        this.isRegistered = isRegistered;
        hasLibm = map.Image.NeededLibraries.Any(n => n is "libm.so" or "libm.so.6");
        exportsByAddress = map.Image.Exports
            .GroupBy(p => p.Value)
            .ToDictionary(g => g.Key, g => g.Select(p => p.Key).OrderBy(n => n, StringComparer.Ordinal).ToArray());
        var byName = new Dictionary<string, HashSet<ulong>>(StringComparer.Ordinal);
        foreach (var (addr, list) in map.Image.DebugFunctionSymbols)
            foreach (var sym in list)
            {
                if (!RulesByName.Contains(sym.QualifiedName) && !(hasLibm && LibmRulesByName.Contains(sym.QualifiedName))) continue;
                if (!byName.TryGetValue(sym.QualifiedName, out var set)) byName[sym.QualifiedName] = set = [];
                set.Add(addr);
            }
        addressesByQualifiedName = byName.ToDictionary(p => p.Key, p => p.Value.Order().ToArray(), StringComparer.Ordinal);
    }

    public RuntimeHelper? At(ulong address)
    {
        if (Helpers.TryGetValue(address, out var known)) return known;
        if (isRegistered is null || isRegistered(address)) return null;
        if (map.At(address) is not { } fn || fn.Start != address) return null;
        return onDemand.GetOrAdd(address, static (addr, self) => self.Classify(addr, 0), this);
    }

    public RuntimeHelper? FrozenAt(ulong address) => frozenHelpers?.GetValueOrDefault(address);

    public RuntimeHelper? InternalCall(ulong address)
    {
        if (Helpers.TryGetValue(address, out var known)) return known;
        if (map.At(address) is not { } fn || fn.Start != address) return null;
        return onDemand.GetOrAdd(address, static (addr, self) => self.Classify(addr, 0), this);
    }

    public bool IsNotificationOnlyBarrier(ulong address) =>
        (FrozenAt(address) ?? At(address)) is { Kind: HelperKind.WriteBarrier, Barrier.StoredValue: null };

    /// <summary>冻结对外可见的 helper 目录；冻结后禁止再写入，只读供并行恢复查询。</summary>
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
            var helper = Classify(target, count);
            mutableHelpers![target] = helper;
            batch[target] = helper;
        }
        return batch;
    }

    private RuntimeHelper Classify(ulong address, int sites)
    {
        // 1. 导入桩（PLT）
        if (map.At(address) is { Region: CodeRegion.Plt } stub && stub.Start == address)
        {
            return stub.Import is not null
                ? new RuntimeHelper(address, HelperKind.Import, stub.Import, "导入桩", sites)
                : new RuntimeHelper(address, HelperKind.Unknown, null, "无符号导入桩", sites);
        }

        // 2. 旁侧符号表匹配（IL2CPP 规则表 + 注入的 ABI 符号表）
        if (map.Image.DebugFunctionSymbols.TryGetValue(address, out var symbols) && symbols.Length > 0)
        {
            var matched = new List<(RuntimeHelper Helper, string Symbol)>();
            foreach (var symbol in symbols)
            {
                if (abiSymbols.TryGetValue(symbol.RawName, out var abiKind) || abiSymbols.TryGetValue(symbol.QualifiedName, out abiKind))
                {
                    var detail = abiKind == HelperKind.Import ? symbol.QualifiedName : null;
                    matched.Add((new RuntimeHelper(address, abiKind, detail, $"符号 {symbol.QualifiedName}", sites), symbol.QualifiedName));
                    continue;
                }
                var symbolRules = hasLibm
                    ? RulesByName[symbol.QualifiedName].Concat(LibmRulesByName[symbol.QualifiedName])
                    : RulesByName[symbol.QualifiedName];
                foreach (var rule in symbolRules)
                {
                    if (!MatchesRule(rule, symbol, address)) continue;
                    matched.Add((new RuntimeHelper(address, rule.Kind, rule.Detail, $"符号 {symbol.QualifiedName}", sites)
                    {
                        ReturnsInitializedMetadata = rule.ReturnsInitializedMetadata,
                        Barrier = rule.Barrier,
                        Prototype = rule.Prototype,
                    }, symbol.QualifiedName));
                }
            }

            if (matched.Count > 0)
            {
                var first = matched[0].Helper;
                var consistent = matched.All(m =>
                    m.Helper.Kind == first.Kind
                    && m.Helper.Detail == first.Detail
                    && m.Helper.ReturnsInitializedMetadata == first.ReturnsInitializedMetadata
                    && Equals(m.Helper.Barrier, first.Barrier)
                    && Equals(m.Helper.Prototype, first.Prototype));
                if (consistent) return first;
                return new RuntimeHelper(address, HelperKind.Unknown, null,
                    "同址符号映射到冲突的 helper 种类：" + string.Join(", ", matched.Select(m => $"{m.Symbol}->{m.Helper.Kind}").Distinct()), sites);
            }
        }

        // 3. 直接命中导出的 il2cpp_* 符号（不沿跳板猜测，防止短包装误认）
        if (exportsByAddress.TryGetValue(address, out var exports))
        {
            foreach (var exportName in exports)
            {
                var rule = RulesByName[exportName].FirstOrDefault();
                if (rule is not null)
                {
                    return new RuntimeHelper(address, rule.Kind, rule.Detail, $"直接导出 {exportName}", sites)
                    {
                        ReturnsInitializedMetadata = rule.ReturnsInitializedMetadata,
                        Barrier = rule.Barrier,
                        Prototype = rule.Prototype,
                    };
                }
            }
            if (exports.FirstOrDefault(e => e.StartsWith("il2cpp_", StringComparison.Ordinal)) is { } genericExport)
                return new RuntimeHelper(address, HelperKind.Export, genericExport, $"直接导出 {genericExport}", sites);
        }

        var names = map.Image.DebugFunctionSymbols.TryGetValue(address, out var dbg) && dbg.Length > 0
            ? "未映射符号：" + string.Join(", ", dbg.Select(d => d.QualifiedName).Distinct().Take(3))
            : "无符号记录";
        return new RuntimeHelper(address, HelperKind.Unknown, null, names, sites);
    }

    private bool MatchesRule(HelperRule rule, DebugFunctionSymbol symbol, ulong address)
    {
        if (!string.Equals(symbol.QualifiedName, rule.QualifiedName, StringComparison.Ordinal))
            return false;
        if (!rule.HasSignatureFilter)
            return true;
        // 带参数摘要的修饰符号直接按参数个数与首参类型精确匹配。
        if (symbol.ParameterCount is not null || symbol.FirstParameterType is not null)
            return rule.MatchesDecorated(symbol);
        // 无参数摘要的符号（如导出的未修饰名）：先看全映像该限定名是否唯一；多地址重载时按同类间调用边消歧。
        if (!addressesByQualifiedName.TryGetValue(rule.QualifiedName, out var peers) || peers.Length == 0)
            return false;
        if (peers.Length == 1)
            return true;
        if (scan is null || rule.Overload == OverloadRole.Unique)
            return false;

        var peerSet = peers.ToHashSet();
        var callsPeer = CallsAnyPeer(address, peerSet);
        var calledByPeer = peers.Any(other => other != address && CallsTarget(other, address));
        return rule.Overload switch
        {
            OverloadRole.CalleeOfOverload => calledByPeer && !callsPeer,
            OverloadRole.CallerOfOverload => callsPeer && !calledByPeer,
            _ => false,
        };
    }

    private bool CallsAnyPeer(ulong fromAddress, HashSet<ulong> peerSet)
    {
        var idx = map.EntryIndex(fromAddress);
        if (idx < 0 || scan is null) return false;
        foreach (var r in scan.Of(idx))
            if (r.Kind is RefKind.Call or RefKind.TailCall && r.Target != fromAddress && peerSet.Contains(r.Target))
                return true;
        return false;
    }

    private bool CallsTarget(ulong fromAddress, ulong target)
    {
        var idx = map.EntryIndex(fromAddress);
        if (idx < 0 || scan is null) return false;
        foreach (var r in scan.Of(idx))
            if (r.Kind is RefKind.Call or RefKind.TailCall && r.Target == target)
                return true;
        return false;
    }
}

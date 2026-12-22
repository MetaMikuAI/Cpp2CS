using Cpp2CS.Ir;
using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Facts;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>按事实层事实计算调用目标读取与写出的存储单元；结果由调用方的缓存持有。</summary>
internal static class FactCallSignatures
{
    private static Storage X(int i) => Storage.Gpr(i);

    internal static CallSignature? Resolve(ProgramFacts facts, ulong target) =>
        Resolve(facts.Base, facts.AdjustorTargets, facts.Unregistered, target);

    internal static CallSignature? Resolve(BaseFacts facts, ulong target) =>
        Resolve(facts, EmptyFactTables.Adjustors, EmptyFactTables.Unregistered, target);

    /// <summary>
    /// helper 原型（libil2cpp 2022.3 codegen/il2cpp-codegen.h 与 vm 导出）：
    /// InitMetadata(uintptr_t* slot) → 槽位的值；InitializedTypeInfo(klass) → klass；il2cpp_runtime_class_init(klass)；
    /// NullCheck(obj)（未内联的判空）；il2cpp_object_new(klass) → obj；il2cpp_array_new_specific(klass, length) → array；il2cpp_value_box(klass, data) → obj；
    /// IsInst(obj, klass) → obj；il2cpp_class_is_assignable_from(klass, oklass) → bool；il2cpp_gc_wbarrier_set_field 的写屏障(ptr, value)；
    /// 接口慢路径(obj, klass, slot) → VirtualInvokeData*；il2cpp_raise_exception(ex, lastManagedFrame)；Rethrow(ex)；
    /// InitMethodRgctx(method) → method；dmb 屏障无参数。其余 helper 退回保守约定。
    /// </summary>
    private static CallSignature? Helper(BaseFacts facts, RuntimeHelper helper)
    {
        if (facts.Machine.Architecture == Cpp2CS.Model.Architecture.Arm64)
            return Arm64Helper(helper);
        var convention = facts.Abi.Convention;
        if (helper.Kind == HelperKind.Import)
            return facts.Machine.PlatformImports.ImportSignature(helper.Detail ?? "", convention);
        if (helper.Kind == HelperKind.WriteBarrier)
            return new(helper.Barrier?.Arguments(convention) ?? [convention.IntegerArguments[0], convention.IntegerArguments[1]], [], "helper");
        if (helper.Prototype is { } explicitPrototype)
            return convention.PrototypeSignature(explicitPrototype);
        var prototype = helper.Kind switch
        {
            HelperKind.NewArray or HelperKind.NewArrayFull => new HelperPrototype(OpKind.NewArray, 2, true),
            HelperKind.Unbox => new HelperPrototype(OpKind.Unbox, 1, true),
            HelperKind.Raise => new HelperPrototype(OpKind.Throw, 2, false),
            HelperKind.ConstrainedCall => new HelperPrototype(null, 6, false, "constrained-call"),
            HelperKind.GenericVirtualResolver => new HelperPrototype(null, 2, true),
            HelperKind.ReferenceOrContainsReferences => new HelperPrototype(null, 1, true),
            HelperKind.VirtualMethodLookup => new HelperPrototype(null, 2, true),
            HelperKind.StringNew => new HelperPrototype(null, 2, true),
            _ => HelperPrototypes.Fixed(helper.Kind, helper.Detail, helper.ReturnsInitializedMetadata),
        };
        return prototype is null ? null : convention.PrototypeSignature(prototype);
    }

    private static CallSignature? Arm64Helper(RuntimeHelper helper) => helper.Kind switch
    {
        // vm::MetadataCache::InitializeRuntimeMetadata(uintptr_t*) 返回槽位初始化之后的值；两个包装都保留 x0（一个加 dmb 后返回，一个直接尾调用）
        HelperKind.InitMetadata => new([X(0)], [X(0)], "helper"),
        HelperKind.InitializedTypeInfo or HelperKind.ObjectNew or HelperKind.InitMethodRgctx => new([X(0)], [X(0)], "helper"),
        HelperKind.ClassInit or HelperKind.NullCheck => new([X(0)], [], "helper"),
        HelperKind.NewArray or HelperKind.Box or HelperKind.IsInst or HelperKind.IsAssignableFrom => new([X(0), X(1)], [X(0)], "helper"),
        HelperKind.WriteBarrier => new([X(0), X(1)], [], "helper"),
        HelperKind.InterfaceLookup => new([X(0), X(1), X(2)], [X(0)], "helper"),
        HelperKind.Raise => new([X(0), X(1)], [], "helper"),
        HelperKind.Rethrow => new([X(0)], [], "helper"),
        HelperKind.Throw => new([], [], "helper"),
        HelperKind.GetException => new([], [X(0)], "helper"),
        HelperKind.MemoryBarrier => new([], [], "helper"),
        HelperKind.CompareExchangeReference => new([X(0), X(1), X(2)], [X(0)], "helper"),
        HelperKind.ExchangeReference => new([X(0), X(1)], [X(0)], "helper"),
        HelperKind.ReadByteArray => new([X(0), X(1)], [X(0)], "native-array-read"),
        HelperKind.GenericHasValue => new([X(0), X(1)], [X(0)], "generic-value-check"),
        HelperKind.ConstrainedCall => new([X(0), X(1), X(2), X(3), X(4), X(5)], [], "constrained-call"),
        HelperKind.UnboxAny => new([X(0), X(1), X(2)], [X(0)], "unbox-any"),
        HelperKind.GenericVirtualResolver => new([X(0), X(1)], [X(0)], "helper"),
        HelperKind.ReferenceOrContainsReferences => new([X(0)], [X(0)], "helper"),
        HelperKind.ResolveIcall => new([X(0)], [X(0)], "helper"),
        HelperKind.ThreadStaticData => new([X(0)], [X(0)], "helper"),
        HelperKind.Import => helper.Detail switch
        {
            "memcpy" or "memmove" or "memset" => new([X(0), X(1), X(2)], [X(0)], "libc"),
            "__stack_chk_fail" => new([], [], "libc"),
            "modf" => new([X(0), Storage.Vec(0)], [Storage.Vec(0)], "libm"),
            "sincosf" => new([X(0), X(1), Storage.Vec(0)], [], "libm"),
            var symbol when MathImportSignature.Find(symbol) is { } signature =>
                new(Enumerable.Range(0, signature.Parameters.Length).Select(signature.Register).ToArray(), [Storage.Vec(0)], "libm"),
            "__cxa_begin_catch" => new([X(0)], [X(0)], "libc++abi"),
            "__cxa_end_catch" => new([], [], "libc++abi"),
            _ => null,
        },
        _ => null,
    };

    private static Storage[] ResultsOf(IManagedAbi abi, AbiSignature signature) =>
        signature.Return is { Passing: Passing.Indirect }
        && abi.Convention.ResultBufferReturnedInIntegerResult
        && abi.Convention.IntegerResults.Length > 0
            ? [abi.Convention.IntegerResults[0]]
            : signature.Results;

    // 内部调用的原生实现不接受隐藏的 MethodInfo* 尾参，其余实参与返回位置与托管方法定义一致。
    private static CallSignature? InternalCall(IManagedAbi abi, MethodDef[] methods)
    {
        CallSignature? common = null;
        foreach (var method in methods)
        {
            if (abi.Classify(new MethodRef(method, [], []), out _) is not { } classified) return null;
            var reads = classified.MethodInfo is { } info ? classified.Reads.Where(r => r != info.Register).ToArray() : classified.Reads;
            var signature = new CallSignature(reads, ResultsOf(abi, classified), "internal-call");
            if (common is null) common = signature;
            else if (!common.Reads.SequenceEqual(signature.Reads) || !common.Results.SequenceEqual(signature.Results)) return null;
        }
        return common;
    }

    private static CallSignature? Resolve(BaseFacts facts, IAdjustorFacts adjustors, IUnregisteredFacts unregistered, ulong target)
    {
        var abi = facts.Abi;
        CallSignature? signature = null;
        if (adjustors.At(target) is { } adjusted && abi.Classify(adjusted.Method, out _) is { } adjustedSignature)
            signature = new(adjustedSignature.Reads, ResultsOf(abi, adjustedSignature), "registered-adjustor-target") { MethodInfo = adjustedSignature.MethodInfo?.Register };
        else if (unregistered.At(target) is { } identity)
            signature = new(identity.Abi.Reads, ResultsOf(abi, identity.Abi), "inferred-definition") { MethodInfo = identity.Abi.MethodInfo?.Register };
        else if (facts.InternalCalls.At(target) is { Length: > 0 } internalCalls && InternalCall(abi, internalCalls) is { } internalSignature)
            signature = internalSignature;
        else if (facts.Helpers.At(target) is { } helper) signature = Helper(facts, helper);
        else
        {
            var forms = new List<CallSignature>();
            foreach (var entry in facts.EntriesAt(target))
            {
                if (entry.Kind == EntryKind.Invoker)
                {
                    // void (*InvokerMethod)(Il2CppMethodPointer, const MethodInfo*, void* obj, void** args, void* returnValue)
                    signature = facts.Machine.Architecture == Cpp2CS.Model.Architecture.Arm64
                        ? new([X(0), X(1), X(2), X(3), X(4)], [], "invoker")
                        : abi.Convention.CCallSignature(
                            [CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer],
                            CArgKind.Void,
                            "invoker");
                    return signature;
                }
                if (entry is { Method: { } method, Kind: EntryKind.Method or EntryKind.GenericMethod or EntryKind.AdjustorThunk or EntryKind.GenericAdjustorThunk }
                    && abi.Classify(method, out _) is { } classified)
                {
                    var hidden = classified.MethodInfo?.Register;
                    var form = new CallSignature(classified.Reads, ResultsOf(abi, classified), "metadata") { MethodInfo = hidden, MethodInfos = hidden is { } register ? [register] : [] };
                    if (!forms.Any(f => f.MethodInfo == hidden && f.Reads.AsSpan().SequenceEqual(form.Reads) && f.Results.AsSpan().SequenceEqual(form.Results))) forms.Add(form);
                }
            }
            signature = Merge(forms);
        }
        return signature;
    }

    /// <summary>
    /// 机器码相同的方法共用一个地址，签名可以不同，实际调用哪一个要到调用点才能确定。读取与写出取各签名的并集，
    /// 只取其中一个会丢掉另一个方法的实参或返回值；放置 MethodInfo* 的寄存器不一致时不指定。
    /// </summary>
    internal static CallSignature? Merge(IReadOnlyList<CallSignature> forms) => forms switch
    {
        [] => null,
        [var only] => only,
        _ => new(forms.SelectMany(f => f.Reads).Distinct().ToArray(), forms.SelectMany(f => f.Results).Distinct().ToArray(), forms[0].Source)
        {
            MethodInfo = forms.All(f => f.MethodInfo == forms[0].MethodInfo) ? forms[0].MethodInfo : null,
            MethodInfos = forms.SelectMany(f => f.MethodInfos).Distinct().ToArray(),
        },
    };
}

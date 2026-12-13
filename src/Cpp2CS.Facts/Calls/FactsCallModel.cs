using System.Collections.Concurrent;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Facts;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// 按事实层确定调用读写的寄存器：
/// 托管方法入口按前端托管 ABI（<see cref="IManagedAbi"/>）；调用器按 InvokerMethod 原型；
/// 运行时 helper 按 C 原型与调用约定换算；其余（间接调用、未识别目标、无法分类的签名）退回保守约定。
/// 实例按目标线程安全地缓存签名。
/// </summary>
public sealed class FactsCallModel : ICallModel
{
    private readonly ProgramFacts facts;
    private readonly IManagedAbi abi;
    private readonly ConservativeCallModel conservative;
    private readonly CallingConvention convention;
    private readonly ConcurrentDictionary<ulong, CallSignature?> cache = new();

    public FactsCallModel(ProgramFacts facts, IManagedAbi abi)
    {
        this.facts = facts;
        this.abi = abi;
        convention = abi.Convention;
        conservative = new ConservativeCallModel(convention);
    }

    /// <summary>固定 helper 的物理读写与投影共用原型，其余 ABI 按已证的原生约定捕获。</summary>
    private CallSignature? Helper(RuntimeHelper helper) => RuntimeHelperAbi.Signature(helper, convention, facts.Base.PlatformImports) ?? helper.Kind switch
    {
        HelperKind.WriteBarrier when helper.Barrier is { } barrier => new(barrier.Arguments(convention), [], "gc-write-barrier"),
        HelperKind.GenericVirtualResolver => convention.CCallSignature([CArgKind.Integer, CArgKind.Integer], CArgKind.Integer, "helper"),
        HelperKind.InterfaceLookup => InterfaceLookupOperands.Signature(convention),
        HelperKind.ConstrainedCall => convention.CCallSignature(
            [CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer], CArgKind.Void, "constrained-call"),
        HelperKind.Import when helper.Detail is { } symbol => facts.Base.PlatformImports.ImportSignature(symbol, convention),
        _ => null,
    };

    /// <summary>目标的签名；没有可靠依据时为 null（调用方使用保守约定）。</summary>
    public CallSignature? Signature(ulong target) => cache.GetOrAdd(target, ComputeSignature);

    private CallSignature? ComputeSignature(ulong target)
    {
        var entries = facts.EntriesAt(target);
        CallSignature? signature;
        if (entries.Length != 0) signature = Registered(entries);
        else signature = facts.Helpers.At(target) is { } helper ? Helper(helper) : null;
        // 机器 SSA 仅捕获寄存器。隐藏参数的栈偏移参与共识，但不能作为 Call.Sources 中的一项。
        if (signature?.MethodInfo is { Bank: Bank.Stack }) signature = signature with { MethodInfo = null };
        return signature;
    }

    private CallSignature? Metadata(AbiSignature? signature, string source)
    {
        if (signature is null) return null;
        var results = signature.Results;
        if (results.Length == 0 && convention.ResultBufferReturnedInIntegerResult
            && signature.Return is { Passing: Passing.Indirect, Type: var returnType }
            && !SharedTypes.IsVariableSized(returnType)
            && convention.IntegerResults.Length > 0)
            results = [convention.IntegerResults[0]];
        return new(signature.Reads, results, source) { MethodInfo = abi.MethodInfoPiece(signature)?.Register };
    }

    private CallSignature? Registered(CodeEntry[] entries)
    {
        CallSignature? common = null;
        foreach (var entry in entries)
        {
            var next = entry.Kind switch
            {
                // InvokerMethod(methodPointer, methodInfo, obj, args, returnAddress) 返回 void。
                EntryKind.Invoker => convention.CCallSignature(
                    [CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer], CArgKind.Void, "invoker"),
                EntryKind.Method or EntryKind.GenericMethod or EntryKind.AdjustorThunk or EntryKind.GenericAdjustorThunk
                    when entry.Method is { } method => Metadata(abi.Classify(method, out _), "metadata"),
                _ => null,
            };
            if (next is null) return null;
            if (common is null) { common = next; continue; }
            // 机器 SSA 复制整个寄存器，参数名、签名顺序和寄存器内有效位数不改变这次读取。
            // 返回寄存器的顺序同时用作结果编号，保留其一致性。
            if (common.MethodInfo != next.MethodInfo || !common.Results.AsSpan().SequenceEqual(next.Results)) return null;
            if (!common.Reads.AsSpan().SequenceEqual(next.Reads))
            {
                if (!common.Reads.ToHashSet().SetEquals(next.Reads)) return null;
                common = common with { Reads = [.. common.Reads.OrderBy(r => r.Bank).ThenBy(r => r.Index)] };
            }
        }
        return common;
    }

    private CallSignature? Of(Call call) =>
        call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target } ? Signature(target.Value) : null;

    public IReadOnlyList<Storage> Reads(Call call) => Of(call)?.Reads ?? conservative.Reads(call);

    public IReadOnlyList<Storage> Results(Call call) =>
        call.Kind is CallKind.Tail or CallKind.TailIndirect ? [] : Of(call)?.Results ?? conservative.Results(call);

    public IReadOnlyList<Storage> CallerClobbered => convention.Clobbered;
    public IReadOnlyList<Storage> Clobbers(Call call) => CallerClobbered;
}

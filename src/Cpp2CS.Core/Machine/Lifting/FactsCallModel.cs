using System.Collections.Concurrent;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Machine.Lifting;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>一个调用目标读取与写出的寄存器，以及依据。</summary>
public sealed record CallSignature(Storage[] Reads, Storage[] Results, string Source)
{
    /// <summary>托管签名中 MethodInfo* 参数的寄存器（IL2CPP 常不设置它，或原样转传调用方收到的值）。</summary>
    public Storage? MethodInfo { get; init; }
}

/// <summary>
/// 按事实层给出的调用目标签名确定调用读写的寄存器：
/// 托管方法入口按元数据签名；调用器按 InvokerMethod 原型；运行时 helper 按 C 原型；其余退回保守约定。
/// 实例按目标线程安全地缓存签名。
/// </summary>
public sealed class FactsCallModel : ICallModel
{
    private readonly ICallFacts facts;
    private readonly ConservativeCallModel conservative;
    private readonly CallingConvention convention;
    private readonly ConcurrentDictionary<ulong, CallSignature?> cache = new();

    public FactsCallModel(ICallFacts facts, CallingConvention convention)
    {
        this.facts = facts;
        this.convention = convention;
        conservative = new ConservativeCallModel(convention);
    }

    /// <summary>目标的签名；没有可靠依据时为 null（调用方使用保守约定）。</summary>
    public CallSignature? Signature(ulong target) => cache.GetOrAdd(target, facts.ResolveSignature);

    private CallSignature? Of(Call call) =>
        call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target } ? Signature(target.Value) : null;

    public IReadOnlyList<Storage> Reads(Call call) => Of(call)?.Reads ?? conservative.Reads(call);

    public IReadOnlyList<Storage> Results(Call call) =>
        call.Kind is CallKind.Tail or CallKind.TailIndirect ? [] : Of(call)?.Results ?? conservative.Results(call);

    public IReadOnlyList<Storage> Clobbers(Call call) => convention.Clobbered;
}

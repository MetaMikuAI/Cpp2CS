using System.Collections.Concurrent;
using Cpp2CS.Facts;
using Cpp2CS.Kernel.Lowering;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Waist;

namespace Cpp2CS.Pipeline;

/// <summary>将新内核的 <see cref="KernelMethodRecovery"/> 适配到 <see cref="IMethodRecovery"/>，供发布流水线与执行对照器共用。</summary>
public sealed class KernelRecoveryAdapter : IMethodRecovery
{
    private readonly KernelMethodRecovery inner;

    public KernelRecoveryAdapter(
        FactsBundle bundle,
        ManagedTypes types,
        IEnumerable<IRecognizer>? catalogRecognizers = null,
        IReadOnlySet<string>? platformTags = null,
        ConcurrentDictionary<MethodRequest, MethodRecoveryResult>? finished = null)
    {
        inner = new KernelMethodRecovery(
            bundle.Machine,
            bundle.Facts,
            types,
            bundle.Facts.Base.Abi,
            catalogRecognizers,
            platformTags,
            finished);
    }

    public MethodRecoveryResult Recover(RecoveryTarget target) =>
        target.Shared ? inner.RecoverShared(target.Instance, target.Entry) : inner.RecoverInstance(target.Instance, target.Entry);

    public MethodRecoveryResult Recover(MethodRef method, ulong entry) => inner.Recover(method, entry);
    public MethodRecoveryResult RecoverInstance(MethodRef method, ulong entry) => inner.RecoverInstance(method, entry);
    public MethodRecoveryResult RecoverDefinition(MethodDef method) => inner.RecoverDefinition(method);
    public MethodRecoveryResult? Summary(MethodRef method) => inner.Summary(method);
}

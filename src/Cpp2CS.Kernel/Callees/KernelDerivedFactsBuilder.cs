using Cpp2CS.Facts;

namespace Cpp2CS.Kernel.Callees;

/// <summary>内核提供的派生事实构建器：未注册入口身份推断与注册调整桩目标。</summary>
public sealed class KernelDerivedFactsBuilder : IDerivedFactsBuilder
{
    public static KernelDerivedFactsBuilder Instance { get; } = new();

    public IUnregisteredFacts BuildUnregistered(BaseFacts basis, Action<string>? log) => UnregisteredInference.Build(basis, log);

    public IAdjustorFacts BuildAdjustors(BaseFacts basis) => AdjustorTargets.Build(basis);
}

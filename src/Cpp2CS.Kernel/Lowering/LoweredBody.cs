using Cpp2CS.Ir;
using Cpp2CS.Kernel.Lowering;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>机器下降产物。待证构造和局部分配边界随方法体交给模板阶段。</summary>
internal sealed record LoweredBody(ManagedBody? Body, IReadOnlyList<RecoveryHole> Holes,
    IReadOnlyDictionary<Variable, NativeConstruction> Constructions, int NextLocal)
{
    public IReadOnlyList<CallResolution> Calls { get; init; } = [];
    public bool HasAmbiguousFoldedCall { get; init; }
}

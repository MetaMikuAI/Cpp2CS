using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models;

/// <summary>单轮只读分析的各层模型产物（脱离旧 L2 的 IdiomResult 内部状态）。</summary>
public sealed record MethodAnalysis(
    MethodRef Method,
    ulong Entry,
    MachineSignature Signature,
    MachineFunction Function,
    MemoryLayout Memory,
    ValueModel Values)
{
    internal MethodEnvironment Environment { get; init; } = null!;
}

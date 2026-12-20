using Cpp2CS.Recovery.Shape;

namespace Cpp2CS.Recovery.Control;

/// <summary>拆分前的正常后继。机器边以块为身份，下降后只能用标签寻址。</summary>
internal sealed class NativeSuccessors(MachineFunction function)
{
    internal PathSplitting.SplitLabels Labels { get; } = new();
    private readonly Dictionary<ulong, ulong[]> nativeTargets = !function.Blocks.Any(b => b.Handler is not null) ? []
        : function.Blocks.GroupBy(b => b.Start).ToDictionary(g => g.Key, g => g.SelectMany(Targets).ToArray());

    // 跳转表可以有多个相同目标，核对时必须保留每一个下标。
    private static IEnumerable<ulong> Targets(Block block) =>
        block.Statements.LastOrDefault() is IndirectJump { Targets.Length: > 0 } table
            ? table.Targets : block.NormalSuccessors.Select(b => b.Start);

    internal static RecoveryHole? CheckLabels(MachineFunction graph)
    {
        var seen = new HashSet<ulong>();
        foreach (var block in graph.Blocks)
            if (!seen.Add(block.Start))
                return new(block.Start, $"控制流一致性 块标签 0x{block.Start:x} 重复，无法唯一确定后继");
        return null;
    }

    // 后面的帧提升和异常归一化能证明分支恒定。原生投影在拆分完成时逐项核对，不能跨过折叠比较边数。
    internal RecoveryHole? CheckSplit(MachineFunction graph)
    {
        if (CheckLabels(graph) is { } duplicate) return duplicate;
        if (nativeTargets.Count == 0) return null;
        foreach (var block in graph.Blocks)
            if (CheckExit(block, Targets(block).ToArray()) is { } problem) return problem;
        return null;
    }

    internal RecoveryHole? CheckExit(Block block, IReadOnlyList<ulong> targets)
    {
        if (CheckLowering(block, targets) is { } mismatch) return mismatch;
        if (nativeTargets.TryGetValue(Labels.Exit(block.Start), out var expected) && !targets.Select(Labels.Origin).SequenceEqual(expected))
            return new(block.Start, $"控制流一致性 0x{block.Start:x} 的拆分出口 {Show(targets.Select(Labels.Origin))} 与原生后继 {Show(expected)} 不符");
        return null;
    }

    internal static RecoveryHole? CheckLowering(Block block, IReadOnlyList<ulong> targets)
    {
        var normal = block.NormalSuccessors.Select(t => t.Start);
        var ordered = block.Statements.LastOrDefault() is IndirectJump ? targets.Distinct() : targets;
        if (!ordered.SequenceEqual(normal))
            return new(block.Start, $"控制流一致性 0x{block.Start:x} 的跳转标签 {Show(targets)} 与机器后继 {Show(normal)} 不符");
        if (!targets.SequenceEqual(Targets(block)))
            return new(block.Start, $"控制流一致性 0x{block.Start:x} 的跳转表下标与机器目标不符");
        return null;
    }

    private static string Show(IEnumerable<ulong> values) => string.Join(",", values.Select(a => $"0x{a:x}"));
}

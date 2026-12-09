using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Machine.Storage;

// 间接跳转本身不证明调用者接收结果。在尚未清理的原生 SSA 上检查 SP 与返回链接，保留保存它的真实内存写。
internal static class RestoredTailFrame
{
    internal static HashSet<ulong> Find(FunctionLifter lifter, ulong entry, IFrameCallEffects effects)
    {
        HashSet<ulong> sites = [];
        var convention = lifter.Machine.Convention;
        if (convention.ReturnLink is not { } link) return sites;
        var raw = lifter.ControlFlow(entry);
        if (raw.Problems.Count != 0 || raw.EntryBlock.IsLandingPad || raw.EntryBlock.Predecessors.Count != 0
            || raw.Blocks.Any(b => b.Statements.Any(s => s is Opaque))) return sites;
        if (Lowering.BuildRegisters(raw, convention, lifter.Calls, out _).Count != 0) return sites;
        var history = new RegisterHistory(raw, r => r == link);
        var frame = new FrameModel(raw, effects);
        foreach (var block in raw.Blocks)
        {
            if (block.Statements.LastOrDefault() is not Call { Kind: CallKind.TailIndirect, DoesNotReturn: false, StackPointer: { } sp } tail
                || block.Successors.Count != 0 || block.Handler is not null || raw.Range.ExceptionTargetAt(tail.Address) != default
                || frame.Slot(sp) != 0 || history.Before(block, block.Statements.Count - 1, tail.Address, link) is not { } returns) continue;
            if (returns.Version == 0 || ReloadsLink(returns)) sites.Add(tail.Address);
        }
        return sites;

        bool ReloadsLink(Variable value)
        {
            foreach (var block in raw.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                    if (block.Statements[i] is Define { Target: var target, Value: Load load } && target == value && load.Width == link.Width)
                        return frame.Slot(load.Address) is < 0 and var offset
                            && frame.StoredValue(block, i, offset, link.Width, normalPathsOnly: true)
                                is Use { Variable.Version: 0 } input && input.Width == link.Width && input.Variable.Storage == link;
            return false;
        }
    }
}

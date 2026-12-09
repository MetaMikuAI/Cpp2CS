using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

/// <summary>块中第 Index 条语句执行前的位置；Count 表示所有语句执行之后。</summary>
public readonly record struct StatementPoint(Block Block, int Index);

/// <summary>前驱末尾的可插入位置，以及这条正常边向合流块传入的完整 SSA 实参行。</summary>
public sealed record IncomingPlacement(Block Predecessor, int Index, IReadOnlyDictionary<Variable, Variable> Sources);

public static class NativePaths
{
    /// <summary>前驱到目标只有一条正常边时，取这条边上的整行实参。</summary>
    public static IReadOnlyDictionary<Variable, Variable>? Incoming(Block join, Block predecessor)
        => Incoming(predecessor, NormalSide(predecessor, join));

    private static int NormalSide(Block from, Block to) => from.NormalSuccessors.Count(b => b == to) == 1 ? from.Successors.IndexOf(to) : -1;

    public static IReadOnlyDictionary<Variable, Variable>? Incoming(Block from, int side)
    {
        if ((uint)side >= (uint)from.NormalSuccessorCount) return null;
        var to = from.Successors[side];
        return Bindings(to.Statements.OfType<Phi>(), MachineFunction.PredecessorIndex(from, side), to.Predecessors.Count);
    }

    /// <summary>条件的一臂沿单入口、单正常出口的块汇入另一臂。允许中间块另有自己的异常出口。</summary>
    internal static (List<Block> Blocks, Block Join)? SingleEntryArm(Block head, Branch branch, int side)
    {
        if ((uint)side >= 2 || !head.HasBranchSuccessors(branch) || branch.Target == branch.Fallthrough) return null;
        var join = head.Successors[1 - side];
        if (join == head || join.Index == 0 || join.IsLandingPad || head.Handler == join || !join.Predecessors.Contains(head)) return null;
        var blocks = new List<Block>();
        var previous = head;
        var current = head.Successors[side];
        while (current != join)
        {
            // 重访必须来自另一前驱或经过 head，两者都终止证明。
            if (current == head || current.Index == 0 || current.IsLandingPad || current.Predecessors is not [var parent]
                || parent != previous || previous.Handler == current || current.NormalSuccessorCount != 1) return null;
            var next = current.Successors[0];
            var last = current.Statements.LastOrDefault();
            if (last is Jump jump && jump.Target != next.Start || last is Branch or IndirectJump or Return or Trap or Call { EndsNormalFlow: true })
                return null;
            blocks.Add(current);
            previous = current;
            current = next;
        }
        return previous.Handler != join && join.Predecessors.Contains(previous) ? (blocks, join) : null;
    }

    // 只沿不产生值的正常跳转前进。保留处理区边界和归档的物理写；重边始终由后继槽定位。
    internal static (Block From, int Side)? ThroughEmptyJumps(MachineFunction function, Block from, int side, bool exclusive)
    {
        if ((uint)side >= (uint)from.NormalSuccessorCount || from.IsLandingPad) return null;
        var origin = from;
        HashSet<Block>? seen = null;
        while (true)
        {
            var via = from.Successors[side];
            if (via == origin || via == function.EntryBlock || via.IsLandingPad || via.Handler != from.Handler) return null;
            if (via.Successors is [var back] && (back == via || back == origin || seen?.Contains(back) == true)) return null;
            if (exclusive && via.Predecessors.Count != 1 || !CanForward(function, from, via)) return (from, side);
            if (!(seen ??= []).Add(via)) return null;
            from = via;
            side = 0;
        }
    }

    internal static bool CanForward(MachineFunction function, Block from, Block via, bool projectPhis = false)
    {
        if (from == via || from.IsLandingPad || from.Handler is not null || via == function.EntryBlock || via.IsLandingPad
            || via.Handler is not null || via.Successors is not [var next] || next == via || next == from
            || next == function.EntryBlock || next.IsLandingPad) return false;
        foreach (var statement in via.Statements)
            if (statement is not Nop && !(projectPhis && statement is Phi)
                && !(statement is Jump jump && ReferenceEquals(statement, via.Statements[^1]) && jump.Target == next.Start)) return false;
        if (function.Dead.Any(d => d.Block == via)) return false;
        if (function.Range.ExceptionRegions.Length == 0) return true;
        var at = from.Statements.LastOrDefault()?.Address ?? from.Start;
        return SameExceptionContext(function.Range, at, via.Start) && SameExceptionContext(function.Range, at, next.Start)
            && via.Statements.All(s => SameExceptionContext(function.Range, at, s.Address));
    }

    // 同一对块的重边按出现顺序对应（与 MachineFunction.PredecessorIndex 相同）；异常槽不参与投影。
    private static bool NormalInputs(Block join, Block parent, int count) =>
        parent.Handler != join && parent.NormalSuccessors.Count(to => to == join) == count;

    /// <summary>φ 的每个物理实参都来自正常前驱末尾。异常边传递抛出点状态。</summary>
    internal static bool NormalInputs(Block join, Phi phi) => !join.IsLandingPad && phi.Sources.Length > 0
        && phi.Sources.Length == join.Predecessors.Count && phi.Sources.All(source => source?.Width == phi.Target.Width)
        && join.Predecessors.GroupBy(parent => parent).All(group => NormalInputs(join, group.Key, group.Count()));

    private static Dictionary<Variable, Variable>? Bindings(IEnumerable<Phi> phis, int index, int count)
    {
        var row = new Dictionary<Variable, Variable>();
        foreach (var phi in phis)
            if (Source(phi, index, count) is not { } source || !row.TryAdd(phi.Target, source)) return null;
        return row;
    }

    /// <summary>入边只传已经获得的值及其纯计算。</summary>
    internal static IncomingPlacement[] ComputationPlacements(Block join) => Placements(join, effect: false);

    /// <summary>可抛出操作只能沿独占的正常出口移动；调用方另核实原生位置的异常作用域和处理块输入。</summary>
    internal static IncomingPlacement[] EffectPlacements(Block join) => Placements(join, effect: true);

    private static IncomingPlacement[] Placements(Block join, bool effect)
    {
        if (join.Predecessors.Count < 2 || join.IsLandingPad) return [];
        var phis = join.Statements.OfType<Phi>().ToArray();
        if (phis.Length == 0) return [];

        var incoming = new IncomingPlacement[join.Predecessors.Count];
        var byParent = join.Predecessors.Select((parent, index) => (parent, index)).ToLookup(p => p.parent, p => p.index);
        foreach (var inputs in byParent)
        {
            var parent = inputs.Key;
            if (parent == join || (effect ? parent.IsLandingPad || inputs.Count() != 1 : parent.Handler is not null)
                || !NormalInputs(join, parent, inputs.Count())) return [];
            var last = parent.Statements.LastOrDefault();
            var normal = parent.Handler is null ? parent.Successors : parent.NormalSuccessors.ToList();
            if (effect && (normal.Count != 1 || last is IndirectJump)) return [];
            var position = parent.Statements.Count;
            switch (last)
            {
                case Jump jump when normal.Count == 1 && normal[0].Start == jump.Target:
                case Branch branch when normal.Count == 2 && normal[0].Start == branch.Target && normal[1].Start == branch.Fallthrough:
                case IndirectJump when normal.Count > 0:
                    position--;
                    break;
                case Jump or Branch or IndirectJump or Return or Trap or Call { EndsNormalFlow: true }:
                    return [];
                default:
                    if (normal.Count != 1) return [];
                    break;
            }
            foreach (var i in inputs)
            {
                if (Bindings(phis, i, incoming.Length) is not { } row) return [];
                incoming[i] = new(parent, position, row);
            }
        }
        return incoming;
    }

    internal static bool SameNormalInputs(Block join, Block first, Block second, Func<Variable, Variable, Variable, bool> equal) =>
        SameNormalInputs((first, NormalSide(first, join)), (second, NormalSide(second, join)), equal);

    internal static bool SameNormalInputs((Block From, int Side) a, (Block From, int Side) b, Func<Variable, Variable, Variable, bool> equal)
    {
        if ((uint)a.Side >= (uint)a.From.NormalSuccessorCount || (uint)b.Side >= (uint)b.From.NormalSuccessorCount) return false;
        var to = a.From.Successors[a.Side];
        return to == b.From.Successors[b.Side] && SameRow(to, MachineFunction.PredecessorIndex(a.From, a.Side),
            MachineFunction.PredecessorIndex(b.From, b.Side), equal);
    }

    private static Variable? Source(Phi phi, int index, int count) => phi.Sources.Length == count && (uint)index < (uint)count
        && phi.Sources[index] is { } source && source.Width == phi.Target.Width ? source : null;

    private static bool SameRow(Block to, int first, int second, Func<Variable, Variable, Variable, bool> equal)
    {
        var phis = to.Statements.OfType<Phi>();
        HashSet<Variable>? targets = null;
        // 先验证整行。比较函数可记录具体的失效见证，损坏的边不能向它提交任何实参。
        return phis.All(p => Source(p, first, to.Predecessors.Count) is not null && Source(p, second, to.Predecessors.Count) is not null
                && (targets ??= []).Add(p.Target))
            && phis.All(p => equal(p.Target, p.Sources[first], p.Sources[second]));
    }

    /// <summary>复用同一处理入口时，两条物理异常边必须传入等价的整行 SSA 实参。</summary>
    internal static bool SameExceptionInputs(Block a, Block b, Func<Variable, Variable, bool> equal)
    {
        if (a.Handler != b.Handler) return false;
        if (a.Handler is not { } pad) return true;
        bool HasEdge(Block from) => from.Successors.LastOrDefault() == pad
            && from.Successors.Count(s => s == pad) == pad.Predecessors.Count(p => p == from);
        if (!HasEdge(a) || !HasEdge(b)) return false;
        var first = MachineFunction.PredecessorIndex(a, a.Successors.Count - 1);
        var second = MachineFunction.PredecessorIndex(b, b.Successors.Count - 1);
        return SameRow(pad, first, second, (_, left, right) => equal(left, right));
    }

    internal static bool SameExceptionContext(CodeFunction range, ulong first, ulong last)
    {
        return range.Contains(first) && range.Contains(last) && range.ExceptionTargetAt(first) == range.ExceptionTargetAt(last);
    }

    /// <summary>回溯所有到达 to 的正常路径；每条都须经过 from，且 [from, to) 中的语句均通过检查。</summary>
    internal static bool AllBetween(MachineFunction function, StatementPoint from, StatementPoint to, Func<Stmt, bool> preserves)
    {
        if ((uint)from.Index > (uint)from.Block.Statements.Count || (uint)to.Index > (uint)to.Block.Statements.Count)
            return false;
        if (from.Block == to.Block)
            return from.Index <= to.Index && Accepts(from.Block, from.Index, to.Index, preserves);

        var seen = new HashSet<Block>();
        var pending = new Stack<StatementPoint>();
        pending.Push(to);
        var reached = false;
        while (pending.TryPop(out var point))
        {
            var block = point.Block;
            var atSource = block == from.Block;
            if (!Accepts(block, atSource ? from.Index : 0, point.Index, preserves)) return false;
            if (atSource)
            {
                reached = true;
                continue;
            }
            if (block == function.EntryBlock || block.IsLandingPad || block.Predecessors.Count == 0) return false;
            foreach (var predecessor in block.Predecessors)
            {
                if (predecessor.Handler == block) return false;
                // 初次到达 to 只检查了前缀；经回边再次经过它时也要检查余下语句。
                if (seen.Add(predecessor)) pending.Push(new(predecessor, predecessor.Statements.Count));
            }
        }
        return reached;
    }

    private static bool Accepts(Block block, int first, int end, Func<Stmt, bool> preserves)
    {
        for (var i = first; i < end; i++)
            if (!preserves(block.Statements[i])) return false;
        return true;
    }

    /// <summary>逆序枚举唯一路径上的既往语句，在合流、异常入口或回环处截止。</summary>
    internal static IEnumerable<Stmt> BeforeOnSinglePath(StatementPoint point, bool requireExclusiveExit = false)
    {
        if ((uint)point.Index > (uint)point.Block.Statements.Count) yield break;
        var seen = new HashSet<Block>();
        while (seen.Add(point.Block))
        {
            var block = point.Block;
            for (var i = point.Index - 1; i >= 0; i--) yield return block.Statements[i];
            if (block.IsLandingPad || block.Predecessors is not [var predecessor] || predecessor.Handler == block
                || !predecessor.NormalSuccessors.Contains(block) || requireExclusiveExit && predecessor.NormalSuccessorCount != 1) yield break;
            point = new(predecessor, predecessor.Statements.Count);
        }
    }
}

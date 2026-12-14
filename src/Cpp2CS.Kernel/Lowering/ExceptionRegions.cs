using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>
/// 一个异常区域：Try 与 Handler 均按最终块序排列、连续且单入口；
/// <see cref="CatchEntry"/> 非空时为接住托管异常对象的 catch 区域（W7 归一交付），否则为只做清理的 fault 区域。
/// </summary>
internal sealed record ExceptionRegionPlan(
    Block Pad,
    IReadOnlyList<Block> Try,
    IReadOnlyList<Block> Handler,
    CatchEntry? CatchEntry,
    bool IsCatch);

internal sealed record ExceptionPlan(IReadOnlyList<ExceptionRegionPlan> Regions, IReadOnlyList<Block> Order);

/// <summary>
/// 由 W7 归一后的异常控制流图构造 CIL 合法异常区域（设计图纸 5.5“内核分三步”第 1 步；改写自旧版 Recovery/Control/ExceptionRegions.cs）。
/// 内核只消费 <see cref="MachineFunction.NormalizedExceptions"/> 与显式 <see cref="CatchEntry"/>/<see cref="Rethrow"/>/<see cref="ContinueUnwind"/> 语句，
/// 不读取 selector、包装对象或原生寄存器。
/// <list type="bullet">
/// <item>若机器层异常归一失败，返回归一记录中的明确失败原因（如各失败子类或未接入平台说明）。</item>
/// <item>对每个活动处理入口，以抛出块的最近公共支配者求 try 范围（若覆盖发往别处的抛出点则退到 <see cref="Between"/>）；处理块为入口支配的块且禁止外部前驱。</item>
/// <item>try 范围内不带异常边的块不得含可抛语句（调用、再抛、继续展开），否则留洞。</item>
/// <item>核对区域之间只嵌套或不相交，按区域嵌套排布连续块序（处理入口固定为处理区首块），并按内层优先排序供 CIL 异常表直接写出。</item>
/// </list>
/// </summary>
internal static class ExceptionRegions
{
    public static RecoveryResult<ExceptionPlan> Build(MachineFunction function)
    {
        if (function.NormalizedExceptions is { Succeeded: false } failed)
        {
            var reason = failed.FailureReason ?? $"异常 机器层归一失败（{failed.FailureKind}）";
            return RecoveryDiagnostics.Fail(function.Entry, reason, rule: "ExceptionRegions");
        }
        if (function.NormalizedExceptions is null
            && (function.Range.HasExceptionRegions || function.Range.ExceptionHandler is not null
                || function.Blocks.Any(b => b.Handler is not null || b.IsLandingPad)))
        {
            return RecoveryDiagnostics.Fail(function.Entry, "异常 尚未执行机器层异常归一", rule: "ExceptionRegions");
        }

        var pads = function.Blocks.Where(b => b.IsLandingPad && b.Predecessors.Any(p => p.Handler == b)).ToArray();
        if (pads.Length == 0)
        {
            if (function.Blocks.Any(b => b.Handler is not null))
                return RecoveryDiagnostics.Fail(function.Entry, "异常 存在未对应活动处理入口的异常边", rule: "ExceptionRegions");
            return new ExceptionPlan([], MachineFunction.ReversePostorder(function.EntryBlock, out _));
        }

        var dominators = Dominators.Compute(function);
        var index = function.Blocks.Select((b, i) => (b, i)).ToDictionary(p => p.b, p => p.i);
        var padSet = pads.ToHashSet();
        var regions = new List<ExceptionRegionPlan>(pads.Length);

        foreach (var pad in pads)
        {
            for (var p = 0; p < pad.Predecessors.Count; p++)
            {
                var pred = pad.Predecessors[p];
                var slot = MachineFunction.SuccessorIndex(pad, p);
                if (pred.Handler != pad || slot != pred.Successors.Count - 1)
                    return RecoveryDiagnostics.Fail(pad.Start, "异常 处理入口存在非异常前驱", rule: "ExceptionRegions");
            }

            var throwing = function.Blocks.Where(b => b.Handler == pad).ToArray();
            if (throwing.Length == 0)
                return RecoveryDiagnostics.Fail(pad.Start, "异常 处理入口没有受保护的抛出块", rule: "ExceptionRegions");

            var entry = throwing.Aggregate((a, b) => CommonDominator(dominators, function, a, b));
            var handler = function.Blocks.Where(b => dominators.Dominates(pad.Index, b.Index)).ToHashSet();
            var tryBlocks = Reaching(throwing, entry, dominators).Where(b => !handler.Contains(b)).ToHashSet();
            if (tryBlocks.Any(b => Foreign(b, pad, tryBlocks)))
                tryBlocks = Between(throwing, handler, pad);
            if (tryBlocks.Count == 0)
                return RecoveryDiagnostics.Fail(pad.Start, "异常 无法构造非空保护区", rule: "ExceptionRegions");

            foreach (var block in handler)
                foreach (var predecessor in block.Predecessors)
                    if (block != pad && !handler.Contains(predecessor))
                        return RecoveryDiagnostics.Fail(block.Start, "异常 处理块有处理入口以外的外部前驱", rule: "ExceptionRegions");

            var catchEntries = pad.Statements.OfType<CatchEntry>().ToArray();
            if (catchEntries.Length > 1)
                return RecoveryDiagnostics.Fail(pad.Start, "异常 处理入口存在多个 CatchEntry", rule: "ExceptionRegions");
            var catchEntry = catchEntries.Length == 1 ? catchEntries[0] : null;

            // 核对非入口的处理块内不存在孤立 CatchEntry（嵌套内层入口的 CatchEntry 除外）。
            foreach (var block in handler)
            {
                if (ReferenceEquals(block, pad)) continue;
                if (block.Statements.Any(s => s is CatchEntry) && !padSet.Contains(block))
                    return RecoveryDiagnostics.Fail(block.Start, "异常 处理块中部存在不在处理入口的 CatchEntry", rule: "ExceptionRegions");
            }

            // 固定把处理入口排在处理区首位，确保 CIL HandlerStart 准确指向入口。
            var orderedHandler = new Block[handler.Count];
            orderedHandler[0] = pad;
            var pos = 1;
            foreach (var b in handler.Where(b => !ReferenceEquals(b, pad)).OrderBy(b => index[b]))
                orderedHandler[pos++] = b;

            regions.Add(new(pad, tryBlocks.OrderBy(b => index[b]).ToArray(), orderedHandler, catchEntry, catchEntry is not null));
        }

        EncloseInner(regions, index);

        // 扩大 try 不得接管原本发往外层的异常。
        foreach (var region in regions)
            foreach (var block in region.Try)
                if (Foreign(block, region.Pad, region.Try))
                    return RecoveryDiagnostics.Fail(block.Start, "异常 try 扩张覆盖了发往其他处理体的调用", rule: "ExceptionRegions");

        // try 的范围按支配关系求，会比异常表登记的宽；只许多圈进不会抛出的块。
        // 没有异常边的块里的调用，原生代码中异常直接向外传播，圈进 try 会被这个处理体接住。
        foreach (var region in regions)
            foreach (var block in region.Try)
                if (block.Handler is null && block.Statements.Any(s => s is Call or Rethrow or ContinueUnwind))
                    return RecoveryDiagnostics.Fail(block.Start, "异常 try 范围内有不带异常边的可抛语句", rule: "ExceptionRegions");

        // 区域之间只能嵌套（一个区域整体位于另一个的 try 或处理块中）或不相交。
        foreach (var a in regions)
            foreach (var b in regions)
            {
                if (ReferenceEquals(a, b)) continue;
                var all = a.Try.Concat(a.Handler).ToArray();
                if (!all.Any(x => b.Try.Contains(x) || b.Handler.Contains(x))) continue;
                if (all.All(b.Try.Contains) || all.All(b.Handler.Contains)) continue;
                var other = b.Try.Concat(b.Handler).ToArray();
                if (other.All(a.Try.Contains) || other.All(a.Handler.Contains)) continue;
                return RecoveryDiagnostics.Fail(a.Pad.Start, "异常 区域交叉", rule: "ExceptionRegions");
            }

        var order = Layout(function.Blocks, regions);
        if (order.Count != function.Blocks.Count || !ReferenceEquals(order[0], function.EntryBlock))
            return RecoveryDiagnostics.Fail(function.Entry, "异常 区域排布未能保留方法入口或全部可达块", rule: "ExceptionRegions");

        var orderPos = order.Select((b, i) => (b, i)).ToDictionary(p => p.b, p => p.i);
        var finalRegions = new List<ExceptionRegionPlan>(regions.Count);
        foreach (var r in regions)
        {
            var orderedTry = r.Try.OrderBy(b => orderPos[b]).ToArray();
            var orderedHandler = r.Handler.OrderBy(b => orderPos[b]).ToArray();
            if (!IsContiguous(orderedTry, orderPos) || !IsContiguous(orderedHandler, orderPos))
                return RecoveryDiagnostics.Fail(r.Pad.Start, "异常 排布后保护区或处理区不连续", rule: "ExceptionRegions");
            if (!ReferenceEquals(orderedHandler[0], r.Pad))
                return RecoveryDiagnostics.Fail(r.Pad.Start, "异常 排布后处理入口未位于处理区首块", rule: "ExceptionRegions");
            finalRegions.Add(r with { Try = orderedTry, Handler = orderedHandler });
        }

        // ECMA-335 要求嵌套异常表条目内层在前、外层在后。
        finalRegions.Sort((a, b) =>
        {
            var sizeCmp = (a.Try.Count + a.Handler.Count).CompareTo(b.Try.Count + b.Handler.Count);
            return sizeCmp != 0 ? sizeCmp : orderPos[a.Try[0]].CompareTo(orderPos[b.Try[0]]);
        });

        return new ExceptionPlan(finalRegions, order);
    }

    private static bool IsContiguous(IReadOnlyList<Block> blocks, Dictionary<Block, int> orderPos) =>
        blocks.Count > 0 && orderPos[blocks[^1]] - orderPos[blocks[0]] + 1 == blocks.Count;

    private static Block CommonDominator(Dominators dominators, MachineFunction function, Block a, Block b)
    {
        var x = a.Index;
        var y = b.Index;
        while (!dominators.Dominates(x, y)) x = dominators.Idom[x];
        return function.Blocks[x];
    }

    /// <summary>
    /// 内层 try 位于外层 try 中时，内层的处理块也要整体在外层 try 中。处理块是落地块支配的块，末尾常有只跳回循环头的块：
    /// 它们到不了外层的抛出点，不在外层的 try 里。这些块的异常不发往别处，并入外层 try 不改变语义。
    /// </summary>
    private static void EncloseInner(List<ExceptionRegionPlan> regions, IReadOnlyDictionary<Block, int> index)
    {
        for (var changed = true; changed;)
        {
            changed = false;
            for (var i = 0; i < regions.Count; i++)
                foreach (var inner in regions.ToArray())
                {
                    var outer = regions[i];
                    if (ReferenceEquals(inner, outer) || !inner.Try.All(outer.Try.Contains)) continue;
                    var missing = inner.Handler.Where(b => !outer.Try.Contains(b)).ToArray();
                    if (missing.Length == 0 || missing.Any(b => outer.Handler.Contains(b) || b.Handler is { } pad && pad != outer.Pad)) continue;
                    regions[i] = outer with { Try = outer.Try.Concat(missing).OrderBy(b => index[b]).ToArray() };
                    changed = true;
                }
        }
    }

    /// <summary>块的异常发往这个 try 之外的处理体：它的处理体不嵌套在 try 中。</summary>
    private static bool Foreign(Block block, Block pad, IReadOnlyCollection<Block> tryBlocks) =>
        block.Handler is { } actual && actual != pad && !tryBlocks.Contains(actual);

    /// <summary>
    /// 位于两个抛出块之间的块：从抛出块出发可达，又能到达抛出块；不经过这个 try 的处理体。
    /// 循环把发往其他处理体的块也带进两个抛出块之间；这些块不属于 try，去掉后在余下的块里重新求闭包，直到没有越界的块。
    /// </summary>
    private static HashSet<Block> Between(IReadOnlyCollection<Block> throwing, IReadOnlySet<Block> handler, Block pad)
    {
        static HashSet<Block> Closure(IEnumerable<Block> from, Func<Block, IEnumerable<Block>> next, IReadOnlySet<Block> excluded)
        {
            var seen = new HashSet<Block>(from);
            var work = new Stack<Block>(seen);
            while (work.TryPop(out var block))
                foreach (var other in next(block))
                    if (!excluded.Contains(other) && seen.Add(other)) work.Push(other);
            return seen;
        }
        var excluded = new HashSet<Block>(handler);
        while (true)
        {
            var forward = Closure(throwing, b => b.Successors, excluded);
            forward.IntersectWith(Closure(throwing, b => b.Predecessors, excluded));
            var foreign = forward.Where(b => !throwing.Contains(b) && Foreign(b, pad, forward)).ToArray();
            if (foreign.Length == 0) return forward;
            excluded.UnionWith(foreign);
        }
    }

    /// <summary>入口支配的、能到达任一抛出块的块。</summary>
    private static IEnumerable<Block> Reaching(IReadOnlyCollection<Block> throwing, Block entry, Dominators dominators)
    {
        var result = new HashSet<Block>(throwing) { entry };
        var work = new Stack<Block>(throwing);
        while (work.Count > 0)
            foreach (var predecessor in work.Pop().Predecessors)
                if (dominators.Dominates(entry.Index, predecessor.Index) && result.Add(predecessor)) work.Push(predecessor);
        return result;
    }

    /// <summary>按区域嵌套排列块：区域的 try 与处理块各自连续，内层区域同样展开。</summary>
    private static IReadOnlyList<Block> Layout(IReadOnlyList<Block> scope, IReadOnlyList<ExceptionRegionPlan> regions)
    {
        var inScope = scope.ToHashSet();
        var candidates = regions.Where(r => r.Try.Concat(r.Handler).All(inScope.Contains)).ToArray();
        var top = candidates.Where(r => !candidates.Any(o => !ReferenceEquals(o, r)
            && r.Try.Concat(r.Handler).All(b => o.Try.Contains(b) || o.Handler.Contains(b))
            && o.Try.Count + o.Handler.Count > r.Try.Count + r.Handler.Count)).ToArray();
        var owner = new Dictionary<Block, ExceptionRegionPlan>();
        foreach (var region in top)
            foreach (var block in region.Try.Concat(region.Handler)) owner[block] = region;
        var result = new List<Block>();
        var done = new HashSet<ExceptionRegionPlan>();
        foreach (var block in scope)
        {
            if (!owner.TryGetValue(block, out var region)) { result.Add(block); continue; }
            if (!done.Add(region)) continue;
            var rest = regions.Where(r => !ReferenceEquals(r, region)).ToArray();
            result.AddRange(Layout(region.Try, rest));
            result.AddRange(Layout(region.Handler, rest));
        }
        return result;
    }
}

using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Recovery.Control;

/// <summary>一个异常区域：Try 与 Handler 按块序排列，首块为入口；Catch 为取得托管异常的 catch（BeginCatch 所在），否则为 fault。</summary>
internal sealed record ExceptionRegionPlan(Block Pad, IReadOnlyList<Block> Try, IReadOnlyList<Block> Handler, Call? BeginCatch)
{
    public bool IsCatch => BeginCatch is not null;
}

/// <summary>
/// 由落地块构造 IL 异常区域。try：异常边指向落地块的块，取它们的最近公共支配者为入口，
/// 加上入口支配的、能到达这些块的全部块；这样会接管发往其他处理体的抛出点时，收缩到位于两个抛出点之间的块。
/// 处理块：落地块支配的块。try 可以有多个入口（状态机的分派被线程化进 try），由 <see cref="ExceptionEntries"/> 收拢为一个。
/// 落地块取得托管异常（BeginCatch）时为 catch（IL2CPP 对托管异常一律捕获 Il2CppExceptionWrapper，类型筛选在处理块的代码里），
/// 否则为只做清理的 fault。块序按区域嵌套排列，使每个区域在块序中连续。
/// </summary>
internal static class ExceptionRegions
{
    public static RecoveryResult<(IReadOnlyList<ExceptionRegionPlan> Regions, IReadOnlyList<Block> Order)> Build(MachineFunction function)
    {
        var pads = function.Blocks.Where(b => b.IsLandingPad && b.Predecessors.Any(p => p.Handler == b)).ToArray();
        var order = function.Blocks.ToList();
        if (pads.Length == 0) return (Array.Empty<ExceptionRegionPlan>(), order);
        var dominators = Dominators.Compute(function);
        var index = function.Blocks.Select((b, i) => (b, i)).ToDictionary(p => p.b, p => p.i);
        var regions = new List<ExceptionRegionPlan>();
        foreach (var pad in pads)
        {
            var throwing = function.Blocks.Where(b => b.Handler == pad).ToArray();
            var entry = function.Blocks[throwing.Select(b => b.Index).Aggregate(dominators.Common)];
            var handler = function.Blocks.Where(b => dominators.Dominates(pad.Index, b.Index)).ToHashSet();
            var tryBlocks = Reaching(throwing, entry, dominators, around: true).Where(b => !handler.Contains(b)).ToHashSet();
            // 末尾判断次数的循环，入口就是循环头：绕过回边收进来的是整个循环体，里面不受保护的调用不能进 try。
            var straight = Reaching(throwing, entry, dominators, around: false).Where(b => !handler.Contains(b)).ToHashSet();
            if (tryBlocks.Any(b => !straight.Contains(b) && Exposed(function, b, listed: false))) tryBlocks = straight;
            if (tryBlocks.Any(b => Foreign(b, pad, tryBlocks) || Exposed(function, b))) tryBlocks = Between(function, throwing, handler, pad);
            foreach (var block in handler)
                foreach (var predecessor in block.Predecessors)
                    if (block != pad && !handler.Contains(predecessor))
                        return RecoveryDiagnostics.Fail(block.Start, "异常 处理块有落地块以外的入口", rule: "Exceptions");
            var beginCatch = pad.Statements.OfType<Call>().FirstOrDefault(c => c.Op?.Kind == OpKind.BeginCatch)
                ?? handler.SelectMany(b => b.Statements).OfType<Call>().FirstOrDefault(c => c.Op?.Kind == OpKind.BeginCatch);
            regions.Add(new(pad, tryBlocks.OrderBy(b => index[b]).ToArray(), handler.OrderBy(b => index[b]).ToArray(), beginCatch));
        }
        EncloseInner(function, regions, index);
        // 扩大 try 不得接管原本发往外层的异常。
        foreach (var region in regions)
            foreach (var block in region.Try)
                if (Foreign(block, region.Pad, region.Try))
                    return RecoveryDiagnostics.Fail(block.Start, "异常 try 扩张覆盖了发往其他处理体的调用", rule: "Exceptions");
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
                return RecoveryDiagnostics.Fail(a.Pad.Start, "异常 区域交叉", rule: "Exceptions");
            }
        return (regions, Layout(function.Blocks, regions));
    }

    /// <summary>
    /// 内层 try 位于外层 try 中时，内层的处理块也要整体在外层 try 中。处理块是落地块支配的块，末尾常有只跳回循环头的块：
    /// 它们到不了外层的抛出点，不在外层的 try 里。这些块的异常不发往别处，并入外层 try 不改变语义。
    /// 里面有不受保护又可能抛出的调用时不并：它的异常会被外层错误地接住，两个区域交叉，留洞。
    /// </summary>
    private static void EncloseInner(MachineFunction function, List<ExceptionRegionPlan> regions, IReadOnlyDictionary<Block, int> index)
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
                    if (missing.Length == 0 || missing.Any(b => outer.Handler.Contains(b) || b.Handler is { } pad && pad != outer.Pad || Exposed(function, b))) continue;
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
    private static HashSet<Block> Between(MachineFunction function, IReadOnlyCollection<Block> throwing, IReadOnlySet<Block> handler, Block pad)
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
            var foreign = forward.Where(b => !throwing.Contains(b) && (Foreign(b, pad, forward) || Exposed(function, b))).ToArray();
            if (foreign.Length == 0) return forward;
            excluded.UnionWith(foreign);
        }
    }

    /// <summary>
    /// 块里有不受保护、又可能抛出的调用：没有挂处理块，操作本身可能抛出，原生的调用点表也没有排除。表里没有登记的位置，编译器认定不会抛。
    /// 按状态登记保护的平台没有这张表，说不准：catch 里继续往外抛的那次抛出、编译器知道不会抛出的调用都没有登记，listed 时一律不算。
    /// </summary>
    private static bool Exposed(MachineFunction function, Block block, bool listed = true) => block.Handler is null && !(listed && function.ProtectionByState is not null)
        && block.Statements.OfType<Call>().Any(c => (c.Op is null || c.Op.Kind is not (OpKind.Import or OpKind.ImportOutPair) && Idioms.FoldedCheckEdges.MayThrow(c) && Runtime.RuntimeOps.Effects(c.Op).MayThrow) && !function.NeverUnwinds(c.NativeExceptionSite ?? c.Address));

    /// <summary>入口支配的、能到达任一抛出块的块。around 为 false 时到入口为止，不再沿回到入口的边往回走。</summary>
    private static HashSet<Block> Reaching(IReadOnlyCollection<Block> throwing, Block entry, Dominators dominators, bool around)
    {
        var result = new HashSet<Block>(throwing) { entry };
        var work = new Stack<Block>(throwing);
        while (work.TryPop(out var block))
            foreach (var predecessor in block == entry && !around ? [] : block.Predecessors)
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

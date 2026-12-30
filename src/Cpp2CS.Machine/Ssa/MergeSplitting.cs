using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// 合流拆分：编译器把几条路径上相同的尾部合成一段，这里把它复制回各条路径。进入合流块的关键边先切开，合流块连同终结语句复制到每个前驱，
/// φ 在各副本中取对应来源，副本中重复的定义经 <see cref="SsaRepair"/> 恢复为 SSA。哪个块该拆由调用方按需求给出，复制只有这一处。
/// </summary>
internal static class MergeSplitting
{
    /// <summary>每轮只拆一个合流块；switch 的各分支共用一条装箱或调用尾部时，每层合流各要一轮。</summary>
    private const int Rounds = 32;
    internal const int MaxStatements = 96;
    /// <summary>复制的语句总量上限；分支很多的 switch 汇到短合流块也在此内。</summary>
    private const int MaxCopiedStatements = 16 * MaxStatements;

    /// <param name="Groups">每条入边属于哪一组，同组共用一份副本；为 null 时每条入边各一份。</param>
    /// <param name="Last">需要分开的最后一条语句。它之后还有调用、写入或分支时，那些仍只留一份。</param>
    internal sealed record Demand(Block Merge, int[]? Groups = null, Stmt? Last = null);

    /// <param name="demands">按当前的函数给出要拆的合流块，每拆一处重新求一次，取第一个能拆的。</param>
    /// <param name="recognize">拆开之后才完整的写法在这里识别；有改动时再清理一次。</param>
    internal static int Run(MachineFunction function, Func<IEnumerable<Demand>> demands, ICallModel calls, SplitLabels labels,
        Func<bool>? recognize = null, Action<string>? trace = null)
    {
        var split = 0;
        for (var round = 0; round < Rounds; round++)
        {
            if (demands().FirstOrDefault(d => Splittable(function, d.Merge)) is not { } demand) break;
            if (demand.Last is { } last) CutAfter(function, demand.Merge, last, labels);
            SplitCriticalEdges(function, demand.Merge, labels);
            trace?.Invoke($"cut-{round}");
            if (demand.Groups is { } groups) JoinGroups(function, demand.Merge, groups, labels);
            Duplicate(function, demand.Merge, calls, labels);
            trace?.Invoke($"duplicate-{round}");
            split++;
            Clean(function);
            trace?.Invoke($"cleanup-{round}");
            if (recognize?.Invoke() == true) Clean(function);
        }
        return split;
    }

    private static bool Splittable(MachineFunction function, Block merge) => !merge.IsLandingPad && merge.Predecessors.Count >= 2
        && merge.Statements.Count <= MaxStatements && merge.Predecessors.Count * merge.Statements.Count <= MaxCopiedStatements
        && merge.Predecessors.Distinct().Count() == merge.Predecessors.Count && !merge.Successors.Contains(merge) && merge.Predecessors.All(p => !p.IsLandingPad && Enters(p, merge)) && KeepsRegions(function, merge);

    /// <summary>
    /// 拆开之后，没有调用换了保护。会换的有两种：合流块就是某个 try 的入口（各抛出块的最近公共支配者），拆开后入口移到前面，前驱里不受保护的调用被并进 try；
    /// 合流块里有调用，保护它的处理块又跳回这里，那一份副本落进这个处理块，不再受它保护。
    /// 正常路径与处理块在结尾共用的调用照拆；副本不受保护、处理块外面却还有一层 try 时，由区域构建拒绝并进外层。
    /// 落地块之后不做事的直线路径随后会收缩掉，几个落地块也就并成一个，所以收缩前后的两种归法都要看。
    /// </summary>
    private static bool KeepsRegions(MachineFunction function, Block merge)
    {
        var throwing = function.Blocks.Where(b => b.Handler is not null).ToArray();
        if (throwing.Length == 0) return true;
        var dominators = Dominators.Compute(function);
        return throwing.GroupBy(b => b.Handler!).Concat(throwing.GroupBy(b => Landing(b.Handler!))).All(region => region.Select(b => b.Index).Aggregate(dominators.Common) != merge.Index
            && !(merge.Handler is { } own && Landing(own) == Landing(region.Key) && merge.Statements.Any(s => s is Call)
                && !dominators.Dominates(region.Key.Index, merge.Index) && merge.Predecessors.Any(p => dominators.Dominates(region.Key.Index, p.Index))));
    }

    /// <summary>落地块之后不做事的直线路径走到的块。</summary>
    private static Block Landing(Block pad)
    {
        var visited = new HashSet<Block>();
        while (visited.Add(pad) && pad.Successors is [var next] && !pad.Statements.Any(s => s is Call or Store or OrderedAccess)) pad = next;
        return pad;
    }

    /// <summary>前驱这条边切得开：跳转、两个去向不同的条件分支，或者经落空进入。跳转表的去向要核对，不在中间加块。</summary>
    private static bool Enters(Block from, Block merge) => from.Statements.LastOrDefault() switch
    {
        Jump jump => jump.Target == merge.Start,
        Branch branch => branch.Target != branch.Fallthrough,
        var last => !Terminates(last) && from.NormalSuccessors.ToArray() is [var only] && only == merge,
    };

    private static void Clean(MachineFunction function)
    {
        if (Lowering.Cleanup(function) is [var error, ..]) throw new InvalidOperationException($"路径拆分后 SSA 不成立：{error}");
    }

    /// <summary>把合流块连同终结语句复制到每个前驱。前驱都以跳转进入合流块；合流块受保护时它们是新切出来的空块，副本仍由同一个处理块保护。</summary>
    private static void Duplicate(MachineFunction function, Block merge, ICallModel calls, SplitLabels labels)
    {
        var predecessors = merge.Predecessors.ToArray();
        var phis = merge.Statements.OfType<Phi>().ToArray();
        var body = merge.Statements.Where(s => s is not Phi).ToArray();
        var successors = merge.Successors.ToArray();
        var exitSources = successors.Select(s => (s, s.Predecessors.IndexOf(merge))).ToArray();
        var repaired = new HashSet<Variable>(phis.Select(p => p.Target));
        // 清理掉的定义仍供展开使用，新的版本号也要避开它们。
        var versions = function.Blocks.SelectMany(b => b.Statements).SelectMany(Defined).Concat(function.Dead.Select(d => d.Define.Target)).GroupBy(v => v.Storage).ToDictionary(g => g.Key, g => g.Max(v => v.Version) + 1);
        foreach (var statement in body)
            if (statement is Define define) repaired.Add(define.Target);
            else if (statement is Call call) repaired.UnionWith(call.Defines.Where(d => d is not null));
            else if (statement is OrderedAccess { Defined: { } defined }) repaired.Add(defined);
        int? temp = null;
        for (var j = 0; j < predecessors.Length; j++)
        {
            var from = predecessors[j];
            labels.CopyExit(from.Start, merge.Start);
            from.Statements.RemoveAt(from.Statements.Count - 1);
            // φ 同时取值，写成赋值就有先后：循环头里以另一个 φ 为来源的，取的是前一次循环的值，先读出来再赋。
            var earlier = new Dictionary<Variable, Variable>();
            foreach (var phi in phis)
                if (phi.Sources[j] is { } source && source != phi.Target && !earlier.ContainsKey(source) && phis.Any(p => p.Target == source))
                {
                    earlier[source] = new Variable(new Storage(Bank.Temp, temp ??= NextTemp(function), source.Width), 1);
                    temp++;
                    from.Statements.Add(new Define(phi.Address, earlier[source], new Use(source, source.Width)));
                }
            foreach (var phi in phis)
                from.Statements.Add(new Define(phi.Address, phi.Target, phi.Sources[j] is { } source ? new Use(earlier.GetValueOrDefault(source, source), phi.Target.Width) : new Unknown("φ 来源缺失", phi.Target.Width, UnknownKind.Undefined)));
            foreach (var statement in body)
            {
                // 每条路径各有自己的语句：帧模型和改写器都按语句的身份记位置。
                if (statement is not Call call) { from.Statements.Add(statement with { }); continue; }
                var fresh = call.Defines.Select(d => d is null ? null! : d with { Version = versions[d.Storage]++ }).ToArray();
                var copy = call.Duplicate() with { Defines = fresh };
                from.Statements.Add(copy);
                for (var r = 0; r < fresh.Length; r++)
                    if (call.Defines[r] is { } original)
                        from.Statements.Insert(from.Statements.Count, new Define(call.Address, original, new Use(fresh[r], original.Width)));
            }
            // 调用之后的复制定义必须位于终结语句之前。
            MoveTerminatorLast(from);
            MachineFunction.RemoveEdge(from, merge);
            foreach (var (successor, index) in exitSources)
            {
                if (successor == merge.Handler) MachineFunction.AttachHandler(from, successor);
                else MachineFunction.AddEdge(from, successor);
                for (var i = 0; i < successor.Statements.Count && successor.Statements[i] is Phi phi; i++)
                    successor.Statements[i] = phi with { Sources = [.. phi.Sources, phi.Sources[index]] };
            }
        }
        foreach (var successor in successors) MachineFunction.RemoveEdge(merge, successor);
        function.Renumber();
        SsaRepair.Run(function, repaired, calls, calls.Convention.StackPointer);
    }

    private static void MoveTerminatorLast(Block block)
    {
        var index = block.Statements.FindLastIndex(Terminates);
        if (index < 0 || index == block.Statements.Count - 1) return;
        var terminator = block.Statements[index];
        block.Statements.RemoveAt(index);
        block.Statements.Add(terminator);
    }

    private static bool Terminates(Stmt? statement) => statement is Jump or Branch or IndirectJump or Return or Trap or Call { Kind: CallKind.Tail or CallKind.TailIndirect };

    private static IEnumerable<Variable> Defined(Stmt statement) => statement switch
    {
        Phi p => [p.Target],
        Define d => [d.Target],
        Call c => c.Defines.OfType<Variable>(),
        OrderedAccess { Defined: { } def } => [def],
        _ => [],
    };

    /// <summary>还没有用过的临时单元编号；清理掉的定义仍供展开使用，也要避开。</summary>
    private static int NextTemp(MachineFunction function) => function.Blocks.SelectMany(b => b.Statements).SelectMany(s => s is Phi p ? p.Sources.OfType<Variable>().Append(p.Target) : Defined(s)).Concat(function.Dead.Select(d => d.Define.Target))
        .Where(v => v.Storage.Bank == Bank.Temp).Select(v => v.Storage.Index).DefaultIfEmpty(-1).Max() + 1;

    /// <summary>需要分开的语句之后还有调用、写入或分支时，从那里切成两块，后一块不复制。</summary>
    private static void CutAfter(MachineFunction function, Block merge, Stmt last, SplitLabels labels)
    {
        var at = merge.Statements.FindIndex(s => ReferenceEquals(s, last)) + 1;
        // 受保护的块不切：抛出那一刻处理块读到什么，要按整块算。
        if (at == 0 || merge.Handler is not null || !merge.NormalSuccessors.Any() || !merge.Statements.Skip(at).Any(s => s is Call or Store or OrderedAccess or Branch or IndirectJump)) return;
        var next = new Block(labels.Allocate(function, merge.Start)) { End = merge.End, Statements = merge.Statements.GetRange(at, merge.Statements.Count - at) };
        labels.CopyExit(next.Start, merge.Start);
        merge.Statements.RemoveRange(at, merge.Statements.Count - at);
        merge.Statements.Add(new Jump(last.Address, next.Start));
        foreach (var successor in merge.Successors)
        {
            next.Successors.Add(successor);
            successor.Predecessors[successor.Predecessors.IndexOf(merge)] = next;
        }
        merge.Successors.Clear();
        MachineFunction.AddEdge(merge, next);
        // 原来经落空进入后继的块，切开之后要有显式的跳转。
        if (!Terminates(next.Statements.LastOrDefault()) && next.NormalSuccessors.ToArray() is [var only]) next.Statements.Add(new Jump(next.End, only.Start));
        function.Blocks.Add(next);
        function.Renumber();
    }

    /// <summary>block 的第 at 条语句按条件选一个值，写成分支：两臂各定义自己的值，到后半段合流。块不受保护。</summary>
    public static void BranchOnSelect(MachineFunction function, Block block, int at, SplitLabels labels, Func<Variable> fresh)
    {
        var define = (Define)block.Statements[at];
        var choice = (Select)define.Value;
        var tail = function.SplitBlock(block, at + 1, labels.Allocate(function, block.Start), trimOriginalEnd: false, moveHandler: false);
        labels.CopyExit(tail.Start, block.Start);
        if (!Terminates(tail.Statements.LastOrDefault()) && tail.NormalSuccessors.ToArray() is [var next]) tail.Statements.Add(new Jump(tail.End, next.Start));
        MachineFunction.RemoveEdge(block, tail);
        var arms = new[] { choice.True, choice.False }.Select(value =>
        {
            var (label, own) = (labels.Allocate(function, tail.Start), fresh());
            var arm = new Block(label) { End = label, Statements = [new Define(define.Address, own, value), new Jump(define.Address, tail.Start)] };
            function.Blocks.Add(arm);
            MachineFunction.AddEdge(block, arm);
            MachineFunction.AddEdge(arm, tail);
            return (label, own);
        }).ToArray();
        block.Statements[at] = new Branch(define.Address, choice.Condition, arms[0].label, arms[1].label);
        tail.Statements.Insert(0, new Phi(define.Address, define.Target, [.. arms.Select(a => a.own)]));
    }

    /// <summary>同组的几条入边先并到一个块，组内取值不同的 φ 在那里合流。</summary>
    private static void JoinGroups(MachineFunction function, Block merge, int[] groups, SplitLabels labels)
    {
        var predecessors = merge.Predecessors.ToArray();
        var phis = merge.Statements.OfType<Phi>().ToArray();
        var next = NextTemp(function);
        foreach (var group in Enumerable.Range(0, predecessors.Length).GroupBy(i => groups[i]).Select(g => g.ToArray()).Where(g => g.Length > 1))
        {
            var address = labels.Allocate(function, merge.Start);
            var join = new Block(address) { End = address };
            var carried = phis.Select(phi =>
            {
                var sources = group.Select(i => phi.Sources[i]).ToArray();
                if (sources.Distinct().Count() == 1) return sources[0];
                var joined = new Variable(new Storage(Bank.Temp, next++, phi.Target.Width), 1);
                join.Statements.Add(new Phi(phi.Address, joined, sources));
                return joined;
            }).ToArray();
            join.Statements.Add(new Jump(address, merge.Start));
            foreach (var i in group)
            {
                MachineFunction.RemoveEdge(predecessors[i], merge);
                MachineFunction.AddEdge(predecessors[i], join);
                predecessors[i].Statements[^1] = (Jump)predecessors[i].Statements[^1] with { Target = address };
            }
            MachineFunction.AddEdge(join, merge);
            for (var (i, at) = (0, 0); i < merge.Statements.Count; i++)
                if (merge.Statements[i] is Phi phi) merge.Statements[i] = phi with { Sources = [.. phi.Sources, carried[at++]] };
            function.Blocks.Add(join);
        }
        function.Renumber();
    }

    /// <summary>以条件分支进入合流块的边、进出 try 的边插入只含跳转的块，使每个前驱都无条件进入合流块，而且能接着写副本。</summary>
    private static void SplitCriticalEdges(MachineFunction function, Block merge, SplitLabels labels)
    {
        for (var j = 0; j < merge.Predecessors.Count; j++)
        {
            var from = merge.Predecessors[j];
            // 机器块可通过隐式落空边进入后继；复制前把它写成显式跳转。
            if (from.NormalSuccessors.ToArray() is [var only] && only == merge && !Terminates(from.Statements.LastOrDefault()))
            {
                from.Statements.Add(new Jump(from.End, merge.Start));
                if (from.Handler is null && merge.Handler is null) continue;
            }
            // 进出 try 的边也要切开：复制的语句与前驱不一定由同一个处理块保护，不能并入前驱。
            var last = from.Statements.LastOrDefault();
            if (!(last is Branch { Target: var target, Fallthrough: var fallthrough } && target != fallthrough || last is Jump && (from.Handler ?? merge.Handler) is not null)) continue;
            var address = labels.Allocate(function, merge.Start);
            var middle = new Block(address) { End = address };
            middle.Statements.Add(new Jump(address, merge.Start));
            var k = from.Successors.IndexOf(merge);
            from.Successors[k] = middle;
            middle.Predecessors.Add(from);
            middle.Successors.Add(merge);
            merge.Predecessors[j] = middle;
            from.Statements[^1] = last switch
            {
                Branch branch => branch.Target == merge.Start ? branch with { Target = address } : branch with { Fallthrough = address },
                Jump jump => jump with { Target = address },
                _ => last!,
            };
            function.Blocks.Add(middle);
        }
        function.Renumber();
    }
}

/// <summary>拆分新建的块的标签。拆分后原块可能被删除，存活块数不能当作下一个编号；副本保留原生入口供出边核对。</summary>
internal sealed class SplitLabels
{
    private const ulong SyntheticBase = 0xffff_fff0_0000_0000;
    private ulong next = SyntheticBase;
    private readonly Dictionary<ulong, ulong> origins = [];

    // 复制后入口仍是前驱，终结语句来自被复制的合流块。
    private readonly Dictionary<ulong, ulong> exits = [];
    public ulong Exit(ulong label) => exits.GetValueOrDefault(label, label);
    public void CopyExit(ulong destination, ulong source) => exits[destination] = Exit(source);

    public ulong Origin(ulong label) => origins.GetValueOrDefault(label, label);

    public ulong Allocate(MachineFunction function, ulong target)
    {
        while (function.Blocks.Any(b => b.Start == next)) next++;
        var label = next++;
        origins.Add(label, Origin(target));
        return label;
    }
}

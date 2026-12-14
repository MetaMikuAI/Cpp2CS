using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Models;
using Cpp2CS.Kernel.Models.Effects;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>
/// 机械下降：按块把机器语句的效果写成托管语句。值从符号值按期望类型得到视图——数据搬运不产生语句，
/// 运算成为 IL 运算，读取按位置成为字段、元素或长度；读取只在被所在语句之外使用时落成局部；
/// 调用按机器签名重组 IL 实参，经指针的 ref 实参与结果缓冲区成为局部；φ 成为局部并在入边上并行赋值，
/// 不冲突的复制两端由 <see cref="LocalCoalescing"/> 合成同一个局部。
/// 表达不了的值与语句记为洞，方法体作为部分体保留。
/// </summary>
internal sealed partial class BodyBuilder
{
    private readonly MethodAnalysis analysis;
    private readonly TypeOracle oracle;
    private readonly ManagedTypes types;
    private readonly ValueModel values;
    private readonly Dictionary<Sym, LocalValue> locals = [];
    private readonly TypeUsePlan uses;
    private readonly HashSet<PhiSym> phis = [];
    private readonly List<RecoveryHole> holes = [];
    private readonly List<CallResolution> callResolutions = [];
    private readonly HashSet<ResultSym> constructions = [];
    private readonly HashSet<Call> checkedDirectCalls = new(ReferenceEqualityComparer.Instance);
    private readonly HashSet<ManagedStatement> omissibleReads = new(ReferenceEqualityComparer.Instance);
    /// <summary>清零序列的整体写入计划（<see cref="ZeroPlan"/>）与已经写出的位置。</summary>
    private readonly Dictionary<Store, List<(Location? Place, long Start, long End, Store? Emitter)>> zeroPlans = new(ReferenceEqualityComparer.Instance);
    private readonly HashSet<Location> emittedZeros = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<CatchEntry, LocalValue> exceptions = new(ReferenceEqualityComparer.Instance);
    private IReadOnlyList<ExceptionRegionPlan> regions = [];
    private EffectAnalysis effects = null!;
    private IReadOnlyList<Block> order = [];
    private Block? currentBlock;
    private (Block Block, int Index)? currentSite;
    private (Block From, int Side)? currentEdge;
    private int nextLocal;

    private readonly InlineEvidence fields;
    private readonly IInlineProof templates;
    private readonly Dictionary<Variable, NativeConstruction> pendingConstructions = [];
    private readonly IReadOnlyDictionary<ulong, IReadOnlyList<MethodRef>> ambiguousFoldedCalls;
    private readonly HashSet<Block> ambiguousFoldedBlocks = new(ReferenceEqualityComparer.Instance);

    private BodyBuilder(MethodAnalysis analysis, TypeOracle oracle, TypeUsePlan uses, InlineEvidence fields, IInlineProof templates,
        IReadOnlyDictionary<ulong, IReadOnlyList<MethodRef>>? ambiguousFoldedCalls)
    {
        this.analysis = analysis;
        this.oracle = oracle;
        this.fields = fields;
        this.templates = templates;
        this.ambiguousFoldedCalls = ambiguousFoldedCalls ?? new Dictionary<ulong, IReadOnlyList<MethodRef>>();
        types = oracle.Types;
        values = analysis.Values;
        this.uses = uses;
    }

    public static LoweredBody Build(MethodAnalysis analysis, TypeOracle oracle, TypeUsePlan uses, InlineEvidence fields, IInlineProof templates,
        IReadOnlyDictionary<ulong, IReadOnlyList<MethodRef>>? ambiguousFoldedCalls = null)
    {
        var builder = new BodyBuilder(analysis, oracle, uses, fields, templates, ambiguousFoldedCalls);
        return builder.Run() with { Calls = builder.callResolutions };
    }

    private LoweredBody Run()
    {
        if (!ExceptionRegions.Build(analysis.Function).TryGet(out var plan, out var failure))
            return new(null, [failure.ToHole()], new Dictionary<Variable, NativeConstruction>(), 0);
        regions = plan.Regions;
        effects = new(analysis, oracle, regions);
        order = plan.Order;
        return LowerBlocks();
    }

    private LoweredBody LowerBlocks()
    {
        foreach (var region in regions.Where(r => r.CatchEntry is not null))
            exceptions[region.CatchEntry!] = NewLocal(types.Corlib("System.Exception"));
        var lowered = new List<(Block Block, List<ManagedStatement> Statements, Terminator? Exit)>();
        var holeRanges = new Dictionary<Block, (int From, int To)>();
        foreach (var block in order)
        {
            var output = new List<ManagedStatement>();
            Terminator? exit = null;
            currentBlock = block;
            var holesBefore = holes.Count;
            currentOutput = output;
            for (var i = 0; i < block.Statements.Count && exit is null; i++)
            {
                scalarUse = (block, i);
                currentSite = (block, i);
                exit = Lower(block, i, output);
                if (expressionBudgetStop is not null) return ExpressionBudgetFailure();
                if (block.Statements[i] is Define defined) NoteScalar(defined, block, i, output);
            }
            currentSite = null;
            currentOutput = null;
            if (exit is null && output.LastOrDefault() is not (ManagedThrow or ManagedRethrow or ManagedReturn or ManagedEndFault or ManagedHole { Terminal: true }))
                exit = block.NormalSuccessorCount == 1 ? new Jump(block.End)
                    // 块止于不返回的调用（事实层已证明），之后不可达；IL 仍需要终结语句。
                    : block.NormalSuccessorCount == 0 && block.Statements.LastOrDefault() is Call { DoesNotReturn: true }
                        && output.LastOrDefault() is ManagedCall or ManagedAssignment { Value: NewObjectValue }
                        ? new Statement(new ManagedThrow(block.End, new ConstantValue(0, types.Object, Width(types.Object))))
                    : Fail(block.End, "控制 块没有终结语句", terminal: true);
            lowered.Add((block, output, exit));
            holeRanges[block] = (holesBefore, holes.Count);
        }
        scalarUse = null;
        foreach (var origin in scalarOrigins.Values.Where(s => s.Assignment is not null).OrderByDescending(s => s.Index))
            origin.Output.Insert(origin.Position, origin.Assignment!);
        // 托管终结语句（不返回的抛出等）之后的机器块在 IL 中不可达：删去它们及其中的洞。
        var reachable = Reachable(lowered.Select(l => (l.Block, l.Exit)).ToArray());
        foreach (var (block, (from, to)) in holeRanges.OrderByDescending(p => p.Value.From))
            if (!reachable.Contains(block)) holes.RemoveRange(from, to - from);
        lowered.RemoveAll(l => !reachable.Contains(l.Block));
        // φ 的闭包：入边赋值的来源可能用到新的 φ。
        var done = new HashSet<PhiSym>();
        var copies = new Dictionary<(Block From, int Side), List<ManagedCopy>>();
        var doneStructs = new HashSet<StructPhiPlan>();
        var outputs = lowered.ToDictionary(l => l.Block, l => l.Statements);
        // 入边上的值需要语句时写在前驱末尾（终结语句尚未加入）；异常边的赋值另有位置，不接受语句。
        List<ManagedCopy> IncomingCopies(Block to, int predecessor)
        {
            var from = to.Predecessors[predecessor];
            var side = MachineFunction.SuccessorIndex(to, predecessor);
            var exceptional = side == from.NormalSuccessorCount;
            currentOutput = exceptional ? null : outputs.GetValueOrDefault(from);
            currentSite = (from, from.Statements.Count);
            currentEdge = exceptional ? null : (from, side);
            sharedEdge = from.NormalSuccessorCount > 1;
            if (!copies.TryGetValue((from, side), out var list)) copies[(from, side)] = list = [];
            return list;
        }
        while (true)
        {
            var pending = phis.Except(done).ToArray();
            var pendingStructs = structPhis.Values.Except(doneStructs).ToArray();
            if (pending.Length == 0 && pendingStructs.Length == 0) break;
            foreach (var phi in pending)
            {
                done.Add(phi);
                var local = locals[phi];
                for (var j = 0; j < phi.Block.Predecessors.Count; j++)
                {
                    var from = phi.Block.Predecessors[j];
                    var list = IncomingCopies(phi.Block, j);
                    var source = phi.Sources[j] is { } s ? View(local.Type is ByRefRef ? oracle.EdgeSource(phi, j) : s, local.Type, from.End) : Hole(from.End, "φ 来源缺失", local.Type);
                    list.Add(new ManagedCopy(local, source));
                }
            }
            foreach (var plan in pendingStructs)
            {
                doneStructs.Add(plan);
                for (var j = 0; j < plan.Block.Predecessors.Count; j++)
                {
                    var from = plan.Block.Predecessors[j];
                    var list = IncomingCopies(plan.Block, j);
                    list.Add(new ManagedCopy(plan.Local, StructPhiSource(plan, j, from.End)));
                }
            }
        }
        if (expressionBudgetStop is not null) return ExpressionBudgetFailure();
        currentOutput = null;
        currentSite = null;
        currentEdge = null;
        sharedEdge = false;
        ManagedEdge Edge(Block from, int side) => new(from.Successors[side].Start, copies.GetValueOrDefault((from, side)) ?? []);
        var blocks = new List<ManagedBlock>();
        foreach (var (block, statements, exit) in lowered)
        {
            // 异常边的 φ 赋值放在可能抛出的语句之前：异常离开时局部已持有入边的值。
            if (block.Handler is not null && copies.TryGetValue((block, block.Successors.Count - 1), out var exceptional))
            {
                var at = exit is Statement { Value: ManagedThrow or ManagedRethrow }
                    ? statements.Count
                    : statements.FindLastIndex(s => s is ManagedCall or ManagedCheck or ManagedThrow or ManagedRethrow || ManagedEffects.Statement(s).MayThrow);
                statements.InsertRange(at < 0 ? statements.Count : at, exceptional.Select(c => (ManagedStatement)new ManagedAssignment(block.End, c.Target, c.Value) { ExceptionArrival = true }));
            }
            switch (exit)
            {
                case Jump jump: statements.Add(new ManagedJump(jump.Address, Edge(block, 0))); break;
                case Branch branch: statements.Add(new ManagedBranch(branch.Address, branch.Condition, Edge(block, 0), Edge(block, 1))); break;
                case Statement statement: statements.Add(statement.Value); break;
                case Switch table: statements.Add(new ManagedSwitch(table.Address, table.Index, table.Sides.Select(side => Edge(block, side)).ToArray())); break;
            }
            blocks.Add(new ManagedBlock(block.Start, statements));
        }
        var readLocals = blocks.SelectMany(b => b.Statements)
            .SelectMany(ManagedValues.InputsAndCopies).SelectMany(ManagedValues.Walk)
            .OfType<LocalValue>().Select(l => l.Variable).ToHashSet();
        foreach (var block in blocks)
            ((List<ManagedStatement>)block.Statements).RemoveAll(s => omissibleReads.Contains(s) && s is ManagedAssignment a && !readLocals.Contains(a.Target.Variable));
        ShareScalars(blocks);
        CheckInstructionIntrinsics(blocks);
        AnnotatePendingAccesses(blocks);
        if (blocks.SelectMany(b => b.Statements).FirstOrDefault(SynthesizesSelfCall) is { } recursive)
        {
            holes.Add(new RecoveryHole(recursive.Address, $"{analysis.Method} 的方法体就是这个运算本身，不能合成为对自己的调用")
                { Code = "recovery.RuntimeOperation" });
            return new(null, holes, pendingConstructions, nextLocal);
        }
        foreach (var result in constructions.Where(r => !locals.ContainsKey(r)))
            holes.Add(new RecoveryHole(result.Site.Address, "构造 分配后没有构造函数调用"));
        var managedRegions = regions
            .Where(r => reachable.Contains(r.Pad) && r.Try.Any(reachable.Contains))
            .Select(r => new ManagedRegion(
                r.Try.Where(reachable.Contains).Select(b => b.Start).ToArray(),
                r.Pad.Start,
                r.Handler.Where(reachable.Contains).Select(b => b.Start).ToArray(),
                r.CatchEntry is { } catchEntry ? exceptions[catchEntry] : null,
                r.IsCatch ? ManagedRegionKind.Catch : ManagedRegionKind.Fault))
            .ToArray();
        var body = new ManagedBody(analysis.Method, blocks) { Regions = managedRegions };
        if (managedRegions.Length > 0 && blocks.Select(b => b.Address).Distinct().Count() == blocks.Count)
            body = ExceptionEntries.Run(body, () => NewLocal(types.Int32));
        return new(body, holes, new Dictionary<Variable, NativeConstruction>(pendingConstructions), nextLocal)
        {
            HasAmbiguousFoldedCall = ambiguousFoldedBlocks.Any(reachable.Contains),
        };
    }

    /// <summary>沿托管终结语句的出边与区域的处理入口可达的块。</summary>
    private HashSet<Block> Reachable(IReadOnlyList<(Block Block, Terminator? Exit)> lowered)
    {
        var exits = lowered.ToDictionary(l => l.Block, l => l.Exit);
        var reached = new HashSet<Block>();
        var work = new Stack<Block>();
        void Visit(Block block)
        {
            if (exits.ContainsKey(block) && reached.Add(block)) work.Push(block);
        }
        Visit(lowered[0].Block);
        while (work.Count > 0)
        {
            var block = work.Pop();
            if (exits[block] is Jump or Branch or Switch)
                foreach (var target in block.NormalSuccessors) Visit(target);
            foreach (var region in regions.Where(r => r.Try.Contains(block))) Visit(region.Pad);
        }
        return reached;
    }

    // ---- 终结语句 ----

    private abstract record Terminator;
    private sealed record Jump(ulong Address) : Terminator;
    private sealed record Branch(ulong Address, ManagedValue Condition) : Terminator;
    private sealed record Statement(ManagedStatement Value) : Terminator;
    private sealed record Switch(ulong Address, ManagedValue Index, int[] Sides) : Terminator;

    // 跳表中多个表项可以共用一条正常边。仅有目标地址时，无法在指向同一地址的两条物理边间选择 φ 行。
    private static int[]? SwitchSides(Block block, ulong[] targets)
    {
        var slots = new Dictionary<ulong, int>();
        for (var side = 0; side < block.NormalSuccessorCount; side++)
            if (!slots.TryAdd(block.Successors[side].Start, side)) return null;
        var sides = new int[targets.Length];
        for (var i = 0; i < targets.Length; i++)
            if (!slots.TryGetValue(targets[i], out sides[i])) return null;
        return slots.Count == targets.Distinct().Count() ? sides : null;
    }

    private static HoleProducer? ValueSource(Sym? value) => value switch
    {
        ReadSym read => new(read.Id),
        ResultSym result => new(result.Site.Site),
        OutSym output => new(output.Site.Site),
        _ => null,
    };

    private Statement Fail(ulong address, string reason, bool terminal, string code = RecoveryHole.Unclassified, MetadataCacheAccess? metadataCache = null, Call? failedCall = null, IReadOnlyList<ManagedValue>? inputs = null)
    {
        holes.Add(new RecoveryHole(address, reason) { Code = code, MetadataCache = metadataCache, MissingValue = failedCall is null ? null : new HoleProducer(failedCall.Site) });
        return new Statement(new ManagedHole(address, reason, terminal) { Inputs = inputs ?? [] });
    }

    private HoleValue Hole(ulong address, string reason, TypeRef? type, string code = RecoveryHole.Unclassified, ConstructionBlocker? blocker = null,
        Sym? missing = null, Sym? required = null, MetadataCacheAccess? metadataCache = null)
    {
        holes.Add(new RecoveryHole(address, reason) { Code = code, ConstructionBlocker = blocker, MetadataCache = metadataCache, MissingValue = ValueSource(missing), RequiredValue = ValueSource(required) });
        var t = type ?? types.Object;
        return new HoleValue(reason, t, Width(t)) { Address = address };
    }

}

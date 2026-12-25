using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Lowering;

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
    private readonly Dictionary<int, LocalValue> argumentCopyLocals = [];
    /// <summary>经栈传进来的实参自己的槽，方法里取过它的地址，写成局部。</summary>
    private readonly Dictionary<int, LocalValue> stackArgumentLocals = [];
    private readonly HashSet<ReadSym> materialized = [];
    private readonly IReadOnlySet<OpSym> shared;
    /// <summary>落成局部的运算在哪些位置赋过值。</summary>
    private readonly Dictionary<OpSym, List<(Block Block, int Index)>> computed = [];
    private readonly HashSet<PhiSym> phis = [];
    private readonly List<RecoveryHole> holes = [];
    private readonly List<Cpp2CS.Diagnostics.RuleTrace> unfolded = [];
    private readonly List<CallResolution> callResolutions = [];
    private readonly HashSet<Block> ambiguousFoldedBlocks = [];
    private readonly Dictionary<ResultSym, Call> constructions = [];
    private readonly HashSet<Sym> absorbedChecks = [];
    /// <summary>原生代码做过元素类型检查的数组对象（IsInstArrayElement 的数组实参），写入时保留 stelem 的同一检查语义。</summary>
    private readonly HashSet<Sym> checkedArrays = [];
    /// <summary>结果没有人读就可以不写的赋值。</summary>
    private readonly HashSet<ManagedStatement> omissibleReads = new(ReferenceEqualityComparer.Instance);
    /// <summary>清零序列的整体写入计划（<see cref="ZeroPlan"/>）与已经写出的位置。</summary>
    private readonly Dictionary<Store, List<(Location Place, long Start, long End, Store Emitter)>> zeroPlans = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Call, LocalValue> exceptions = new(ReferenceEqualityComparer.Instance);
    private IReadOnlyList<ExceptionRegionPlan> regions = [];
    private EffectAnalysis effects = null!;
    private IReadOnlyList<Block> order = [];
    private Block? currentBlock;
    private int currentIndex;
    private int nextLocal;

    private readonly InlineEvidence fields;
    private readonly InlineProof templates;
    private readonly Dictionary<Variable, PendingConstruction> pendingConstructions = [];
    private readonly InlinedConstructions inlinedConstructions;

    private BodyBuilder(MethodAnalysis analysis, TypeOracle oracle, TypeUsePlan uses, InlineEvidence fields, InlineProof templates)
    {
        this.analysis = analysis;
        this.oracle = oracle;
        this.fields = fields;
        this.templates = templates;
        types = oracle.Types;
        values = analysis.Values;
        inlinedConstructions = new(analysis, oracle);
        materialized.UnionWith(uses.Materialized);
        shared = uses.Shared;
    }

    public static LoweredBody Build(MethodAnalysis analysis, TypeOracle oracle, TypeUsePlan uses, InlineEvidence fields, InlineProof templates) =>
        new BodyBuilder(analysis, oracle, uses, fields, templates).Run();

    private LoweredBody Run()
    {
        var function = analysis.Function;
        if (NativeSuccessors.CheckLabels(function) is { } duplicate)
            return new(null, [duplicate], new Dictionary<Variable, PendingConstruction>(), 0);
        if (!ExceptionRegions.Build(function).TryGet(out var plan, out var failure))
            return new(null, [new(failure.Address, failure.Reason)], new Dictionary<Variable, PendingConstruction>(), 0);
        regions = plan.Regions;
        analysis.Trace?.Machine("regions", function, regions);
        effects = new(values, oracle, analysis.Method, regions, function.Blocks);
        order = plan.Order;
        return LowerBlocks();
    }

    private LoweredBody LowerBlocks()
    {
        var function = analysis.Function;
        foreach (var region in regions.Where(r => r.BeginCatch is not null))
            exceptions[region.BeginCatch!] = NewLocal(types.Corlib("System.Exception"));
        var protectedBlocks = regions.SelectMany(r => r.Try.Concat(r.Handler)).ToHashSet();
        // 仅保留从机器语句直接下降的来源。后加的入口初始化、边赋值等不能拿块尾当作原指令。
        var sites = regions.Count == 0 ? null : new Dictionary<ManagedStatement, ulong>(ReferenceEqualityComparer.Instance);
        var lowered = new List<(Block Block, List<ManagedStatement> Statements, Terminator? Exit, ulong? ExitSite)>();
        var holeRanges = new Dictionary<Block, (int From, int To)>();
        foreach (var block in order)
        {
            var output = new List<ManagedStatement>();
            Terminator? exit = null;
            currentBlock = block;
            var holesBefore = holes.Count;
            currentOutput = output;
            ulong? exitSite = null;
            for (var i = 0; i < block.Statements.Count && exit is null; i++)
            {
                var count = output.Count;
                currentIndex = i;
                exit = Lower(block, i, output);
                if (sites is null) continue;
                var site = block.Statements[i].Address;
                for (var j = count; j < output.Count; j++)
                    if (output[j].Address == site) sites[output[j]] = site;
                if (exit is not null && !(exit is Jump && site == block.End)) exitSite = site;
            }
            currentOutput = null;
            var normal = block.NormalSuccessors.ToArray();
            if (exit is null && output.LastOrDefault() is not (ManagedThrow or ManagedRethrow or ManagedReturn or ManagedEndFault or ManagedHole { Terminal: true }))
                exit = normal.Length == 1 ? new Jump(block.End, normal[0].Start)
                    // 块止于不返回的调用（机器层已标记），之后不可达；IL 仍需要终结语句。
                    : normal.Length == 0 && block.Statements.LastOrDefault() is Call { DoesNotReturn: true } && output.LastOrDefault() is ManagedCall or ManagedAssignment { Value: NewObjectValue } ? new Statement(new ManagedThrow(block.End, new ConstantValue(0, types.Object, 64)))
                    : Fail(block.End, "控制 块没有终结语句", terminal: true);
            if (protectedBlocks.Contains(block) && exit is Jump or Branch or Switch)
            {
                ulong[] targets = exit switch
                {
                    Jump jump => [jump.Target],
                    Branch branch => [branch.Target, branch.Fallthrough],
                    Switch table => table.Targets,
                    _ => [],
                };
                if (NativeSuccessors.CheckLowering(block, targets) is { } problem)
                    return new(null, [problem], new Dictionary<Variable, PendingConstruction>(), 0);
            }
            lowered.Add((block, output, exit, exitSite));
            holeRanges[block] = (holesBefore, holes.Count);
        }
        // 托管终结语句（不返回的抛出等）之后的机器块在 IL 中不可达：删去它们及其中的洞。
        var reachable = Reachable(lowered.Select(l => (l.Block, l.Exit)).ToArray());
        foreach (var (block, (from, to)) in holeRanges.OrderByDescending(p => p.Value.From))
            if (!reachable.Contains(block)) holes.RemoveRange(from, to - from);
        lowered.RemoveAll(l => !reachable.Contains(l.Block));
        // φ 的闭包：入边赋值的来源可能用到新的 φ。
        var done = new HashSet<PhiSym>();
        var copies = new Dictionary<(Block From, Block To, int Index), List<ManagedCopy>>();
        var doneStructs = new HashSet<StructPhiPlan>();
        var outputs = lowered.ToDictionary(l => l.Block, l => l.Statements);
        // 入边上的值需要语句时写在前驱末尾（终结语句尚未加入）；异常边的赋值另有位置，不接受语句。
        void OnEdge(Block from, Block to)
        {
            currentOutput = from.Handler != to ? outputs.GetValueOrDefault(from) : null;
            // 求值的位置：异常可能在块里任何一处离开，只有块的开头之前的事实成立。
            (currentBlock, currentIndex) = (from, from.Handler == to ? 0 : from.Statements.Count);
            sharedEdge = from.NormalSuccessors.Skip(1).Any();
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
                    OnEdge(from, phi.Block);
                    var source = phi.Sources[j] is { } s ? View(local.Type is ByRefRef ? oracle.EdgeSource(phi, j) : s, local.Type, from.End) : Hole(from.End, "φ 来源缺失", local.Type);
                    if (!copies.TryGetValue((from, phi.Block, j), out var list)) copies[(from, phi.Block, j)] = list = [];
                    list.Add(new ManagedCopy(local, source));
                }
            }
            foreach (var plan in pendingStructs)
            {
                doneStructs.Add(plan);
                for (var j = 0; j < plan.Block.Predecessors.Count; j++)
                {
                    var from = plan.Block.Predecessors[j];
                    OnEdge(from, plan.Block);
                    if (!copies.TryGetValue((from, plan.Block, j), out var list)) copies[(from, plan.Block, j)] = list = [];
                    list.Add(new ManagedCopy(plan.Local, StructPhiSource(plan, j, from.End)));
                }
            }
        }
        currentOutput = null;
        sharedEdge = false;
        var byAddress = function.Blocks.ToDictionary(b => b.Start);
        ManagedEdge Edge(Block from, ulong target)
        {
            if (!byAddress.TryGetValue(target, out var to)) return new ManagedEdge(target, []);
            var index = Enumerable.Range(0, to.Predecessors.Count).FirstOrDefault(j => to.Predecessors[j] == from, -1);
            return new ManagedEdge(target, index >= 0 && copies.TryGetValue((from, to, index), out var list) ? list : []);
        }
        var blocks = new List<ManagedBlock>();
        ILookup<ulong, ulong>? fallthroughs = null;
        foreach (var (block, statements, exit, exitSite) in lowered)
        {
            // 异常边的 φ 赋值放在可能抛出的语句之前：异常离开时局部已持有入边的值。
            if (block.Handler is { } pad && pad.Predecessors.IndexOf(block) is var padIndex and >= 0
                && copies.TryGetValue((block, pad, padIndex), out var exceptional) && exceptional.Count > 0)
            {
                var at = ExceptionEntries.ArrivalIndex(block, statements, exceptional);
                statements.InsertRange(at, exceptional.Select(c => (ManagedStatement)new ManagedAssignment(block.End, c.Target, c.Value) { ExceptionArrival = true }));
            }
            switch (exit)
            {
                case Jump jump: statements.Add(new ManagedJump(jump.Address, Edge(block, jump.Target))); break;
                case Branch branch: statements.Add(new ManagedBranch(branch.Address, branch.Condition, Edge(block, branch.Target), Edge(block, branch.Fallthrough))); break;
                case Statement statement: statements.Add(statement.Value); break;
                case Switch table: statements.Add(new ManagedSwitch(table.Address, table.Index, table.Targets.Select(t => Edge(block, t)).ToArray())); break;
            }
            if (sites is not null && exit is not null)
            {
                if (exitSite is { } pc && statements[^1].Address == pc)
                    sites[statements[^1]] = pc;
                else if (exitSite is null && exit is Jump jump && jump.Target == block.End && function.Instructions is { } instructions)
                {
                    // 显式化的顺序边来自上一条原指令，块尾地址本身已是下一条指令。
                    fallthroughs ??= instructions.Where(p => p.Value.FallsThrough).ToLookup(p => p.Value.End, p => p.Key);
                    var origins = fallthroughs[block.End];
                    if (origins.Count() == 1) sites[statements[^1]] = origins.Single();
                }
            }
            blocks.Add(new ManagedBlock(block.Start, statements));
        }
        var readLocals = blocks.SelectMany(b => b.Statements)
            .SelectMany(s => (s is ManagedAssignment a ? [a.Value] : ManagedValues.Of(s)).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk)
            .OfType<LocalValue>().Select(l => l.Variable).ToHashSet();
        foreach (var block in blocks)
            ((List<ManagedStatement>)block.Statements).RemoveAll(s => omissibleReads.Contains(s) && s is ManagedAssignment a && !readLocals.Contains(a.Target.Variable));
        var managedRegions = regions.Where(r => reachable.Contains(r.Pad) && r.Try.Any(reachable.Contains)).Select(r => new ManagedRegion(
            r.Try.Where(reachable.Contains).Select(b => b.Start).ToArray(), r.Pad.Start, r.Handler.Where(reachable.Contains).Select(b => b.Start).ToArray(),
            r.BeginCatch is { } begin ? exceptions[begin] : null, r.IsCatch ? ManagedRegionKind.Catch : ManagedRegionKind.Fault)).ToArray();
        // 编译器也会拿这个槽另作他用；先写后读的不用从形参取初值。
        var entering = argumentCopyLocals.Concat(blocks.Count == 0 ? [] : stackArgumentLocals.Where(p => UsedOnEntry(blocks, managedRegions, p.Value.Variable))).ToArray();
        if (entering.Length > 0 && blocks.Count > 0)
        {
            var initCopies = entering.OrderBy(p => p.Key)
                .Select(p => (ManagedStatement)new ManagedAssignment(analysis.Function.Entry, p.Value,
                    new ArgumentValue(p.Key, p.Value.Type, Width(p.Value.Type))))
                .ToList();
            if (order[0].Predecessors.Count == 0)
                ((List<ManagedStatement>)blocks[0].Statements).InsertRange(0, initCopies);
            else
            {
                var prologueLabel = blocks.Max(b => b.Address) + 1;
                initCopies.Add(new ManagedJump(analysis.Function.Entry, new ManagedEdge(blocks[0].Address, [])));
                blocks.Insert(0, new ManagedBlock(prologueLabel, initCopies));
            }
        }
        foreach (var (result, _) in constructions.Where(p => !locals.ContainsKey(p.Key)))
            holes.Add(new RecoveryHole(result.Site.Address, "构造 分配后没有构造函数调用"));
        // 合成调用不许指向当前正在恢复的方法自身：运行时操作或机器指令合成的 C# 调用不是原生调用事件。
        foreach (var block in blocks)
            foreach (var statement in block.Statements)
            {
                if (statement is ManagedCheck check && check.Exception.Method == analysis.Method.Method)
                    holes.Add(new RecoveryHole(statement.Address, $"合成调用 {check.Exception} 指向当前方法"));
                foreach (var value in ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk))
                    if (SynthesizedSelfTarget(value) is { } target)
                        holes.Add(new RecoveryHole(statement.Address, $"合成调用 {target} 指向当前方法"));
            }
        var loweredBody = new ManagedBody(analysis.Method, blocks) { Regions = managedRegions, Trace = analysis.Trace };
        analysis.Trace?.Managed("lower", loweredBody);
        if (sites is not null && managedRegions.Length > 0 && holes.Count == 0 && LocalDefinitions.Check(loweredBody) is not null)
        {
            loweredBody = ExceptionEntries.TrimPrefix(loweredBody, function, sites);
            analysis.Trace?.Managed("prefix", loweredBody);
        }
        var body = ExceptionEntries.Run(loweredBody, () => NewLocal(types.Int32));
        analysis.Trace?.Managed("entries", body);
        return new(body, holes.DistinctBy(h => (h.Address, h.Reason)).ToArray(), new Dictionary<Variable, PendingConstruction>(pendingConstructions), nextLocal)
        {
            Unfolded = unfolded.DistinctBy(u => (u.Site, u.Detail)).ToArray(),
            Calls = callResolutions,
            HasAmbiguousFoldedCall = ambiguousFoldedBlocks.Any(reachable.Contains),
        };
    }

    /// <summary>值与目标方法名：合成值写出时会调用这个托管方法，且它正是当前恢复的方法。</summary>
    private string? SynthesizedSelfTarget(ManagedValue value)
    {
        var current = analysis.Method.Method;
        bool Is(MethodDef? method) => method is not null && method == current;
        switch (value)
        {
            case StringLengthValue:
                if (Is(types.CorlibDefinition("System.String")?.Methods.FirstOrDefault(m => m.Name == "get_Length" && !m.IsStatic && m.Parameters.Count == 0)))
                    return "String.get_Length";
                break;
            case ArrayLengthValue { Array.Type: ArrayRef { IsVector: false } }:
                if (Is(types.CorlibDefinition("System.Array")?.Methods.FirstOrDefault(m => m.Name == "get_Length" && !m.IsStatic && m.Parameters.Count == 0)))
                    return "Array.get_Length";
                break;
            case ArrayBoundValue bound:
                {
                    var name = bound.Lower ? "GetLowerBound" : "GetLength";
                    if (Is(types.CorlibDefinition("System.Array")?.Methods.FirstOrDefault(m => m.Name == name && !m.IsStatic && m.Parameters.Count == 1
                        && m.Parameters[0].Type.Equals(types.Int32))))
                        return $"Array.{name}";
                    break;
                }
            case MultiArrayElementValue:
                if (current.Owner.FullName == "System.Array" && current.Name is "Get" or "Set" or "Address")
                    return $"Array.{current.Name}";
                break;
            case ConversionValue { Kind: ConvKind.Bitcast } conversion:
                {
                    var from = conversion.Operand.Type;
                    var to = conversion.Type;
                    var fromFloat = types.Kind(from) is TypeKind.Float or TypeKind.Double;
                    var toFloat = types.Kind(to) is TypeKind.Float or TypeKind.Double;
                    if (fromFloat == toFloat) break;
                    // 写出优先用 Unsafe.As；目标库没有 Unsafe.As 时才回退 BitConverter。
                    if (UnsafeAsTarget() is { } unsafeAs)
                    {
                        if (Is(unsafeAs)) return "Unsafe.As";
                    }
                    else if (BitConverterTarget(from, to) is { } bit && Is(bit))
                        return $"BitConverter.{bit.Name}";
                    break;
                }
            case UnaryValue math when Is(MathFunctions.Target(types, math.Op, math.Width)?.Method):
                return $"Math.{MathFunctions.Name(math.Op)}";
        }
        return null;
    }

    private MethodDef? BitConverterTarget(TypeRef from, TypeRef to)
    {
        var width = types.Bits(from);
        if (width != types.Bits(to) || width is not (32 or 64)) return null;
        var name = (types.Kind(from), types.Kind(to)) switch
        {
            (TypeKind.Float, TypeKind.Int) => "SingleToInt32Bits",
            (TypeKind.Double, TypeKind.Int) => "DoubleToInt64Bits",
            (TypeKind.Int, TypeKind.Float) => "Int32BitsToSingle",
            (TypeKind.Int, TypeKind.Double) => "Int64BitsToDouble",
            _ => null,
        };
        if (name is null) return null;
        var parameter = types.Kind(from) == TypeKind.Int ? types.Integer(width, true) : from;
        var expected = types.Kind(to) == TypeKind.Int ? types.Integer(width, true) : to;
        return types.CorlibMethod("System.BitConverter", name, parameter) is { Method.IsStatic: true } method
            && method.Method.ReturnType.Equals(expected) ? method.Method : null;
    }

    private MethodDef? UnsafeAsTarget() =>
        types.CorlibDefinition("System.Runtime.CompilerServices.Unsafe")?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "As"
            && m.GenericParameters.Count == 2 && m.Parameters.Count == 1
            && m.Parameters[0].Type is ByRefRef { Element: GenericParameterRef { IsMethod: true, Position: 0 } }
            && m.ReturnType is ByRefRef { Element: GenericParameterRef { IsMethod: true, Position: 1 } });

    /// <summary>沿托管终结语句的出边与区域的处理入口可达的块。</summary>
    private HashSet<Block> Reachable(IReadOnlyList<(Block Block, Terminator? Exit)> lowered)
    {
        var byStart = lowered.ToDictionary(l => l.Block.Start);
        var reached = new HashSet<Block>();
        var work = new Stack<Block>();
        void Visit(ulong address)
        {
            if (byStart.TryGetValue(address, out var entry) && reached.Add(entry.Block)) work.Push(entry.Block);
        }
        Visit(lowered[0].Block.Start);
        while (work.Count > 0)
        {
            var block = work.Pop();
            var exit = byStart[block.Start].Exit;
            foreach (var target in exit switch
            {
                Jump j => [j.Target],
                Branch b => [b.Target, b.Fallthrough],
                Switch w => w.Targets,
                _ => Array.Empty<ulong>(),
            }) Visit(target);
            foreach (var region in regions.Where(r => r.Try.Contains(block))) Visit(region.Pad.Start);
        }
        return reached;
    }

    // ---- 终结语句 ----

    private abstract record Terminator;
    private sealed record Jump(ulong Address, ulong Target) : Terminator;
    private sealed record Branch(ulong Address, ManagedValue Condition, ulong Target, ulong Fallthrough) : Terminator;
    private sealed record Statement(ManagedStatement Value) : Terminator;
    private sealed record Switch(ulong Address, ManagedValue Index, ulong[] Targets) : Terminator;

    private Terminator Fail(ulong address, string reason, bool terminal)
    {
        holes.Add(new RecoveryHole(address, reason));
        return new Statement(new ManagedHole(address, reason, terminal));
    }

    private ManagedValue Hole(ulong address, string reason, TypeRef? type)
    {
        holes.Add(new RecoveryHole(address, reason));
        var t = type ?? types.Object;
        return new HoleValue(reason, t, Width(t));
    }

}

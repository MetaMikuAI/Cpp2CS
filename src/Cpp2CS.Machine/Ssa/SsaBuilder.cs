using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>不知道被调用者签名时的保守约定：读全部参数寄存器，写全部结果寄存器。</summary>
public sealed class ConservativeCallModel(CallingConvention convention) : ICallModel
{
    private readonly Storage[] reads = [.. convention.IntegerArguments, .. convention.IndirectResult is { } x8 ? [x8] : Array.Empty<Storage>(), .. convention.FloatArguments];
    private readonly Storage[] results = [.. convention.IntegerResults, .. convention.FloatResults];

    public IReadOnlyList<Storage> Reads(Call call) => reads;
    public IReadOnlyList<Storage> Results(Call call) => call.Kind is CallKind.Tail or CallKind.TailIndirect ? [] : results;
    public IReadOnlyList<Storage> Clobbers(Call call) => convention.Clobbered;
}

/// <summary>
/// 构建剪枝 SSA（Cytron 等，按活跃性剪枝）。只处理 include 选中的存储单元，其余语句原样保留，
/// 因此同一构建器先用于寄存器，栈槽提升之后再用于栈槽。
/// 约定：版本 0 为入口值；负版本按调用点、寄存器及正常/异常出口区分，读取时保留为带来源的 Unknown；
/// 入口 SP 读作 FrameAddress(0)。
/// </summary>
public sealed class SsaBuilder
{
    private readonly MachineFunction function;
    private readonly Func<Storage, bool> include;
    private readonly ICallModel calls;
    private readonly Storage stackPointer;
    private readonly Dominators dominators;
    private readonly Dictionary<Storage, int> index = new();
    private readonly List<Storage> storages = [];
    private readonly Dictionary<Storage, int> counters = new();

    private SsaBuilder(MachineFunction function, Dominators dominators, Func<Storage, bool> include, ICallModel calls, Storage stackPointer)
    {
        this.function = function;
        this.dominators = dominators;
        this.include = include;
        this.calls = calls;
        this.stackPointer = stackPointer;
    }

    /// <summary>
    /// 先把调用的参数/结果按 calls 填好（尚未填写过的调用）、返回语句按 returnValue 填好，再构建 SSA。
    /// </summary>
    public static void Build(MachineFunction function, Dominators dominators, Func<Storage, bool> include, ICallModel calls, Storage stackPointer)
    {
        if (function.Blocks[0].Predecessors.Count > 0) throw new InvalidOperationException("入口块有前驱，SSA 需要独立的起始块");
        new SsaBuilder(function, dominators, include, calls, stackPointer).Run();
    }

    /// <summary>按调用模型填写调用读取的参数与结果存储，按签名填写返回值。只处理尚未填写的调用。</summary>
    public static void PrepareCalls(MachineFunction function, ICallModel calls, Expr? returnValue, Storage? stackPointer = null, ReturnPiece[]? returnPieces = null)
    {
        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                block.Statements[i] = block.Statements[i] switch
                {
                    Call { Arguments.Length: 0, Results.Length: 0 } call => call with
                    {
                        Arguments = calls.Reads(call).Select(s => (Expr)new Read(s, s.Width)).ToArray(),
                        Sources = calls.Reads(call).ToArray(),
                        Results = calls.Results(call).ToArray(),
                        StackPointer = call.StackPointer ?? (stackPointer is { } sp ? new Read(sp, sp.Width) : null),
                    },
                    Return { Value: null, Pieces.Length: 0, Buffer: null } ret when returnPieces is { Length: > 0 } => ret with { Pieces = returnPieces },
                    Return { Value: null, Pieces.Length: 0, Buffer: null } ret when returnValue is not null => ret with { Value = returnValue },
                    var other => other,
                };
            }
        }
    }

    private int Id(Storage storage)
    {
        if (!index.TryGetValue(storage, out var id))
        {
            id = storages.Count;
            index[storage] = id;
            storages.Add(storage);
        }
        return id;
    }

    private IEnumerable<Storage> Reads(Stmt stmt) =>
        ExprMap.Operands(stmt).SelectMany(ExprMap.Walk).OfType<Read>().Select(r => r.Storage).Where(include);

    private IEnumerable<Storage> Writes(Stmt stmt) => stmt switch
    {
        { RegisterWrite: { } result } when include(result) => [result],
        Call call => call.Results.Concat(calls.Clobbers(call)).Where(include),
        _ => [],
    };

    private void Run()
    {
        var blocks = function.Blocks;
        var count = blocks.Count;
        foreach (var block in blocks)
            foreach (var stmt in block.Statements)
            {
                foreach (var s in Reads(stmt)) Id(s);
                foreach (var s in Writes(stmt)) Id(s);
            }
        var words = (storages.Count + 63) / 64;
        if (words == 0) return;

        // 活跃性：向上暴露的使用与定义
        var used = new ulong[count][];
        var killed = new ulong[count][];
        var defBlocks = new List<int>[storages.Count];
        for (var s = 0; s < storages.Count; s++) defBlocks[s] = [];
        for (var b = 0; b < count; b++)
        {
            used[b] = new ulong[words];
            killed[b] = new ulong[words];
            foreach (var stmt in blocks[b].Statements)
            {
                foreach (var s in Reads(stmt))
                {
                    var id = index[s];
                    if (!Has(killed[b], id)) Set(used[b], id);
                }
                foreach (var s in Writes(stmt))
                {
                    var id = index[s];
                    Set(killed[b], id);
                    if (defBlocks[id].Count == 0 || defBlocks[id][^1] != b) defBlocks[id].Add(b);
                }
            }
        }
        var liveIn = new ulong[count][];
        for (var b = 0; b < count; b++) liveIn[b] = (ulong[])used[b].Clone();
        var changed = true;
        var scratch = new ulong[words];
        while (changed)
        {
            changed = false;
            for (var b = count - 1; b >= 0; b--)
            {
                Array.Clear(scratch);
                foreach (var successor in blocks[b].Successors)
                    for (var w = 0; w < words; w++) scratch[w] |= liveIn[successor.Index][w];
                for (var w = 0; w < words; w++)
                {
                    var value = used[b][w] | (scratch[w] & ~killed[b][w]);
                    if (value != liveIn[b][w])
                    {
                        liveIn[b][w] = value;
                        changed = true;
                    }
                }
            }
        }

        // φ 放置：迭代支配边界，且变量在该块入口活跃
        var phis = new List<(int Storage, Phi Phi)>[count];
        for (var b = 0; b < count; b++) phis[b] = [];
        // 调用结果和易失寄存器在两个出口上不同。即使抛出块支配落地块，也要按异常边取值。
        var exceptionEntries = blocks.Where(b => b.Handler is not null)
            .SelectMany(b => b.Statements.OfType<Call>().TakeLast(1).SelectMany(Writes)
                .Select(storage => (storage, handler: b.Handler!.Index)))
            .ToLookup(input => input.storage, input => input.handler);
        var placed = new int[count];
        var queued = new int[count];
        var work = new Stack<int>();
        for (var s = 0; s < storages.Count; s++)
        {
            var stamp = s + 1;
            foreach (var b in defBlocks[s])
            {
                queued[b] = stamp;
                work.Push(b);
            }
            foreach (var handler in exceptionEntries[storages[s]])
                if (Has(liveIn[handler], s)) Place(handler);
            while (work.Count > 0)
            {
                var b = work.Pop();
                foreach (var frontier in dominators.Frontier[b]) Place(frontier);
            }

            void Place(int b)
            {
                if (placed[b] == stamp) return;
                placed[b] = stamp;
                if (Has(liveIn[b], s))
                {
                    var storage = storages[s];
                    phis[b].Add((s, new Phi(blocks[b].Start, new Variable(storage, 0), new Variable[blocks[b].Predecessors.Count])));
                }
                if (queued[b] == stamp) return;
                queued[b] = stamp;
                work.Push(b);
            }
        }

        Rename(phis);
    }

    private static bool Has(ulong[] set, int id) => (set[id >> 6] & (1UL << (id & 63))) != 0;
    private static void Set(ulong[] set, int id) => set[id >> 6] |= 1UL << (id & 63);

    private int Fresh(Storage storage)
    {
        var next = counters.GetValueOrDefault(storage) + 1;
        counters[storage] = next;
        return next;
    }

    private void Rename(List<(int Storage, Phi Phi)>[] phis)
    {
        var blocks = function.Blocks;
        var stacks = new List<(int Version, CallSite? Kill)>[storages.Count];
        for (var s = 0; s < storages.Count; s++) stacks[s] = [(0, null)];
        var pushed = new List<int>[blocks.Count];
        Variable Top(int s)
        {
            var (version, kill) = stacks[s][^1];
            return kill?.Clobbered(storages[s]) ?? new Variable(storages[s], version);
        }

        Expr Rewrite(Expr expr) => ExprMap.Map(expr, e =>
        {
            if (e is not Read read || !include(read.Storage)) return null;
            var value = Top(index[read.Storage]);
            if (value.Version == 0 && read.Storage == stackPointer) return Fold.Convert(ConvKind.Truncate, new FrameAddress(0), read.Width);
            return value.Read(read.Width);
        });

        var walk = new Stack<(int Block, bool Exit)>();
        walk.Push((0, false));
        while (walk.Count > 0)
        {
            var (b, exit) = walk.Pop();
            if (exit)
            {
                foreach (var s in pushed[b]) stacks[s].RemoveAt(stacks[s].Count - 1);
                continue;
            }
            var block = blocks[b];
            var mine = pushed[b] = [];
            void Push(int s, int version, CallSite? kill = null)
            {
                stacks[s].Add((version, kill));
                mine.Add(s);
            }

            var output = new List<Stmt>(block.Statements.Count + phis[b].Count);
            for (var k = 0; k < phis[b].Count; k++)
            {
                var (s, phi) = phis[b][k];
                var version = Fresh(storages[s]);
                Push(s, version);
                phis[b][k] = (s, phi with { Target = new Variable(storages[s], version) });
                output.Add(phis[b][k].Phi);
            }

            (CallSite Site, HashSet<Storage> Killed)? exceptional = null;
            foreach (var stmt in block.Statements)
            {
                var rewritten = ExprMap.MapOperands(stmt, Rewrite);
                switch (rewritten)
                {
                    case Assign assign when include(assign.Target):
                        {
                            var target = assign.Target;
                            var value = assign.Value;
                            if (target.Bank is Bank.Gpr or Bank.Vec or Bank.Temp or Bank.Stack && value.Width < target.Width)
                                value = Fold.Convert(ConvKind.ZeroExtend, value, target.Width);
                            var version = Fresh(target);
                            Push(index[target], version);
                            output.Add(new Define(assign.Address, new Variable(target, version), value));
                            break;
                        }
                    case OrderedAccess { Result: { } result } access when include(result):
                        var memoryVersion = Fresh(result);
                        Push(index[result], memoryVersion);
                        output.Add(access with { Defined = new(result, memoryVersion) });
                        break;
                    case Call call:
                        {
                            var results = call.Results.Where(include).ToHashSet();
                            if (block.Handler is not null) exceptional = (call.Site, Writes(call).ToHashSet());
                            foreach (var s in calls.Clobbers(call))
                                if (include(s) && !results.Contains(s)) Push(index[s], -1, call.Site);
                            if (results.Count == 0)
                            {
                                output.Add(call);
                                break;
                            }
                            var defines = call.Defines.Length == call.Results.Length ? (Variable[])call.Defines.Clone() : new Variable[call.Results.Length];
                            for (var r = 0; r < call.Results.Length; r++)
                            {
                                var s = call.Results[r];
                                if (!include(s)) continue;
                                var version = Fresh(s);
                                Push(index[s], version);
                                defines[r] = new Variable(s, version);
                            }
                            output.Add(call with { Defines = defines });
                            break;
                        }
                    default:
                        output.Add(rewritten);
                        break;
                }
            }
            block.Statements = output;

            for (var edge = 0; edge < block.Successors.Count; edge++)
            {
                var inputs = phis[block.Successors[edge].Index];
                if (inputs.Count == 0) continue;
                var row = MachineFunction.PredecessorIndex(block, edge);
                var viaHandler = block.Handler is not null && edge == block.Successors.Count - 1;
                foreach (var (s, phi) in inputs)
                    phi.Sources[row] = viaHandler && exceptional is { } thrown && thrown.Killed.Contains(storages[s])
                        ? thrown.Site.Clobbered(storages[s], exceptional: true) : Top(s);
            }

            walk.Push((b, true));
            var children = dominators.Children[b];
            for (var c = children.Count - 1; c >= 0; c--) walk.Push((children[c], false));
        }
    }
}

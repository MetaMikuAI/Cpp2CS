using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;



public sealed class Block
{
    internal Block(ulong start) => Start = start;

    public int Index { get; internal set; }
    public ulong Start { get; }
    /// <summary>最后一条指令之后的地址。</summary>
    public ulong End { get; internal set; }
    private StatementList statements = [];
    public StatementList Statements
    {
        get => statements;
        set { value.Rewriter = statements.Rewriter; statements = value; }
    }
    /// <summary>后继。以 Branch 结尾时 [0] 为跳转目标、[1] 为顺序后继；异常边（Handler）总在最后。</summary>
    public List<Block> Successors { get; } = [];
    public List<Block> Predecessors { get; } = [];
    /// <summary>块末尾的调用抛出异常时进入的落地块。</summary>
    public Block? Handler { get; internal set; }
    public bool IsLandingPad { get; internal set; }
    /// <summary>正常后继占据的前置槽数，后接可选的异常槽。</summary>
    public int NormalSuccessorCount => Successors.Count - (Handler is null ? 0 : 1);
    public IEnumerable<Block> NormalSuccessors => Handler is null ? Successors : Successors.Take(NormalSuccessorCount);
    public bool HasBranchSuccessors(Branch branch) => NormalSuccessorCount == 2
        && Successors[0].Start == branch.Target && Successors[1].Start == branch.Fallthrough;
    public override string ToString() => $"B{Index}@0x{Start:x}";
}

/// <summary>一个函数的控制流图。Blocks 按逆后序排列，Blocks[0] 为入口。</summary>
public sealed partial class MachineFunction
{
    public required ulong Entry { get; init; }
    public AbiPiece? UnboundReceiver { get; init; }
    internal Ir.Storage? StackPointer { get; init; }
    /// <summary>调用方在入口 SP 上方为本函数预留的私有归位/影子空间起点与长度（无影子空间时为 0）。</summary>
    internal int HomeSpaceStart { get; init; }
    internal int HomeSpaceSize { get; init; }
    /// <summary>本函数发起对外调用时，在调用点 SP 上方为被调方预留的影子空间长度（被调方可改写）。</summary>
    internal int CallShadowSpaceSize { get; init; }
    public required CodeFunction Range { get; init; }
    public required List<Block> Blocks { get; set; }
    public List<string> Problems { get; } = [];
    /// <summary>无法解析为跳转表、按尾调用处理的寄存器间接跳转数（推测）。</summary>
    public int UnresolvedIndirectJumps { get; internal set; }
    public int JumpTables { get; internal set; }
    internal bool HasStackGuard { get; set; }
    /// <summary>W7 平台无关的异常归一结果（开启异常归一后由 Machine 层填充，供内核消费）。</summary>
    public NormalizedExceptions? NormalizedExceptions { get; internal set; }
    public Block EntryBlock => Blocks[0];
    public bool ContainsBlock(Block block) => (uint)block.Index < (uint)Blocks.Count && ReferenceEquals(Blocks[block.Index], block);
    public Block CreateBlock(ulong start, ulong end)
    {
        var block = new Block(start) { End = end, Index = Blocks.Count };
        Blocks.Add(block);
        return block;
    }
    /// <summary>传播删去的死定义及其所在块：机器状态里这些寄存器仍被写过，追溯某条指令处寄存器的值时需要它们。</summary>
    public List<(Block Block, Define Define)> Dead { get; } = [];

    /// <summary>分析用的独立图：复制可变块、边和 SSA 来源，保留调用身份与不可变表达式。</summary>
    public MachineFunction Copy(Func<Call, Call>? rewriteCall = null)
    {
        var blocks = Blocks.Concat(Dead.Select(d => d.Block)).Distinct().ToDictionary(b => b,
            b => new Block(b.Start) { End = b.End, Index = b.Index, IsLandingPad = b.IsLandingPad });
        foreach (var block in Blocks)
        {
            var copy = blocks[block];
            copy.Statements = [.. block.Statements.Select(s => s switch
            {
                Phi phi => phi with { Sources = [.. phi.Sources] },
                Call call => CopyCall(call),
                _ => s,
            })];
            copy.Successors.AddRange(block.Successors.Select(b => blocks[b]));
            copy.Predecessors.AddRange(block.Predecessors.Select(b => blocks[b]));
            copy.Handler = block.Handler is { } handler ? blocks[handler] : null;
        }
        var result = new MachineFunction { Entry = Entry, Range = Range, StackPointer = StackPointer, UnboundReceiver = UnboundReceiver,
            HomeSpaceStart = HomeSpaceStart, HomeSpaceSize = HomeSpaceSize, CallShadowSpaceSize = CallShadowSpaceSize,
            Blocks = Blocks.Select(b => blocks[b]).ToList(),
            JumpTables = JumpTables, UnresolvedIndirectJumps = UnresolvedIndirectJumps, HasStackGuard = HasStackGuard,
            NormalizedExceptions = NormalizedExceptions };
        result.Dead.AddRange(Dead.Select(d => (blocks[d.Block], d.Define)));
        result.Problems.AddRange(Problems);
        return result;

        Call CopyCall(Call call)
        {
            var copy = call with { Arguments = [.. call.Arguments], Sources = [.. call.Sources], Results = [.. call.Results],
                Defines = [.. call.Defines], Memory = [.. call.Memory] };
            return rewriteCall?.Invoke(copy) ?? copy;
        }
    }

    // 异常归一在副本中分配捕获对象和暂存值。提交副本时一并接管其临时名，
    // 避免后续改写从原图缓存的编号开始分配，覆盖归一产生的定义。
    internal void AdoptNormalizedGraph(MachineFunction normalized)
    {
        Blocks = normalized.Blocks;
        Dead.Clear();
        Dead.AddRange(normalized.Dead);
        Problems.Clear();
        Problems.AddRange(normalized.Problems);
        nextTemporary = normalized.nextTemporary;
    }

    /// <summary>重新按逆后序编号并删除不可达块（变换之后调用）。</summary>
    public void Renumber()
    {
        var order = ReversePostorder(Blocks[0], out var seen);
        foreach (var block in Blocks.Where(b => !seen.Contains(b)))
            while (block.Successors.Count > 0) RemoveEdge(block, block.Successors[^1]);
        for (var i = 0; i < order.Count; i++) order[i].Index = i;
        Blocks = order;
        PruneDead(seen);
    }

    // 不可达块的物理写不属于任何活路径。若活动的 SSA 或归档仍依赖旧定义，
    // 只保留所需的值来源；不把它猜作另一个活动块的寄存器写。
    private void PruneDead(HashSet<Block> reachable)
    {
        if (!Dead.Any(d => !reachable.Contains(d.Block))) return;
        var detached = Dead.Where(d => !reachable.Contains(d.Block)).ToLookup(d => d.Define.Target, d => d.Define);
        var needed = new HashSet<Variable>();
        var work = new Stack<Stmt>(Blocks.SelectMany(b => b.Statements)
            .Concat(Dead.Where(d => reachable.Contains(d.Block)).Select(d => d.Define)));
        while (work.TryPop(out var statement))
        {
            foreach (var input in statement.Inputs())
                if (detached.Contains(input) && needed.Add(input))
                    foreach (var definition in detached[input]) work.Push(definition);
        }
        Dead.RemoveAll(d => !reachable.Contains(d.Block) && !needed.Contains(d.Define.Target));
    }

    public static List<Block> ReversePostorder(Block entry, out HashSet<Block> seen)
    {
        var order = new List<Block>();
        seen = new HashSet<Block>();
        var stack = new Stack<(Block Block, int Next)>();
        stack.Push((entry, 0));
        seen.Add(entry);
        while (stack.Count > 0)
        {
            var (block, next) = stack.Pop();
            if (next < block.Successors.Count)
            {
                stack.Push((block, next + 1));
                var successor = block.Successors[next];
                if (seen.Add(successor)) stack.Push((successor, 0));
            }
            else order.Add(block);
        }
        order.Reverse();
        return order;
    }

    /// <summary>添加一条 from→to 的正常边（加在异常边之前）。to 中各 φ 的新操作数由调用方追加。</summary>
    public static void AddEdge(Block from, Block to)
    {
        if (from.Handler == to && to.Statements.FirstOrDefault() is Phi)
            throw new InvalidOperationException("与异常边同目标的正常边必须同时给出 φ 实参");
        InsertEdge(from, to, false);
    }

    /// <summary>把边和整行 φ 实参一起安装。同目标的正常边排在异常边之前。</summary>
    public static void AddEdge(Block from, Block to, Func<Phi, Variable> source, bool exceptional = false)
    {
        if (exceptional && from.Handler is not null) throw new InvalidOperationException($"{from} 已有异常边");
        var phis = to.Statements.TakeWhile(s => s is Phi).Cast<Phi>().ToArray();
        var values = phis.Select(source).ToArray();
        if (phis.Where((p, i) => p.Sources.Length != to.Predecessors.Count || values[i]?.Width != p.Target.Width).Any())
            throw new InvalidOperationException($"{to} 的 φ 入边行无效");
        var predecessor = InsertEdge(from, to, exceptional);
        for (var i = 0; i < phis.Length; i++)
        {
            var phi = phis[i];
            to.Statements[i] = phi with { Sources = [.. phi.Sources[..predecessor], values[i], .. phi.Sources[predecessor..]] };
        }
    }

    private static int InsertEdge(Block from, Block to, bool exceptional)
    {
        var successor = !exceptional && from.Handler is not null ? from.Successors.Count - 1 : from.Successors.Count;
        var predecessor = !exceptional && from.Handler == to ? PredecessorIndex(from, successor) : to.Predecessors.Count;
        from.Successors.Insert(successor, to);
        to.Predecessors.Insert(predecessor, from);
        if (exceptional) from.Handler = to;
        return predecessor;
    }

    /// <summary>用已选定的正常入边行替换终结语句和正常出口，异常出口保留原行。</summary>
    public static void ReplaceNormalExits(Block head, IEnumerable<Stmt> insert, Stmt terminator,
        params (Block To, IReadOnlyDictionary<Variable, Variable> Row)[] exits)
    {
        foreach (var (to, row) in exits)
        {
            var phis = to.Statements.TakeWhile(s => s is Phi).Cast<Phi>();
            if (phis.Any(p => p.Sources.Length != to.Predecessors.Count || !row.TryGetValue(p.Target, out var value) || value.Width != p.Target.Width))
                throw new InvalidOperationException($"{to} 的正常入边行无效");
        }
        for (var i = head.NormalSuccessors.Count() - 1; i >= 0; i--) RemoveEdgeAt(head, i);
        head.Statements.RemoveAt(head.Statements.Count - 1);
        head.Statements.AddRange(insert);
        head.Statements.Add(terminator);
        foreach (var (to, row) in exits) AddEdge(head, to, p => row[p.Target]);
    }

    /// <summary>删除一条 from→to 边（有重边时删一条），同时删去 to 中各 φ 对应该前驱的操作数。</summary>
    public static void RemoveEdge(Block from, Block to)
    {
        var successor = from.Successors.LastIndexOf(to);
        if (successor < 0) throw new InvalidOperationException($"{from} → {to} 不是边");
        RemoveEdgeAt(from, successor);
    }

    /// <summary>按后继位置删除一条边，保留同目标的其他正常边、异常边及其 φ 输入。</summary>
    public static void RemoveEdgeAt(Block from, int successor)
    {
        var to = from.Successors[successor];
        var predecessor = PredecessorIndex(from, successor);
        var handler = from.Handler is not null && successor == from.Successors.Count - 1;
        from.Successors.RemoveAt(successor);
        to.Predecessors.RemoveAt(predecessor);
        if (handler) from.Handler = null;
        for (var i = 0; i < to.Statements.Count && to.Statements[i] is Phi phi; i++)
            to.Statements[i] = phi with { Sources = [.. phi.Sources[..predecessor], .. phi.Sources[(predecessor + 1)..]] };
    }

    /// <summary>后继位置对应的前驱位置；同一对块的重边按出现顺序对应。</summary>
    public static int PredecessorIndex(Block from, int successor)
    {
        var to = from.Successors[successor];
        return OppositeIndex(from.Successors, successor, to.Predecessors, from);
    }

    /// <summary>前驱位置对应的实际后继槽，包括同源同目标的正常边和异常边。</summary>
    public static int SuccessorIndex(Block to, int predecessor) =>
        OppositeIndex(to.Predecessors, predecessor, to.Predecessors[predecessor].Successors, to);

    private static int OppositeIndex(List<Block> edges, int index, List<Block> opposite, Block match)
    {
        var occurrence = 0;
        for (var i = 0; i < index; i++)
            if (edges[i] == edges[index]) occurrence++;
        for (var i = 0; i < opposite.Count; i++)
            if (opposite[i] == match && occurrence-- == 0) return i;
        throw new InvalidOperationException($"{match} 的边与另一端不对应");
    }

    public override string ToString()
    {
        var text = new System.Text.StringBuilder();
        foreach (var block in Blocks)
        {
            text.Append($"{block}{(block.IsLandingPad ? " landing" : "")} <- [{string.Join(", ", block.Predecessors)}]");
            if (block.Handler is not null) text.Append($" handler {block.Handler}");
            text.AppendLine();
            foreach (var stmt in block.Statements) text.AppendLine($"    {stmt.Address:x}: {stmt}");
            text.AppendLine($"    -> [{string.Join(", ", block.Successors)}]");
        }
        return text.ToString();
    }
}

/// <summary>
/// 递归下降构建控制流图。函数外的直接跳转视为尾调用；不返回的被调用者终止基本块；
/// LSDA 落地块作为额外入口，区间内的调用各自结束一个基本块并带一条到落地块的异常边。
/// </summary>
public sealed class CfgBuilder
{
    /// <summary>条件分支跳出函数时，用这个标记位构造的合成地址承载尾调用。</summary>
    private const ulong Synthetic = 1UL << 63;

    private readonly IInstructionLifter machine;
    private readonly IFunctionDirectory functions;

    public CfgBuilder(IInstructionLifter machine, IFunctionDirectory functions)
    {
        this.machine = machine;
        this.functions = functions;
        NoReturn = new NoReturnOracle(machine, functions);
    }

    public NoReturnOracle NoReturn { get; }
    public IInstructionLifter Machine => machine;
    public IFunctionDirectory Functions => functions;

    public MachineFunction Build(ulong entry)
    {
        var range = functions.At(entry) is { } found && found.Start == entry ? found : throw new InvalidOperationException($"0x{entry:x} 不是函数入口");
        return Build(entry, range);
    }

    public MachineFunction Build(ulong entry, CodeFunction range) => Build(machine, NoReturn, entry, range);

    public static MachineFunction Build(IInstructionLifter machine, NoReturnOracle noReturn, ulong entry, CodeFunction range)
    {
        var rejected = new HashSet<ulong>();
        while (true)
            if (new Exploration(machine, noReturn, entry, range).Run(rejected) is { } graph) return graph;
    }

    private sealed class Insn(ulong address, int size, List<Stmt> statements)
    {
        public ulong Address { get; } = address;
        public int Size { get; } = size;
        public List<Stmt> Statements { get; } = statements;
        public ulong[] Targets { get; set; } = [];
        public bool FallsThrough { get; set; }
        public bool Ends { get; set; }
        public bool IsCall { get; set; }
        public ulong Next => Address + (ulong)Size;
    }

    private sealed class Exploration(IInstructionLifter machine, NoReturnOracle noReturn, ulong entry, CodeFunction range)
    {
        private readonly Dictionary<ulong, Insn> insns = new();
        private readonly HashSet<ulong> leaders = [];
        private readonly Dictionary<ulong, ulong[]> tables = new();
        private readonly HashSet<ulong> failedTables = [];
        private readonly List<string> problems = [];

        private bool InRange(ulong address) => range.Contains(address);

        private ExceptionRegion? RegionAt(ulong address)
        {
            foreach (var region in range.ExceptionRegions)
                if (address >= region.Start && address < region.End) return region;
            return null;
        }

        public MachineFunction? Run(HashSet<ulong> rejected)
        {
            var roots = new List<ulong> { entry };
            foreach (var region in range.ExceptionRegions)
                if (region.LandingPad != 0 && InRange(region.LandingPad) && !roots.Contains(region.LandingPad)) roots.Add(region.LandingPad);
            foreach (var root in roots)
            {
                leaders.Add(root);
                Explore(root);
            }
            while (true)
            {
                var blocks = Assemble(out var blockAt);
                var progress = false;
                foreach (var block in blocks)
                {
                    if (block.Statements.LastOrDefault() is not IndirectJump jump || tables.ContainsKey(jump.Address) || failedTables.Contains(jump.Address) || rejected.Contains(jump.Address)) continue;
                    var targets = JumpTables.Resolve(machine, block, entry, InRange);
                    if (targets is null) { failedTables.Add(jump.Address); continue; }
                    tables[jump.Address] = targets;
                    foreach (var target in targets)
                    {
                        leaders.Add(target);
                        Explore(target);
                    }
                    progress = true;
                }
                if (progress) continue;
                // 新发现的 case 可能绕过之前的边界检查。只有最终 CFG 仍能证明的表可以发布。
                var stale = false;
                foreach (var block in blocks)
                    if (block.Statements.LastOrDefault() is IndirectJump jump && tables.TryGetValue(jump.Address, out var prior)
                        && (JumpTables.Resolve(machine, block, entry, InRange) is not { } final || !prior.SequenceEqual(final)))
                        stale |= rejected.Add(jump.Address);
                return stale ? null : Finish(blocks, blockAt);
            }
        }

        private void Explore(ulong start)
        {
            var work = new Stack<ulong>();
            work.Push(start);
            while (work.Count > 0)
            {
                var address = work.Pop();
                if (insns.ContainsKey(address)) continue;
                if ((address & Synthetic) != 0)
                {
                    var target = address & ~Synthetic;
                    insns[address] = new Insn(address, 0, [new Call(target, CallKind.Tail, Expr.C(target, 64))]) { Ends = true };
                    continue;
                }
                var statements = new List<Stmt>();
                var size = machine.Lift(address, statements);
                if (size == 0)
                {
                    problems.Add($"0x{address:x} 不可读");
                    insns[address] = new Insn(address, 0, [new Trap(address, "unreadable")]) { Ends = true };
                    continue;
                }
                var insn = new Insn(address, size, statements);
                insns[address] = insn;
                Classify(insn);
                if (insn.FallsThrough)
                {
                    if (!InRange(insn.Next))
                    {
                        insn.FallsThrough = false;
                        insn.Ends = true;
                        problems.Add($"0x{address:x} 顺序执行越出函数范围");
                    }
                    else
                    {
                        if (insn.Ends || insn.IsCall && range.ExceptionRegions.Length > 0) leaders.Add(insn.Next);
                        work.Push(insn.Next);
                    }
                }
                foreach (var target in insn.Targets)
                {
                    leaders.Add(target);
                    work.Push(target);
                }
            }
        }

        private void Classify(Insn insn)
        {
            var statements = insn.Statements;
            switch (statements.LastOrDefault())
            {
                case Jump jump when InRange(jump.Target):
                    insn.Targets = [jump.Target];
                    insn.Ends = true;
                    break;
                case Jump jump:
                    statements[^1] = new Call(jump.Address, CallKind.Tail, Expr.C(jump.Target, 64));
                    insn.Ends = true;
                    break;
                case Branch branch:
                    {
                        var target = InRange(branch.Target) ? branch.Target : branch.Target | Synthetic;
                        if (branch.Target == branch.Fallthrough)
                        {
                            statements[^1] = new Nop(branch.Address, "branch to next");
                            insn.FallsThrough = true;
                            break;
                        }
                        if (target != branch.Target) statements[^1] = branch with { Target = target };
                        insn.Targets = [target];
                        insn.FallsThrough = true;
                        insn.Ends = true;
                        break;
                    }
                case IndirectJump or Return or Trap:
                    insn.Ends = true;
                    break;
                case Call { Kind: CallKind.Tail or CallKind.TailIndirect }:
                    insn.Ends = true;
                    break;
                case Call call:
                    insn.IsCall = true;
                    if (call.Kind == CallKind.Direct && call.Target is Const callee && noReturn.IsNoReturn(callee.Value)
                        || call.Kind == CallKind.Indirect && call.Target is Load { Address: Const slot } && noReturn.IsNoReturnImportSlot(slot.Value))
                    {
                        insn.Ends = true;
                        statements[^1] = call with { DoesNotReturn = true };
                    }
                    else insn.FallsThrough = true;
                    break;
                default:
                    insn.FallsThrough = true;
                    break;
            }
        }

        private List<Block> Assemble(out Dictionary<ulong, Block> blockAt)
        {
            blockAt = new Dictionary<ulong, Block>();
            var blocks = new List<Block>();
            var last = new Dictionary<Block, Insn>();
            Block? current = null;
            Insn? previous = null;
            foreach (var address in insns.Keys.Order())
            {
                var insn = insns[address];
                var start = current is null || previous is null || leaders.Contains(address) || previous.Ends || !previous.FallsThrough
                    || previous.Next != address || RegionAt(previous.Address) != RegionAt(address)
                    // 后续判空可能取得另一处抛出路径的异常边，不能把前一个调用一并纳入其 catch。
                    || previous.IsCall && range.ExceptionRegions.Length > 0;
                if (start)
                {
                    current = new Block(address);
                    blocks.Add(current);
                    blockAt[address] = current;
                }
                current!.Statements.AddRange(insn.Statements);
                current.End = insn.Next;
                last[current] = insn;
                previous = insn;
            }
            foreach (var block in blocks)
            {
                var insn = last[block];
                foreach (var target in insn.Targets) Link(block, blockAt[target]);
                if (insn.FallsThrough) Link(block, blockAt[insn.Next]);
                if (insn.Statements.LastOrDefault() is IndirectJump jump && tables.TryGetValue(jump.Address, out var table))
                    foreach (var target in table.Distinct()) Link(block, blockAt[target]);
                if (insn.IsCall && RegionAt(insn.Address) is { LandingPad: not 0 } region && blockAt.TryGetValue(region.LandingPad, out var pad))
                {
                    block.Handler = pad;
                    Link(block, pad);
                }
            }
            foreach (var region in range.ExceptionRegions)
                if (region.LandingPad != 0 && blockAt.TryGetValue(region.LandingPad, out var landing)) landing.IsLandingPad = true;
            return blocks;
        }

        private static void Link(Block from, Block to)
        {
            from.Successors.Add(to);
            to.Predecessors.Add(from);
        }

        private MachineFunction Finish(List<Block> blocks, Dictionary<ulong, Block> blockAt)
        {
            var unresolved = 0;
            foreach (var block in blocks)
            {
                if (block.Statements.LastOrDefault() is IndirectJump jump)
                {
                    if (tables.TryGetValue(jump.Address, out var table)) block.Statements[^1] = jump with { Targets = table };
                    else
                    {
                        // 无法解析的寄存器跳转按间接尾调用处理（推测：托管代码里常见于尾位置的虚调用）
                        block.Statements[^1] = new Call(jump.Address, CallKind.TailIndirect, jump.Target);
                        unresolved++;
                    }
                }
            }
            var entryAbi = machine.Exceptions.EntryAbi;
            Func<ulong>? nextLabel = null;
            foreach (var root in machine.Exceptions.RegionsOf(range).Select(r => r.LandingPad).Distinct())
            {
                if (!blockAt.TryGetValue(root, out var pad) || !pad.IsLandingPad) continue;
                if (root == entry || pad.Predecessors.Any(p => p.NormalSuccessors.Contains(pad)))
                {
                    // 同一段机器码可经普通分支或展开进入。异常 ABI 只在展开入口定义寄存器。
                    nextLabel ??= MachineFunction.SyntheticLabels(blocks);
                    var landing = new Block(nextLabel()) { End = root, IsLandingPad = true };
                    foreach (var from in pad.Predecessors.Where(p => p.Handler == pad).Distinct().ToArray())
                    {
                        MachineFunction.RemoveEdgeAt(from, from.Successors.Count - 1);
                        Link(from, landing);
                        from.Handler = landing;
                    }
                    landing.Statements.Add(new Jump(root, pad.Start));
                    Link(landing, pad);
                    blocks.Add(landing);
                    pad.IsLandingPad = false;
                    pad = landing;
                }
                var defs = new List<Stmt> { new Assign(root, entryAbi.ExceptionRegister, new Intrinsic("eh_exception", [], entryAbi.ExceptionRegister.Width)) };
                if (entryAbi.SelectorRegister is { } selector)
                    defs.Add(new Assign(root, selector, new Intrinsic("eh_selector", [], selector.Width)));
                pad.Statements.InsertRange(0, defs);
            }
            var ordered = blocks.OrderBy(b => b.Start != entry).ToList();
            if (ordered[0].Predecessors.Count > 0)
            {
                // 入口处于环上：加一个空的起始块，保证入口值只从函数外流入
                var start = new Block(entry) { End = entry };
                Link(start, ordered[0]);
                ordered.Insert(0, start);
            }
            var function = new MachineFunction { Entry = entry, Range = range, StackPointer = machine.Convention.StackPointer,
                UnboundReceiver = machine.Convention.UnboundReceiver,
                HomeSpaceStart = machine.Convention.HomeSpaceStart(machine.ImageContract.DataLayout),
                HomeSpaceSize = machine.Convention.ShadowSpaceSize,
                CallShadowSpaceSize = machine.Convention.ShadowSpaceSize,
                Blocks = ordered };
            function.Problems.AddRange(problems);
            function.UnresolvedIndirectJumps = unresolved;
            function.JumpTables = tables.Count;
            var all = function.Blocks.ToList();
            function.Renumber();
            if (function.Blocks.Count != all.Count)
                function.Problems.Add($"从入口不可达的块: {string.Join(", ", all.Except(function.Blocks).Select(b => $"0x{b.Start:x}"))}");
            return function;
        }
    }
}

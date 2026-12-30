using Cpp2CS.Ir;
namespace Cpp2CS.Recovery.Inlining;

/// <summary>
/// 被比较的方法体编成的微操作：每条语句按 CIL 的求值次序拆成取值、读取、写入与事件，隐式抛出和事件都落在操作之间，
/// 共同执行可以在任何一处分叉或对齐。临时量只在一条语句内存活。
/// </summary>
internal abstract record MicroOp(int Statement);

/// <summary>位置的求值结果：根、根的操作数（临时量）与字段路径。Local 为局部变量（值在环境中或可取址的单元）。</summary>
internal sealed record Place(RootKind Root, int Base, int Index, int[]? Indices, IReadOnlyList<FieldRef> Path, LocalValue? Local, TypeRef Type);

internal sealed record PureOp(int Statement, int Target, ManagedValue Node, int[] Operands) : MicroOp(Statement);
internal sealed record LocalOp(int Statement, int Target, LocalValue Local) : MicroOp(Statement);
internal sealed record LoadOp(int Statement, int Target, Place Place, ManagedValue Node) : MicroOp(Statement);
/// <summary>结构体右值的字段投影。</summary>
internal sealed record ProjectOp(int Statement, int Target, int Source, FieldRef Field, ManagedValue Node) : MicroOp(Statement);
internal sealed record AddressOp(int Statement, int Target, Place Place, ManagedValue Node) : MicroOp(Statement);
/// <summary>表达式中的事件：静态调用值、newobj、newarr、box、委托。</summary>
internal sealed record ValueEventOp(int Statement, int Target, ManagedValue Node, int[] Operands) : MicroOp(Statement);
/// <summary>可能抛出的转换：castclass、unbox.any、unbox。</summary>
internal sealed record CheckedOp(int Statement, int Target, ManagedValue Node, int Operand) : MicroOp(Statement);
internal sealed record StoreOp(int Statement, Place Place, int Value) : MicroOp(Statement);
internal sealed record AssignOp(int Statement, LocalValue Target, int Value) : MicroOp(Statement);
internal sealed record CallOp(int Statement, ManagedCall Call, int Receiver, int[] Arguments) : MicroOp(Statement);
internal sealed record CheckOp(int Statement, int Condition, MethodRef Exception) : MicroOp(Statement);
internal sealed record BranchOp(int Statement, int Condition, int Taken, int Fallthrough) : MicroOp(Statement);
internal sealed record SwitchOp(int Statement, int Index, int[] Cases) : MicroOp(Statement);
internal sealed record JumpOp(int Statement, int Unit) : MicroOp(Statement);
internal sealed record CopyOp(int Statement, LocalValue[] Targets, int[] Values) : MicroOp(Statement);
internal sealed record GotoOp(int Statement, ulong Block) : MicroOp(Statement);
internal sealed record ReturnOp(int Statement, int Value) : MicroOp(Statement);
internal sealed record ThrowOp(int Statement, int Value) : MicroOp(Statement);
internal sealed record UnsupportedOp(int Statement, string Reason) : MicroOp(Statement);

/// <summary>代码单元：一个块，或一条出边（边上的并行复制加跳转）。Block 是块本身或边的目标，Source 是代码所在的块。</summary>
internal sealed record CodeUnit(int Index, ulong Block, bool Edge, MicroOp[] Ops)
{
    public ulong Source { get; init; } = Block;
}

internal sealed class Program
{
    public required ManagedBody Body { get; init; }
    public required IReadOnlyList<CodeUnit> Units { get; init; }
    public required IReadOnlyDictionary<ulong, int> BlockUnits { get; init; }

    /// <summary>块中第 index 条语句产生的事件数（调用、分配、装箱、委托）。</summary>
    public int EventsAt(ulong block, int index) => Units[BlockUnits[block]].Ops.Count(o => o.Statement == index && o is CallOp or ValueEventOp && !(o is CallOp call && InitializesClass(call.Call.Invocation)));

    /// <summary>触发类初始化的显式调用。已经初始化过时它什么也不做；被调方法入口的初始化也常常正是它。</summary>
    public static bool InitializesClass(ManagedInvocation invocation) => invocation is { Receiver: null, Arguments.Count: 1, Method.Method: { Name: "RunClassConstructor", Owner.FullName: "System.Runtime.CompilerServices.RuntimeHelpers" } };

    /// <summary>方法体只做一次调用，转给另一个方法时是那个方法。</summary>
    public MethodRef? Forwarded => !Cyclic && Units.SelectMany(u => u.Ops).Where(o => o is CallOp or ValueEventOp).Take(2).ToArray() is [var only] && Callee(only) is (var method, false) ? method : null;

    /// <summary>方法体中可能产生事件的微指令数，展开的调用按被调方法的算：无环方法体每条路径上的事件数不超过它。</summary>
    /// <param name="opened">模板里对它的真实调用也能展开的方法（<see cref="Joint.Opened"/>）。只增不减，缓存以个数为版本。</param>
    public int EventBound(Func<MethodRef, Program?> templates, IReadOnlySet<MethodRef> opened)
    {
        if (events is var (version, known) && version == opened.Count) return known;
        // 递归中按一个事件算。
        events = (opened.Count, 1);
        var bound = Units.SelectMany(u => u.Ops).Where(o => o is CallOp or ValueEventOp)
            .Sum(o => Callee(o) is var (method, inlined) && (inlined || opened.Contains(method)) && templates(method) is { } inner ? Math.Max(1, inner.EventBound(templates, opened)) : 1);
        if (Cyclic) bound = Unbounded;
        events = (opened.Count, bound = Math.Min(bound, Unbounded));
        return bound;
    }

    private (int Version, int Bound)? events;
    /// <summary>有环的方法体没有事件数的上限。</summary>
    private const int Unbounded = 1 << 20;
    public required IReadOnlyDictionary<ulong, ManagedBlock> Blocks { get; init; }

    /// <summary>
    /// 自然环：从 Header 进入，走回 Header 的边都由 Header 支配。Modified 是环里赋值的局部，Cells 是环里改写或交出地址的存储单元；
    /// Effects：环里有事件，或写局部以外的存储。Arguments：环里给形参赋值。
    /// </summary>
    internal sealed record Loop(ulong Header, IReadOnlySet<ulong> Blocks, IReadOnlySet<Variable> Modified, IReadOnlySet<Variable> Cells, bool Effects, bool Arguments);

    private (IReadOnlyDictionary<ulong, Loop>? Found, bool Known) loops;

    /// <summary>各个环，按头所在的块；同一个头的合成一个。控制流不可约时为 null。</summary>
    public IReadOnlyDictionary<ulong, Loop>? Loops => (loops = loops.Known ? loops : (FindLoops(), true)).Found;
    public bool Cyclic => Loops is not { Count: 0 };

    private IReadOnlyDictionary<ulong, Loop>? FindLoops()
    {
        var idom = Dominators(Entry);
        bool Dominates(ulong a, ulong b)
        {
            for (; ; b = idom[b])
            {
                if (a == b) return true;
                if (!idom.ContainsKey(b) || idom[b] == b) return false;
            }
        }
        IEnumerable<ulong> Next(ulong block) => Blocks[block].Statements.SelectMany(ManagedValues.Edges).Select(e => e.Target).Where(Blocks.ContainsKey).Distinct();
        var back = idom.Keys.SelectMany(b => Next(b).Where(t => Dominates(t, b)).Select(t => (From: b, To: t))).ToHashSet();
        // 去掉回边之后仍有环：有环能从两处进入。
        var waiting = idom.Keys.ToDictionary(b => b, b => Predecessors(b).Count(p => idom.ContainsKey(p) && !back.Contains((p, b))));
        var ready = new Queue<ulong>(waiting.Where(w => w.Value == 0).Select(w => w.Key));
        var ordered = 0;
        while (ready.TryDequeue(out var block))
        {
            ordered++;
            foreach (var next in Next(block))
                if (!back.Contains((block, next)) && --waiting[next] == 0) ready.Enqueue(next);
        }
        if (ordered < idom.Count) return null;
        var found = new Dictionary<ulong, Loop>();
        foreach (var group in back.GroupBy(e => e.To))
        {
            var inside = new HashSet<ulong> { group.Key };
            var stack = new Stack<ulong>(group.Select(e => e.From));
            while (stack.TryPop(out var block))
                if (inside.Add(block)) foreach (var p in Predecessors(block)) if (idom.ContainsKey(p)) stack.Push(p);
            var statements = inside.SelectMany(b => Blocks[b].Statements).ToArray();
            var copied = statements.SelectMany(ManagedValues.Edges).Where(e => inside.Contains(e.Target)).SelectMany(e => e.Copies).Select(c => c.Target.Variable);
            var ops = Units.Where(u => inside.Contains(u.Source)).SelectMany(u => u.Ops).ToArray();
            var modified = statements.SelectMany(Definitions).Concat(copied).ToHashSet();
            var cells = ops.Select(o => o switch { StoreOp { Place: { Root: RootKind.Cell, Local: { } stored } } => stored, AddressOp { Place: { Root: RootKind.Cell, Local: { } taken } } => taken, _ => null })
                .OfType<LocalValue>().Select(l => l.Variable).Concat(modified.Where(Cells.Contains)).ToHashSet();
            found[group.Key] = new(group.Key, inside, modified.Where(v => !Cells.Contains(v)).ToHashSet(), cells,
                ops.Any(o => o is CallOp or ValueEventOp or UnsupportedOp or StoreOp { Place.Root: not RootKind.Cell } or LoadOp { Place.Root: RootKind.Static }),
                statements.Any(s => s is ManagedStore { Target: ArgumentValue }));
        }
        return found;
    }

    private const int MaxReturnPaths = 1024;
    private int? returnPaths;

    /// <summary>无环方法体里从入口到返回的路径数，很多时取上限；不展开它内联的调用。</summary>
    public int ReturnPaths => returnPaths ??= CountReturnPaths();

    private int CountReturnPaths()
    {
        if (Cyclic) return MaxReturnPaths;
        var counts = new Dictionary<ulong, int>();
        var stack = new Stack<ulong>([Entry]);
        while (stack.TryPeek(out var block))
        {
            var statements = Blocks[block].Statements;
            var next = statements.SelectMany(ManagedValues.Edges).Select(e => e.Target).ToArray();
            var waiting = next.Where(n => !counts.ContainsKey(n)).ToArray();
            if (waiting.Length > 0) { foreach (var n in waiting) stack.Push(n); continue; }
            stack.Pop();
            counts[block] = Math.Min(MaxReturnPaths, next.Sum(n => counts[n]) + (statements[^1] is ManagedReturn ? 1 : 0));
        }
        return counts[Entry];
    }
    /// <summary>以存储单元建模的局部：取址的局部与结构体局部。</summary>
    public required IReadOnlySet<Variable> Cells { get; init; }
    /// <summary>取过地址的局部：可能经地址被调用改写，不能按定义推断它的值。</summary>
    public required IReadOnlySet<Variable> AddressTaken { get; init; }
    /// <summary>
    /// 地址逃出语句的局部：地址赋给局部、存入位置、参与运算后可能在别处经它读到，活跃性上一直活跃。
    /// 字段访问的接收者、解引用、调用的接收者与实参只在语句内用到地址，按这条语句的使用计算。
    /// </summary>
    public required IReadOnlySet<Variable> Escaped { get; init; }
    public required int Temps { get; init; }
    public MethodRef Method => Body.Method;
    public ulong Entry => Body.Blocks[0].Address;

    private Dictionary<ulong, HashSet<Variable>>? liveIn;
    private Dictionary<Variable, LocalValue>? locals;

    /// <summary>方法体中出现的局部（取其类型）。</summary>
    public LocalValue? LocalOf(Variable variable)
    {
        locals ??= Body.Blocks.SelectMany(b => b.Statements)
            .SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)).Concat(ManagedValues.Edges(s).SelectMany(e => e.Copies).Select(c => (ManagedValue)c.Target))
                .Concat(s is ManagedCall { Result: { } r } ? [r] : []))
            .SelectMany(ManagedValues.Walk).OfType<LocalValue>().DistinctBy(l => l.Variable).ToDictionary(l => l.Variable);
        return locals.GetValueOrDefault(variable);
    }
    private Dictionary<ulong, ulong[]>? predecessors;

    /// <summary>块所在的最内层 try 区域；不在 try 中为 null。</summary>
    public ManagedRegion? HandlerOf(ulong block) =>
        Body.Regions.Where(r => r.Try.Contains(block)).OrderBy(r => r.Try.Count).FirstOrDefault();

    public IReadOnlyList<ulong> Predecessors(ulong block)
    {
        predecessors ??= Body.Blocks.SelectMany(b => b.Statements.SelectMany(ManagedValues.Edges).Select(e => (From: b.Address, e.Target)))
            .Distinct().GroupBy(p => p.Target).ToDictionary(g => g.Key, g => g.Select(p => p.From).ToArray());
        return predecessors.GetValueOrDefault(block) ?? [];
    }

    /// <summary>块之后可能到的块：正常的边，块里有语句可能抛出时加上处理块。</summary>
    public IEnumerable<ulong> Onward(ulong block)
    {
        var next = Blocks[block].Statements.SelectMany(ManagedValues.Edges).Select(e => e.Target);
        if (HandlerOf(block) is { } region && Enumerable.Range(0, Blocks[block].Statements.Count).Any(i => MayThrow(block, i))) next = next.Append(region.HandlerEntry);
        return next.Where(Blocks.ContainsKey).Distinct();
    }

    /// <summary>从 from 出发，不经过 at 也不重新赋值，就能走到 variable 的某次使用；途中抛出、经处理块走到的也算。</summary>
    public bool UsedWithout(Variable variable, (ulong Block, int Index) from, (ulong Block, int Index) at)
    {
        var pending = new Stack<(ulong Block, int Index)>([from]);
        var seen = new HashSet<ulong> { from.Block };
        while (pending.TryPop(out var now))
        {
            var statements = Blocks[now.Block].Statements;
            var (thrown, passed) = (false, true);
            for (var i = now.Index; i < statements.Count; i++)
            {
                if (now.Block == at.Block && i == at.Index) { passed = false; break; }
                if (Uses(statements[i]).Contains(variable)) return true;
                thrown |= MayThrow(now.Block, i);
                if (Definitions(statements[i]).Contains(variable)) { passed = false; break; }
            }
            var next = passed ? ManagedValues.Edges(statements[^1]).Select(e => e.Target) : [];
            if (thrown && HandlerOf(now.Block) is { } region) next = next.Append(region.HandlerEntry);
            foreach (var target in next)
                if (Blocks.ContainsKey(target) && seen.Add(target)) pending.Push((target, 0));
        }
        return false;
    }

    /// <summary>
    /// 从 from 走到 to 之前不调用、不抛出，也不读写局部以外的存储：静态构造放在两处中的哪一处都一样。
    /// 实参里的强制转换除外：IL 先转换再 newobj，生成的代码先分配，转换写在传实参的地方。
    /// </summary>
    public bool Quiet((ulong Block, int Index) from, (ulong Block, int Index) to)
    {
        var pending = new Stack<(ulong Block, int Index)>([from]);
        var seen = new HashSet<ulong> { from.Block };
        while (pending.TryPop(out var now))
        {
            var (statements, ops) = (Blocks[now.Block].Statements, Units[BlockUnits[now.Block]].Ops);
            var arrives = now.Block == to.Block && to.Index >= now.Index;
            for (var i = now.Index; i < (arrives ? to.Index : statements.Count); i++)
            {
                if (statements[i] is ManagedCheck { Exception.DeclaringType: DefinitionRef { Definition.FullName: "System.InvalidCastException" } }) continue;
                if (MayThrow(now.Block, i) || ops.Any(o => o.Statement == i && o is LoadOp { Place.Root: not RootKind.Cell } or StoreOp { Place.Root: not RootKind.Cell })) return false;
            }
            if (!arrives)
                foreach (var target in ManagedValues.Edges(statements[^1]).Select(e => e.Target))
                    if (seen.Add(target)) pending.Push((target, 0));
        }
        return true;
    }

    private Dictionary<ulong, ulong>? dominators;

    /// <summary>块的直接支配者：沿正常的边从方法入口出发；入口与只经异常进入的块没有。</summary>
    public ulong? Dominator(ulong block)
    {
        dominators ??= Dominators(Entry);
        return dominators.TryGetValue(block, out var dominator) && block != Entry ? dominator : null;
    }

    /// <summary>从 root 出发沿正常的边走得到的各块的直接支配者；root 的是它自己。</summary>
    public Dictionary<ulong, ulong> Dominators(ulong root)
    {
        IEnumerable<ulong> Next(ulong block) => Blocks[block].Statements.SelectMany(ManagedValues.Edges).Select(e => e.Target).Where(Blocks.ContainsKey).Distinct();
        var post = new List<ulong>();
        var seen = new HashSet<ulong> { root };
        var stack = new Stack<(ulong Block, IEnumerator<ulong> Next)>();
        stack.Push((root, Next(root).GetEnumerator()));
        while (stack.TryPeek(out var top))
        {
            if (!top.Next.MoveNext()) { stack.Pop(); post.Add(top.Block); }
            else if (seen.Add(top.Next.Current)) stack.Push((top.Next.Current, Next(top.Next.Current).GetEnumerator()));
        }
        var order = post.Select((b, i) => (b, i)).ToDictionary(p => p.b, p => p.i);
        var idom = new Dictionary<ulong, ulong> { [root] = root };
        ulong Meet(ulong a, ulong b)
        {
            while (a != b)
            {
                while (order[a] < order[b]) a = idom[a];
                while (order[b] < order[a]) b = idom[b];
            }
            return a;
        }
        for (var changed = true; changed;)
        {
            changed = false;
            for (var i = post.Count - 2; i >= 0; i--)
            {
                var block = post[i];
                ulong? meet = null;
                foreach (var p in Predecessors(block))
                    if (idom.ContainsKey(p)) meet = meet is { } m ? Meet(p, m) : p;
                if (meet is { } d && (!idom.TryGetValue(block, out var old) || old != d)) { idom[block] = d; changed = true; }
            }
        }
        return idom;
    }

    /// <summary>语句读到的局部（含边上复制的源值；赋值目标不算）。</summary>
    public static IEnumerable<Variable> Uses(ManagedStatement statement) =>
        (statement is ManagedAssignment a ? [a.Value] : ManagedValues.Of(statement)).Concat(ManagedValues.CopiedValues(statement))
            .SelectMany(ManagedValues.Walk).OfType<LocalValue>().Select(l => l.Variable);

    public static IEnumerable<Variable> Definitions(ManagedStatement statement) => statement switch
    {
        ManagedAssignment a => [a.Target.Variable],
        ManagedCall { Result: { } result } => [result.Variable],
        _ => [],
    };

    /// <summary>块入口处活跃的局部。地址逃出语句的局部视为一直活跃（可能经地址读到）；其余局部（含结构体局部）按使用与定义计算。</summary>
    public IReadOnlySet<Variable> LiveIn(ulong block)
    {
        if (liveIn is null) ComputeLiveness();
        return liveIn!.GetValueOrDefault(block) ?? [];
    }

    /// <summary>块中第 index 条语句之前活跃的局部。</summary>
    public HashSet<Variable> LiveBefore(ulong block, int index)
    {
        if (liveIn is null) ComputeLiveness();
        return Before(block, index, Out(block, liveIn!, Feasible));
    }

    /// <summary>第 index 条语句之后活跃的局部，不计这条语句自己（含它的边上复制）读到的局部。</summary>
    public HashSet<Variable> LiveThrough(ulong block, int index)
    {
        if (liveIn is null) ComputeLiveness();
        var statements = Blocks[block].Statements;
        if (index < statements.Count - 1) return LiveBefore(block, index + 1);
        var live = new HashSet<Variable>(Escaped);
        foreach (var edge in ManagedValues.Edges(statements[index]))
        {
            if (!Feasible(block, edge.Target)) continue;
            var target = new HashSet<Variable>(liveIn!.GetValueOrDefault(edge.Target) ?? []);
            foreach (var copy in edge.Copies) target.Remove(copy.Target.Variable);
            live.UnionWith(target);
        }
        if (HandlerLive(block) is { } handler) live.UnionWith(handler);
        return live;
    }

    /// <summary>处理块入口在异常进入时活跃的局部（见 <see cref="ComputeLiveness"/>）：单独求过的取它，否则与全局的入口活跃集合相同。</summary>
    public IReadOnlySet<Variable> HandlerLiveIn(ManagedRegion region)
    {
        if (liveIn is null) ComputeLiveness();
        return handlerLive!.TryGetValue(region, out var own) ? own : liveIn!.GetValueOrDefault(region.HandlerEntry) ?? [];
    }

    /// <summary>块末尾活跃的局部：可执行的出边上目标活跃的局部去掉边上复制的目标、加上复制读到的局部；try 中并入处理块入口活跃的局部（边上复制可能抛出）。</summary>
    private HashSet<Variable> Out(ulong block, IReadOnlyDictionary<ulong, HashSet<Variable>> live, Func<ulong, ulong, bool> feasible)
    {
        var result = new HashSet<Variable>(Escaped);
        var last = Blocks[block].Statements.LastOrDefault();
        if (last is null) return result;
        foreach (var edge in ManagedValues.Edges(last))
        {
            if (!feasible(block, edge.Target)) continue;
            var target = new HashSet<Variable>(live.GetValueOrDefault(edge.Target) ?? []);
            foreach (var copy in edge.Copies) target.Remove(copy.Target.Variable);
            foreach (var copy in edge.Copies) target.UnionWith(ManagedValues.Walk(copy.Value).OfType<LocalValue>().Select(l => l.Variable));
            result.UnionWith(target);
        }
        if (HandlerLive(block) is { } handler) result.UnionWith(handler);
        return result;
    }

    /// <summary>由块末尾的活跃局部倒推到第 index 条语句之前；try 中可能抛出的语句之前并入处理块入口活跃的局部（抛出时处理块看到语句之前的值）。</summary>
    private HashSet<Variable> Before(ulong block, int index, HashSet<Variable> live)
    {
        var statements = Blocks[block].Statements;
        var handler = HandlerLive(block);
        for (var i = statements.Count - 1; i >= index; i--)
        {
            Transfer(statements[i], live);
            if (handler is not null && MayThrow(block, i)) live.UnionWith(handler);
        }
        return live;
    }

    /// <summary>
    /// 语句可能抛出：读写存储、取址、事件、检查、转换、抛出、整数除法。局部之间的计算与控制转移不会；
    /// 局部单元的读写、经方法自己的 this 读写字段也不会（this 非空）。
    /// </summary>
    private bool MayThrow(ulong block, int index)
    {
        if (!BlockUnits.TryGetValue(block, out var unit)) return true;
        var ops = Units[unit].Ops;
        bool Safe(Place place) => place.Root == RootKind.Cell || place.Root is RootKind.Field or RootKind.Reference
            && ops.Any(o => o is PureOp { Node: ArgumentValue { Index: -1 } } self && self.Statement == index && self.Target == place.Base);
        return ops.Any(op => op.Statement == index && op switch
        {
            PureOp { Node: BinaryValue { Op: BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem } } => true,
            LoadOp load => !Safe(load.Place),
            StoreOp store => !Safe(store.Place),
            AddressOp address => !Safe(address.Place),
            PureOp or LocalOp or AssignOp or CopyOp or ProjectOp or JumpOp or GotoOp or BranchOp or SwitchOp or ReturnOp => false,
            _ => true,
        });
    }

    /// <summary>try 中的块：最内层处理块入口在异常进入时活跃的局部；不在 try 中为 null。</summary>
    private IReadOnlySet<Variable>? HandlerLive(ulong block) => HandlerOf(block) is { } region ? HandlerLiveIn(region) : null;

    private Dictionary<ManagedRegion, HashSet<Variable>>? handlerLive;
    private HashSet<(ulong Block, ulong Target)>? unreachable;

    private bool Feasible(ulong block, ulong target) => !unreachable!.Contains((block, target));

    /// <summary>处理块入口的已知非空局部：catch 只能经异常进入，入口保存的异常对象非空。</summary>
    private static (ulong Block, HashSet<Variable> Known) Root(ManagedRegion region) =>
        (region.HandlerEntry, region is { Kind: ManagedRegionKind.Catch, Exception: { } exception } ? new HashSet<Variable> { exception.Variable } : new HashSet<Variable>());

    /// <summary>
    /// 已知非空局部的前向事实：从根出发，合流处取交，按事实可判定的判空分支只走一侧。返回到达的块与入口事实。
    /// </summary>
    /// <param name="nonEmpty">只走事实非空的块：事实为空的块与全局相同，用于判断是否剪掉了边。</param>
    private Dictionary<ulong, HashSet<Variable>> Facts(IEnumerable<(ulong Block, HashSet<Variable> Known)> roots, bool nonEmpty = false)
    {
        var facts = new Dictionary<ulong, HashSet<Variable>>();
        var queue = new Queue<ulong>();
        void Meet(ulong block, HashSet<Variable> incoming)
        {
            if (!Blocks.ContainsKey(block) || nonEmpty && incoming.Count == 0 && !facts.ContainsKey(block)) return;
            if (!facts.TryGetValue(block, out var old)) facts[block] = new HashSet<Variable>(incoming);
            else if (old.Any(v => !incoming.Contains(v))) old.IntersectWith(incoming);
            else return;
            queue.Enqueue(block);
        }
        foreach (var (block, known) in roots) Meet(block, known);
        while (queue.TryDequeue(out var block))
            foreach (var (target, known) in Successors(block, facts[block])) Meet(target, known);
        return facts;
    }

    /// <summary>按事实可执行的边。</summary>
    private HashSet<(ulong, ulong)> FeasibleEdges(Dictionary<ulong, HashSet<Variable>> facts) =>
        facts.SelectMany(f => Successors(f.Key, f.Value).Select(s => (f.Key, s.Target))).ToHashSet();

    /// <summary>已知非空的局部经过块：可执行的出边与边上复制之后的事实。</summary>
    private IEnumerable<(ulong Target, HashSet<Variable> Known)> Successors(ulong block, HashSet<Variable> entry)
    {
        var known = new HashSet<Variable>(entry);
        foreach (var statement in Blocks[block].Statements)
        {
            IEnumerable<ManagedEdge> edges = statement switch
            {
                ManagedBranch branch when branch.Taken.Target != branch.Fallthrough.Target && NonNull(branch.Condition, known) is { } taken
                    => [taken ? branch.Taken : branch.Fallthrough],
                _ => ManagedValues.Edges(statement),
            };
            foreach (var edge in edges)
            {
                var after = new HashSet<Variable>(known);
                foreach (var copy in edge.Copies) after.Remove(copy.Target.Variable);
                foreach (var copy in edge.Copies)
                    if (copy.Value is LocalValue copied && known.Contains(copied.Variable)) after.Add(copy.Target.Variable);
                yield return (edge.Target, after);
            }
            foreach (var defined in Definitions(statement)) known.Remove(defined);
            if (statement is ManagedAssignment { Value: LocalValue source } assignment && known.Contains(source.Variable)) known.Add(assignment.Target.Variable);
        }
    }

    /// <summary>按已知非空的局部判定判空条件。</summary>
    private static bool? NonNull(ManagedValue condition, IReadOnlySet<Variable> known) => condition switch
    {
        NegatedValue negated => !NonNull(negated.Operand, known),
        ComparisonValue { Condition: Cond.Eq or Cond.Ne } compare when Null(compare.Left, compare.Right, known) || Null(compare.Right, compare.Left, known)
            => compare.Condition == Cond.Ne,
        _ => null,
    };

    private static bool Null(ManagedValue local, ManagedValue zero, IReadOnlySet<Variable> known) =>
        local is LocalValue { Variable: var variable } && known.Contains(variable) && zero is ConstantValue { Bits: 0 };

    /// <summary>语句之前的活跃局部。边上复制在边上执行，由 <see cref="Out"/> 按边计入（不会执行的边不计）。</summary>
    private void Transfer(ManagedStatement statement, HashSet<Variable> live)
    {
        foreach (var defined in Definitions(statement)) live.Remove(defined);
        live.UnionWith((statement is ManagedAssignment a ? [a.Value] : ManagedValues.Of(statement)).SelectMany(ManagedValues.Walk).OfType<LocalValue>().Select(l => l.Variable));
        if (Allocations.Contains(statement)) live.Remove(((LocalValue)((ManagedCall)statement).Invocation.Receiver!).Variable);
    }

    /// <summary>
    /// 隐式分配：对方法体中没有任何定义的局部调用构造函数（待证构造，分配不在方法体里）。分配在调用之前定义这个局部，
    /// 活跃性按“先定义、后使用”计算，否则构造调用像是读了未定义的局部，使它一路活跃到方法入口与处理块入口。
    /// </summary>
    public required IReadOnlySet<ManagedStatement> Allocations { get; init; }

    /// <summary>
    /// 活跃性。方法入口与各处理块入口出发求已知非空的事实（处理块入口的异常对象非空）；按事实判定不会执行的判空分支边不参与。
    /// 处理块入口的活跃集合只沿异常进入后的路径计算：从这个入口单独求事实，可执行的边上倒推。finally 写成 catch 加汇合后
    /// “异常为空才走正常出口”时，汇合之后正常出口用到的局部不算处理块入口活跃。try 中的语句又按这些集合计入，两者一起迭代到不动点。
    /// </summary>
    private void ComputeLiveness()
    {
        var regions = Body.Regions.Where(r => Blocks.ContainsKey(r.HandlerEntry)).ToArray();
        var global = Facts(regions.Select(Root).Prepend((Entry, new HashSet<Variable>())));
        var feasible = FeasibleEdges(global);
        unreachable = global.Keys.SelectMany(b => Blocks[b].Statements.SelectMany(ManagedValues.Edges).Select(e => (b, e.Target)))
            .Where(e => !feasible.Contains(e)).ToHashSet();
        // 活跃性只取决于之后的路径：从处理块入口出发没有剪掉全局可执行的边时，入口的活跃集合就是全局的，不单独求。
        // 全局事实是各根出发的事实取交，处处不多于从这个入口出发的事实，只需看事实非空的块。
        var contexts = new List<(ManagedRegion Region, ulong[] Blocks, HashSet<(ulong, ulong)> Edges)>();
        handlerLive = new(ReferenceEqualityComparer.Instance);
        foreach (var region in regions)
        {
            if (Root(region).Known.Count == 0) continue;
            var reached = Facts([Root(region)], nonEmpty: true);
            if (!reached.Any(f => f.Value.Count > 0 && Successors(f.Key, f.Value).Count() < Successors(f.Key, global.GetValueOrDefault(f.Key) ?? []).Count())) continue;
            var facts = Facts([Root(region)]);
            contexts.Add((region, facts.Keys.ToArray(), FeasibleEdges(facts)));
            handlerLive[region] = [];
        }
        liveIn = Body.Blocks.ToDictionary(b => b.Address, _ => new HashSet<Variable>());
        for (var changed = true; changed;)
        {
            changed = false;
            Solve(liveIn, Feasible);
            foreach (var (region, blocks, edges) in contexts)
            {
                var live = blocks.ToDictionary(b => b, _ => new HashSet<Variable>());
                Solve(live, (b, t) => edges.Contains((b, t)));
                if (!live[region.HandlerEntry].SetEquals(handlerLive[region])) { handlerLive[region] = live[region.HandlerEntry]; changed = true; }
            }
        }
    }

    /// <summary>在给定的块集合与可执行的边上求块入口活跃的局部，从 live 的当前值出发（处理块入口的集合取当前值）。</summary>
    private void Solve(Dictionary<ulong, HashSet<Variable>> live, Func<ulong, ulong, bool> feasible)
    {
        var order = Body.Blocks.Select(b => b.Address).Where(live.ContainsKey).Reverse().ToArray();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var block in order)
            {
                var set = Before(block, 0, Out(block, live, feasible));
                if (!set.SetEquals(live[block])) { live[block] = set; changed = true; }
            }
        }
    }

    // ---- 事件的静态概况（展开与起点的必要条件） ----

    private (int Version, HashSet<MethodRef> Methods)? reach;
    private (int Version, bool Value)? silent;

    /// <summary>共同执行展开调用的最大深度。</summary>
    public const int UnfoldDepth = 5;

    /// <summary>事件微指令调用或构造的方法，与原生代码是否在此处内联了它（共同执行中只展开这种）。</summary>
    private static (MethodRef Method, bool Inlined)? Callee(MicroOp op) => op switch
    {
        CallOp call => (call.Call.Invocation.Method, call.Call.Inlined),
        ValueEventOp { Node: StaticCallValue value } => (value.Method, value.Inlined),
        ValueEventOp { Node: NewObjectValue created } => (created.Constructor, created.Transparent),
        _ => null,
    };

    /// <summary>方法体里的调用与构造，以及是不是从内联代码折回来的。</summary>
    public IEnumerable<(MethodRef Method, bool Inlined)> Callees => Units.SelectMany(u => u.Ops).Select(Callee).OfType<(MethodRef, bool)>();

    /// <summary>
    /// 方法体可能发出的调用与构造：方法体中的，以及展开深度之内内联调用的模板中的（共同执行中它们可以展开）。按层计算，是上近似。
    /// </summary>
    /// <param name="opened">见 <see cref="EventBound"/>。</param>
    public HashSet<MethodRef> Reach(Func<MethodRef, Program?> templates, IReadOnlySet<MethodRef> opened)
    {
        if (reach is var (version, known) && version == opened.Count) return known;
        var result = new HashSet<MethodRef>();
        var seen = new HashSet<Program>(ReferenceEqualityComparer.Instance) { this };
        var level = new List<Program> { this };
        for (var depth = 0; depth <= UnfoldDepth && level.Count > 0; depth++)
        {
            var next = new List<Program>();
            foreach (var program in level)
                foreach (var (method, inlined) in program.Callees)
                {
                    result.Add(method);
                    if ((inlined || opened.Contains(method)) && depth < UnfoldDepth && templates(method) is { } inner && seen.Add(inner)) next.Add(inner);
                }
            level = next;
        }
        reach = (opened.Count, result);
        return result;
    }

    /// <summary>
    /// 可能不发出事件就返回：存在一条到达返回的路径，途中的事件都是可展开的内联调用、且被调方法本身可能不发出事件就返回。
    /// 递归中的方法按可能处理（上近似）。
    /// </summary>
    public bool Silent(Func<MethodRef, Program?> templates, IReadOnlySet<MethodRef> opened)
    {
        if (silent is var (version, known) && version == opened.Count) return known;
        if (silencing) return true;
        silencing = true;
        var result = SilentPath(templates, opened);
        silencing = false;
        silent = (opened.Count, result);
        return result;
    }

    private bool silencing;

    private bool SilentPath(Func<MethodRef, Program?> templates, IReadOnlySet<MethodRef> opened)
    {
        var visited = new HashSet<int>();
        var queue = new Queue<int>([BlockUnits[Entry]]);
        while (queue.TryDequeue(out var index))
        {
            if (!visited.Add(index)) continue;
            foreach (var op in Units[index].Ops)
            {
                if (op is CallOp or ValueEventOp && (Callee(op) is not var (callee, inlined) || !inlined && !opened.Contains(callee) || templates(callee) is not { } inner || !inner.Silent(templates, opened))) goto blocked;
                switch (op)
                {
                    case ReturnOp: return true;
                    case BranchOp branch: queue.Enqueue(branch.Taken); queue.Enqueue(branch.Fallthrough); break;
                    case SwitchOp cases: foreach (var target in cases.Cases) queue.Enqueue(target); break;
                    case JumpOp jump: queue.Enqueue(jump.Unit); break;
                    case GotoOp go: queue.Enqueue(BlockUnits[go.Block]); break;
                }
            }
        blocked:;
        }
        return false;
    }

    /// <summary>
    /// 方法体不可能抛出：只有局部之间的计算、赋值与控制流，没有读写存储（隐式判空、界检）、检查、抛出与事件。
    /// </summary>
    public bool Total => total ??= Units.SelectMany(u => u.Ops).All(op => op is PureOp or LocalOp or AssignOp or CopyOp or JumpOp or GotoOp or BranchOp or SwitchOp or ReturnOp);
    private bool? total;

    /// <summary>
    /// 从（块，语句）出发，各条路径上第一个事件是否都不可能对应：possible 判定一个事件能否对应。
    /// 不经事件到达返回或抛出的路径算作可能；不经事件绕回的路径不可能（区域里不能有调用方自己的循环）。
    /// </summary>
    public bool FirstEventsImpossible(ulong block, int index, Func<MicroOp, bool> possible)
    {
        var visited = new HashSet<int>();
        var stack = new Stack<(int Unit, int Statement)>();
        stack.Push((BlockUnits[block], index));
        while (stack.TryPop(out var at))
        {
            if (at.Statement == 0 && !visited.Add(at.Unit)) continue;
            foreach (var op in Units[at.Unit].Ops)
            {
                if (op.Statement < at.Statement) continue;
                if (op is CallOp or ValueEventOp)
                {
                    if (possible(op)) return false;
                    goto next;
                }
                switch (op)
                {
                    case ReturnOp or ThrowOp or UnsupportedOp: return false;
                    case BranchOp branch: stack.Push((branch.Taken, 0)); stack.Push((branch.Fallthrough, 0)); goto next;
                    case SwitchOp cases: foreach (var target in cases.Cases) stack.Push((target, 0)); goto next;
                    case JumpOp jump: stack.Push((jump.Unit, 0)); goto next;
                    case GotoOp go: stack.Push((BlockUnits[go.Block], 0)); goto next;
                }
            }
            // 单元没有控制转移就结束（总是失败的检查即运行时抛出）：路径以抛出结束。
            return false;
        next:;
        }
        return true;
    }

    /// <summary>
    /// 从 (block, index) 出发的每条路径上，第一个有副作用的操作自己触发 owner 的类初始化（<see cref="ClassInitialization"/>）：
    /// 下降时这样的操作吸收了原代码在它之前的初始化检查；写成显式初始化的检查也算，编译器常把读取排到检查前面。读取没有副作用；可能抛出的检查算副作用，初始化不能移到它之前。initialized 是起点处已初始化的类型。
    /// </summary>
    public bool InitializesFirst(ulong block, int index, DefinitionRef owner, IReadOnlySet<DefinitionRef> initialized, double metadataVersion)
    {
        bool Owns(TypeRef type) => TypeRefs.SameInstantiation(type, owner);
        // 触发 owner 的初始化为真，有别的副作用为假，没有副作用为 null。
        bool? Static(Place place) => place.Root != RootKind.Static || place.Path[0].DeclaringType is not DefinitionRef type || !ClassInitialization.TriggersOnStaticField(type) || initialized.Contains(type) ? null : Owns(type);
        bool Calls(MethodRef method) => Owns(method.DeclaringType) && ClassInitialization.TriggersOnCall(method, Method, metadataVersion);
        bool? Effect(MicroOp op) => op switch
        {
            LoadOp load => Static(load.Place),
            AddressOp address => Static(address.Place),
            StoreOp { Place.Root: RootKind.Cell } => null,
            StoreOp store => Static(store.Place) ?? false,
            CallOp { Call.Invocation: { Arguments: [TypeHandleValue { Target: var target }] } initialization } when InitializesClass(initialization) => Owns(target),
            CallOp call => Calls(Target(call.Call.Invocation)),
            ValueEventOp { Node: StaticCallValue call } => Calls(call.Method),
            ValueEventOp { Node: BoxValue box } => Owns(box.Boxed) && ClassInitialization.TriggersOnBox(owner),
            ValueEventOp or CheckedOp or CheckOp or ReturnOp or ThrowOp or UnsupportedOp => false,
            _ => null,
        };
        var visited = new HashSet<int>();
        var stack = new Stack<(int Unit, int Statement)>();
        stack.Push((BlockUnits[block], index));
        while (stack.TryPop(out var at))
        {
            if (at.Statement == 0 && !visited.Add(at.Unit)) continue;
            foreach (var op in Units[at.Unit].Ops.Where(o => o.Statement >= at.Statement))
            {
                if (Effect(op) is { } effect)
                {
                    if (!effect) return false;
                    goto next;
                }
                switch (op)
                {
                    case BranchOp branch: stack.Push((branch.Taken, 0)); stack.Push((branch.Fallthrough, 0)); goto next;
                    case SwitchOp cases: foreach (var target in cases.Cases) stack.Push((target, 0)); goto next;
                    case JumpOp jump: stack.Push((jump.Unit, 0)); goto next;
                    case GotoOp go: stack.Push((BlockUnits[go.Block], 0)); goto next;
                }
            }
            return false;
        next:;
        }
        return true;
    }

    // ---- 编译 ----

    public static Program Compile(ManagedBody body, ManagedTypes types)
    {
        var values = body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s))
            .Concat(ManagedValues.Edges(s).SelectMany(e => e.Copies.Select(c => (ManagedValue)c.Target)))
            .Concat(s is ManagedCall { Result: { } result } ? [result] : [])).SelectMany(ManagedValues.Walk).ToArray();
        var addressTaken = values.OfType<AddressValue>().Select(a => a.Target).OfType<LocalValue>().Select(l => l.Variable).ToHashSet();
        // 结构体局部也是存储单元：内联的实例方法经 ref this 访问它，两侧须是同一种位置。
        var cells = values.OfType<LocalValue>().Where(l => types.Kind(l.Type) == TypeKind.Struct).Select(l => l.Variable).Concat(addressTaken).ToHashSet();
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var defined = statements.SelectMany(Definitions)
            .Concat(statements.SelectMany(ManagedValues.Edges).SelectMany(e => e.Copies).Select(c => c.Target.Variable)).ToHashSet();
        var allocations = new HashSet<ManagedStatement>(statements.Where(st => st is ManagedCall { Invocation: { Method.Method.Name: ".ctor", Receiver: LocalValue receiver } }
            && !defined.Contains(receiver.Variable) && ManagedTypes.IsReferenceType(receiver.Type)), ReferenceEqualityComparer.Instance);
        var compiler = new Compiler(types, cells);
        var blockUnits = new Dictionary<ulong, int>();
        foreach (var block in body.Blocks) blockUnits[block.Address] = compiler.Reserve(block.Address, false);
        foreach (var block in body.Blocks) compiler.CompileBlock(block, blockUnits[block.Address]);
        return new Program
        {
            Body = body,
            Units = compiler.Units,
            BlockUnits = blockUnits,
            Blocks = body.Blocks.ToDictionary(b => b.Address),
            Cells = cells,
            AddressTaken = addressTaken,
            Escaped = EscapedLocals(statements),
            Allocations = allocations,
            Temps = compiler.MaxTemps,
        };
    }

    private static HashSet<Variable> EscapedLocals(IEnumerable<ManagedStatement> statements)
    {
        var escaped = new HashSet<Variable>();
        static Variable? Storage(ManagedValue target) => target switch
        {
            LocalValue local => local.Variable,
            FieldValue { Receiver: AddressValue inner } => Storage(inner.Target),
            FieldValue { Receiver: LocalValue or FieldValue } field => Storage(field.Receiver),
            _ => null,
        };
        // consumed：所在位置在语句内直接用掉这个地址。
        void Scan(ManagedValue value, bool consumed)
        {
            if (value is AddressValue taken && !consumed && Storage(taken.Target) is { } root) escaped.Add(root);
            switch (value)
            {
                case FieldValue field: Scan(field.Receiver, true); return;
                case IndirectValue indirect: Scan(indirect.Address, true); return;
                case AddressValue address: Scan(address.Target, true); return;
                case NewObjectValue created: foreach (var argument in created.Arguments) Scan(argument, true); return;
            }
            foreach (var child in ManagedValues.Children(value)) Scan(child, false);
        }
        foreach (var statement in statements)
        {
            switch (statement)
            {
                case ManagedCall call: foreach (var value in ManagedValues.Of(call.Invocation)) Scan(value, true); break;
                case ManagedStore store: Scan(store.Target, true); Scan(store.Value, false); break;
                default: foreach (var value in ManagedValues.Of(statement)) Scan(value, false); break;
            }
            foreach (var value in ManagedValues.CopiedValues(statement)) Scan(value, false);
        }
        return escaped;
    }

    /// <summary>
    /// 调用的目标。受约束调用的约束是值类型、并由它自己实现或重写时，目标就是那个方法，没有分派，也不装箱；
    /// 值类型没有重写的基类方法要装箱后调用，保持原样。
    /// </summary>
    public static MethodRef Target(ManagedInvocation invocation)
    {
        var method = invocation.Method;
        if (invocation.Constraint is not DefinitionRef { Definition: { IsValueType: true, VTable: var table } } type || method.Method.Slot < 0) return method;
        int? start = !method.Method.Owner.IsInterface ? 0
            : type.Definition.InterfaceOffsets.FirstOrDefault(i => i.Interface.Substitute(type.Arguments, []).Equals(method.DeclaringType)) is { Interface: not null } found ? found.Offset : null;
        return start + method.Method.Slot is { } slot && slot < table.Count && table[slot]?.Method is { } target && target.Owner == type.Definition
            ? new MethodRef(target, type.Arguments, method.MethodArguments) : method;
    }

    private sealed class Compiler(ManagedTypes types, HashSet<Variable> cells)
    {
        public readonly List<CodeUnit> Units = [];
        private readonly List<(ulong Block, bool Edge)> reserved = [];
        public int MaxTemps;
        private List<MicroOp> ops = [];
        private int temps;
        private int statement;

        public int Reserve(ulong block, bool edge)
        {
            reserved.Add((block, edge));
            Units.Add(null!);
            return Units.Count - 1;
        }

        private int Temp() { var t = temps++; MaxTemps = Math.Max(MaxTemps, temps); return t; }

        public void CompileBlock(ManagedBlock block, int unit)
        {
            ops = [];
            source = block.Address;
            for (statement = 0; statement < block.Statements.Count; statement++)
            {
                temps = 0;
                Statement(block.Statements[statement]);
            }
            if (block.Statements.Count == 0 || ManagedValues.Edges(block.Statements[^1]).Count == 0 && block.Statements[^1] is not
                (ManagedReturn or ManagedThrow or ManagedRethrow or ManagedEndFault or ManagedHole { Terminal: true }))
                ops.Add(new UnsupportedOp(block.Statements.Count, "块没有终结语句"));
            Units[unit] = new CodeUnit(unit, block.Address, false, ops.ToArray());
        }

        private ulong source;

        private int EdgeUnit(ManagedEdge edge)
        {
            var saved = (ops, temps);
            var unit = Reserve(edge.Target, true);
            ops = [];
            temps = 0;
            if (edge.Copies.Count > 0)
            {
                var values = edge.Copies.Select(c => Value(c.Value)).ToArray();
                ops.Add(new CopyOp(statement, edge.Copies.Select(c => c.Target).ToArray(), values));
            }
            ops.Add(new GotoOp(statement, edge.Target));
            Units[unit] = new CodeUnit(unit, edge.Target, true, ops.ToArray()) { Source = source };
            (ops, temps) = saved;
            return unit;
        }

        private void Statement(ManagedStatement s)
        {
            switch (s)
            {
                case ManagedAssignment a:
                    ops.Add(new AssignOp(statement, a.Target, Value(a.Value)));
                    break;
                case ManagedStore store:
                    {
                        if (Locate(store.Target) is not { } place) { ops.Add(new UnsupportedOp(statement, $"写入目标不是位置：{store.Target}")); break; }
                        ops.Add(new StoreOp(statement, place, Value(store.Value)));
                        break;
                    }
                // 取整、平方根等只是计算，不是事件：原生编译器会把它们移过判断和写入。
                case ManagedCall { Result: { } computed, Invocation: { Arguments: [var operand] } invocation } when MathFunctions.Operation(invocation.Method) is { } operation:
                    ops.Add(new AssignOp(statement, computed, Value(new UnaryValue(operation, operand, computed.Type, computed.Width))));
                    break;
                case ManagedCall call:
                    {
                        var receiver = call.Invocation.Receiver is { } r ? Value(r) : -1;
                        var arguments = call.Invocation.Arguments.Select(Value).ToArray();
                        // 值类型上的受约束调用就是对实现方法的直接调用。
                        var direct = Target(call.Invocation);
                        // 引用类型上的受约束调用在实参求值之后读出引用，再判空、分派。
                        if (call.Invocation is { Constraint: { } reference, Receiver: { } place } && ManagedTypes.IsReferenceType(reference))
                        {
                            var held = new IndirectValue(place, reference, 64);
                            receiver = Value(held);
                            call = call with { Invocation = call.Invocation with { Receiver = held, Constraint = null, Virtual = true } };
                        }
                        ops.Add(new CallOp(statement, direct.Equals(call.Invocation.Method) ? call
                            : call with { Invocation = call.Invocation with { Method = direct, Constraint = null, Virtual = false } }, receiver, arguments));
                        break;
                    }
                case ManagedReturn r:
                    ops.Add(new ReturnOp(statement, r.Value is { } v ? Value(v) : -1));
                    break;
                // 运行时抛出的异常（IL2CPP 的 raise，降成 throw new E()）与运行时检查是同一形式：新的、默认构造的 E。
                case ManagedThrow { Exception: NewObjectValue { Transparent: false, Arguments.Count: 0 } raised }:
                    ops.Add(new CheckOp(statement, Value(new ConstantValue(1, types.Boolean, 1)), raised.Constructor));
                    break;
                case ManagedThrow t:
                    ops.Add(new ThrowOp(statement, Value(t.Exception)));
                    break;
                case ManagedCheck c:
                    ops.Add(new CheckOp(statement, Value(c.Condition), c.Exception));
                    break;
                case ManagedJump j:
                    ops.Add(new JumpOp(statement, EdgeUnit(j.Edge)));
                    break;
                case ManagedBranch b:
                    {
                        var condition = Value(b.Condition);
                        ops.Add(new BranchOp(statement, condition, EdgeUnit(b.Taken), EdgeUnit(b.Fallthrough)));
                        break;
                    }
                case ManagedSwitch w:
                    {
                        var index = Value(w.Index);
                        ops.Add(new SwitchOp(statement, index, w.Cases.Select(EdgeUnit).ToArray()));
                        break;
                    }
                case ManagedHole hole:
                    ops.Add(new UnsupportedOp(statement, $"未恢复的语句：{hole.Reason}"));
                    break;
                default:
                    ops.Add(new UnsupportedOp(statement, $"不支持的语句：{s.GetType().Name}"));
                    break;
            }
        }

        private bool IsStruct(TypeRef type) => types.Kind(type) == TypeKind.Struct;

        /// <summary>值作为位置求值：字段链、静态字段、数组元素、经引用、局部变量。右值的字段不是位置，返回 null。</summary>
        private Place? Locate(ManagedValue value)
        {
            switch (value)
            {
                case FieldValue field:
                    {
                        var receiver = field.Receiver;
                        if (receiver.Type is ByRefRef or PointerRef)
                            return new Place(RootKind.Reference, Value(receiver), -1, null, [field.Field], null, field.Type);
                        if (ManagedTypes.IsReferenceType(receiver.Type) || types.Kind(receiver.Type) == TypeKind.Reference)
                            return new Place(RootKind.Field, Value(receiver), -1, null, [field.Field], null, field.Type);
                        if (receiver is FieldValue or StaticFieldValue or ArrayElementValue or MultiArrayElementValue or IndirectValue or LocalValue
                            && Locate(receiver) is { } inner)
                            return inner with { Path = [.. inner.Path, field.Field], Type = field.Type };
                        return null;
                    }
                case StaticFieldValue field:
                    return new Place(RootKind.Static, -1, -1, null, [field.Field], null, field.Type);
                case ArrayElementValue element:
                    {
                        var array = Value(element.Array);
                        return new Place(RootKind.Element, array, Value(element.Index), null, [], null, element.Type);
                    }
                case MultiArrayElementValue element:
                    {
                        var array = Value(element.Array);
                        return new Place(RootKind.MultiElement, array, -1, element.Indices.Select(Value).ToArray(), [], null, element.Type);
                    }
                case IndirectValue indirect:
                    return new Place(RootKind.Reference, Value(indirect.Address), -1, null, [], null, indirect.Type);
                case LocalValue local:
                    return new Place(RootKind.Cell, -1, -1, null, [], local, local.Type);
                default:
                    return null;
            }
        }

        private int Value(ManagedValue value)
        {
            switch (value)
            {
                case LocalValue local when !cells.Contains(local.Variable):
                    {
                        var t = Temp();
                        ops.Add(new LocalOp(statement, t, local));
                        return t;
                    }
                case LocalValue or FieldValue or StaticFieldValue or ArrayElementValue or MultiArrayElementValue or IndirectValue:
                    {
                        if (Locate(value) is { } place)
                        {
                            var t = Temp();
                            ops.Add(new LoadOp(statement, t, place, value));
                            return t;
                        }
                        // 结构体右值的字段。
                        var field = (FieldValue)value;
                        var source = Value(field.Receiver);
                        var target = Temp();
                        ops.Add(new ProjectOp(statement, target, source, field.Field, value));
                        return target;
                    }
                case AddressValue address:
                    {
                        if (Locate(address.Target) is not { } place) { ops.Add(new UnsupportedOp(statement, $"取址的不是位置：{address.Target}")); return Temp(); }
                        var t = Temp();
                        ops.Add(new AddressOp(statement, t, place, value));
                        return t;
                    }
                case ArrayLengthValue length:
                    {
                        var array = Value(length.Array);
                        var t = Temp();
                        ops.Add(new LoadOp(statement, t, new Place(RootKind.Length, array, -1, null, [], null, length.Type), value));
                        return t;
                    }
                case StringLengthValue length:
                    {
                        var text = Value(length.String);
                        var t = Temp();
                        ops.Add(new LoadOp(statement, t, new Place(RootKind.StringLength, text, -1, null, [], null, length.Type), value));
                        return t;
                    }
                case ArrayBoundValue bound:
                    {
                        var array = Value(bound.Array);
                        var t = Temp();
                        ops.Add(new LoadOp(statement, t, new Place(RootKind.Bound, array, bound.Dimension * 2 + (bound.Lower ? 1 : 0), null, [], null, bound.Type), value));
                        return t;
                    }
                // 装箱一定得到对象时，与空比较的结果已定，装箱的对象没有别的用处，不算一次分配。
                case ComparisonValue { Condition: Cond.Eq or Cond.Ne } comparison
                    when (comparison.Left, comparison.Right) is (BoxValue, ConstantValue { Bits: 0 }) or (ConstantValue { Bits: 0 }, BoxValue)
                        && (comparison.Left as BoxValue ?? (BoxValue)comparison.Right) is var box && ManagedTypes.BoxesToObject(box.Boxed):
                    Value(box.Operand);
                    return Value(new ConstantValue(comparison.Condition == Cond.Ne ? 1UL : 0UL, types.Boolean, 1));
                case StaticCallValue or NewObjectValue or NewArrayValue or NewMultiArrayValue or BoxValue or DelegateValue:
                    {
                        var operands = ManagedValues.Children(value).Select(Value).ToArray();
                        var t = Temp();
                        ops.Add(new ValueEventOp(statement, t, value, operands));
                        return t;
                    }
                case CheckedCastValue or UnboxValue or UnboxAddressValue or ArrayDataValue:
                    {
                        var operand = Value(ManagedValues.Children(value).Single());
                        var t = Temp();
                        ops.Add(new CheckedOp(statement, t, value, operand));
                        return t;
                    }
                case HoleValue hole:
                    ops.Add(new UnsupportedOp(statement, $"未恢复的值：{hole.Reason}"));
                    return Temp();
                case AsyncResultValue:
                    ops.Add(new UnsupportedOp(statement, "async 结果"));
                    return Temp();
                default:
                    {
                        var operands = ManagedValues.Children(value).Select(Value).ToArray();
                        var t = Temp();
                        ops.Add(new PureOp(statement, t, value, operands));
                        return t;
                    }
            }
        }
    }
}

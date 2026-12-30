using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Storage;

/// <summary>调用对一个实参的使用。Size 为 -1 时范围未知；Retained 表示地址在调用之后仍可能被使用。</summary>
public readonly record struct ArgumentUse(int Size, MemoryAccess Access, bool Retained)
{
    public static readonly ArgumentUse Unknown = new(-1, MemoryAccess.ReadWrite, true);
    public static readonly ArgumentUse None = new(0, MemoryAccess.None, false);
}

/// <summary>调用对帧内存的影响，随调用目标的确定而变精确。</summary>
public interface IFrameCallEffects
{
    ArgumentUse Argument(Call call, int index);
    /// <summary>调用可能经已逃逸的地址写入。</summary>
    bool WritesEscaped(Call call);
    /// <summary>调用从栈上读取、又没有列为操作数的实参字节数；未知时为 null。</summary>
    int? StackRead(Call call);
    /// <summary>
    /// 被调方可能经栈指针取走没有列出的实参：输入已经列全的调用不再带着栈指针，运行时函数的实参都已列出。
    /// 栈指针算不出唯一的固定位置时（下标不定，或几处固定偏移的合流），取走的可能是帧上任何一处的写入。帧模型与内存提升都按它判断。
    /// </summary>
    bool TakesStack(Call call) => call.StackPointer is not null && StackRead(call) != 0;
    /// <summary>调用栈实参区相对于 call.StackPointer 的起始字节偏移（普通调用为 0，返回地址在栈上的尾调用跳过返回地址，有影子空间时再跳过它）。</summary>
    int StackReadOffset(Call call) => 0;
}

/// <summary>程序点上某段帧内存的来源。Complete 时每条路径都到达 Stores 中的完整写入。</summary>
public sealed record FrameReach(IReadOnlyList<Store> Stores, bool FromEntry, Stmt? Clobber, bool Exhausted)
{
    public bool Complete => !FromEntry && Clobber is null && !Exhausted && Stores.Count > 0;
}

/// <summary>
/// 方法的固定帧内存模型。地址按流不敏感的指向关系解析（经寄存器、私有栈槽、常量偏移与选择传递），
/// 动态分配的区域不覆盖固定帧。地址的使用分为直接访问、调用的有界访问与逃逸；逃逸的地址可访问其上方直到入口 SP 的整段内存，
/// 除非签名给出长度。各规则通过这里的查询判断“这里存的是什么、谁能看到”，不再各写一份。
/// 调用后再读取实参区的值不属于 clang 的生成形态，因此 SP 记录本身不算访问。
/// </summary>
public sealed class FrameModel
{
    private const int ReachBudget = 8192;
    /// <summary>指向集合中的特殊值：变量可能指向帧内任意偏移，无法逐一枚举。</summary>
    private const long UnknownOffset = long.MinValue;
    /// <summary>下标可能是负数时，访问从帧底算起。它比任何帧都低，再加减位移也还是帧底。</summary>
    private const long Bottom = -(1L << 30);
    /// <summary>不同时段共用一段栈的几个局部分开之后，搬走的各占一段：偏移加上它的倍数，比真正的帧都低，彼此不相接，仍高于帧底。</summary>
    public const long Separated = -(1L << 20);
    /// <summary>最多能分出多少段。</summary>
    public const int MaxRegions = 256;
    /// <summary>偏移在搬走的第几段里；没有搬过的是 0。</summary>
    public static long Region(long offset) => (Separated / 2 + offset) / Separated;
    /// <summary>单个变量可枚举的帧偏移上限；循环携带的指针算术会不断产生新偏移，超过后归为未知。</summary>
    private const int MaxOffsets = 64;
    private bool escapedAll;

    private readonly record struct CallRange(long Offset, int Size, MemoryAccess Access);

    private readonly MachineFunction function;
    private readonly IFrameCallEffects calls;
    private readonly Dictionary<Variable, Expr> definitions = [];
    private readonly Dictionary<Variable, Phi> merges = [];
    private readonly Dictionary<Variable, HashSet<long>> pointsTo = [];
    private readonly Dictionary<long, HashSet<long>> held = [];
    /// <summary>128 位变量两个 64 位分道中的帧地址：成对搬运的闭包与结构体经它复制，地址不能在途中丢失。</summary>
    private readonly Dictionary<(Variable Variable, int Lane), HashSet<long>> lanes = [];
    /// <summary>有帧地址可能流入、但也可能是别的值的变量。指向集合只记流入的帧地址，只有一个偏移不说明一定指向它。</summary>
    private readonly HashSet<Variable> mixed = [];
    private readonly HashSet<(Variable Variable, int Lane)> mixedLanes = [];
    /// <summary>定义里从帧槽读出的 64 位分道，与每条路径上最后写入它的语句。没有列出的读取，内容不确定。</summary>
    private readonly Dictionary<(Stmt Site, Load Load, int Lane), (Store Store, long Start)[]> contents = [];
    /// <summary>把帧地址存进各槽的写入，以及地址在写入值中的 64 位分道。路径复制出的写入与原来的内容相同而位置不同，按身份区分。</summary>
    private readonly Dictionary<long, HashSet<(Store Store, int Lane)>> writers = [];
    private readonly Dictionary<long, SlotFlow> flows = [];
    private readonly Dictionary<Stmt, (Block Block, int Index)> positions = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Call, ((long Start, long End)? Range, bool Known)> stackArguments = new(ReferenceEqualityComparer.Instance);
    /// <summary>以帧地址为基址、加变量下标得到的地址最低指到哪里：只在作为读写地址时不算逃逸。</summary>
    private readonly Dictionary<Variable, HashSet<long>> indexed = [];
    private readonly IndexSign signs;
    /// <summary>下标是帧上计数的地址（见 <see cref="IsCounter"/>）：计数不会是负数，最低指到计数为 0 的地方。</summary>
    private readonly Dictionary<Expr, long> countedFrom = [];
    /// <summary>本函数从固定槽取回的内容，不含调用的操作数里列出的栈实参。</summary>
    private readonly List<(int Block, int Index, long Start, long End)> reloads = [];
    /// <summary>可能落在固定槽里的写入。</summary>
    private readonly List<(int Block, int Index, long Start, long End)> slotWrites = [];
    private readonly Dictionary<(long Offset, int Bytes), Reclaims> reclaims = [];
    private readonly Dictionary<CallSite, (int Block, int Index)> callPositions = [];
    /// <summary>各块中不是运行时操作的调用的位置。</summary>
    private readonly Dictionary<int, int[]> plainCalls = [];
    private readonly Dictionary<(long First, long Counter), bool> counters = [];
    /// <summary>由各计数槽给出位置的写入，在计数为 0 时写到哪里。</summary>
    private readonly Dictionary<long, long[]> pushes = [];
    /// <summary>不按 64 位分道取出内容的读取（窄读、带下标的读取）：读到的槽里若有地址，之后不再追踪。End 为空表示上界未知。</summary>
    private readonly List<(long Start, long? End, Stmt Site)> opaqueReads = [];
    /// <summary>按调用身份记录：转发改写实参后仍是同一次调用，访问范围不变。</summary>
    private readonly Dictionary<CallSite, List<CallRange>> ranges = [];
    /// <summary>逃逸的帧地址与发生逃逸的语句：从那里开始，其他代码随时可以访问它。</summary>
    private readonly List<(long Offset, int? Size, Stmt Site)> escaped = [];
    private BlockGraph? graph;
    private readonly List<(int Block, int Index, long Start, long End)> overwriting;
    /// <summary>正在收集用途的语句。</summary>
    private Stmt? site;

    public FrameModel(MachineFunction function, IFrameCallEffects calls)
    {
        this.function = function;
        this.calls = calls;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                positions[block.Statements[i]] = (block, i);
                if (block.Statements[i] is Call call) callPositions[call.Site] = (Graph.IndexOf(block), i);
                if (block.Statements[i] is Define define) definitions[define.Target] = define.Value;
                else if (block.Statements[i] is Phi phi) merges[phi.Target] = phi;
            }
        foreach (var block in function.Blocks) plainCalls[Graph.IndexOf(block)] = [.. Enumerable.Range(0, block.Statements.Count).Where(i => block.Statements[i] is Call { Op: null })];
        // 转发会改写和删去语句，之后的查询仍按建模时的位置。
        overwriting = [.. Overwriting()];
        signs = new(definitions, merges);
        SolvePointers();
        SolveIndexed();
        SolveMixed();
        // 认出一个计数，别的下标地址就可能不再够得着另一个计数。
        while (SolveCounted()) SolveIndexed();
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements)) Collect(site = statement);
        SolveEscapes();
        while (ResolveLoads()) SolveMixed();
    }

    /// <summary>地址可能指向的帧偏移；不指向固定帧时为空。</summary>
    public IReadOnlyCollection<long> Targets(Expr address) => Targets(address, null);

    /// <summary>经帧槽取出的地址，给出读取所在的语句时只算能到达它的写入。</summary>
    private IReadOnlyCollection<long> Targets(Expr address, Stmt? site) => Points(address, site).Where(o => o != UnknownOffset).Distinct().ToArray();

    /// <summary>地址可能指向帧内任意偏移（指向集合溢出或经未知地址读取）。</summary>
    private bool Unknown(Expr address) => Points(address).Any(o => o == UnknownOffset) || IndexedRoots(address).Any(o => o == UnknownOffset);

    /// <summary>地址在每条路径上都指向的同一个帧偏移；可能指向别处时为 null。</summary>
    public long? Slot(Expr address) => MayPointOutside(address) ? null : OnlyTarget(address);

    /// <summary>地址如果指向固定帧，只会是这个偏移。它也可能指向别处，只能用来划定可能的访问范围。</summary>
    private long? OnlyTarget(Expr address) => !Unknown(address) && !IndexedRoots(address).Any() && Targets(address) is { Count: 1 } targets ? targets.First() : null;

    public bool Escaped(long offset, int bytes) => escapedAll || escaped.Any(e => Overlaps(e.Offset, e.Size, offset, bytes));

    /// <summary>执行到这条语句时可能已经逃逸：有逃逸的地方能先到达它，或者就是它自己。</summary>
    private bool EscapedBy(Stmt statement, long offset, int bytes) =>
        escapedAll || escaped.Any(e => Overlaps(e.Offset, e.Size, offset, bytes) && (ReferenceEquals(e.Site, statement) || Follows(e.Site, statement)));

    /// <summary>
    /// 区间不再被读取，地址未逃逸，调用也不经指针或栈实参观察它。目标未定的调用取走哪些栈实参见 <see cref="Takes"/>。
    /// </summary>
    public bool Unobserved(long offset, int bytes) => Unobserved(offset, bytes, spillConfirmed: true);

    internal bool Unobserved(long offset, int bytes, bool spillConfirmed) =>
        Unobserved(offset, bytes, spillConfirmed, function.Blocks.SelectMany(b => b.Statements).OfType<Call>()) && !ReadsDirectly(offset, bytes);

    /// <summary>地址未逃逸，各调用也不经指针或栈实参区观察这段内存；直接读取另外判断。</summary>
    private bool Unobserved(long offset, int bytes, bool spillConfirmed, IEnumerable<Call> observers, Store? writer = null)
    {
        if (Escaped(offset, bytes)) return false;
        foreach (var call in observers)
        {
            if (ranges.TryGetValue(call.Site, out var used) && used.Any(r => Overlaps(r.Offset, r.Size < 0 ? null : r.Size, offset, bytes))) return false;
            if (spillConfirmed ? Takes(call, offset, bytes, writer) : ReadsOnStack(call, offset, bytes)) return false;
        }
        return true;
    }

    /// <summary>函数当前的全部直接读取与调用。逐条判断写入有没有读者时只收集一次；写入被删去时，它的值里的读取随之去掉。</summary>
    internal sealed class Readers(FrameModel model)
    {
        private readonly List<(Stmt Site, Load Load)> loads = model.function.Blocks.SelectMany(b => b.Statements)
            .SelectMany(s => ExprMap.Operands(s).SelectMany(ExprMap.Walk).OfType<Load>().Select(l => (s, l))).ToList();
        private readonly Call[] calls = model.function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();

        public void Remove(Stmt site) => loads.RemoveAll(l => ReferenceEquals(l.Site, site));
        /// <summary>writer 写进这段的内容没有别的读者；spillConfirmed 表示它在别处已经取回过。</summary>
        public bool Unobserved(Store writer, long offset, int bytes, bool spillConfirmed) =>
            model.Unobserved(offset, bytes, spillConfirmed, calls, writer) && !loads.Any(l => model.Reads(l.Load, offset, bytes));
    }

    internal bool ReadsDirectly(long offset, int bytes) =>
        function.Blocks.SelectMany(b => b.Statements).Any(s => ReadsDirectly(s, offset, bytes));

    private bool ReadsDirectly(Stmt statement, long offset, int bytes)
    {
        foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>())
            if (Reads(load, offset, bytes)) return true;
        return false;
    }

    private bool Reads(Load load, long offset, int bytes) =>
        Unknown(load.Address) || Points(load.Address).Any(at => at < offset + bytes && offset < at + load.Width / 8)
        || IndexedRoots(load.Address).Any(root => IndexedOverlaps(root, ReadEnd(load, root), offset, bytes));

    /// <summary>
    /// 从指定写入之后检查旧值的所有观察路径。调用正常返回时才可用完整写出截断路径。逐字节看还剩下哪些没有被盖住：
    /// 同一个槽后来装别的类型时，新的写入往往只盖住一部分，之后读的也只是那一部分。
    /// </summary>
    internal bool UnobservedAfter(Block block, int index, long offset, int bytes)
    {
        var written = block.Statements[index];
        if (bytes > 64 || escapedAll || escaped.Any(e => Overlaps(e.Offset, e.Size, offset, bytes) && Follows(e.Site, written))) return false;
        var exposing = escaped.Where(e => Overlaps(e.Offset, e.Size, offset, bytes)).Select(e => e.Site).ToHashSet<Stmt>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<(Block Block, int Start, ulong Left)>();
        var visited = new Dictionary<Block, ulong>();
        var steps = 0;
        pending.Push((block, index + 1, ulong.MaxValue >> (64 - bytes)));
        void Enter(Block next, ulong left)
        {
            var known = visited.GetValueOrDefault(next);
            if ((left & ~known) == 0) return;
            visited[next] = known | left;
            pending.Push((next, 0, left & ~known));
        }
        ulong Covered(long start, long end)
        {
            var (from, to) = (Math.Max(start, offset) - offset, Math.Min(end, offset + bytes) - offset);
            return from < to ? ulong.MaxValue >> (int)(64 - (to - from)) << (int)from : 0;
        }
        // 还剩下的字节，连着的合成一段。
        List<(long At, int Size)> Runs(ulong left)
        {
            var runs = new List<(long, int)>();
            for (var at = 0; at < bytes; at++)
            {
                var from = at;
                while (at < bytes && (left >> at & 1) != 0) at++;
                if (at > from) runs.Add((offset + from, at - from));
            }
            return runs;
        }
        while (pending.TryPop(out var current))
        {
            var (left, runs) = (current.Left, Runs(current.Left));
            void Cover(long start, long end)
            {
                if ((left & Covered(start, end)) == 0) return;
                left &= ~Covered(start, end);
                runs = Runs(left);
            }
            for (var i = current.Start; i < current.Block.Statements.Count && left != 0; i++)
            {
                var statement = current.Block.Statements[i];
                if (++steps > ReachBudget || statement is OrderedAccess or Opaque || exposing.Contains(statement) || runs.Any(r => ReadsDirectly(statement, r.At, r.Size))) return false;
                if (statement is Store { Target: FrameAddress target } store) Cover(target.Offset, target.Offset + store.Value.Width / 8);
                if (statement is not Call call) continue;
                if (current.Block.Handler is { } handler) Enter(handler, left);
                if (runs.Any(run => ReadsOnStack(call, run.At, run.Size)
                    || ranges.TryGetValue(call.Site, out var used) && used.Any(r => (r.Access & MemoryAccess.Read) != 0
                        && Overlaps(r.Offset, r.Size < 0 ? null : r.Size, run.At, run.Size)))) return false;
                foreach (var (start, end) in Overwritten(call)) Cover(start, end);
            }
            if (left != 0)
                foreach (var next in current.Block.Successors) Enter(next, left);
        }
        return true;
    }

    /// <summary>区间 [offset, offset+bytes) 在指定块集合之外不被逃逸、调用或外部路径读取所观察。</summary>
    public bool UnobservedOutside(IReadOnlyCollection<Block> insideBlocks, long offset, int bytes)
    {
        if (Escaped(offset, bytes)) return false;
        var inside = insideBlocks as IReadOnlySet<Block> ?? insideBlocks.ToHashSet();
        var insideStores = inside.SelectMany(b => b.Statements).OfType<Store>().ToHashSet(ReferenceEqualityComparer.Instance);
        foreach (var block in function.Blocks)
        {
            if (inside.Contains(block)) continue;
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                if (statement is Call call)
                {
                    if (ranges.TryGetValue(call.Site, out var used) && used.Any(r => Overlaps(r.Offset, r.Size < 0 ? null : r.Size, offset, bytes)))
                        return false;
                    if (Takes(call, offset, bytes)) return false;
                }
                foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>())
                {
                    if (Unknown(load.Address) || IndexedRoots(load.Address).Any(root => IndexedOverlaps(root, ReadEnd(load, root), offset, bytes))) return false;
                    if (!Points(load.Address).Any(at => at < offset + bytes && offset < at + load.Width / 8)) continue;
                    var reach = Reach(block, i, offset, bytes);
                    if (!reach.Complete || reach.Stores.Any(insideStores.Contains)) return false;
                }
            }
        }
        return true;
    }

    /// <summary>第 index 条语句之前，[offset, offset+bytes) 的来源。throughCalls：已知调用不改写它，只看写入。</summary>
    public FrameReach Reach(Block block, int index, long offset, int bytes, bool throughCalls = false)
    {
        var stores = new List<Store>();
        var fromEntry = false;
        var steps = 0;
        var visited = new HashSet<Block>();
        var pending = new Stack<(Block Block, int End)>();
        pending.Push((block, index));
        while (pending.TryPop(out var current))
        {
            var stopped = false;
            for (var i = current.End - 1; i >= 0 && !stopped; i--)
            {
                if (++steps > ReachBudget) return new(stores, fromEntry, null, true);
                var statement = current.Block.Statements[i];
                if ((!throughCalls || statement is not Call) && Kill(statement, offset, bytes, out var store))
                {
                    if (store is null) return new(stores, fromEntry, statement, false);
                    // 按身份比较：路径拆开之后，两条路径上可以各有一条内容相同的写入。
                    if (!stores.Any(s => ReferenceEquals(s, store))) stores.Add(store);
                    stopped = true;
                }
            }
            if (stopped) continue;
            if (current.Block == function.EntryBlock) fromEntry = true;
            foreach (var predecessor in current.Block.Predecessors)
                if (visited.Add(predecessor)) pending.Push((predecessor, predecessor.Statements.Count));
        }
        return new(stores, fromEntry, null, false);
    }

    /// <summary>
    /// 第 index 条语句之前，[offset, offset+bytes) 在每条路径上都被写入覆盖，可以由多条写入拼成（如 stp 成对写入）。
    /// 从区间起点逐段推进：每段取到达它的各条写入中最早的终点，保证每条路径都覆盖这一段。
    /// </summary>
    public bool Written(Block block, int index, long offset, int bytes)
    {
        for (var at = offset; at < offset + bytes;)
        {
            var reach = Reach(block, index, at, 1);
            if (!reach.Complete) return false;
            var end = offset + bytes;
            foreach (var store in reach.Stores)
                if (Slot(store.Target) is { } start) end = Math.Min(end, start + store.Value.Width / 8);
                else return false;
            if (end <= at) return false;
            at = end;
        }
        return true;
    }

    /// <summary>语句可能改写这段帧内存。</summary>
    public bool Writes(Stmt statement, long offset, int bytes) => Kill(statement, offset, bytes, out _);

    private bool Kill(Stmt statement, long offset, int bytes, out Store? definite)
    {
        definite = null;
        switch (statement)
        {
            case Store store:
                {
                    if (Unknown(store.Target)) return true;
                    var width = store.Value.Width / 8;
                    if (Slot(store.Target) is { } slot && slot <= offset && slot + width >= offset + bytes)
                    {
                        definite = store;
                        return true;
                    }
                    return Targets(store.Target).Any(t => Overlaps(t, width, offset, bytes))
                        || IndexedRoots(store.Target).Any(root => IndexedOverlaps(root, IndexEnd(store.Target, root), offset, bytes))
                        || MayPointOutside(store.Target) && EscapedBy(statement, offset, bytes);
                }
            case Call call:
                if (ranges.TryGetValue(call.Site, out var used)
                    && used.Any(r => (r.Access & MemoryAccess.Write) != 0 && Overlaps(r.Offset, r.Size < 0 ? null : r.Size, offset, bytes))) return true;
                return calls.WritesEscaped(call) && EscapedBy(statement, offset, bytes);
            case OrderedAccess or Fence or Opaque:
                return true;
            default:
                return false;
        }
    }

    private static bool Overlaps(long start, int? size, long offset, int bytes) =>
        start < offset + bytes && (size is { } known ? offset < start + known : offset < Ceiling(start));

    /// <summary>
    /// 帧地址加变量下标的访问，root 是它最低指到的地方。编译器会把下标的偏置并进基址，基址不一定是对象的起点，因此不能按基址所在的一侧限定上界；
    /// 只有下标取自数组之后的计数槽时，数组止于该槽（end）。
    /// </summary>
    private static bool IndexedOverlaps(long root, long? end, long offset, int bytes) =>
        root < offset + bytes && (end is not { } known || offset < known);

    /// <summary>
    /// 大小未知的访问从 start 起最远能到的位置。入口 SP 以下是本函数自己的帧，以上是返回地址、实参回存区与调用方的内存：
    /// 本函数的局部对象和传出的栈实参都不跨过入口 SP。只用于作为完整地址传出或存入内存的帧地址。
    /// </summary>
    private static long Ceiling(long start) => start > Bottom / 2 && Region(start) is > 0 and var moved ? moved * Separated - Separated / 2 : start < 0 ? 0 : long.MaxValue;

    // ---- 指向关系 ----

    private void SolvePointers()
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var statement in statements)
                switch (statement)
                {
                    case Define { Target.Width: 64 } define:
                        changed |= Add(pointsTo, define.Target, Points(define.Value, define).ToArray());
                        break;
                    case Phi { Target.Width: 64 } phi:
                        foreach (var source in phi.Sources)
                            if (pointsTo.TryGetValue(source, out var incoming)) changed |= Add(pointsTo, phi.Target, incoming.ToArray());
                        break;
                    case Store { Value.Width: 64 } store:
                        changed |= Hold(store, 0, Points(store.Value).ToArray());
                        break;
                    case Define { Target.Width: 128 } wide:
                        for (var lane = 0; lane < 16; lane += 8) changed |= Add(lanes, (wide.Target, lane), Lane(wide.Value, lane, wide).ToArray());
                        break;
                    case Phi { Target.Width: 128 } wide:
                        foreach (var source in wide.Sources)
                            for (var lane = 0; lane < 16; lane += 8)
                                if (lanes.TryGetValue((source, lane), out var incoming)) changed |= Add(lanes, (wide.Target, lane), incoming.ToArray());
                        break;
                    case Store { Value.Width: 128 } wide:
                        for (var lane = 0; lane < 16; lane += 8) changed |= Hold(wide, lane, Lane(wide.Value, lane).ToArray());
                        break;
                }
        }
    }

    /// <summary>指向关系求完之后，沿定义与合流传递带下标的帧地址。</summary>
    private void SolveIndexed()
    {
        indexed.Clear();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (target, value) in definitions)
                if (target.Width == 64) changed |= Add(indexed, target, IndexedRoots(value).ToArray());
            foreach (var (target, phi) in merges)
                if (target.Width == 64)
                    foreach (var source in phi.Sources)
                        if (indexed.TryGetValue(source, out var roots)) changed |= Add(indexed, target, roots.ToArray());
        }
    }

    /// <summary>
    /// 说不清正负的下标先都从帧底算起，在此之上认出帧上的计数，以它为下标的地址就从计数为 0 的地方算起。有新认出的就返回真。
    /// </summary>
    private bool SolveCounted()
    {
        var addresses = function.Blocks.SelectMany(b => b.Statements).SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk)
            .Where(e => e is Binary { Op: BinOp.Add, Left: not Const, Right: not Const, Width: 64 } && !countedFrom.ContainsKey(e) && IndexedRoots(e).Contains(Bottom)).Distinct().ToArray();
        if (addresses.Length == 0) return false;
        counters.Clear();
        pushes.Clear();
        var known = countedFrom.Count;
        var proven = function.Blocks.SelectMany(b => b.Statements).SelectMany(s => ExprMap.Operands(s).SelectMany(ExprMap.Walk).OfType<Load>().Select(l => l.Address).Concat(s is Store store ? [store.Target] : []))
            .Select(Stack).OfType<(long, long Counter)>().Select(s => s.Counter).ToHashSet();
        foreach (var address in addresses)
            if (Counted(address) is var (start, counter) && proven.Contains(counter)) countedFrom[address] = start;
        return countedFrom.Count > known;
    }

    /// <summary>指向关系求完之后，沿定义与合流找出可能不是帧地址的变量。没有帧地址流入的变量不必记。</summary>
    private void SolveMixed()
    {
        mixed.Clear();
        mixedLanes.Clear();
        var statements = function.Blocks.SelectMany(b => b.Statements).Where(s => s is Define or Phi).ToArray();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var statement in statements)
                switch (statement)
                {
                    case Define { Target.Width: 64 } define when pointsTo.ContainsKey(define.Target):
                        changed |= MayPointOutside(define.Value, define) && mixed.Add(define.Target);
                        break;
                    case Phi { Target.Width: 64 } phi when pointsTo.ContainsKey(phi.Target):
                        changed |= phi.Sources.Any(Mixed) && mixed.Add(phi.Target);
                        break;
                    case Define { Target.Width: 128 } wide:
                        for (var lane = 0; lane < 16; lane += 8)
                            changed |= lanes.ContainsKey((wide.Target, lane)) && LaneMayPointOutside(wide.Value, lane, wide) && mixedLanes.Add((wide.Target, lane));
                        break;
                    case Phi { Target.Width: 128 } wide:
                        for (var lane = 0; lane < 16; lane += 8)
                            changed |= lanes.ContainsKey((wide.Target, lane)) && wide.Sources.Any(s => Mixed(s, lane)) && mixedLanes.Add((wide.Target, lane));
                        break;
                }
        }
    }

    /// <summary>
    /// 从帧槽读出的指针先都按可能是别的值处理，在此之上求出的访问范围与逃逸只多不少；再用它们查这些读取的来源。
    /// 查明的来源又能确定更多的地址，有新查明的就返回真。
    /// </summary>
    private bool ResolveLoads()
    {
        var known = contents.Count;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Define define && (mixed.Contains(define.Target) || mixedLanes.Contains((define.Target, 0)) || mixedLanes.Contains((define.Target, 8))))
                    foreach (var load in ExprMap.Walk(define.Value).OfType<Load>().Where(l => l.Width is 64 or 128))
                        for (var lane = 0; lane < load.Width / 8; lane += 8)
                            if (!contents.ContainsKey((define, load, lane)) && Slot(load.Address) is { } slot
                                && Reach(block, i, slot + lane, 8) is { Complete: true } reach)
                                contents[(define, load, lane)] = [.. reach.Stores.Select(s => (s, slot + lane - Slot(s.Target)!.Value))];
        return contents.Count > known;
    }

    private bool Mixed(Variable variable) => !pointsTo.ContainsKey(variable) || mixed.Contains(variable);

    private bool Mixed(Variable variable, int lane) => !lanes.ContainsKey((variable, lane)) || mixedLanes.Contains((variable, lane));

    /// <summary>值可能不是固定偏移的帧地址。site 是求值所在的语句；没有给出时，从内存读出的值都算。</summary>
    private bool MayPointOutside(Expr expression, Stmt? site = null) => expression switch
    {
        FrameAddress => false,
        Use { Width: 64, Variable.Width: 128 } low => Mixed(low.Variable, 0),
        Use { Width: 64 } use => Mixed(use.Variable),
        Binary { Op: BinOp.Add, Right: Const } add => MayPointOutside(add.Left, site),
        Binary { Op: BinOp.Add, Left: Const } add => MayPointOutside(add.Right, site),
        Binary { Op: BinOp.Sub, Right: Const } sub => MayPointOutside(sub.Left, site),
        Select select => MayPointOutside(select.True, site) || MayPointOutside(select.False, site),
        Load { Width: 64 } load => LoadMayPointOutside(load, 0, site),
        Extract { Width: 64, Operand.Width: 128 } extract when extract.Low % 64 == 0 => LaneMayPointOutside(extract.Operand, extract.Low / 8, site),
        Ir.Convert { Kind: ConvKind.Truncate, Width: 64, Operand.Width: 128 } low => LaneMayPointOutside(low.Operand, 0, site),
        Ir.Convert { Kind: ConvKind.Bitcast, Width: 64, Operand.Width: 64 } same => MayPointOutside(same.Operand, site),
        _ => true,
    };

    private bool LaneMayPointOutside(Expr expression, int lane, Stmt? site) => expression switch
    {
        Use { Width: 128 } use => Mixed(use.Variable, lane),
        Load { Width: 128 } load => LoadMayPointOutside(load, lane, site),
        Select { Width: 128 } select => LaneMayPointOutside(select.True, lane, site) || LaneMayPointOutside(select.False, lane, site),
        Insert { Base.Width: 128, Value.Width: 64 } insert when insert.Low % 64 == 0 =>
            insert.Low / 8 == lane ? MayPointOutside(insert.Value, site) : LaneMayPointOutside(insert.Base, lane, site),
        Ir.Convert { Width: 128, Operand.Width: 64 } widened => lane != 0 || MayPointOutside(widened.Operand, site),
        _ => true,
    };

    /// <summary>写入的值里又有读取时不再往下追：那次读取与写入在同一条语句，来源没有列出。</summary>
    private bool LoadMayPointOutside(Load load, int lane, Stmt? site) =>
        site is null || !contents.TryGetValue((site, load, lane), out var stores) || stores.Any(s => s switch
        {
            { Store.Value: { Width: 64 } value, Start: 0 } => MayPointOutside(value),
            { Store.Value: { Width: 128 } value, Start: 0 or 8 } => LaneMayPointOutside(value, (int)s.Start, null),
            _ => true,
        });

    private bool Hold(Store store, int lane, long[] values)
    {
        if (values.Length == 0) return false;
        var changed = false;
        foreach (var target in Points(store.Target).ToArray())
        {
            var slot = target == UnknownOffset ? target : target + lane;
            changed |= Add(held, slot, values);
            if (!writers.TryGetValue(slot, out var stores)) writers[slot] = stores = new(WriterIdentity.Instance);
            changed |= stores.Add((store, lane));
        }
        return changed;
    }

    /// <summary>
    /// 从槽中读出的帧地址。site 给出读取所在的语句时只算能到达它的写入：同一段栈先作结果缓冲区、之后才存放地址时，较早的读取取不到地址。
    /// </summary>
    private IEnumerable<long> Held(long slot, Stmt? site)
    {
        if (!held.TryGetValue(slot, out var all)) return [];
        if (site is null || !writers.ContainsKey(slot)) return all;
        return Flow(slot).Reaching(site).SelectMany(Stored).ToArray();
    }

    /// <summary>写入存进槽里的帧地址。</summary>
    private IEnumerable<long> Stored((Store Store, int Lane) writer) =>
        writer.Store.Value.Width == 128 ? Lane(writer.Store.Value, writer.Lane) : Points(writer.Store.Value);

    private sealed class WriterIdentity : IEqualityComparer<(Store Store, int Lane)>
    {
        public static readonly WriterIdentity Instance = new();
        public bool Equals((Store Store, int Lane) x, (Store Store, int Lane) y) => ReferenceEquals(x.Store, y.Store) && x.Lane == y.Lane;
        public int GetHashCode((Store Store, int Lane) writer) => HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(writer.Store), writer.Lane);
    }

    private BlockGraph Graph => graph ??= new(function);

    /// <summary>槽的到达集；求指向关系的途中又发现新的写入时重新求。</summary>
    private SlotFlow Flow(long slot)
    {
        var stores = writers[slot];
        if (flows.TryGetValue(slot, out var known) && known.Count == stores.Count) return known;
        return flows[slot] = new(this, [.. stores], Whole(slot, 8));
    }

    /// <summary>
    /// 把帧地址存进同一个槽的各条写入分别能到达哪里。沿控制流向前传播一次，得到每块入口处的到达集；读取点再看它所在块里先于它的写入。
    /// 异常可能在块中任何一条语句处离开，其后的写入不一定执行过，因此沿异常边离开时，块内的写入都可能到达，也都不截断先前的写入。
    /// </summary>
    private sealed class SlotFlow
    {
        private readonly FrameModel model;
        private readonly (Store Store, int Lane)[] stores;
        /// <summary>各块中与这个槽有关的语句，按次序；Writer 为空表示只改写而不存入地址。</summary>
        private readonly Dictionary<int, List<(int Index, int? Writer, bool Overwrites)>> events = [];
        private readonly Dictionary<int, ulong[]> entry = [];

        public SlotFlow(FrameModel model, (Store Store, int Lane)[] stores, IEnumerable<(int Block, int Index)> overwriting)
        {
            this.model = model;
            this.stores = stores;
            var killed = overwriting.ToHashSet();
            for (var i = 0; i < stores.Length; i++)
            {
                var (block, index) = model.positions[stores[i].Store];
                var at = (model.Graph.IndexOf(block), index);
                Events(at.Item1).Add((index, i, killed.Contains(at)));
            }
            foreach (var (block, index) in killed) Events(block).Add((index, null, true));
            // 同一条语句先截断先前的写入，再存入自己的地址。
            foreach (var list in events.Values) list.Sort((a, b) => a.Index != b.Index ? a.Index.CompareTo(b.Index) : (a.Writer is null ? -1 : a.Writer.Value).CompareTo(b.Writer is null ? -1 : b.Writer.Value));
            var work = new Queue<int>(events.Keys);
            while (work.TryDequeue(out var block))
            {
                var after = After(block, int.MaxValue);
                ulong[]? interrupted = null;
                foreach (var (next, exceptional) in model.Graph.Successors(block))
                    if (Merge(next, exceptional ? interrupted ??= Interrupted(block) : after)) work.Enqueue(next);
            }

            List<(int Index, int? Writer, bool Overwrites)> Events(int block) => events.TryGetValue(block, out var list) ? list : events[block] = [];
        }

        public int Count => stores.Length;

        /// <summary>执行到 site 之前，地址仍可能留在槽里的写入。</summary>
        public IEnumerable<(Store Store, int Lane)> Reaching(Stmt site)
        {
            var (block, index) = model.positions[site];
            return Reaching(model.Graph.IndexOf(block), index);
        }

        public IEnumerable<(Store Store, int Lane)> Reaching(int block, int index)
        {
            var reaching = After(block, index);
            for (var i = 0; i < stores.Length; i++)
                if ((reaching[i >> 6] >> i & 1) != 0) yield return stores[i];
        }

        private ulong[] Before(int block) => entry.TryGetValue(block, out var known) ? [.. known] : new ulong[(stores.Length + 63) / 64];

        private ulong[] After(int block, int end)
        {
            var set = Before(block);
            if (!events.TryGetValue(block, out var list)) return set;
            var index = -1;
            foreach (var step in list)
            {
                if (step.Index >= end) break;
                // 一条语句可以有两个分道存进同一个槽，只在第一次遇到时截断。
                if (step.Overwrites && step.Index != index) Array.Clear(set);
                index = step.Index;
                if (step.Writer is { } writer) set[writer >> 6] |= 1UL << writer;
            }
            return set;
        }

        private ulong[] Interrupted(int block)
        {
            var set = Before(block);
            foreach (var step in events.GetValueOrDefault(block) ?? [])
                if (step.Writer is { } writer) set[writer >> 6] |= 1UL << writer;
            return set;
        }

        private bool Merge(int block, ulong[] incoming)
        {
            if (!entry.TryGetValue(block, out var set)) entry[block] = set = new ulong[incoming.Length];
            var changed = false;
            for (var i = 0; i < set.Length; i++)
            {
                changed |= (incoming[i] & ~set[i]) != 0;
                set[i] |= incoming[i];
            }
            return changed;
        }
    }

    /// <summary>
    /// 本函数取回一段槽的地方。实参区归被调方所有，调用返回之后里面的内容不再可靠：调用之后不经改写又读到它，它就不是这次调用的实参；
    /// 到达调用的写入在每条路径上都已经取回过，也是写给本函数自己的（内联进来的方法体从传出区取它的实参）；
    /// 写入与调用之间隔着别的调用时同样不是实参，传出区里的实参都在紧靠调用的地方写，中间的调用会占用这个区。都不成立时可能是实参。
    /// 同一个槽在别处取回过不算依据：传出区由许多次调用先后共用。
    /// </summary>
    private sealed class Reclaims
    {
        private enum Step { Read, Write, Result }

        private readonly FrameModel model;
        private readonly BlockGraph graph;
        /// <summary>各块中与这段槽有关的语句，按次序。Bytes 是取回的或确定改写的那些字节。</summary>
        private readonly Dictionary<int, List<(int Index, Step Kind, ulong Bytes)>> events = [];
        /// <summary>块入口处，可能还留着没有取回过的写入。</summary>
        private readonly bool[] pending;
        /// <summary>块入口处的内容里，之后不经改写还会被取回的字节。</summary>
        private readonly ulong[] live;
        private readonly ulong whole;

        public Reclaims(FrameModel model, long offset, int bytes)
        {
            (this.model, graph) = (model, model.Graph);
            var count = model.function.Blocks.Count;
            (pending, live) = (new bool[count], new ulong[count]);
            whole = Bytes(offset, offset + bytes);
            ulong Bytes(long start, long end)
            {
                (start, end) = (Math.Max(start, offset), Math.Min(end, offset + bytes));
                return start < end ? ulong.MaxValue >> (int)(64 - (end - start)) << (int)(start - offset) : 0;
            }
            void Add(int block, int index, Step kind, ulong mask) => (events.TryGetValue(block, out var list) ? list : events[block] = []).Add((index, kind, mask));
            var stores = new HashSet<(int, int)>();
            foreach (var (block, index, start, end) in model.reloads)
                if (Bytes(start, end) is not 0 and var read) Add(block, index, Step.Read, read);
            foreach (var (block, index, start, end) in model.slotWrites)
                if (Bytes(start, end) != 0 && stores.Add((block, index))) Add(block, index, Step.Write, 0);
            foreach (var (block, index, start, end) in model.overwriting)
                if (Bytes(start, end) is not 0 and var written) Add(block, index, stores.Contains((block, index)) ? Step.Write : Step.Result, written);
            // 同一条语句先读后写。
            foreach (var list in events.Values) list.Sort((a, b) => a.Index != b.Index ? a.Index.CompareTo(b.Index) : a.Kind.CompareTo(b.Kind));

            var work = new Queue<int>(events.Keys);
            while (work.TryDequeue(out var block))
            {
                var after = Pending(block, int.MaxValue);
                // 异常可能在块中任何一处离开，取回不一定执行过。
                var interrupted = pending[block] || Steps(block).Any(e => e.Kind == Step.Write);
                foreach (var (next, exceptional) in graph.Successors(block))
                    if (!pending[next] && (exceptional ? interrupted : after))
                    {
                        pending[next] = true;
                        work.Enqueue(next);
                    }
            }
            for (var changed = true; changed;)
            {
                changed = false;
                for (var block = count - 1; block >= 0; block--)
                    if (Live(block, -1) is var entering && entering != live[block]) (live[block], changed) = (entering, true);
            }
        }

        /// <summary>调用可能抛出，处理块里的取回也算。</summary>
        public bool Takes(int block, int index) => Pending(block, index) && Live(block, index) == 0 && !graph.Successors(block).Any(s => s.Exceptional && live[s.Block] != 0);

        private List<(int Index, Step Kind, ulong Bytes)> Steps(int block) => events.GetValueOrDefault(block) ?? [];

        /// <summary>第 end 条语句之前留着没有取回过的写入，而且写入之后没有别的调用。</summary>
        private bool Pending(int block, int end)
        {
            var (left, written) = (pending[block], -1);
            foreach (var step in Steps(block).TakeWhile(e => e.Index < end))
                if (step.Kind == Step.Write) (left, written) = (true, step.Index);
                else if (step.Kind == Step.Read || step.Bytes == whole) left = false;
            return left && !model.plainCalls[block].Any(i => i > written && i < end);
        }

        /// <summary>第 from 条语句之后，不经改写会被取回的字节。</summary>
        private ulong Live(int block, int from) =>
            Steps(block).AsEnumerable().Reverse().TakeWhile(e => e.Index > from).Aggregate(graph.Successors(block).Aggregate(0UL, (left, s) => left | live[s.Block]),
                (left, e) => e.Kind == Step.Read ? left | e.Bytes : left & ~e.Bytes);
    }

    /// <summary>块的编号、后继与可达关系。同一个强连通分量里的块互相可达，可达集按分量共享。</summary>
    private sealed class BlockGraph
    {
        private readonly Dictionary<Block, int> indices = [];
        private readonly (int Block, bool Exceptional)[][] successors;
        private int[]? component;
        private ulong[][] reachable = [];

        public BlockGraph(MachineFunction function)
        {
            foreach (var block in function.Blocks) indices[block] = indices.Count;
            successors = [.. function.Blocks.Select(b => b.Successors.Distinct().Select(s => (indices[s], !b.NormalSuccessors.Contains(s))).ToArray())];
        }

        public int IndexOf(Block block) => indices[block];
        public (int Block, bool Exceptional)[] Successors(int block) => successors[block];

        /// <summary>从 from 离开之后可以再到达 to；from 等于 to 时要求它在回路上。</summary>
        public bool Reaches(int from, int to)
        {
            if (component is null) Solve();
            var target = component![to];
            return (reachable[component[from]][target >> 6] >> target & 1) != 0;
        }

        /// <summary>分量按后继先于前驱的次序完成，完成时其后继分量的可达集都已求出。</summary>
        private void Solve()
        {
            var count = successors.Length;
            component = new int[count];
            Array.Fill(component, -1);
            var (order, low, open) = (new int[count], new int[count], new Stack<int>());
            var (next, sets) = (0, new List<ulong[]>());
            var walk = new Stack<(int Block, int Edge)>();
            for (var root = 0; root < count; root++)
            {
                if (order[root] != 0) continue;
                walk.Push((root, 0));
                while (walk.TryPop(out var at))
                {
                    var (block, edge) = at;
                    if (edge == 0)
                    {
                        order[block] = low[block] = ++next;
                        open.Push(block);
                    }
                    else if (component[successors[block][edge - 1].Block] < 0) low[block] = Math.Min(low[block], low[successors[block][edge - 1].Block]);
                    if (edge < successors[block].Length)
                    {
                        walk.Push((block, edge + 1));
                        if (order[successors[block][edge].Block] == 0) walk.Push((successors[block][edge].Block, 0));
                        continue;
                    }
                    if (low[block] != order[block]) continue;
                    var members = new List<int>();
                    int member;
                    do
                    {
                        member = open.Pop();
                        component[member] = sets.Count;
                        members.Add(member);
                    } while (member != block);
                    var set = new ulong[count / 64 + 1];
                    foreach (var (to, _) in members.SelectMany(m => successors[m]))
                    {
                        var reached = component[to];
                        set[reached >> 6] |= 1UL << reached;
                        if (reached == sets.Count) continue;
                        for (var i = 0; i < set.Length; i++) set[i] |= sets[reached][i];
                    }
                    sets.Add(set);
                }
            }
            reachable = [.. sets];
        }
    }

    /// <summary>转发换掉了一条语句：位置不变，地址从那里交出去的也还是从那里。</summary>
    internal void Replace(Stmt before, Stmt after)
    {
        if (positions.TryGetValue(before, out var at)) positions[after] = at;
        for (var i = 0; i < escaped.Count; i++)
            if (ReferenceEquals(escaped[i].Site, before)) escaped[i] = escaped[i] with { Site = after };
    }

    /// <summary>later 可以在 from 之后执行，包括经回边与异常边再次到达。</summary>
    private bool Follows(Stmt from, Stmt later)
    {
        // 建模之后换掉的语句不知道位置，按能到达处理。
        if (!positions.TryGetValue(from, out var origin) || !positions.TryGetValue(later, out var target)) return true;
        return origin.Block == target.Block && target.Index > origin.Index || Graph.Reaches(Graph.IndexOf(origin.Block), Graph.IndexOf(target.Block));
    }

    /// <summary>完整改写一段固定帧内存的语句与这段内存：固定偏移的写入，或只写这段内存的调用（结果缓冲区）。</summary>
    private IEnumerable<(int Block, int Index, long Start, long End)> Overwriting()
    {
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                switch (block.Statements[i])
                {
                    case Store { Target: FrameAddress target } store:
                        yield return (Graph.IndexOf(block), i, target.Offset, target.Offset + store.Value.Width / 8);
                        break;
                    case Call call:
                        foreach (var (start, end) in Overwritten(call)) yield return (Graph.IndexOf(block), i, start, end);
                        break;
                }
    }

    /// <summary>调用正常返回时已完整写过的固定帧内存：结果缓冲区与 out 实参。</summary>
    private IEnumerable<(long Start, long End)> Overwritten(Call call)
    {
        for (var k = 0; k < call.Arguments.Length; k++)
            if (call.Arguments[k] is FrameAddress result && calls.Argument(call, k) is { Access: MemoryAccess.Write, Retained: false, Size: var size })
                yield return (result.Offset, result.Offset + size);
    }

    /// <summary>128 位值第 lane 字节起的 64 位分道中可能的帧地址。</summary>
    private IEnumerable<long> Lane(Expr expression, int lane, Stmt? site = null) => expression switch
    {
        Use { Width: 128 } use => lanes.TryGetValue((use.Variable, lane), out var set) ? set : [],
        Load { Width: 128 } load => Points(load.Address).SelectMany(s => s == UnknownOffset ? [UnknownOffset] : Held(s + lane, site)),
        Select { Width: 128 } select => Lane(select.True, lane, site).Concat(Lane(select.False, lane, site)),
        Insert { Base.Width: 128, Value.Width: 64 } insert when insert.Low % 64 == 0 => insert.Low / 8 == lane ? Points(insert.Value, site) : Lane(insert.Base, lane, site),
        Ir.Convert { Width: 128, Operand.Width: 64 } widened => lane == 0 ? Points(widened.Operand, site) : [],
        _ => [],
    };

    private static bool Add<TKey>(Dictionary<TKey, HashSet<long>> sets, TKey key, IEnumerable<long> values) where TKey : notnull
    {
        var changed = false;
        foreach (var value in values)
        {
            if (!sets.TryGetValue(key, out var set)) sets[key] = set = [];
            if (set.Contains(UnknownOffset)) continue;
            if (value == UnknownOffset || set.Count >= MaxOffsets && !set.Contains(value))
            {
                set.Clear();
                set.Add(UnknownOffset);
                changed = true;
                continue;
            }
            changed |= set.Add(value);
        }
        return changed;
    }

    private static IEnumerable<long> Shift(IEnumerable<long> points, long delta) =>
        points.Select(o => o == UnknownOffset ? UnknownOffset : o + delta);

    private IEnumerable<long> Points(Expr expression, Stmt? site = null) => expression switch
    {
        FrameAddress frame => [frame.Offset],
        Use { Width: 64, Variable.Width: 128 } low => lanes.TryGetValue((low.Variable, 0), out var set) ? set : [],
        Use { Width: 64 } use => pointsTo.TryGetValue(use.Variable, out var set) ? set : [],
        Binary { Op: BinOp.Add, Right: Const c } add => Shift(Points(add.Left, site), c.Signed),
        Binary { Op: BinOp.Add, Left: Const c } add => Shift(Points(add.Right, site), c.Signed),
        Binary { Op: BinOp.Sub, Right: Const c } sub => Shift(Points(sub.Left, site), -c.Signed),
        Select select => Points(select.True, site).Concat(Points(select.False, site)),
        Load { Width: 64 } load => Points(load.Address).SelectMany(s => s == UnknownOffset ? [UnknownOffset] : Held(s, site)),
        Extract { Width: 64, Operand.Width: 128 } extract when extract.Low % 64 == 0 => Lane(extract.Operand, extract.Low / 8, site),
        Ir.Convert { Kind: ConvKind.Truncate, Width: 64, Operand.Width: 128 } low => Lane(low.Operand, 0, site),
        Ir.Convert { Kind: ConvKind.Bitcast, Width: 64, Operand.Width: 64 } same => Points(same.Operand, site),
        _ => [],
    };

    /// <summary>
    /// 帧地址加变量下标（之后可以再加常量位移或变量）最低指到哪里。下标不会是负数时就是基址，否则可能落在基址的任何一侧，从帧底算起：
    /// 编译器把下标里的常量并进基址之后，基址可以在数组中间（见 <see cref="IndexSign"/>）。减去变量也一样；动态栈分配在固定帧之下，不算。
    /// 两个帧地址相减是距离，不是地址。
    /// </summary>
    private IEnumerable<long> IndexedRoots(Expr expression) => expression switch
    {
        Binary { Op: BinOp.Add, Right: Const c } add => Raise(IndexedRoots(add.Left), c.Signed),
        Binary { Op: BinOp.Add, Left: Const c } add => Raise(IndexedRoots(add.Right), c.Signed),
        Binary { Op: BinOp.Sub, Right: Const c } sub => Raise(IndexedRoots(sub.Left), -c.Signed),
        Select { Width: 64 } select => IndexedRoots(select.True).Concat(IndexedRoots(select.False)),
        Use { Width: 64 } use => indexed.TryGetValue(use.Variable, out var set) ? set : [],
        Binary { Op: BinOp.Add, Left: not Const, Right: not Const } add => (Based(add.Left), Based(add.Right)) switch
        {
            (false, false) => [],
            (true, true) => [Bottom],
            (var left, _) => signs.NonNegative(left ? add.Right : add.Left) ? Roots(left ? add.Left : add.Right) : countedFrom.TryGetValue(add, out var start) ? [start] : [Bottom],
        },
        Binary { Op: BinOp.Sub, Right: not Const } sub when !Based(sub.Right) && Based(sub.Left) && !DynamicAllocation(sub, out _) => [Bottom],
        _ => [],
    };

    /// <summary>值是帧地址时最低指到哪里，下标可以有也可以没有。</summary>
    private IEnumerable<long> Roots(Expr expression) => Points(expression).Concat(IndexedRoots(expression));

    private static IEnumerable<long> Raise(IEnumerable<long> roots, long delta) => roots.Select(r => r is UnknownOffset or Bottom ? r : Math.Max(r + delta, Bottom + 1));

    /// <summary>带下标的地址最低指到哪里；从帧底算起，或也可能是没有下标的帧地址时为 null。</summary>
    internal long? IndexStart(Expr address) => Points(address).Any() ? null : IndexedRoots(address).DefaultIfEmpty(Bottom).Min() is > Bottom and var start ? start : null;

    /// <summary>值以帧地址为基址，下标可以有也可以没有。</summary>
    private bool Based(Expr expression) => Roots(expression).Any();

    /// <summary>从 root 起按下标写入的数组止于哪里；上界未知时为 null。从帧底算起时说不出数组在哪里，计数槽可能在它下面。</summary>
    internal long? IndexEnd(Expr address, long root) => root > Bottom && IndexCeiling(address, 0) is { } end && end > root ? end : null;

    /// <summary>
    /// 从 root 起按下标读取的数组止于哪里。漏看一次读取会删掉还有用的写入，所以只认“数组后面紧跟着自己的计数”这一种形状：
    /// 元素和步长都是 8 字节，读的是最后压进去的那一个，计数槽之前正好是整数个元素，并且 <see cref="IsCounter"/> 成立。
    /// </summary>
    internal long? ReadEnd(Load load, long root) => Stack(load.Address) is var (_, end) && end > root ? end : null;

    /// <summary>地址的下标取自紧跟在数组后面的计数：数组的第一个元素与计数槽。</summary>
    private (long First, long Counter)? Stack(Expr address)
    {
        if (Counted(address) is not var (at, end)) return null;
        // 数组从计数为 0 时压栈写入的地方开始，读取的下标是计数减一；压栈之后没有重读计数时，下标就是压栈前的计数。
        // 压栈都化简成直接写入时，由计数为 1 时读的地方给出，<see cref="IsCounter"/> 核对那里确实写过。
        if (!pushes.TryGetValue(end, out var starts))
            pushes[end] = starts = [.. function.Blocks.SelectMany(b => b.Statements).OfType<Store>().Select(s => Counted(s.Target)).Where(c => c?.Counter == end).Select(c => c!.Value.First).Distinct()];
        if (starts.Length > 1 || starts is [var pushed] && at != pushed && at != pushed - 8) return null;
        var first = starts is [var start] ? start : at + 8;
        return end > first && (end - first) % 8 == 0 && IsCounter(first, end) ? (first, end) : null;
    }

    /// <summary>地址是帧上某处加 8 乘以（计数加常量），计数是直接从帧槽读出的 32 位数：返回计数为 0 时的地址与计数槽。</summary>
    private (long First, long Counter)? Counted(Expr address)
    {
        address = Followed(address);
        if (address is not Binary { Op: BinOp.Add or BinOp.Sub } sum) return null;
        if (Followed(sum.Right) is Const c) return Counted(sum.Left) is var (at, slot) ? (at + (sum.Op == BinOp.Add ? c.Signed : -c.Signed), slot) : null;
        if (sum.Op != BinOp.Add) return null;
        if (Followed(sum.Left) is Const l) return Counted(sum.Right) is var (at, slot) ? (at + l.Signed, slot) : null;
        var (place, scaled) = Points(sum.Left).Any() ? (sum.Left, sum.Right) : (sum.Right, sum.Left);
        if (Slot(place) is not { } start || Points(scaled).Any()) return null;
        return Followed(scaled) is Binary { Op: BinOp.Shl, Left: var index, Right: Const { Value: 3 } } && Stepped(index) is var (count, bias) && Slot(count.Address) is { } counter ? (start + bias * 8, counter) : null;
    }

    /// <summary>值是一次 32 位读取加常量；途中的扩展与截断不改变 32 位的计数。</summary>
    private (Load Source, long Bias)? Stepped(Expr value)
    {
        long bias = 0;
        for (var depth = 0; depth < 16; depth++)
            switch (Followed(value))
            {
                case Ir.Convert { Kind: ConvKind.SignExtend or ConvKind.ZeroExtend or ConvKind.Truncate, Width: 32 or 64, Operand: { Width: 32 or 64 } same }: value = same; break;
                case Binary { Op: BinOp.Add, Right: Const k } add: (value, bias) = (add.Left, bias + k.Signed); break;
                case Binary { Op: BinOp.Sub, Right: Const k } sub: (value, bias) = (sub.Left, bias - k.Signed); break;
                case Load { Width: 32 } source: return (source, bias);
                default: return null;
            }
        return null;
    }

    private Expr Followed(Expr expression)
    {
        for (var i = 0; i < 8 && expression is Use use && definitions.TryGetValue(use.Variable, out var value); i++) expression = value;
        return expression;
    }

    /// <summary>
    /// counter 处是数组 [first, counter) 的计数，而不是数组里的一个元素（a[a[1]] 的下标就取自数组自身，元素也可以是两个 32 位整数）：
    /// 对它的直接读写都正好是 32 位，写入的只有不超过容量的常量或它自己加减常量；数组的第一个元素写过，数组里没有更窄的读写；
    /// 别的带下标的写入都够不着它。清零可以更宽。
    /// </summary>
    private bool IsCounter(long first, long counter)
    {
        if (counters.TryGetValue((first, counter), out var known)) return known;
        var capacity = (counter - first) / 8;
        var started = false;
        bool Steps(Expr value) => Followed(value) is Const c ? c.Signed >= 0 && c.Signed <= capacity : Stepped(value) is var (self, _) && Slot(self.Address) == counter;
        // 直接访问：计数槽上正好 32 位，数组里是对齐的整个元素。
        bool Aligned(Expr address, int width) => !Unknown(address) && Points(address).All(at => at == counter && width == 32
            || !Overlaps(at, width / 8, first, (int)(counter + 4 - first)) || width == 64 && at >= first && at < counter && (at - first) % 8 == 0);
        // 带下标的访问：由同一个计数给出位置，或整个在数组和计数之上。
        bool Clear(Expr address, int width) => !IndexedRoots(address).Any() || width == 64 && Counted(address) is var (_, slot) && slot == counter || IndexedRoots(address).All(root => root >= counter + 4);
        bool Valid(Stmt statement)
        {
            if (statement is Store store)
            {
                var zero = store.Value is Const { Value: 0 };
                if (!zero && !Aligned(store.Target, store.Value.Width) || !Clear(store.Target, store.Value.Width)) return false;
                if (Points(store.Target).Contains(counter) && !zero && !Steps(store.Value)) return false;
                started |= store.Value.Width == 64 && (Slot(store.Target) == first || Counted(store.Target)?.Counter == counter);
            }
            return ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>().All(l => Aligned(l.Address, l.Width) && Clear(l.Address, l.Width));
        }
        return counters[(first, counter)] = function.Blocks.SelectMany(b => b.Statements).All(Valid) && started;
    }

    /// <summary>下标取自帧上的计数槽时，数组止于该槽：计数不会是数组自身的元素。</summary>
    private long? IndexCeiling(Expr expression, int depth)
    {
        if (depth > 8) return null;
        if (expression is Load load) return Slot(load.Address);
        if (expression is Use use) return definitions.TryGetValue(use.Variable, out var value) ? IndexCeiling(value, depth + 1) : null;
        long? lowest = null;
        foreach (var child in ExprMap.Children(expression))
            if (IndexCeiling(child, depth + 1) is { } at) lowest = lowest is { } known ? Math.Min(known, at) : at;
        return lowest;
    }

    /// <summary>向下的动态分配：起点减去按 16 字节对齐的 32 位无符号大小。结果位于起点之下，不覆盖固定帧。</summary>
    private bool DynamicAllocation(Expr expression, out Expr? size)
    {
        size = null;
        if (expression is not Binary { Op: BinOp.Sub } sub) return false;
        var aligned = Local(sub.Right);
        if (aligned is not Binary { Op: BinOp.And, Right: Const { Value: 0x1fffffff0 or 0xfffffffffffffff0 } } mask
            || Local(mask.Left) is not Binary { Op: BinOp.Add, Right: Const { Value: 15 } } padded
            || Local(padded.Left) is not Ir.Convert { Kind: ConvKind.ZeroExtend, Width: 64, Operand.Width: 32 }) return false;
        size = sub.Right;
        return true;
    }

    private Expr Local(Expr expression) => expression is Use use && definitions.TryGetValue(use.Variable, out var value) ? value : expression;

    // ---- 使用 ----

    private void Collect(Stmt statement)
    {
        switch (statement)
        {
            case Define define:
                Walk(define.Value, false);
                break;
            case Phi:
                break;
            case Store store:
                {
                    var direct = Points(store.Target).Any();
                    var (block, index) = positions[store];
                    slotWrites.AddRange(Targets(store.Target).Select(at => (Graph.IndexOf(block), index, at, at + store.Value.Width / 8)));
                    if (IndexedRoots(store.Target).Any()) WalkIndex(store.Target);
                    else if (!direct) Walk(store.Target, true);
                    // 经下标写入帧的地址、位置不定或可能落在帧外的写入，都按存入不可追踪的位置处理；带下标的帧地址存入内存后不再追踪。
                    Walk(store.Value, !direct || Unknown(store.Target) || MayPointOutside(store.Target) || IndexedRoots(store.Value).Any());
                    break;
                }
            case Call call:
                Walk(call.Target, true);
                if (call.DelegateReceiver is { } receiver) Walk(receiver, true);
                // 实参区可能就是任何一个固定槽，被调方取走也可以改写，等于把整个帧交给它。
                if (calls.TakesStack(call) && Based(call.StackPointer!) && OnlyTarget(call.StackPointer!) is null) escapedAll = true;
                for (var i = 0; i < call.Arguments.Length; i++)
                {
                    var targets = Unknown(call.Arguments[i]) ? [] : Targets(call.Arguments[i], call);
                    if (targets.Count > 0)
                    {
                        var use = calls.Argument(call, i);
                        foreach (var target in targets) Pass(call, target, use);
                        // 一边是固定槽、一边是带下标的地址：下标落在哪里不知道，从基址往上都可能被访问。
                        foreach (var root in IndexedRoots(call.Arguments[i]).Distinct()) Pass(call, root, use with { Size = int.MaxValue });
                    }
                    Walk(call.Arguments[i], consumed: targets.Count == 0);
                }
                break;
            default:
                foreach (var operand in ExprMap.Operands(statement)) Walk(operand, true);
                break;
        }
    }

    /// <summary>帧地址作为指针实参传给调用：访问范围记在这次调用上，被保留的地址就此逃逸。</summary>
    private void Pass(Call call, long target, ArgumentUse use)
    {
        if (target == UnknownOffset) escapedAll = true;
        else if (use.Retained) escaped.Add((target, use.Size < 0 ? null : use.Size, call));
        else if (use.Access != MemoryAccess.None)
        {
            if (!ranges.TryGetValue(call.Site, out var used)) ranges[call.Site] = used = [];
            used.Add(new(target, use.Size, use.Access));
        }
    }

    /// <summary>consumed 表示这个值不再只是地址的搬运：其中的帧地址就此逃逸。partial 表示它只是更大算式的一部分，不是完整地址。</summary>
    private void Walk(Expr expression, bool consumed, bool partial = false)
    {
        switch (expression)
        {
            case Load load:
                if (Unknown(load.Address))
                {
                    // 位置不定的读取可能取走任何一个槽里存着的帧地址。
                    opaqueReads.Add((UnknownOffset, null, site!));
                    if (consumed) escapedAll = true;
                    break;
                }
                if (Points(load.Address).Any())
                {
                    foreach (var at in Points(load.Address))
                    {
                        if (!Outgoing(load))
                        {
                            var (block, index) = positions[site!];
                            reloads.Add((Graph.IndexOf(block), index, at, at + load.Width / 8));
                        }
                        if (load.Width is not (64 or 128)) opaqueReads.Add((at, at + load.Width / 8, site!));
                    }
                    if (consumed) Escape(load, partial);
                }
                // 合流可能一边是固定槽、一边是带下标的地址，两边都登记。
                if (IndexedRoots(load.Address).Any())
                {
                    foreach (var root in IndexedRoots(load.Address)) opaqueReads.Add((root, ReadEnd(load, root), site!));
                    // 位置不定的栈实参：那里从此是被调方的实参区，它取走之后也可以改写。
                    if (Outgoing(load) && IndexedRoots(load.Address).Contains(Bottom)) Escape(load.Address);
                    WalkIndex(load.Address);
                }
                else if (!Points(load.Address).Any()) Walk(load.Address, true);
                break;
            case FrameAddress or Use:
                if (consumed) Escape(expression, partial);
                break;
            case Binary when !consumed && IndexedRoots(expression).Any():
                WalkIndex(expression);
                break;
            case Binary { Op: BinOp.Add or BinOp.Sub, Right: Const } offset:
                Walk(offset.Left, consumed, partial);
                break;
            case Binary { Op: BinOp.Add, Left: Const } offset:
                Walk(offset.Right, consumed, partial);
                break;
            case Select select:
                Walk(select.Condition, true);
                Walk(select.True, consumed, partial);
                Walk(select.False, consumed, partial);
                break;
            case Compare compare:
                Walk(compare.Left, false);
                Walk(compare.Right, false);
                break;
            case not null when DynamicAllocation(expression, out var size):
                Walk(size!, true);
                break;
            case Insert or Extract or Ir.Convert when !consumed && (Lane(expression, 0).Any() || Lane(expression, 8).Any() || Points(expression).Any()):
                // 分道的拼合与取出仍是地址的搬运。
                foreach (var child in ExprMap.Children(expression)) Walk(child, false);
                break;
            default:
                if (IndexedRoots(expression!).Any(root => root is UnknownOffset or Bottom)) Escape(expression!);
                // 在更大的算式里被消费的帧地址不是完整地址：编译器可能把其他位移并进了基址，不能限定它能到多远。
                foreach (var child in ExprMap.Children(expression!)) Walk(child, true, partial: true);
                break;
        }
    }

    /// <summary>调用的操作数里列出的读取是经栈传出的实参：槽在传出实参区，别的调用也用它，不是本函数取回的私有保存。</summary>
    private bool Outgoing(Load load) => site is Call call && call.Arguments.Any(a => ExprMap.Walk(a).Any(e => ReferenceEquals(e, load)));

    /// <summary>下标地址只检查下标本身。</summary>
    private void WalkIndex(Expr address)
    {
        if (address is not Binary { Op: BinOp.Add or BinOp.Sub } add) return;
        if (add.Right is Const || add.Left is Const)
        {
            WalkIndex(add.Right is Const ? add.Left : add.Right);
            return;
        }
        Walk(Points(add.Left).Any() ? add.Right : add.Left, true);
    }

    private void Escape(Expr expression, bool partial = false)
    {
        void Add(long target, bool unbounded)
        {
            if (target == UnknownOffset) escapedAll = true;
            else escaped.Add((target, unbounded ? int.MaxValue : null, site!));
        }
        foreach (var target in Points(expression)) Add(target, partial);
        foreach (var root in IndexedRoots(expression)) Add(root, true);
        if (expression.Width == 128)
            foreach (var target in Lane(expression, 0).Concat(Lane(expression, 8))) Add(target, partial);
    }

    private bool ReadsOnStack(Call call, long offset, int bytes) =>
        StackArguments(call).Range is var (start, end) && start < end && offset + bytes > start && offset < end;

    /// <summary>
    /// 调用可能把这段栈当实参取走。签名没有给出长度时，只知道实参区从哪里开始，再往上可能是实参，也可能是本函数自己的保存，
    /// 由本函数有没有取回它来区分（见 <see cref="Reclaims"/>）。给出 writer 时只问它写入的内容，到不了这次调用的不算。
    /// </summary>
    private bool Takes(Call call, long offset, int bytes, Store? writer = null)
    {
        if (!ReadsOnStack(call, offset, bytes)) return false;
        if (bytes > 64) return Takes(call, offset, 64, writer) || Takes(call, offset + 64, bytes - 64, writer);
        if (StackArguments(call).Known || !reloads.Any(r => r.Start < offset + bytes && offset < r.End) || !callPositions.TryGetValue(call.Site, out var at)) return true;
        if (!reclaims.TryGetValue((offset, bytes), out var flow)) reclaims[(offset, bytes)] = flow = new(this, offset, bytes);
        return flow.Takes(at.Block, at.Index) && (writer is null || !positions.ContainsKey(writer)
            || new SlotFlow(this, [(writer, 0)], Whole(offset, bytes)).Reaching(at.Block, at.Index).Any());
    }

    /// <summary>完整改写这一段的语句的位置。</summary>
    private IEnumerable<(int Block, int Index)> Whole(long offset, int bytes) =>
        overwriting.Where(o => o.Start <= offset && o.End >= offset + bytes).Select(o => (o.Block, o.Index));

    /// <summary>调用读取的栈实参区；Known 表示签名给出了长度。每条写入都要问一遍所有调用，因此按调用记下。</summary>
    private ((long Start, long End)? Range, bool Known) StackArguments(Call call)
    {
        if (stackArguments.TryGetValue(call, out var known)) return known;
        var read = calls.StackRead(call);
        (long, long)? range = null;
        if (call.StackPointer is { } pointer && OnlyTarget(pointer) is { } sp)
        {
            var start = sp + calls.StackReadOffset(call);
            range = (start, read is { } bytes ? start + bytes : Ceiling(start));
        }
        return stackArguments[call] = (range, read is not null);
    }

    /// <summary>
    /// 栈槽中的地址：槽本身可被观察，或可能作为未读取的栈实参传出时，其中的地址也逃逸。同一个槽在不同生存期可以先后存放不同的地址，
    /// 每个观察点只看得到能到达它的写入；只写这个槽的调用读不到其中的地址，完整的结果缓冲区还截断先前的写入。
    /// 槽的地址逃逸之后随时可能被读取，因此逃逸时槽里的内容和之后存进来的内容都算。
    /// </summary>
    private void SolveEscapes()
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        var stored = writers.Where(w => w.Key != UnknownOffset).SelectMany(w => w.Value).Distinct(WriterIdentity.Instance)
            .ToDictionary(w => w, w => Stored(w).Distinct().ToArray(), WriterIdentity.Instance);
        // 从同一处逃逸、没有给出长度的地址都能访问到同一个上界，最低的一个已包括其余；入口 SP 以上与以下的上界不同，分开记。
        var lowest = new Dictionary<Stmt, (long Below, long Above)>(ReferenceEqualityComparer.Instance);
        foreach (var (slot, _) in writers)
            if (slot != UnknownOffset)
                foreach (var observer in Observers(slot))
                    foreach (var writer in Flow(slot).Reaching(observer)) Leak(writer, observer);
        // 逃逸的地址所指的槽里可能还有地址，逐条追到底。同一处看到同一个槽，结果相同，只追一次。
        var followed = new Dictionary<Stmt, HashSet<long>>(ReferenceEqualityComparer.Instance);
        for (var next = 0; next < escaped.Count && !escapedAll; next++)
        {
            var (offset, size, from) = escaped[next];
            if (!followed.TryGetValue(from, out var seen)) followed[from] = seen = [];
            foreach (var (slot, stores) in writers)
            {
                if (slot == UnknownOffset || !Overlaps(offset, size, slot, 8) || !seen.Add(slot)) continue;
                var reaching = Flow(slot).Reaching(from).ToHashSet(WriterIdentity.Instance);
                foreach (var writer in stores)
                    if (reaching.Contains(writer)) Leak(writer, from);
                    else if (Follows(from, writer.Store)) Leak(writer, writer.Store);
            }
        }

        void Leak((Store Store, int Lane) writer, Stmt at)
        {
            foreach (var value in stored[writer])
            {
                if (value == UnknownOffset)
                {
                    escapedAll = true;
                    continue;
                }
                var (below, above) = lowest.GetValueOrDefault(at, (long.MaxValue, long.MaxValue));
                if (value >= (value < 0 ? below : above)) continue;
                lowest[at] = value < 0 ? (value, above) : (below, value);
                escaped.Add((value, null, at));
            }
        }

        Stmt[] Observers(long slot) =>
        [
            .. opaqueReads.Where(r => IndexedOverlaps(r.Start, r.End, slot, 8)).Select(r => r.Site),
            .. statements.Where(c => Takes(c, slot, 8) || ranges.TryGetValue(c.Site, out var used) && used.Any(r => (r.Access & MemoryAccess.Read) != 0 && Overlaps(r.Offset, r.Size < 0 ? null : r.Size, slot, 8))),
        ];
    }
}

/// <summary>
/// 私有帧内存的转发：读取在每条路径上都来自同值的完整写入时，改写为该值；不再被观察的写入随之删除。
/// 传出实参区和暂存槽在不同的生存期里先后放不同的内容。lifetimes 时写入按自己的生存期判断有没有观察者，不因为别的生存期还在用这个槽就留下。
/// </summary>
internal static class FrameForwarding
{
    private const int Rounds = 8;

    public static bool Run(MachineFunction function, IFrameCallEffects calls, (long Start, long End)? privateHome = null, bool lifetimes = false)
    {
        var any = false;
        for (var round = 0; round < Rounds; round++)
        {
            var model = new FrameModel(function, calls);
            var changed = false;
            var forwardedStores = new HashSet<Store>(ReferenceEqualityComparer.Instance);
            foreach (var block in function.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                {
                    var statement = block.Statements[i];
                    if (!ExprMap.Operands(statement).SelectMany(ExprMap.Walk).Any(e => e is Load)) continue;
                    var index = i;
                    var forwarded = false;
                    var rewritten = ExprMap.MapOperands(statement, operand => Fold.Simplify(ExprMap.Map(operand, e =>
                    {
                        if (e is not Load load || Forward(model, block, index, load, out var reachStores) is not { } value) return null;
                        forwarded = true;
                        forwardedStores.UnionWith(reachStores);
                        return value;
                    })));
                    if (!forwarded) continue;
                    model.Replace(statement, rewritten);
                    block.Statements[i] = rewritten;
                    changed = true;
                }
            var readers = new FrameModel.Readers(model);
            foreach (var block in function.Blocks)
                for (var i = block.Statements.Count - 1; i >= 0; i--)
                {
                    if (block.Statements[i] is not Store { Value.Width: > 0 } store || model.Slot(store.Target) is not { } slot
                        || slot >= 0 && !(privateHome is var (homeStart, homeEnd) && slot >= homeStart && slot + store.Value.Width / 8 <= homeEnd)) continue;
                    var bytes = store.Value.Width / 8;
                    if (!readers.Unobserved(store, slot, bytes, forwardedStores.Contains(store))
                        && !(lifetimes && store.Value is { Width: 64 } and not Const && model.UnobservedAfter(block, i, slot, bytes))) continue;
                    readers.Remove(store);
                    block.Statements.RemoveAt(i);
                    changed = true;
                }
            if (!changed) break;
            any = true;
        }
        return any;
    }

    private static Expr? Forward(FrameModel model, Block block, int index, Load load, out IReadOnlyList<Store> stores)
    {
        stores = [];
        if (load.Width % 8 != 0 || model.Slot(load.Address) is not { } slot) return null;
        var reach = model.Reach(block, index, slot, load.Width / 8);
        if (!reach.Complete) return null;
        var values = reach.Stores.Select(store => Bits(model, store, slot, load.Width)).Distinct().ToArray();
        if (values is not [{ } value]) return null;
        stores = reach.Stores;
        return value;
    }

    private static Expr? Bits(FrameModel model, Store store, long slot, int width)
    {
        if (ExprMap.Walk(store.Value).Any(e => e is Load or Intrinsic or Flags or TestFlags or ConditionalFlags or MergeFlags or ExplicitFlags)) return null;
        return Fold.Extract(store.Value, checked((int)(slot - model.Slot(store.Target)!.Value) * 8), width);
    }
}

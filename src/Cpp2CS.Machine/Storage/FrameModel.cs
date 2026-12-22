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
    /// <summary>调用从栈上读取的实参字节数；未知时为 null。</summary>
    int? StackRead(Call call);
    /// <summary>调用栈实参区相对于 call.StackPointer 的起始字节偏移（普通调用为 0，返回地址在栈上的尾调用跳过返回地址）。</summary>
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
    /// <summary>单个变量可枚举的帧偏移上限；循环携带的指针算术会不断产生新偏移，超过后归为未知。</summary>
    private const int MaxOffsets = 64;
    private bool escapedAll;

    private readonly record struct CallRange(long Offset, int Size, MemoryAccess Access);

    private readonly MachineFunction function;
    private readonly IFrameCallEffects calls;
    private readonly Dictionary<Variable, Expr> definitions = [];
    private readonly Dictionary<Variable, HashSet<long>> pointsTo = [];
    private readonly Dictionary<long, HashSet<long>> held = [];
    /// <summary>以帧地址为基址、加变量下标得到的地址：只在作为读写地址时不算逃逸。</summary>
    private readonly Dictionary<Variable, HashSet<long>> indexed = [];
    private readonly HashSet<long> loaded = [];
    /// <summary>按调用身份记录：转发改写实参后仍是同一次调用，访问范围不变。</summary>
    private readonly Dictionary<CallSite, List<CallRange>> ranges = [];
    private readonly List<(long Offset, int? Size)> escaped = [];

    public FrameModel(MachineFunction function, IFrameCallEffects calls)
    {
        this.function = function;
        this.calls = calls;
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements))
            if (statement is Define define) definitions[define.Target] = define.Value;
        SolvePointers();
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements)) Collect(statement);
        SolveEscapes();
    }

    /// <summary>地址可能指向的帧偏移；不指向固定帧时为空。</summary>
    public IReadOnlyCollection<long> Targets(Expr address) => Points(address).Where(o => o != UnknownOffset).Distinct().ToArray();

    /// <summary>地址可能指向帧内任意偏移（指向集合溢出或经未知地址读取）。</summary>
    private bool Unknown(Expr address) => Points(address).Any(o => o == UnknownOffset) || IndexedRoots(address).Any(o => o == UnknownOffset);

    /// <summary>地址唯一指向的帧偏移。</summary>
    public long? Slot(Expr address) => !Unknown(address) && Targets(address) is { Count: 1 } targets ? targets.First() : null;

    public bool Escaped(long offset, int bytes) => escapedAll || escaped.Any(e => Overlaps(e.Offset, e.Size, offset, bytes));

    /// <summary>
    /// 区间不再被读取，地址未逃逸，调用也不经指针观察它。没有被直接读取过的槽可能是未解析调用的栈实参，因此要求调用不读这段栈；
    /// 被读取过的槽是私有保存，不在实参区。
    /// </summary>
    public bool Unobserved(long offset, int bytes) => Unobserved(offset, bytes, spillConfirmed: true);

    internal bool Unobserved(long offset, int bytes, bool spillConfirmed)
    {
        if (Escaped(offset, bytes)) return false;
        var spilled = spillConfirmed && loaded.Any(l => l >= offset && l < offset + bytes);
        foreach (var call in function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
        {
            if (ranges.TryGetValue(call.Site, out var used) && used.Any(r => Overlaps(r.Offset, r.Size < 0 ? null : r.Size, offset, bytes))) return false;
            if ((calls.StackRead(call) is not null || !spilled) && ReadsOnStack(call, offset, bytes)) return false;
        }
        return !ReadsDirectly(offset, bytes);
    }

    internal bool ReadsDirectly(long offset, int bytes) =>
        function.Blocks.SelectMany(b => b.Statements).Any(s => ReadsDirectly(s, offset, bytes));

    /// <summary>经寄存器实参间接读取的帧区间。大小未知时没有已知上界。</summary>
    internal IEnumerable<(long Start, long End)> IndirectReads(Call call)
    {
        if (!ranges.TryGetValue(call.Site, out var used)) yield break;
        foreach (var range in used)
            if ((range.Access & MemoryAccess.Read) != 0)
                yield return (range.Offset, range.Size < 0 ? Ceiling(range.Offset) : range.Offset + range.Size);
    }

    private bool ReadsDirectly(Stmt statement, long offset, int bytes)
    {
        foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>())
        {
            if (Unknown(load.Address)) return true;
            if (Points(load.Address).Any(at => at < offset + bytes && offset < at + load.Width / 8)) return true;
            if (IndexedRoots(load.Address).Any(root => Overlaps(root, null, offset, bytes))) return true;
        }
        return false;
    }

    /// <summary>从指定写入之后检查旧值的所有观察路径。调用正常返回时才可用完整写出截断路径。</summary>
    internal bool UnobservedAfter(Block block, int index, long offset, int bytes, Func<Call, bool> overwrites)
    {
        if (Escaped(offset, bytes)) return false;
        var pending = new Stack<(Block Block, int Start)>();
        var visited = new HashSet<Block>();
        var steps = 0;
        pending.Push((block, index + 1));
        void Enter(Block next)
        {
            if (visited.Add(next)) pending.Push((next, 0));
        }
        while (pending.TryPop(out var current))
        {
            var killed = false;
            for (var i = current.Start; i < current.Block.Statements.Count; i++)
            {
                var statement = current.Block.Statements[i];
                if (++steps > ReachBudget || statement is OrderedAccess or Opaque || ReadsDirectly(statement, offset, bytes)) return false;
                if (statement is Store { Target: FrameAddress target } store
                    && target.Offset <= offset && target.Offset + store.Value.Width / 8 >= offset + bytes)
                {
                    killed = true;
                    break;
                }
                if (statement is not Call call) continue;
                if (current.Block.Handler is { } handler) Enter(handler);
                if (ReadsOnStack(call, offset, bytes)
                    || ranges.TryGetValue(call.Site, out var used) && used.Any(r => (r.Access & MemoryAccess.Read) != 0
                        && Overlaps(r.Offset, r.Size < 0 ? null : r.Size, offset, bytes))) return false;
                if (overwrites(call))
                {
                    killed = true;
                    break;
                }
            }
            if (!killed)
                foreach (var next in current.Block.Successors) Enter(next);
        }
        return true;
    }

    /// <summary>区间 [offset, offset+bytes) 在指定块集合之外不被逃逸、调用或外部路径读取所观察。</summary>
    public bool UnobservedOutside(IReadOnlyCollection<Block> insideBlocks, long offset, int bytes)
    {
        if (Escaped(offset, bytes)) return false;
        var inside = insideBlocks as IReadOnlySet<Block> ?? insideBlocks.ToHashSet();
        var insideStores = inside.SelectMany(b => b.Statements).OfType<Store>().ToHashSet(ReferenceEqualityComparer.Instance);
        var spilled = loaded.Any(l => l >= offset && l < offset + bytes);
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
                    if ((calls.StackRead(call) is not null || !spilled) && ReadsOnStack(call, offset, bytes))
                        return false;
                }
                foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>())
                {
                    if (Unknown(load.Address) || IndexedRoots(load.Address).Any(root => Overlaps(root, null, offset, bytes))) return false;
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
                    if (!stores.Contains(store)) stores.Add(store);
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

    private bool Kill(Stmt statement, long offset, int bytes, out Store? definite)
    {
        definite = null;
        switch (statement)
        {
            case Store store:
                {
                    if (Unknown(store.Target)) return true;
                    var targets = Targets(store.Target);
                    var width = store.Value.Width / 8;
                    if (targets.Count == 0)
                    {
                        var ceiling = IndexCeiling(store.Target, 0);
                        return IndexedRoots(store.Target).Any(root => root == UnknownOffset || Overlaps(root, ceiling is { } end && end > root ? checked((int)(end - root)) : null, offset, bytes))
                            || Escaped(offset, bytes);
                    }
                    if (targets.Count == 1 && targets.First() <= offset && targets.First() + width >= offset + bytes)
                    {
                        definite = store;
                        return true;
                    }
                    return targets.Any(t => Overlaps(t, width, offset, bytes));
                }
            case Call call:
                if (ranges.TryGetValue(call.Site, out var used)
                    && used.Any(r => (r.Access & MemoryAccess.Write) != 0 && Overlaps(r.Offset, r.Size < 0 ? null : r.Size, offset, bytes))) return true;
                return calls.WritesEscaped(call) && Escaped(offset, bytes);
            case OrderedAccess or Fence or Opaque:
                return true;
            default:
                return false;
        }
    }

    private static bool Overlaps(long start, int? size, long offset, int bytes) =>
        start < offset + bytes && (size is { } known ? offset < start + known : offset < Ceiling(start));

    /// <summary>
    /// 大小未知的访问从 start 起最远能到的位置。入口 SP 以下是本函数自己的帧，以上是返回地址、实参回存区与调用方的内存：
    /// 本函数的局部对象和传出的栈实参都不跨过入口 SP。
    /// </summary>
    private static long Ceiling(long start) => start < 0 ? 0 : long.MaxValue;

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
                        changed |= Add(pointsTo, define.Target, Points(define.Value));
                        changed |= Add(indexed, define.Target, IndexedRoots(define.Value));
                        break;
                    case Phi { Target.Width: 64 } phi:
                        foreach (var source in phi.Sources)
                            if (pointsTo.TryGetValue(source, out var incoming)) changed |= Add(pointsTo, phi.Target, incoming.ToArray());
                        break;
                    case Store { Value.Width: 64 } store:
                        var values = Points(store.Value).ToArray();
                        if (values.Length > 0)
                            foreach (var slot in Points(store.Target).ToArray()) changed |= Add(held, slot, values);
                        break;
                }
        }
    }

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

    private IEnumerable<long> Points(Expr expression) => expression switch
    {
        FrameAddress frame => [frame.Offset],
        Use { Width: 64 } use => pointsTo.TryGetValue(use.Variable, out var set) ? set : [],
        Binary { Op: BinOp.Add, Right: Const c } add => Shift(Points(add.Left), c.Signed),
        Binary { Op: BinOp.Add, Left: Const c } add => Shift(Points(add.Right), c.Signed),
        Binary { Op: BinOp.Sub, Right: Const c } sub => Shift(Points(sub.Left), -c.Signed),
        Select select => Points(select.True).Concat(Points(select.False)),
        Load { Width: 64 } load => Points(load.Address).SelectMany(s => s == UnknownOffset ? [UnknownOffset] : held.TryGetValue(s, out var values) ? values : []),
        _ => [],
    };

    /// <summary>帧地址加变量下标的基址；下标范围未知，访问按基址以上的任意位置计。</summary>
    private IEnumerable<long> IndexedRoots(Expr expression) => expression switch
    {
        Use { Width: 64 } use => indexed.TryGetValue(use.Variable, out var set) ? set : [],
        Binary { Op: BinOp.Add, Right: not Const } add when Points(add.Left).Any() && !Points(add.Right).Any() => Points(add.Left),
        Binary { Op: BinOp.Add, Left: not Const } add when Points(add.Right).Any() && !Points(add.Left).Any() => Points(add.Right),
        _ => [],
    };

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
                    if (IndexedRoots(store.Target).Any()) WalkIndex(store.Target);
                    else if (!direct) Walk(store.Target, true);
                    // 经下标写入帧的地址按存入不可追踪的位置处理。
                    Walk(store.Value, !direct);
                    break;
                }
            case Call call:
                Walk(call.Target, true);
                if (call.DelegateReceiver is { } receiver) Walk(receiver, true);
                for (var i = 0; i < call.Arguments.Length; i++)
                {
                    var targets = Unknown(call.Arguments[i]) ? [] : Targets(call.Arguments[i]);
                    if (targets.Count == 0) { Walk(call.Arguments[i], true); continue; }
                    var use = calls.Argument(call, i);
                    if (!ranges.TryGetValue(call.Site, out var used)) ranges[call.Site] = used = [];
                    foreach (var target in targets)
                    {
                        if (use.Retained) escaped.Add((target, use.Size < 0 ? null : use.Size));
                        else if (use.Access != MemoryAccess.None) used.Add(new(target, use.Size, use.Access));
                    }
                    Walk(call.Arguments[i], false);
                }
                break;
            default:
                foreach (var operand in ExprMap.Operands(statement)) Walk(operand, true);
                break;
        }
    }

    /// <summary>consumed 表示这个值不再只是地址的搬运：其中的帧地址就此逃逸。</summary>
    private void Walk(Expr expression, bool consumed)
    {
        switch (expression)
        {
            case Load load:
                if (Unknown(load.Address))
                {
                    if (consumed) escapedAll = true;
                    break;
                }
                if (Points(load.Address).Any())
                {
                    foreach (var at in Points(load.Address)) loaded.Add(at);
                    if (consumed) Escape(load);
                }
                else if (IndexedRoots(load.Address).Any()) WalkIndex(load.Address);
                else Walk(load.Address, true);
                break;
            case FrameAddress or Use:
                if (consumed) Escape(expression);
                break;
            case Binary when !consumed && IndexedRoots(expression).Any():
                WalkIndex(expression);
                break;
            case Binary { Op: BinOp.Add or BinOp.Sub, Right: Const } offset:
                Walk(offset.Left, consumed);
                break;
            case Binary { Op: BinOp.Add, Left: Const } offset:
                Walk(offset.Right, consumed);
                break;
            case Select select:
                Walk(select.Condition, true);
                Walk(select.True, consumed);
                Walk(select.False, consumed);
                break;
            case Compare compare:
                Walk(compare.Left, false);
                Walk(compare.Right, false);
                break;
            case not null when DynamicAllocation(expression, out var size):
                Walk(size!, true);
                break;
            default:
                foreach (var child in ExprMap.Children(expression!)) Walk(child, true);
                break;
        }
    }

    /// <summary>下标地址只检查下标本身。</summary>
    private void WalkIndex(Expr address)
    {
        if (address is not Binary { Op: BinOp.Add } add) return;
        Walk(Points(add.Left).Any() ? add.Right : add.Left, true);
    }

    private void Escape(Expr expression)
    {
        foreach (var target in Points(expression).Concat(IndexedRoots(expression)))
        {
            if (target == UnknownOffset) { escapedAll = true; return; }
            escaped.Add((target, null));
        }
    }

    private bool ReadsOnStack(Call call, long offset, int bytes)
    {
        if (call.StackPointer is not { } pointer || Slot(pointer) is not { } sp) return false;
        var argStart = sp + calls.StackReadOffset(call);
        if (offset + bytes <= argStart) return false;
        return offset < (calls.StackRead(call) is { } read ? argStart + read : Ceiling(argStart));
    }

    /// <summary>栈槽中的地址：槽本身可被观察，或可能作为未读取的栈实参传出时，其中的地址也逃逸。只写这个槽的调用读不到其中的地址。</summary>
    private void SolveEscapes()
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        var done = new HashSet<long>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (slot, values) in held)
            {
                if (slot == UnknownOffset || done.Contains(slot)) continue;
                var observed = Escaped(slot, 8) || !loaded.Contains(slot) && statements.Any(c => ReadsOnStack(c, slot, 8))
                    || ranges.Values.Any(used => used.Any(r => (r.Access & MemoryAccess.Read) != 0 && Overlaps(r.Offset, r.Size < 0 ? null : r.Size, slot, 8)));
                if (!observed) continue;
                done.Add(slot);
                foreach (var value in values) escaped.Add((value, null));
                changed = true;
            }
        }
    }
}

/// <summary>私有帧内存的转发：读取在每条路径上都来自同值的完整写入时，改写为该值；不再被观察的写入随之删除。</summary>
internal static class FrameForwarding
{
    private const int Rounds = 8;

    public static bool Run(MachineFunction function, IFrameCallEffects calls, (long Start, long End)? privateHome = null)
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
                    block.Statements[i] = rewritten;
                    changed = true;
                }
            foreach (var block in function.Blocks)
                changed |= block.Statements.RemoveAll(s => s is Store { Value.Width: > 0 } store && model.Slot(store.Target) is { } slot
                    && (slot < 0 || privateHome is var (homeStart, homeEnd) && slot >= homeStart && slot + store.Value.Width / 8 <= homeEnd)
                    && model.Unobserved(slot, store.Value.Width / 8, forwardedStores.Contains(store))) > 0;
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

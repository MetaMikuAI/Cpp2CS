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
    int? StackRead(Call call, bool requireProof = false);
}

/// <summary>
/// 方法的固定帧内存模型。地址按流不敏感的指向关系解析（经寄存器、私有栈槽、常量偏移与选择传递），
/// 动态分配的区域不覆盖固定帧。地址的使用分为直接访问、调用的有界访问与逃逸；逃逸的地址可访问其上方的整段内存，
/// 除非签名给出长度。各规则通过这里的查询判断“这里存的是什么、谁能看到”，不再各写一份。
/// 入口实参区若与后续调用传参的栈区重叠，其内容不能继续视为原入口值。
/// </summary>
public sealed class FrameModel
{
    private const int ReachBudget = 8192;
    private const int PointerAlternatives = 256;

    private sealed record FrameReach(IReadOnlyList<Store> Stores, bool FromEntry, Stmt? Clobber, bool Unresolved)
    {
        public bool Complete => !FromEntry && Clobber is null && !Unresolved && Stores.Count > 0;
    }

    private enum History { AllEdges, NormalEdges, UnobservedEntry, UnpublishedLocal }

    private readonly record struct CallRange(long Offset, int Size, MemoryAccess Access)
    {
        internal bool Touches(long offset, int bytes) => Size < 0 || FrameOffsets.Overlaps(Offset, Size, offset, bytes);
    }

    private readonly MachineFunction function;
    private readonly IFrameCallEffects calls;
    private readonly Dictionary<Variable, Expr> definitions = [];
    private readonly Dictionary<Variable, HashSet<long>> pointsTo = [];
    private readonly FrameOffsets fixedSlots = new(mergeAlternatives: true);
    // 入口字节遇到任意调用就须保守；本方法分配的局部区只在地址可能发布时失去私有性。
    private readonly Dictionary<Block, (int CallOrEscape, int? Publication)> firstUse = [];
    private Dictionary<Block, int>? publishedAt;
    private bool pointersExhausted;
    private bool hasUnmodeledReads;
    private readonly Dictionary<long, HashSet<long>> held = [];
    /// <summary>以帧地址为基址、加变量下标得到的地址：只在作为读写地址时不算逃逸。</summary>
    private readonly Dictionary<Variable, HashSet<long>> indexed = [];
    private readonly HashSet<long> loaded = [];
    private readonly List<(Expr Pointer, int Width)> reads = [];
    /// <summary>按调用身份记录：转发改写实参后仍是同一次调用，访问范围不变。</summary>
    private readonly Dictionary<CallSite, List<CallRange>> ranges = [];
    private readonly List<(long Offset, int? Size)> escaped = [];

    private readonly long entryFrameBottom;
    private RegisterHistory? stackHistory;
    private Dictionary<Variable, Expr>? stackDefinitions;
    private readonly Dictionary<Variable, long?> stackUpperBounds = [];

    // 调用遵守 ABI 后 SP 保持不变。只对该位置上全部正常前驱确实保留的同一个原生 SP 定义作证。
    private bool AllocatedAt(StatementPoint point, long offset, int bytes)
    {
        if (bytes <= 0 || offset > -(long)bytes || function.StackPointer is not { } sp) return false;
        var statements = point.Block.Statements;
        var address = point.Index < statements.Count ? statements[point.Index].Address : point.Block.End;
        stackHistory ??= new(function, static _ => false);
        if (stackHistory.Before(point.Block, point.Index, address, sp) is not { Version: > 0 } version) return false;
        if (!stackUpperBounds.TryGetValue(version, out var bound))
        {
            if (stackDefinitions is null)
            {
                stackDefinitions = new(definitions);
                foreach (var (_, definition) in function.Dead) stackDefinitions.TryAdd(definition.Target, definition.Value);
            }
            var value = ExprMap.Expand(new Use(version, sp.Width), stackDefinitions, 10);
            // 每次减去对齐后的 uint 大小。连续动态分配保持 SP 在同一固定帧之下。
            while (value is Binary { Op: BinOp.Sub, Width: 64 } sub
                && FrameOffsets.AlignedSize(sub.Right, static e => e) is Ir.Convert { Kind: ConvKind.ZeroExtend, Width: 64, Operand.Width: 32 })
                value = sub.Left;
            bound = fixedSlots.At(value);
            stackUpperBounds.Add(version, bound);
        }
        return bound is { } bottom && bottom <= offset;
    }

    public FrameModel(MachineFunction function, IFrameCallEffects calls)
    {
        this.function = function;
        this.calls = calls;
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements))
            if (statement is Define define) definitions[define.Target] = define.Value;
        SolvePointers();
        if (pointersExhausted) return;
        entryFrameBottom = ComputeEntryFrameBottom();
        foreach (var block in function.Blocks)
        {
            int? callOrEscape = null, publication = null;
            for (var index = 0; index < block.Statements.Count; index++)
            {
                var statement = block.Statements[index];
                var before = escaped.Count;
                // 不透明指令、已提升而缺少单元布局的调用都不能证明栈写只有一个物理观察者。
                if (statement is Opaque or Call { Memory.Length: > 0 }) hasUnmodeledReads = true;
                foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>()) reads.Add((load.Address, load.Width));
                if (statement is OrderedAccess { Stored: null } read) reads.Add((read.Pointer, read.Width));
                Collect(statement);
                // 直接逃逸由 Collect 记录；SolveEscapes 还可能经保存的指针或栈上传参传播逃逸。
                var publishes = escaped.Count != before || statement is Opaque or Call { Memory.Length: > 0 }
                    || statement.MemoryWrite is { } write && (Points(write.Value).Any() || IndexedRoots(write.Value).Any());
                if (publishes) publication ??= index;
                if (publishes || statement is Call) callOrEscape ??= index;
            }
            if (callOrEscape is { } first) firstUse.Add(block, (first, publication));
        }
        if (held.Count > 0) SolveEscapes();
    }

    /// <summary>整个半开区间由入口序言对 SP 的固定下调实际分配，或落在调用方预留的本函数私有影子/归位空间内。</summary>
    public bool ContainsAllocatedLocal(long offset, int bytes) =>
        bytes > 0 && (offset >= entryFrameBottom && offset <= -(long)bytes
            || function.HomeSpaceSize > 0
                && offset >= function.HomeSpaceStart
                && offset <= (long)function.HomeSpaceStart + function.HomeSpaceSize - bytes);

    /// <summary>
    /// 只把入口块序言（首个调用/分支/控制转移/动态 SP 改写/SP 上调之前）实际从 SP 划出的固定范围当成本次调用的帧，
    /// 兼容单指令序言与多指令序言，不从见过的任意帧相对偏移猜长度。
    /// </summary>
    private long ComputeEntryFrameBottom()
    {
        if (function.StackPointer is not { } sp) return 0;
        var entry = function.EntryBlock;
        var firstStop = ulong.MaxValue;
        foreach (var stmt in entry.Statements)
        {
            if (stmt is Call or Opaque or Fence or Branch or Jump or IndirectJump or Return or Trap)
            {
                firstStop = stmt.Address;
                break;
            }
        }
        var spDefines = entry.Statements.OfType<Define>()
            .Concat(function.Dead.Where(p => p.Block == entry).Select(p => p.Define))
            .Where(d => d.Target.Storage == sp && d.Address < firstStop)
            .OrderBy(d => d.Address)
            .ThenBy(d => d.Target.Version)
            .ToArray();
        if (spDefines.Length == 0) return 0;

        // 入口块里已删除的 SP 定义可能链式引用前一条已删除定义（例如连续 push 后接 sub rsp）。
        var deadSpOffsets = new Dictionary<Variable, long>();
        long? ResolveSp(Expr expr) => fixedSlots.At(expr) ?? expr switch
        {
            Use { Width: 64, Variable.Width: 64 } use when deadSpOffsets.TryGetValue(use.Variable, out var off) => off,
            Binary { Width: 64 } when AddressForm.Displacement(expr) is { } step && ResolveSp(step.Basis) is { } b => b + unchecked((long)step.Offset),
            _ => null,
        };

        long bottom = 0;
        foreach (var group in spDefines.GroupBy(d => d.Address))
        {
            long? next = null;
            var ambiguous = false;
            foreach (var d in group)
            {
                var resolved = ResolveSp(d.Value);
                if (resolved is { } val) deadSpOffsets[d.Target] = val;
                if (resolved is null) { ambiguous = true; break; }
                if (next is { } prev && prev != resolved) { ambiguous = true; break; }
                next = resolved;
            }
            if (ambiguous || next is not { } lowered || lowered >= bottom) break;
            bottom = lowered;
        }
        return bottom;
    }

    public bool ContainsAllocatedLocal(Expr address, int bytes) => Slot(address) is { } offset && ContainsAllocatedLocal(offset, bytes);

    /// <summary>地址可能指向的帧偏移；不指向固定帧时为空。</summary>
    private IReadOnlyCollection<long> Targets(Expr address) => Points(address).Distinct().ToArray();

    /// <summary>所有来源都是同一个固定帧偏移时才返回。未知来源不能因另一路指向帧而被消去。</summary>
    public long? Slot(Expr address) => fixedSlots.At(address);

    private bool Escaped(long offset, int bytes) => pointersExhausted || escaped.Any(e => e.Size is null || FrameOffsets.Overlaps(e.Offset, e.Size, offset, bytes));

    /// <summary>
    /// 区间不再被读取，地址未逃逸，调用也不经指针观察它。没有被直接读取过的槽可能是未解析调用的栈实参，因此要求调用不读这段栈；
    /// 被读取过的槽是私有保存，不在实参区。
    /// </summary>
    public bool Unobserved(long offset, int bytes) => NoOtherRead(offset, bytes, except: null);

    /// <summary>唯一正常来源的精确私有栈写。只豁免消费调用的栈读，其他调用、直接读取与地址逃逸仍可观察这次写入。</summary>
    public Store? ExclusiveStackInput(Block block, int index, int displacement, int bytes)
    {
        if (block.IsLandingPad || block.Handler is not null || displacement < 0 || bytes <= 0
            || block.Statements[index] is not Call { StackPointer: { } pointer } call || Slot(pointer) is not { } sp
            || sp > long.MaxValue - displacement || function.Range.ExceptionTargetAt(call.Address) != default) return null;
        var offset = sp + displacement;
        // 证明只接受当前块中的来源。首次可能改写该区间的语句必须正好写满它。
        for (var i = index - 1; i >= 0 && index - i <= ReachBudget; i--)
        {
            var statement = block.Statements[i];
            if (statement is Call or Fence or Opaque || function.Range.ExceptionTargetAt(statement.Address) != default) return null;
            if (!Kill(statement, offset, bytes, out var store)) continue;
            return store is not null && Slot(store.Target) == offset && store.Value.Width == bytes * 8
                && NoOtherRead(offset, bytes, call) ? store : null;
        }
        return null;
    }

    // 只有该调用从这个私有槽读取时才能吞并保存写；从调用里再写或保留地址仍会失败。
    internal Store? SolePointerRead(Block block, int index, long offset, int bytes)
    {
        if (block.Statements[index] is not Call call || MayUseStackArgument(call, offset, bytes) || !AllocatedAt(new(block, index), offset, bytes)
            || Reach(block, index, offset, bytes, History.NormalEdges) is not { Complete: true, Stores: [var store] }
            || Slot(store.Target) != offset || store.Value.Width != bytes * 8
            || !function.Blocks.Any(b => b.Statements.FindIndex(s => ReferenceEquals(s, store)) is >= 0 and var at && AllocatedAt(new(b, at), offset, bytes))
            || !NoOtherRead(offset, bytes, call, pointerRead: true)) return null;
        return store;
    }

    private bool NoOtherRead(long offset, int bytes, Call? except, bool pointerRead = false)
    {
        if ((pointerRead ? Escaped(offset, bytes) : !Private(offset, bytes)) || except is not null && hasUnmodeledReads) return false;
        var spilled = loaded.Any(l => FrameOffsets.Overlaps(l, 1, offset, bytes));
        foreach (var call in function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
        {
            if (ranges.TryGetValue(call.Site, out var used) && used.Any(r => r.Touches(offset, bytes)
                && (!pointerRead || !ReferenceEquals(call, except) || (r.Access & MemoryAccess.Write) != 0))) return false;
            if (except is null)
            {
                if (!spilled && ReadsOnStack(call, offset, bytes)) return false;
            }
            else if (!ReferenceEquals(call, except) && MayUseStackArgument(call, offset, bytes)) return false;
        }
        // 普通读取和有序读取都实际观察原生字节；变量下标没有边界证明时可以命中任何帧槽。
        return reads.All(read => !Points(read.Pointer).Any(at => FrameOffsets.Overlaps(at, TouchedBytes(read.Width), offset, bytes))
            && !IndexedRoots(read.Pointer).Any());
    }

    private static bool ReceivesException(Block block) => block.IsLandingPad || block.Predecessors.Any(p => p.Handler == block);

    // 直到读取时还没有向外提供过本帧的任何地址。保存帧指针、无法定界的栈实参及异常入口均阻止这项证明。
    // 已取得地址的路径可能经回边再次抵达读取。只在整方法私有性不足时构造传播表。
    private bool BeforePublication(Block block, int index)
    {
        if (publishedAt is null)
        {
            var boundaries = new Dictionary<Block, int>();
            var pending = new Stack<Block>();
            foreach (var candidate in function.Blocks)
            {
                if (ReceivesException(candidate)) pending.Push(candidate);
                if (!firstUse.TryGetValue(candidate, out var use)) continue;
                var first = use.Publication ?? candidate.Statements.Count;
                for (var i = use.CallOrEscape; i < first; i++)
                    if (candidate.Statements[i] is Call call && calls.StackRead(call, requireProof: true) != 0)
                    {
                        first = i;
                        break;
                    }
                if (first == candidate.Statements.Count) continue;
                boundaries.Add(candidate, first);
                foreach (var next in candidate.Successors) pending.Push(next);
            }
            // -1 表示进入块前已经发布，包括通过回边抵达块的开头。
            while (pending.TryPop(out var exposed))
            {
                if (boundaries.GetValueOrDefault(exposed, int.MaxValue) == -1) continue;
                boundaries[exposed] = -1;
                foreach (var next in exposed.Successors) pending.Push(next);
            }
            publishedAt = boundaries;
        }
        return index <= publishedAt.GetValueOrDefault(block, int.MaxValue);
    }

    /// <summary>第 index 条语句之前，[offset, offset+bytes) 的来源。</summary>
    private FrameReach Reach(Block block, int index, long offset, int bytes, History history)
    {
        var budget = ReachBudget;
        return Reach(block, index, offset, bytes, history, ref budget);
    }

    private FrameReach Reach(Block block, int index, long offset, int bytes, History history, ref int budget)
    {
        if (pointersExhausted) return new([], false, null, true);
        var stores = new List<Store>();
        var fromEntry = false;
        var scoped = history == History.UnpublishedLocal || offset < entryFrameBottom && !Escaped(offset, bytes) && AllocatedAt(new(block, index), offset, bytes);
        var visited = new HashSet<Block>();
        var pending = new Stack<(Block Block, int End)>();
        pending.Push((block, index));
        while (pending.TryPop(out var current))
        {
            if (history == History.UnobservedEntry && firstUse.TryGetValue(current.Block, out var use) && use.CallOrEscape < current.End)
                return new(stores, fromEntry, current.Block.Statements[use.CallOrEscape], false);
            var stopped = false;
            for (var i = current.End - 1; i >= 0 && !stopped; i--)
            {
                if (--budget < 0) return new(stores, fromEntry, null, true);
                var statement = current.Block.Statements[i];
                if (Kill(statement, offset, bytes, out var store, scoped ? new(current.Block, i) : null))
                {
                    if (store is null || history == History.UnpublishedLocal && !AllocatedAt(new(current.Block, i), offset, bytes)) return new(stores, fromEntry, statement, false);
                    if (!stores.Any(s => ReferenceEquals(s, store))) stores.Add(store);
                    stopped = true;
                }
            }
            if (stopped) continue;
            // 异常边传递的是抛出点状态；要求正常来源时不能从前驱末尾回溯它。
            if (history is History.NormalEdges or History.UnpublishedLocal && ReceivesException(current.Block))
                return new(stores, fromEntry, null, true);
            if (current.Block == function.EntryBlock) fromEntry = true;
            foreach (var predecessor in current.Block.Predecessors)
                if (visited.Add(predecessor)) pending.Push((predecessor, predecessor.Statements.Count));
        }
        return new(stores, fromEntry, null, false);
    }

    /// <summary>每条到达路径上读到的都是入口字节；地址逃逸、未知写入或查询截断都不能作证。</summary>
    public bool FromEntry(Block block, int index, long offset, int bytes) => bytes > 0
        && Reach(block, index, offset, bytes, Escaped(offset, bytes) ? History.UnobservedEntry : History.AllEdges) is { FromEntry: true, Stores.Count: 0, Clobber: null, Unresolved: false };

    /// <summary>所有到达写入在指定字节区间给出同一个可重用的 SSA 表达式。不重放读取、标志或其他依赖执行时点的运算。</summary>
    public Expr? StoredValue(Block block, int index, long offset, int width, bool normalPathsOnly = false)
    {
        if (width <= 0 || width % 8 != 0) return null;
        var bytes = width / 8;
        if (StoredBytes(block, index, offset, bytes, normalPathsOnly ? History.NormalEdges : History.AllEdges, out var value)) return value;
        if (pointersExhausted || !Escaped(offset, bytes) || !BeforePublication(block, index) || !AllocatedAt(new(block, index), offset, bytes)) return null;
        return StoredBytes(block, index, offset, bytes, History.UnpublishedLocal, out value) ? value : null;
    }

    private Expr? CommonStoredValue(IReadOnlyList<Store> stores, long offset, int width, bool requirePure)
    {
        Expr? common = null;
        foreach (var store in stores)
        {
            if (Slot(store.Target) is not { } start || (requirePure ? !IncomingValues.Pure(store.Value, metadata: false)
                : ExprMap.Walk(store.Value).Any(e => e is Load or Read or Unknown or Intrinsic or Flags or TestFlags or ConditionalFlags or MergeFlags or ExplicitFlags))) return null;
            var value = Fold.Extract(store.Value, checked((int)(offset - start) * 8), width);
            if (common is not null && !Equals(common, value)) return null;
            common = value;
        }
        return common;
    }

    /// <summary>所有到达路径上的写入须覆盖整个区间，不以某次写的首字节代替其后的字节。</summary>
    public bool Written(Block block, int index, long offset, int bytes) => StoredBytes(block, index, offset, bytes, History.NormalEdges, out _, needValue: false);

    private bool StoredBytes(Block block, int index, long offset, int bytes, History history, out Expr? value, bool needValue = true)
    {
        value = null;
        if (bytes <= 0 || offset > long.MaxValue - bytes) return false;
        var budget = ReachBudget;
        var at = offset;
        var end = offset + bytes;
        Stack<(long At, long End)>? pending = null;
        while (true)
        {
            var count = (int)(end - at);
            var reach = Reach(block, index, at, count, history, ref budget);
            if (reach.Complete)
            {
                if (needValue)
                {
                    if (CommonStoredValue(reach.Stores, at, count * 8, history == History.UnpublishedLocal || count != bytes) is not { } piece) return false;
                    value = count == bytes ? piece : Fold.Insert(value ?? Expr.C(0, bytes * 8), piece, (int)(at - offset) * 8);
                }
                if (pending is null || !pending.TryPop(out var next)) return true;
                (at, end) = next;
                continue;
            }
            // 只按确切相交写入的物理边界切分，并重新核对两侧的完整范围。未知改写不能充当分界。
            if (reach.Clobber is not Store store || Slot(store.Target) is not { } start
                || store.Value.Width <= 0 || store.Value.Width % 8 != 0 || start > long.MaxValue - store.Value.Width / 8
                || needValue && pending is null && history != History.UnpublishedLocal && !Private(offset, bytes)) return false;
            var boundary = start > at ? start : start + store.Value.Width / 8;
            if (boundary <= at || boundary >= end) return false;
            (pending ??= new()).Push((boundary, end));
            end = boundary;
            if (history == History.AllEdges) history = History.NormalEdges;
        }
    }

    internal bool Preserves(Stmt statement, long offset, int bytes) => !pointersExhausted && bytes > 0
        && !Kill(statement, offset, bytes, out _);

    private bool Private(long offset, int bytes) => ContainsAllocatedLocal(offset, bytes) && !Escaped(offset, bytes);

    private bool Kill(Stmt statement, long offset, int bytes, out Store? definite, StatementPoint? scoped = null)
    {
        bool IsPrivate() => Private(offset, bytes) || scoped is { } point && AllocatedAt(point, offset, bytes);
        definite = null;
        if (statement is OrderedAccess { Order: MemoryOrder.Release } && !IsPrivate()) return true;
        if (statement.MemoryWrite is { } write)
        {
            var width = TouchedBytes(write.Width);
            if (Slot(write.Address) is { } exact)
            {
                if (!FrameOffsets.Overlaps(exact, width, offset, bytes)) return false;
                if (statement is Store store && width is { } whole && write.Width % 8 == 0
                    && MemoryRange.FrameBytes(exact, whole).OffsetOf(MemoryRange.FrameBytes(offset, bytes)) is not null) definite = store;
                return true;
            }
            if (Targets(write.Address).Any(t => FrameOffsets.Overlaps(t, width, offset, bytes)) || IndexedRoots(write.Address).Any()) return true;
            return !IsPrivate();
        }
        switch (statement)
        {
            case Call call:
                if (MayUseStackArgument(call, offset, bytes)) return true;
                if (function.CallShadowSpaceSize > 0
                    && (call.Op is null || call.Op.Kind is OpKind.Import or OpKind.Export)
                    && call.StackPointer is { } shadowSp && Slot(shadowSp) is { } callSp
                    && FrameOffsets.Overlaps(callSp, function.CallShadowSpaceSize, offset, bytes)) return true;
                if (ranges.TryGetValue(call.Site, out var used)
                    && used.Any(r => (r.Access & MemoryAccess.Write) != 0 && r.Touches(offset, bytes))) return true;
                return calls.WritesEscaped(call) && !IsPrivate();
            case OrderedAccess { Order: MemoryOrder.AcquireRCsc or MemoryOrder.AcquireRCpc }:
            case Fence { Kind: FenceKind.FullMemory }:
                return !IsPrivate();
            case Fence or Opaque:
                return true;
            default:
                return false;
        }
    }

    private static int? TouchedBytes(int bits) => bits > 0 ? (bits - 1) / 8 + 1 : null;

    // ---- 指向关系 ----

    private void SolvePointers()
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var statement in statements)
            {
                if (pointersExhausted) return;
                switch (statement)
                {
                    case Define { Target.Width: 64 } define:
                        changed |= fixedSlots.Learn(define);
                        changed |= Add(pointsTo, define.Target, Points(define.Value));
                        changed |= Add(indexed, define.Target, IndexedRoots(define.Value));
                        break;
                    case Phi { Target.Width: 64 } phi:
                        changed |= fixedSlots.Learn(phi);
                        foreach (var source in phi.Sources)
                        {
                            if (pointsTo.TryGetValue(source, out var incoming)) changed |= Add(pointsTo, phi.Target, incoming.ToArray());
                            if (indexed.TryGetValue(source, out var roots)) changed |= Add(indexed, phi.Target, roots.ToArray());
                        }
                        break;
                    case OrderedAccess { Width: 64, Defined: { } result } read:
                        changed |= Add(pointsTo, result, HeldAt(read.Pointer).ToArray());
                        break;
                    case var store when store.MemoryWrite is { Width: 64, Value.Width: 64 } write:
                        var values = Points(write.Value).ToArray();
                        if (values.Length > 0)
                            foreach (var slot in Points(write.Address).ToArray()) changed |= Add(held, slot, values);
                        break;
                }
            }
        }
    }

    private bool Add<TKey>(Dictionary<TKey, HashSet<long>> sets, TKey key, IEnumerable<long> values) where TKey : notnull
    {
        var changed = false;
        foreach (var value in values)
        {
            if (!sets.TryGetValue(key, out var set)) sets[key] = set = [];
            changed |= set.Add(value);
            // φ 的回边可能反复给帧指针加常数，偏移集合无界。停止并放弃整个模型的来源/未观察证明。
            if (set.Count > PointerAlternatives) { pointersExhausted = true; break; }
        }
        return changed;
    }

    private IEnumerable<long> HeldAt(Expr pointer) => Points(pointer).SelectMany(s => held.TryGetValue(s, out var values) ? values : []);

    private IEnumerable<long> Points(Expr expression) => expression switch
    {
        FrameAddress frame => [frame.Offset],
        Use { Width: 64 } use => pointsTo.TryGetValue(use.Variable, out var set) ? set : [],
        Binary { Op: BinOp.Add, Right: Const c } add => Points(add.Left).Select(o => o + c.Signed),
        Binary { Op: BinOp.Add, Left: Const c } add => Points(add.Right).Select(o => o + c.Signed),
        Binary { Op: BinOp.Sub, Right: Const c } sub => Points(sub.Left).Select(o => o - c.Signed),
        Select select => Points(select.True).Concat(Points(select.False)),
        Load { Width: 64 } load => HeldAt(load.Address),
        _ => [],
    };

    /// <summary>帧地址加变量下标后的起始偏移；常量位移也作用于可能访问的范围。</summary>
    private IEnumerable<long> IndexedRoots(Expr expression) => expression switch
    {
        Use { Width: 64 } use => indexed.TryGetValue(use.Variable, out var set) ? set : [],
        Select select => IndexedRoots(select.True).Concat(IndexedRoots(select.False)),
        Binary { Op: BinOp.Add, Right: Const c } add => IndexedRoots(add.Left).Select(o => o + c.Signed),
        Binary { Op: BinOp.Sub, Right: Const c } sub => IndexedRoots(sub.Left).Select(o => o - c.Signed),
        Binary { Op: BinOp.Add, Left: Const c } add => IndexedRoots(add.Right).Select(o => o + c.Signed),
        Binary { Op: BinOp.Add, Right: not Const } add when Points(add.Left).Any() && !Points(add.Right).Any() => Points(add.Left),
        Binary { Op: BinOp.Add, Left: not Const } add when Points(add.Right).Any() && !Points(add.Left).Any() => Points(add.Right),
        _ => [],
    };

    /// <summary>向下的动态分配：起点减去按 16 字节对齐的 32 位无符号大小。结果位于起点之下，不覆盖固定帧。</summary>
    private bool DynamicAllocation(Expr expression, out Expr? size)
    {
        size = null;
        if (expression is not Binary { Op: BinOp.Sub } sub) return false;
        if (FrameOffsets.AlignedSize(sub.Right, Local) is not Ir.Convert { Kind: ConvKind.ZeroExtend, Width: 64, Operand.Width: 32 }) return false;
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
            case OrderedAccess { Stored: null } read:
                // 仅使用地址读内存不会把地址本身泄露给其他线程。
                ReadAddress(read.Pointer);
                break;
            case var store when store.MemoryWrite is { } write:
                if (IndexedRoots(write.Address).Any()) WalkIndex(write.Address);
                else if (!Points(write.Address).Any()) Walk(write.Address, true);
                Walk(write.Value, Slot(write.Address) is null);
                break;
            case Call call:
                Walk(call.Target, true);
                if (call.DelegateReceiver is { } receiver) Walk(receiver, true);
                for (var i = 0; i < call.Arguments.Length; i++)
                {
                    var argument = call.Arguments[i];
                    var targets = Targets(argument);
                    var roots = IndexedRoots(argument).Distinct().ToArray();
                    if (targets.Count == 0 && roots.Length == 0) { Walk(argument, true); continue; }
                    var use = calls.Argument(call, i);
                    if (!ranges.TryGetValue(call.Site, out var used)) ranges[call.Site] = used = [];
                    void Observe(long offset, int size)
                    {
                        if (use.Retained) escaped.Add((offset, size < 0 ? null : size));
                        else if (use.Access != MemoryAccess.None) used.Add(new(offset, size, use.Access));
                    }
                    foreach (var target in targets) Observe(target, use.Size);
                    // 浮动起点的有限访问仍可能落在基址之上的任意位置。
                    foreach (var root in roots) Observe(root, -1);
                    Walk(argument, false);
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
                ReadAddress(load.Address);
                if (consumed) Escape(load);
                break;
            case FrameAddress or Use:
                if (consumed) Escape(expression);
                break;
            case Binary when IndexedRoots(expression).Any():
                if (consumed) Escape(expression);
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

    private void ReadAddress(Expr address)
    {
        if (Points(address).Any())
            foreach (var at in Points(address)) loaded.Add(at);
        else if (IndexedRoots(address).Any()) WalkIndex(address);
        else Walk(address, true);
    }

    /// <summary>下标地址只检查下标本身。</summary>
    private void WalkIndex(Expr address)
    {
        switch (address)
        {
            case Binary { Op: BinOp.Add or BinOp.Sub, Right: Const } offset:
                WalkIndex(offset.Left);
                break;
            case Binary { Op: BinOp.Add, Left: Const } offset:
                WalkIndex(offset.Right);
                break;
            case Binary { Op: BinOp.Add } add:
                Walk(Points(add.Left).Any() ? add.Right : add.Left, true);
                break;
        }
    }

    private void Escape(Expr expression)
    {
        foreach (var target in Points(expression).Concat(IndexedRoots(expression))) escaped.Add((target, null));
    }

    /// <summary>调用可读取或覆盖其栈实参区；只有确定 SP 和范围时才能排除相交。</summary>
    private bool MayUseStackArgument(Call call, long offset, int bytes)
    {
        var size = calls.StackRead(call);
        return size != 0 && (call.StackPointer is not { } pointer || Slot(pointer) is not { } sp || FrameOffsets.Overlaps(sp, size, offset, bytes));
    }

    private bool ReadsOnStack(Call call, long offset, int bytes)
    {
        if (call.StackPointer is not { } pointer) return false;
        var read = calls.StackRead(call);
        return Points(pointer).Any(sp => FrameOffsets.Overlaps(sp, read, offset, bytes));
    }

    /// <summary>栈槽中的地址：槽本身可被观察，或可能作为未读取的栈实参传出时，其中的地址也逃逸。</summary>
    private void SolveEscapes()
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        var done = new HashSet<long>();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (slot, values) in held)
            {
                if (done.Contains(slot)) continue;
                var observed = Escaped(slot, 8) || !loaded.Contains(slot) && statements.Any(c => ReadsOnStack(c, slot, 8))
                    || ranges.Values.Any(used => used.Any(r => r.Touches(slot, 8)));
                if (!observed) continue;
                done.Add(slot);
                foreach (var value in values) escaped.Add((value, null));
                changed = true;
            }
        }
    }
}

/// <summary>私有帧内存的转发：读取在每条路径上都来自同值的完整写入时，改写为该值；不再被观察的写入随之删除。</summary>
public static class FrameForwarding
{
    private const int Rounds = 8;

    public static bool Run(MachineFunction function, IFrameCallEffects calls)
    {
        var any = false;
        for (var round = 0; round < Rounds; round++)
        {
            var model = new FrameModel(function, calls);
            var changed = false;
            foreach (var block in function.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                {
                    var statement = block.Statements[i];
                    if (!ExprMap.Operands(statement).SelectMany(ExprMap.Walk).Any(e => e is Load)) continue;
                    var index = i;
                    var forwarded = false;
                    var rewritten = ExprMap.MapOperands(statement, operand => Fold.Simplify(ExprMap.Map(operand, e =>
                    {
                        if (e is not Load load || Forward(model, block, index, load) is not { } value) return null;
                        forwarded = true;
                        return value;
                    })));
                    if (!forwarded) continue;
                    block.Statements[i] = rewritten;
                    changed = true;
                }
            foreach (var block in function.Blocks)
                changed |= block.Statements.RemoveAll(s => s is Store { Value.Width: > 0 } store && store.Value.Width % 8 == 0 && model.Slot(store.Target) is { } slot
                    && model.ContainsAllocatedLocal(slot, store.Value.Width / 8) && IncomingValues.Pure(store.Value) && model.Unobserved(slot, store.Value.Width / 8)) > 0;
            if (!changed) break;
            any = true;
        }
        return any;
    }

    private static Expr? Forward(FrameModel model, Block block, int index, Load load)
    {
        return model.Slot(load.Address) is { } slot ? model.StoredValue(block, index, slot, load.Width) : null;
    }
}

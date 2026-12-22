using Cpp2CS.Recovery.Memory;

namespace Cpp2CS.Idioms;

/// <summary>
/// 函数里的活动异常栈（il2cpp::utils::ExceptionSupportStack）：异常对象的数组，后面紧跟 32 位的长度。进入 catch 时压入捕获到的异常，top() 读长度减一处。
/// 识别只看写入的值：压入的都读自 __cxa_begin_catch 给出的包装。stackalloc 与 fixed 缓冲区里放不下对象引用，不会认错；
/// 结构体里相邻的几个引用字段也能按下标写入捕获到的异常，从写法上分不出来。因此传出去的地址按它能访问的范围判断，不凭“它是独立的对象”排除。
/// </summary>
internal sealed class ActiveExceptionStacks
{
    /// <summary>以帧地址为基址的地址，常量都并入 Root。Varies 表示还有变量部分，它恰好是元素大小乘下标时 Index 为下标。</summary>
    internal readonly record struct Place(long Root, bool Varies, Expr? Index);

    /// <summary>加法各项之和。Other 表示其中还有帧地址、常量和唯一一个“下标 × 8”以外的项。</summary>
    private readonly record struct Sum(bool Frame, long Offset, Expr? Index, bool Other);

    /// <summary>值的一个来源。Wrapper 区分变量里是异常对象，还是指向 Il2CppExceptionWrapper 的指针。</summary>
    private readonly record struct Source(Variable Variable, bool Wrapper);

    private readonly MachineFunction function;
    private readonly IFrameCallEffects effects;
    private readonly Dictionary<Variable, (Block Block, Stmt Statement)> origins = [];
    private readonly Dictionary<Variable, Sum> sums = [];
    private readonly Dictionary<long, List<(Store Store, bool Varies)>> writes = [];
    private readonly List<(long Start, int Bytes)> reads = [];
    private readonly HashSet<long> indexedReads = [];
    private readonly List<Expr> indexes = [];
    /// <summary>作为值出现的帧地址：传给调用、存入内存或进入合流。</summary>
    private readonly HashSet<long> exposed = [];
    /// <summary>内容可能被读到的位置。</summary>
    private readonly HashSet<long> observed = [];
    /// <summary>不会是异常栈元素的位置：放着长度，或者只有不足 8 字节的读写。</summary>
    private readonly HashSet<long> foreign = [];
    /// <summary>已提升、又放得下异常对象的单元：对它们的写入已经是 SSA 值，在语句里看不见。</summary>
    private readonly List<Cell> hidden = [];
    /// <summary>各块写过哪些这样的单元。没有人用的定义已经删去，只留下所在的块，块内的先后不可知。</summary>
    private readonly Dictionary<Block, List<Cell>> unseen = [];
    /// <summary>地址不是帧地址算式的读取：经合流、选择或内存得到的指针也可能指向这里。</summary>
    private readonly List<Load> pointed = [];
    private readonly Dictionary<long, long> ends = [];
    private readonly Dictionary<long, bool> stacks = [];
    private readonly Dictionary<Source, bool> caught = [];
    private FrameModel? model;

    /// <param name="layout">内存提升之后运行时的单元划分；提升之前为 null，全部读写都还在语句里。</param>
    public ActiveExceptionStacks(MachineFunction function, IFrameCallEffects effects, MemoryLayout? layout = null)
    {
        this.function = function;
        this.effects = effects;
        foreach (var block in function.Blocks)
            foreach (var statement in block.Statements)
                switch (statement)
                {
                    case Define define:
                        origins[define.Target] = (block, define);
                        break;
                    case Phi phi:
                        origins[phi.Target] = (block, phi);
                        break;
                    case Call call:
                        foreach (var result in call.Defines.OfType<Variable>()) origins[result] = (block, call);
                        break;
                }
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements)) Collect(statement);
        // 同一段栈在不同的生存期里可以各有用途：别处按窄宽度用过，这里仍可能是元素。
        foreign.ExceptWith(reads.Where(r => r.Bytes >= 8).Select(r => r.Start));
        CollectLengths(layout);
        foreach (var cell in layout?.Cells ?? [])
        {
            if (!cell.Promoted || cell.Space != LocalSpace.Frame) continue;
            observed.Add(cell.Start);
            if (cell.Size < 8) foreign.Add(cell.Start);
            else hidden.Add(cell);
        }
        if (hidden.Count == 0) return;
        foreach (var block in function.Blocks)
            foreach (var statement in block.Statements)
                if (statement is Define define) Note(block, define.Target);
                else if (statement is Call call)
                    foreach (var result in call.Defines.OfType<Variable>()) Note(block, result);
        foreach (var (block, define) in function.Dead) Note(block, define.Target);

        void Note(Block block, Variable target)
        {
            if (layout?.Of(target.Storage) is not { } cell || !hidden.Contains(cell)) return;
            if (!unseen.TryGetValue(block, out var cells)) unseen[block] = cells = [];
            cells.Add(cell);
        }
    }

    /// <summary>没有 catch 就没有异常栈，不必收集访问。</summary>
    public static bool Possible(MachineFunction function) => function.Blocks.Any(b => b.Statements.Any(s => s is Call { Op.Kind: OpKind.BeginCatch }));

    private FrameModel Model => model ??= new FrameModel(function, effects);

    // ---- 地址 ----

    /// <summary>栈数组的字节偏移对应的下标：元素大小为 8，左移三位与乘八是同一种寻址。不是这种形式时为 null。</summary>
    private static Expr? Element(Expr offset) => offset is Binary { Op: BinOp.Shl, Left: var shifted, Right: Const { Value: 3 } } ? shifted
        : offset is Binary { Op: BinOp.Mul, Left: var scaled, Right: Const { Value: 8 } } ? scaled : null;

    /// <summary>变量的定义值；合流、调用结果和入口值没有。</summary>
    public Expr? Value(Variable variable) => origins.TryGetValue(variable, out var origin) && origin.Statement is Define define ? define.Value : null;

    /// <summary>复制与运算展开到读取为止：同一位置的两次读取不一定相等，保留为各自的 SSA 变量。</summary>
    public Expr Expand(Expr expression) => ExprMap.Map(expression, e => e is Use use && Value(use.Variable) is { } value
        && !ExprMap.Walk(value).Any(part => part is Load) ? Expand(value) : null);

    /// <summary>位移可以加在任何一层，也可以单独定义，按加法各项合并之后才是同一种形式。</summary>
    public Place? At(Expr address) => Terms(address) is { Frame: true } sum
        ? new Place(sum.Offset, sum.Other || sum.Index is not null, sum.Other ? null : sum.Index) : null;

    private Sum Terms(Expr expression)
    {
        switch (expression)
        {
            case Const constant:
                return new Sum(false, constant.Signed, null, false);
            case FrameAddress frame:
                return new Sum(true, frame.Offset, null, false);
            case Binary { Op: BinOp.Add, Width: 64 } add:
                var (left, right) = (Terms(add.Left), Terms(add.Right));
                return new Sum(left.Frame || right.Frame, left.Offset + right.Offset, left.Index ?? right.Index,
                    left.Other || right.Other || left.Index is not null && right.Index is not null);
            case Use { Width: 64 } use when Value(use.Variable) is { } value:
                if (!sums.TryGetValue(use.Variable, out var known)) sums[use.Variable] = known = Terms(value);
                return known;
            default:
                return Element(expression) is { } index ? new Sum(false, 0, index, false) : new Sum(false, 0, null, true);
        }
    }

    // ---- 访问 ----

    private void Collect(Stmt statement)
    {
        foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>())
        {
            if (At(load.Address) is not { } place)
            {
                Expose(load.Address);
                pointed.Add(load);
                continue;
            }
            observed.Add(place.Root);
            if (place.Index is { } index) indexes.Add(index);
            if (place.Varies) indexedReads.Add(place.Root);
            else
            {
                reads.Add((place.Root, load.Width / 8));
                if (load.Width < 64) foreign.Add(place.Root);
            }
        }
        switch (statement)
        {
            // 地址的定义不是使用，它的每处使用各自分类。
            case Define define when At(define.Value) is not null:
                break;
            case Phi phi:
                foreach (var source in phi.Sources) Expose(new Use(source, source.Width));
                break;
            case Store store:
                if (At(store.Target) is { } target)
                {
                    if (!writes.TryGetValue(target.Root, out var stores)) writes[target.Root] = stores = [];
                    stores.Add((store, target.Varies));
                    if (target.Index is { } depth) indexes.Add(depth);
                    if (!target.Varies && store.Value.Width < 64) foreign.Add(target.Root);
                }
                else Expose(store.Target);
                Expose(store.Value);
                break;
            case Call call:
                // SP 不是传出去的地址，数组可以就在 SP 处。
                foreach (var operand in ExprMap.Operands(call with { StackPointer = null })) Expose(operand);
                break;
            default:
                foreach (var operand in ExprMap.Operands(statement)) Expose(operand);
                break;
        }
    }

    /// <summary>下标读自哪些位置，那里放的是长度。只沿复制、加减和合流追：选择的条件、读取的地址里出现的不是下标本身。</summary>
    private void CollectLengths(MemoryLayout? layout)
    {
        var pending = new Stack<Expr>(indexes);
        var seen = new HashSet<Variable>();
        while (pending.TryPop(out var part))
            switch (part)
            {
                case Load { Address: FrameAddress length }:
                    foreign.Add(length.Offset);
                    break;
                case Ir.Convert converted:
                    pending.Push(converted.Operand);
                    break;
                case Extract extracted:
                    pending.Push(extracted.Operand);
                    break;
                case Binary { Op: BinOp.Add or BinOp.Sub } sum:
                    pending.Push(sum.Left);
                    pending.Push(sum.Right);
                    break;
                case Use use when seen.Add(use.Variable):
                    if (layout?.Of(use.Variable.Storage) is { } cell && cell.Space == LocalSpace.Frame) foreign.Add(cell.Start);
                    if (!origins.TryGetValue(use.Variable, out var origin)) break;
                    if (origin.Statement is Define define) pending.Push(define.Value);
                    else if (origin.Statement is Phi phi)
                        foreach (var source in phi.Sources) pending.Push(new Use(source, source.Width));
                    break;
            }
    }

    private void Expose(Expr expression)
    {
        if (expression is Load) return;
        if (At(expression) is { } place)
        {
            observed.Add(place.Root);
            exposed.Add(place.Root);
            return;
        }
        foreach (var child in ExprMap.Children(expression)) Expose(child);
    }

    /// <summary>按下标写入的各个基址。</summary>
    public IEnumerable<long> IndexedWrites => writes.Where(w => w.Value.Any(s => s.Varies)).Select(w => w.Key);

    /// <summary>[start, end) 内有地址作为值传了出去。</summary>
    public bool Exposed(long start, long end) => exposed.Any(p => p >= start && p < end);

    /// <summary>[start, end) 内可能有已提升的元素。</summary>
    public bool Hidden(long start, long end) => hidden.Any(c => c.Start < end && start < c.End);

    /// <summary>这个块里有对已提升的元素的写入。</summary>
    public bool Unseen(Block block, long buffer) => unseen.TryGetValue(block, out var cells) && cells.Any(c => c.Start < End(buffer) && buffer < c.End);

    /// <summary>
    /// 数组的内容还可能被读到：读取盖住它的起点，带下标的读取以它为基址，或者有地址传了出去。
    /// top() 的下标是长度减一，基址可能折叠到更低的地址。从下方传出的地址看它能访问到哪里。
    /// </summary>
    public bool Observed(long buffer)
    {
        if (Exposed(buffer, buffer + 8) || reads.Any(r => r.Start <= buffer && buffer < r.Start + r.Bytes)
            || indexedReads.Any(r => r >= buffer - 16 && r <= buffer)) return true;
        var bytes = Bytes(buffer, Above(buffer));
        return Model.ReadIndirectly(buffer, bytes) || pointed.Any(load => Model.Reads(load, buffer, bytes));
    }

    /// <summary>数组起点之上第一个内容可能被读到的位置。</summary>
    public long Above(long buffer) => Next(observed, buffer);

    /// <summary>数组最远到哪里：它连续存放，止于起点之上第一个不会是元素的位置，通常就是长度。</summary>
    public long End(long buffer)
    {
        if (!ends.TryGetValue(buffer, out var end)) ends[buffer] = end = Next(foreign, buffer);
        return end;
    }

    /// <summary>入口 SP 以下的局部不跨过入口 SP，那之上的位置与它无关。</summary>
    private static long Next(HashSet<long> positions, long buffer)
    {
        var ceiling = buffer < 0 ? 0 : long.MaxValue;
        return positions.Where(p => p > buffer && p < ceiling).DefaultIfEmpty(ceiling).Min();
    }

    private static int Bytes(long start, long end) => (int)Math.Min(end - start, int.MaxValue);

    /// <summary>
    /// 语句可能改写异常栈的元素；给出下标时，只问这个下标的元素。压入的下标就是长度，基址最多折叠到低一格的地址。
    /// 已提升的元素的写入不在这里，见 <see cref="Unseen"/>。
    /// </summary>
    public bool MayWrite(Stmt statement, long buffer, Expr? index = null) => statement switch
    {
        Store store when At(store.Target) is { } target => target.Root < End(buffer)
            && (target.Varies ? target.Root >= buffer - 8 && !(index is not null && Apart(store, target, buffer, index)) : target.Root + store.Value.Width / 8 > buffer),
        // 经别的指针写入和调用，只能通过传出去的地址到达这里。
        Store or Call or Opaque => Model.MayWrite(statement, buffer, Bytes(buffer, End(buffer))),
        OrderedAccess { Stored: not null } => Model.Escaped(buffer, Bytes(buffer, End(buffer))),
        _ => false,
    };

    /// <summary>这块固定偏移的内存可能被语句改写。</summary>
    public bool MayOverwrite(Stmt statement, long offset, int bytes) => Model.MayWrite(statement, offset, bytes);

    /// <summary>写入的是另一个元素：两个下标是同一个变量加上不同的常量。</summary>
    private bool Apart(Store store, Place target, long buffer, Expr index) => target.Index is { } written && store.Value.Width <= 64 && (target.Root - buffer) % 8 == 0
        && Split(Expand(written)) is var (left, shift) && Split(Expand(index)) is var (right, offset)
        && left == right && unchecked(shift + (uint)((target.Root - buffer) / 8)) != offset;

    /// <summary>下标拆成变量加常量，只算低 32 位：长度是 32 位的，扩展、截断和加减都不影响这一段。</summary>
    private static (Variable Base, uint Offset)? Split(Expr index)
    {
        var offset = 0u;
        while (true)
            switch (index)
            {
                case Ir.Convert { Kind: ConvKind.SignExtend or ConvKind.ZeroExtend or ConvKind.Truncate, Width: >= 32, Operand: { Width: >= 32 } operand }:
                    index = operand;
                    break;
                case Binary { Op: BinOp.Add, Width: >= 32, Right: Const added } sum:
                    offset = unchecked(offset + (uint)added.Value);
                    index = sum.Left;
                    break;
                case Binary { Op: BinOp.Sub, Width: >= 32, Right: Const removed } difference:
                    offset = unchecked(offset - (uint)removed.Value);
                    index = difference.Left;
                    break;
                case Use { Width: >= 32 } use:
                    return (use.Variable, offset);
                default:
                    return null;
            }
    }

    // ---- 基址 ----

    /// <summary>读取以 root 为基址时，它读的是从哪里开始的异常栈，变量部分还要加上多少才是下标：top() 的减一可能折叠进基址。</summary>
    public (long Buffer, int Initial)? Base(long root)
    {
        if (Holds(root)) return (root, 0);
        return Holds(root + 8) ? (root + 8, -1) : null;
    }

    /// <summary>
    /// 下标为 -1 时读的是空栈，内容未定义。减一折叠进基址、下面一格又有写入时不成立：
    /// 那里可能是别的局部，也可能是下标带偏移的另一种数组的第一个元素，分不出来。
    /// </summary>
    public bool Vacant(long buffer, int initial) => initial == 0 || !writes.ContainsKey(buffer - 8);

    // ---- 来历 ----

    /// <summary>
    /// 从 buffer 开始的是异常栈：压入的都是捕获到的异常，而且确实压入过。
    /// 带下标的写入都算压入，写常量的也算：清零只写固定槽，按下标写常量的是另一个数组，只是位移并进基址之后碰巧落在这里。
    /// 有带下标的压入就定下了这段栈的用途；没有时，固定槽上清零以外的写入要全部符合，否则那里可能是别的局部。
    /// </summary>
    public bool Holds(long buffer)
    {
        if (stacks.TryGetValue(buffer, out var known)) return known;
        var stored = writes.GetValueOrDefault(buffer) ?? [];
        var pushes = stored.Any(w => w.Varies) ? stored.Where(w => w.Varies).ToArray() : stored.Where(w => w.Store.Value is not Const).ToArray();
        return stacks[buffer] = pushes.Length > 0 && pushes.All(w => Direct(w.Store.Value, false) is { } source && Caught(source));
    }

    /// <summary>
    /// 沿复制、合流、栈槽暂存和类型判断追到全部来源，每一个都到达 __cxa_begin_catch 才成立。
    /// 先走完能追到的变量，再把不成立的传回用到它的变量：每个变量只追一次，环也不必重走。
    /// </summary>
    private bool Caught(Source root)
    {
        if (caught.TryGetValue(root, out var known)) return known;
        var uses = new Dictionary<Source, List<Source>>();
        var refuted = new Stack<Source>();
        var pending = new Stack<Source>([root]);
        caught[root] = true;
        while (pending.TryPop(out var source))
        {
            if (Inputs(source) is not { } inputs)
            {
                caught[source] = false;
                refuted.Push(source);
                continue;
            }
            foreach (var input in inputs)
            {
                if (uses.TryGetValue(input, out var users))
                {
                    users.Add(source);
                    continue;
                }
                uses[input] = [source];
                if (caught.TryAdd(input, true)) pending.Push(input);
                else if (!caught[input]) refuted.Push(input);
            }
        }
        while (refuted.TryPop(out var source))
            foreach (var user in uses.GetValueOrDefault(source) ?? [])
                if (caught[user])
                {
                    caught[user] = false;
                    refuted.Push(user);
                }
        return caught[root];
    }

    /// <summary>变量的值由哪些来源给出；已经是 __cxa_begin_catch 的结果时为空，不是异常对象的传递时为 null。</summary>
    private IEnumerable<Source>? Inputs(Source source)
    {
        if (!origins.TryGetValue(source.Variable, out var origin)) return null;
        switch (origin.Statement)
        {
            case Call { Op.Kind: OpKind.BeginCatch } when source.Wrapper:
                return [];
            // 类型判断成立之后的使用改读判断的结果，仍是同一个对象。
            case Call { Op.Kind: OpKind.IsInst, Arguments: [Use { Width: 64 } tested, ..] } when !source.Wrapper:
                return [new Source(tested.Variable, false)];
            case Phi phi:
                return phi.Sources.Select(s => new Source(s, source.Wrapper));
            case Define { Value: Load { Width: 64, Address: FrameAddress slot } }:
                return Spilled(origin.Block, source, slot.Offset);
            case Define define when Direct(define.Value, source.Wrapper) is { } copied:
                return [copied];
            default:
                return null;
        }
    }

    /// <summary>复制，或经包装读出其中的异常对象（它是包装的第一个字段）。</summary>
    private static Source? Direct(Expr value, bool wrapper) => value switch
    {
        Use { Width: 64 } use => new Source(use.Variable, wrapper),
        Load { Width: 64, Address: Use { Width: 64 } holder } when !wrapper => new Source(holder.Variable, true),
        _ => null,
    };

    /// <summary>经栈槽暂存或合流的值：到达读取的写入就是它的来源。</summary>
    private Source[]? Spilled(Block block, Source loaded, long slot)
    {
        var reach = Model.Reach(block, block.Statements.FindIndex(s => s is Define define && define.Target == loaded.Variable), slot, 8);
        var saved = reach.Stores.Select(s => Direct(s.Value, loaded.Wrapper)).OfType<Source>().ToArray();
        return reach.Complete && saved.Length == reach.Stores.Count ? saved : null;
    }
}

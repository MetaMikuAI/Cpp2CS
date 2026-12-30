using Cpp2CS.Ir;
using System.Collections.Immutable;

namespace Cpp2CS.Recovery.Inlining;

internal enum JointMode { Discovery, Validation }

/// <summary>一条联合路径：两侧状态与共享的路径条件、事件序号。</summary>
internal sealed class JointPath
{
    public required SideState A { get; set; }
    public required SideState B { get; set; }
    public ImmutableList<Term> Phi { get; set; } = [];
    public int Serial { get; set; }
    /// <summary>复核中第一次在同一块入口未收敛的原因（之后继续执行，可能在更后面收敛）。</summary>
    public string? Divergence { get; set; }
    /// <summary>复核：自上一对对应的事件以来，各侧到过的未改动块入口与当时的状态。</summary>
    public ImmutableDictionary<ulong, SideState> SeenA { get; set; } = ImmutableDictionary<ulong, SideState>.Empty;
    public ImmutableDictionary<ulong, SideState> SeenB { get; set; } = ImmutableDictionary<ulong, SideState>.Empty;
    /// <summary>发现：模板停在其上的可展开事件（调用点）；没有时为 null。</summary>
    public (Program Program, int Unit, int Op)? Waiting { get; set; }
    /// <summary>发现：模板上一次推进时所在的停点，与当时调用方轨迹的长度。</summary>
    public (int Depth, Program? Program, int Unit, int Op) Mark { get; set; }
    public int Since { get; set; }
    /// <summary>发现：模板的返回路径的标识，模板返回时给出；返回之后调用方再分叉出来的路径与它相同。</summary>
    public object? Returned { get; set; }
    /// <summary>发现：模板在这个真实调用之前都对得上，到它这里对不上；Ending：它之后只有抛出。</summary>
    public (MethodRef Method, bool Ending)? Blocked { get; set; }
    /// <summary>最近一对对应的事件（调用方一侧）。</summary>
    public EventInfo? Last { get; set; }
    /// <summary>发现：路径因等待而失败（模板停着时调用方绕回，或路径预算用尽），不是因为两侧不对应。</summary>
    public bool Stalled { get; set; }
    /// <summary>新鲜局部单元的一一对应（A 侧单元根 → B 侧单元根，及其逆映射）。</summary>
    public ImmutableDictionary<Term, Term> CellMap { get; set; } = ImmutableDictionary.Create<Term, Term>(ReferenceEqualityComparer.Instance);
    public ImmutableDictionary<Term, Term> CellMapInverse { get; set; } = ImmutableDictionary.Create<Term, Term>(ReferenceEqualityComparer.Instance);
    /// <summary>发现：模板自己的检查加进 Φ 的文字。每次分叉都加，很少去查，所以用链表。</summary>
    public ImmutableStack<Term> Asked { get; set; } = ImmutableStack<Term>.Empty;
    /// <summary>两侧一起进入过的环（各在哪一帧里），与进入时的情形。</summary>
    public ImmutableDictionary<(int A, int B, LoopPair Pair), (Turn A, Turn B)> Turns { get; set; } = ImmutableDictionary<(int, int, LoopPair), (Turn, Turn)>.Empty;
    /// <summary>只在一侧有的环走过的圈数。</summary>
    public int Alone { get; set; }
    public JointPath Clone() => new()
    {
        A = A.Clone(), B = B.Clone(), Phi = Phi, Serial = Serial, Divergence = Divergence, SeenA = SeenA, SeenB = SeenB,
        Waiting = Waiting, Mark = Mark, Since = Since, Returned = Returned, Last = Last, Blocked = Blocked, Turns = Turns, Alone = Alone, Asked = Asked, CellMap = CellMap, CellMapInverse = CellMapInverse,
    };
}

/// <summary>两侧同时走到的一对环的头。</summary>
internal readonly record struct LoopPair(Program A, ulong HeaderA, Program B, ulong HeaderB);

/// <summary>
/// 进入环时一侧的情形：环里没有改写的局部、已初始化的类型、私有的存储单元，和（环里不动公共存储时）存储的内容。走回来时与它相同，才是同一次进入的下一圈；
/// 离开过这个环、改了别的局部再进来的不是。
/// </summary>
internal sealed record Turn(ImmutableDictionary<Variable, Term> Env, Term[] Arguments, ImmutableHashSet<DefinitionRef> Initialized, int Version, ImmutableList<(Term Location, Term Value)> Writes)
{
    private static readonly ImmutableHashSet<Term> None = ImmutableHashSet.Create<Term>(ReferenceEqualityComparer.Instance);
    /// <summary>
    /// 本方法自己的存储单元里是什么（写入的值，或哪一次调用留下的）。环里可以经引用改写它们，语句里看不出改的是哪一个；
    /// 只比较公共存储时，第一圈开始时的内容会被当成每一圈的。
    /// </summary>
    public ImmutableDictionary<Term, object> Cells { get; init; } = ImmutableDictionary.Create<Term, object>(ReferenceEqualityComparer.Instance);
    /// <summary>地址在别处还留着的单元：圈里交出去的，下一圈里别的调用就能改它。</summary>
    public ImmutableHashSet<Term> Open { get; init; } = None;

    public bool Same(Turn other, IEnumerable<Variable> kept, bool effects) => Initialized.SetEquals(other.Initialized)
        && Open.SetEquals(other.Open) && Cells.Count == other.Cells.Count && Cells.All(c => other.Cells.TryGetValue(c.Key, out var held) && Equals(c.Value, held))
        && Arguments.Length == other.Arguments.Length && Arguments.Zip(other.Arguments).All(p => ReferenceEquals(p.First, p.Second))
        && kept.All(v => ReferenceEquals(Env.GetValueOrDefault(v), other.Env.GetValueOrDefault(v)))
        && (effects || Version == other.Version && Writes.Count == other.Writes.Count && Writes.Zip(other.Writes).All(p => ReferenceEquals(p.First.Location, p.Second.Location) && ReferenceEquals(p.First.Value, p.Second.Value)));
}

/// <summary>
/// 各对环的头处，两侧的局部怎样对应：同一组的值相同。先按第一次进入时的值分组，走一圈回来不再相同的就分开，重新走，直到不变。
/// 分组只会变细，所以会停下来；停下来时每一圈开始与结束都满足同一个对应，对任意圈数成立。
/// </summary>
internal sealed class LoopPlan
{
    public Dictionary<LoopPair, Dictionary<(bool A, Variable Local), int>> Groups { get; } = [];
    /// <summary>上一次共同执行中分得更细了：结果建立在不成立的对应上，要重新走。</summary>
    public bool Changed { get; set; }
}

/// <summary>一条路径的结果；Vacuous 表示路径条件在绑定下自相矛盾，这条路径不存在。</summary>
internal sealed record PathOutcome(JointPath Path, string? Failure, bool Vacuous = false)
{
    public bool Success => Failure is null;
}

/// <summary>
/// 共同执行：两段程序在共享的 Φ 与 θ 下同步推进。每侧执行到下一个观察点；不可判定的分支与隐式抛出在 Φ 上分叉，
/// 两侧的分支不需要对齐；两侧都到事件时，事件必须同种、同身份、操作数相等，且此刻两侧的公共存储相等；
/// 一侧的调用与另一侧不对应时，调用在静态上唯一且有模板就展开为模板。
/// 发现模式中 A 是模板、B 是调用方，模板返回即结束（出口由发现过程选择）；复核模式中 A 是原方法体、B 是替换后的方法体，
/// 两侧在同一未改动的块入口状态相等，或同样返回、同样抛出即结束。
/// </summary>
internal sealed class Joint(Interpreter interpreter, Func<MethodRef, Program?> templates, JointMode mode)
{
    public int PathBudget { get; init; } = 256;
    public int UnfoldDepth { get; init; } = Program.UnfoldDepth;
    /// <summary>事件的方法与类型按完全相同比较，见 <see cref="Candidate.Exact"/>。</summary>
    public bool Exact { get; init; }
    /// <summary>发现：模板返回后，调用方的轨迹里是否已有出口。</summary>
    public Func<JointPath, bool>? Settled { get; init; }
    /// <summary>
    /// 发现：对单独一个真假形参的判断不与调用方的条件对齐。调用方传的可能是常量，这次判断在内联时折叠掉了，对齐会绑到不相干的条件上。
    /// </summary>
    public bool Strict { get; init; }
    /// <summary>发现：做过上述对齐；失败时可以不对齐再试。</summary>
    public bool Guessed { get; private set; }
    /// <summary>复核：两侧停在同一个可展开的调用上时也展开，不当作同一个事件。整体比较时返回值是未知量，展开后才知道每条路径上是什么。</summary>
    public bool Expand { get; init; }
    /// <summary>复核：有可展开的调用被当作同一个事件比较过；失败时可以展开再试。</summary>
    public bool Whole { get; private set; }
    /// <summary>模板里真实调用、不可访问的成员又正在其中的方法：它单独编译时没有内联，在调用方里却一起内联了。</summary>
    public IReadOnlySet<MethodRef> Opened { get; init; } = new HashSet<MethodRef>();
    /// <summary>展开过模板的这种真实调用。</summary>
    public bool Within { get; private set; }
    /// <summary>反过来：调用方里真实调用、不可访问的方法，模板单独编译时却把它内联了。两侧对不上时，调用方一侧展开它来比。</summary>
    public MethodRef? Kept { get; init; }
    /// <summary>方法体没有事件，也没有对外可见的写入。</summary>
    public Func<Program, bool>? ReadOnly { get; init; }
    /// <summary>方法只用这个引用形参（-1 为接收者）所指的内容，不拿地址本身去比较或返回。</summary>
    public Func<Program, int, bool>? OnlyContents { get; init; }
    /// <summary>模板或它内联的方法里有环：两侧的环一圈对一圈地比较。没有时调用方自己的环照旧直接走过。</summary>
    public LoopPlan? Loops { get; init; }
    /// <summary>发现：模板的形参（下标 0 为 this，i + 1 为第 i 个形参）。</summary>
    public Term[]? Formals { get; init; }
    /// <summary>发现：模板没有返回值时，它做出的值（构造函数写成的新值）。</summary>
    public Func<SideState, Term?>? Produced { get; init; }
    /// <summary>见 <see cref="Candidate.Superseded"/>：调用方改写过的初值不参加形参的绑定。</summary>
    public bool Superseded { get; init; }
    /// <summary>发现：模板中按“调用方内联了它”立即展开的调用点（前几轮失败在这些调用点上等待）。</summary>
    public IReadOnlySet<(Program, int, int)> Eager { get; init; } = new HashSet<(Program, int, int)>();
    private Solver Solver => interpreter.Solver;
    private TermTable Terms => interpreter.Terms;

    /// <summary>入口的路径条件个数：入口事实不参与对齐，只有共同执行中两侧加入的文字参与。</summary>
    private int entryLiterals;

    private const int MaxFailures = 12;

    public List<PathOutcome> Run(JointPath start, bool stopAtFailure)
    {
        entryLiterals = start.Phi.Count;
        start.A.Looping = start.B.Looping = Loops is not null;
        var outcomes = new List<PathOutcome>();
        var stack = new Stack<JointPath>();
        stack.Push(start);
        var (explored, failures) = (0, 0);
        while (stack.TryPop(out var path))
        {
            if (++explored > PathBudget)
            {
                path.Stalled = true;
                var position = $"{Side(true)}{Position(path.A)}，{Side(false)}{Position(path.B)}";
                outcomes.Add(new(path, path.Divergence is { } divergence ? $"联合路径超过预算（{position}；{divergence}）" : $"联合路径超过预算（{position}）"));
                break;
            }
            var (mark, pending) = (Solver.Mark, stack.Count);
            var outcome = Step(path, stack);
            // 绑定只由存在的路径建立。这一步合一得到的绑定使本路径的条件自相矛盾时，合一强制了这个绑定，
            // 所以在任何使各路径都成立的绑定下这条路径都不存在：撤销这一步的绑定，丢弃路径与它的分叉。
            if (mode == JointMode.Discovery && Solver.Mark != mark && Solver.Infeasible(path.Phi))
            {
                Solver.Undo(mark);
                while (stack.Count > pending) stack.Pop();
                outcomes.Add(new(path, null, true));
                continue;
            }
            if (outcome is null) continue;
            outcomes.Add(outcome);
            // 发现：条件里还有形参的路径，绑定确定之后可能并不存在，先走别的；对不上的路径已经很多时，不会是同一段代码。
            if (stopAtFailure && !outcome.Success
                && (mode != JointMode.Discovery || ++failures >= MaxFailures || !outcome.Path.Phi.Skip(entryLiterals).Any(l => l.HasFormal)))
                break;
        }
        if (mode == JointMode.Discovery)
        {
            for (var i = 0; i < outcomes.Count; i++)
                if (!outcomes[i].Success && Solver.Infeasible(outcomes[i].Path.Phi))
                    outcomes[i] = new(outcomes[i].Path, null, true);
        }
        return outcomes;
    }

    /// <summary>失败的路径若在当前绑定下不可行（绑定只增不减，之后仍不可行），这条路径不存在，不算失败。</summary>
    private PathOutcome Failed(JointPath path, string reason)
    {
        if (Solver.Infeasible(path.Phi)) return new(path, null, true);
        if (path.Divergence is { } divergence) reason = $"{reason}（此前 {divergence}）";
        // 附上共同执行中加入的路径条件（代入当前绑定），便于看出失败的是哪条路径。
        if (path.Phi.Count > entryLiterals)
        {
            var literals = string.Join("，", path.Phi.Skip(entryLiterals).Select(Solver.Apply));
            reason = $"{reason}［路径 {(literals.Length > 400 ? literals[..400] + "…" : literals)}］";
        }
        return new(path, reason);
    }

    /// <summary>推进一条路径，直到结束（返回结果）或分叉（子路径压栈，返回 null）。</summary>
    private PathOutcome? Step(JointPath path, Stack<JointPath> stack)
    {
        while (true)
        {
            var a = interpreter.Advance(path.A, path.Phi);
            if (a.Kind == StopKind.Fail) return Failed(path, $"{Side(true)}：{a.Reason}");
            if (a.Kind == StopKind.Fork) { Fork(path, a.Alternatives!, stack, true); return null; }
            if (mode == JointMode.Discovery)
            {
                var mark = path.A.Frames.Count == 0 ? (0, null, 0, 0) : (path.A.Frames.Count, path.A.Top.Program, path.A.Top.Unit, path.A.Top.Op);
                if (!Equals(mark, path.Mark)) { path.Mark = mark; path.Since = path.B.Trace.Count; }
                path.Waiting = a.Kind == StopKind.Event && Unfoldable(path, true, a.Event!) is not null ? (path.A.Top.Program, path.A.Top.Unit, path.A.Top.Op) : null;
                if (path.Waiting is { } site && Eager.Contains(site) && Unfold(path, true, a.Event!)) continue;
            }
            if (mode == JointMode.Discovery && a.Kind == StopKind.Return)
            {
                // 调用方推进到它的下一个观察点（事件、返回、抛出），续接窗口到此为止；途中的分支照常对齐、分叉。
                // 分叉之前轨迹里已有出口时不再分叉：区域止于最早的出口，之后的分支属于续接。窗口也止于回边：再走只是续接里的循环。
                var next = interpreter.Advance(path.B, path.Phi);
                // 原生代码内联的事件（已证成的内联调用、透明构造）不是观察点：展开后继续推进。
                while (next.Kind == StopKind.Event && Unfold(path, false, next.Event!) || next.Kind == StopKind.Loop && Pass(path.B)) next = interpreter.Advance(path.B, path.Phi);
                path.Returned ??= new object();
                var produced = a.Value ?? Produced?.Invoke(path.A);
                if (next.Kind == StopKind.Fork)
                {
                    // 构造出来的值里还有没绑定的形参，这处判断又可能就是模板自己做过的那一次时，走过去才看得到调用方的那一份值。
                    var settled = Settled?.Invoke(path) == true && !(a.Value is null && produced is not null && Solver.Apply(produced).HasFormal && Resembles(path, next.Alternatives!));
                    if (settled) BindAtReturn(path, produced);
                    // 分叉的条件是模板自己做过的检查时不算分叉：它已经在 Φ 里，只是写在还没有绑定的形参上。
                    if (Repeats(path, next.Alternatives!) is { } known)
                    {
                        path.Phi = path.Phi.Add(known);
                        path.B.Stop = null;
                        continue;
                    }
                    // 分叉问的正是返回值的真假时照常分叉：模板的另一条返回路径可能直接返回常量，调用方那边没有这次判断，
                    // 各路径要走过它才到得了共同的两个去向。
                    if ((!settled || Tests(a.Value, next.Alternatives!)) && Looped(path) is null) { Fork(path, next.Alternatives!, stack, false); return null; }
                }
                BindAtReturn(path, produced);
                return new(path, null);
            }
            var b = interpreter.Advance(path.B, path.Phi);
            if (b.Kind == StopKind.Fail) return Failed(path, $"{Side(false)}：{b.Reason}");
            if (b.Kind == StopKind.Fork)
            {
                // 模板停着时调用方绕回执行过的语句：区域里不能有调用方自己的循环，这条路径不成立。
                if (mode == JointMode.Discovery && Looped(path) is { } again)
                {
                    path.Stalled = true;
                    return Failed(path, $"模板停在{Describe(a)}时调用方绕回 {again.Block:x}:{again.Statement}");
                }
                Fork(path, b.Alternatives!, stack, false);
                return null;
            }
            if (Unreachable(path, a) || Unreachable(path, b)) return new(path, null, true);
            if (mode == JointMode.Validation)
            {
                if (a.Kind == StopKind.Soft && Met(path, a.Block, true) || b.Kind == StopKind.Soft && Met(path, b.Block, false)) return new(path, null);
                if (a.Kind == StopKind.Soft && b.Kind == StopKind.Soft)
                {
                    if (a.Block == b.Block)
                    {
                        if (Divergence(path, a.Block) is not { } divergence) return new(path, null);
                        path.Divergence ??= $"块 0x{a.Block:x}：{divergence}";
                    }
                    Resume(path.A, a.Block);
                    Resume(path.B, b.Block);
                    continue;
                }
                if (a.Kind == StopKind.Soft || b.Kind == StopKind.Soft)
                {
                    // 停在未改动块入口的一侧等另一侧：另一侧的事件能展开就先展开；否则两侧不在这里汇合，停着的一侧继续。
                    var waiting = a.Kind == StopKind.Soft;
                    var other = waiting ? b : a;
                    if (other.Kind == StopKind.Event && TryUnfoldOne(path, !waiting, other.Event!)) continue;
                    Resume(waiting ? path.A : path.B, (waiting ? a : b).Block);
                    continue;
                }
            }
            if (a.Kind == StopKind.Loop && b.Kind == StopKind.Loop)
            {
                if (Meet(path, a.Block, b.Block) is { } met) return met;
                continue;
            }
            if (a.Kind == StopKind.Loop || b.Kind == StopKind.Loop)
            {
                // 环可能在另一侧停着的调用里；不是时这个环只在一侧有，照常走。圈数不定的环这样走不完，走过几圈就不再试。
                var ahead = a.Kind == StopKind.Loop;
                if ((ahead ? b : a) is { Kind: StopKind.Event, Event: { } held } && TryUnfoldOne(path, !ahead, held)) continue;
                if (++path.Alone > MaxAlone) return Failed(path, $"环 0x{(ahead ? a : b).Block:x} 只在{Side(ahead)}有");
                Pass(ahead ? path.A : path.B);
                continue;
            }
            switch (a.Kind, b.Kind)
            {
                case (StopKind.Event, StopKind.Event):
                    if (Expand && (Unfold(path, true, a.Event!) | Unfold(path, false, b.Event!))) continue;
                    Whole |= Unfoldable(path, true, a.Event!) is not null && Unfoldable(path, false, b.Event!) is not null;
                    if (Match(path, a.Event!, b.Event!) is { } mismatch)
                    {
                        if (TryUnfold(path, a.Event!, b.Event!)) continue;
                        Block();
                        return Failed(path, mismatch);
                    }
                    path.SeenA = path.SeenB = ImmutableDictionary<ulong, SideState>.Empty;
                    continue;
                case (StopKind.Event, _) when TryUnfoldOne(path, true, a.Event!):
                case (_, StopKind.Event) when TryUnfoldOne(path, false, b.Event!):
                    continue;
                case (StopKind.Throw, StopKind.Throw):
                    return SameThrow(path, a.Thrown!, b.Thrown!) is { } different ? Failed(path, different) : new(path, null);
                case (StopKind.Event, StopKind.Throw) when Raised(path, true, a.Event!) is { } raised:
                    return SameThrow(path, raised.Thrown, b.Thrown!, raised.At) is { } differentA ? Failed(path, differentA) : new(path, null);
                case (StopKind.Throw, StopKind.Event) when Raised(path, false, b.Event!) is { } raised:
                    return SameThrow(path, a.Thrown!, raised.Thrown, raised.At) is { } differentB ? Failed(path, differentB) : new(path, null);
                case (StopKind.Return, StopKind.Return):
                    return SameReturn(path, a.Value, b.Value) is { } different2 ? Failed(path, different2) : new(path, null);
                default:
                    Block();
                    return Failed(path, $"{Side(true)}的{Describe(a)}{Where(path.A)}对应{Side(false)}的{Describe(b)}{Where(path.B)}");
            }
            void Block()
            {
                if (mode == JointMode.Discovery && a.Event is { Kind: EventKind.Call, Inlined: false, Virtual: false, Identity: MethodRef called } && Ends(path.A.Top) is var ending && (ending || path.Serial > 0)) path.Blocked = (called, ending);
            }
        }
    }

    /// <summary>停着的调用之后只有抛出：它自己不返回（后面是抛出空对象，见 <see cref="Unreachable"/>），或者造出要抛的异常。</summary>
    private static bool Ends(Frame frame) => frame.Program.Units[frame.Unit].Ops.Skip(frame.Op + 1).SkipWhile(o => o is PureOp or LocalOp).FirstOrDefault() is ThrowOp;

    /// <summary>发现：模板上次推进以来调用方第二次执行到的语句。</summary>
    private static (ulong Block, int Statement)? Looped(JointPath path)
    {
        var seen = new HashSet<(ulong, int)>();
        var trace = path.B.Trace;
        for (var i = path.Since; i < trace.Count; i++)
            if (!seen.Add((trace[i].Block, trace[i].Statement))) return (trace[i].Block, trace[i].Statement);
        return null;
    }

    /// <summary>复核诊断：一侧所在的帧深与块、语句。</summary>
    private string Where(SideState side) => mode != JointMode.Validation ? "" : Position(side);

    private static string Position(SideState side)
    {
        if (side.Frames.Count == 0) return "";
        var top = side.Top;
        var unit = top.Program.Units[top.Unit];
        var op = top.Op < unit.Ops.Length ? unit.Ops[top.Op].Statement : -1;
        return $"（{(side.Frames.Count > 1 ? $"展开 {side.Frames.Count - 1} 层，" : "")}{unit.Source:x}:{op}）";
    }

    private string Side(bool a) => mode == JointMode.Discovery ? a ? "模板" : "调用方" : a ? "原方法体" : "替换后";

    private static string Describe(Stop stop) => stop.Kind switch
    {
        StopKind.Event => stop.Event!.Kind == EventKind.Call ? $"调用 {((MethodRef)stop.Event.Identity).Method.Name}" : $"{stop.Event.Kind}",
        StopKind.Throw => $"抛出 {stop.Thrown!.ExceptionType ?? "对象"}",
        StopKind.Return => "返回",
        StopKind.Soft => $"块 0x{stop.Block:x}",
        StopKind.Loop => $"环 0x{stop.Block:x}",
        _ => stop.Kind.ToString(),
    };

    private static void Resume(SideState side, ulong block)
    {
        side.Resumed = block;
        side.Stop = side.Looping && side.Top.Program.Loops?.ContainsKey(block) == true ? new Stop(StopKind.Loop) { Block = block } : null;
    }

    private const int MaxAlone = 16;

    private static bool Pass(SideState side)
    {
        side.Stop = null;
        return true;
    }

    // ---- 环 ----

    /// <summary>
    /// 两侧都到了环的头。第一次到：公共存储相同，之后按任意一圈来走——环里改写过的局部换成未知量，同一组的是同一个；环里动过公共存储时开始新的堆版本。
    /// 又走回来：公共存储仍相同、同一组的局部仍相同，下一圈与已经走过的这一圈情形一样，这条路径到此为止。
    /// 圈里的事件、写入、抛出和离开环的条件都照常逐个比较，两侧转的圈数因此相同，一侧不停时另一侧也不停。
    /// </summary>
    private PathOutcome? Meet(JointPath path, ulong atA, ulong atB)
    {
        var (frameA, frameB) = (path.A.Top, path.B.Top);
        var pair = new LoopPair(frameA.Program, atA, frameB.Program, atB);
        var (loopA, loopB) = (frameA.Program.Loops![atA], frameB.Program.Loops![atB]);
        interpreter.Publish(path.A);
        interpreter.Publish(path.B);
        if (SameHeap(path, false) is { } heap) return Failed(path, $"环 0x{atA:x} 与 0x{atB:x}：{heap}");
        if (Carried(frameA.Program, loopA) || Carried(frameB.Program, loopB)) return Failed(path, $"环 0x{atA:x} 与 0x{atB:x}：每一圈改写的结构体局部带到下一圈");
        var locals = Items(path, frameA, loopA, true).Concat(Items(path, frameB, loopB, false)).ToList();
        if (locals.Any(l => l.Value is null)) return Failed(path, $"环 0x{atA:x} 与 0x{atB:x}：局部没有值");
        var key = (frameA.Id, frameB.Id, pair);
        Loops!.Groups.TryGetValue(pair, out var groups);
        if (!path.Turns.ContainsKey(key)) Start(path, locals, groups);
        if (groups is null) Loops.Groups[pair] = groups = Pair(locals);
        // 同一组里值不再相同的分开。
        var split = locals.GroupBy(l => groups!.GetValueOrDefault((l.A, l.Local.Variable), -1)).Where(g => g.Key >= 0)
            .SelectMany(g => g.GroupBy(l => l.Value, ReferenceEqualityComparer.Instance).Skip(1)).ToArray();
        if (split.Length > 0)
        {
            foreach (var part in split)
            {
                var id = groups!.Values.DefaultIfEmpty(0).Max() + 1;
                foreach (var l in part) groups[(l.A, l.Local.Variable)] = id;
            }
            Loops.Changed = true;
            return Failed(path, $"环 0x{atA:x} 与 0x{atB:x}：局部的对应变了");
        }
        // 类初始化只做一次：这一圈里新做过时，之后各圈的情形不同，再走一遍。
        var effects = loopA.Effects || loopB.Effects;
        var turn = (A: State(path.A, loopA), B: State(path.B, loopB));
        if (path.Turns.TryGetValue(key, out var turned) && turned.A.Same(turn.A, Steady(frameA, loopA), effects) && turned.B.Same(turn.B, Steady(frameB, loopB), effects)) return new(path, null, true);
        path.Turns = path.Turns.SetItem(key, turn);
        var serial = ++path.Serial;
        foreach (var l in locals)
        {
            var frame = l.A ? frameA : frameB;
            var value = interpreter.Turn(l.Local, serial, groups![(l.A, l.Local.Variable)]);
            value.Hint ??= l.Local.Type;
            frame.Env = frame.Env.SetItem(l.Local.Variable, value);
        }
        if (effects)
        {
            interpreter.Barrier(path.A);
            interpreter.Barrier(path.B);
        }
        path.A.Events++;
        path.B.Events++;
        path.SeenA = path.SeenB = ImmutableDictionary<ulong, SideState>.Empty;
        Pass(path.A);
        Pass(path.B);
        return null;
    }

    private static bool Carried(Program program, Program.Loop loop) => loop.Arguments || loop.Cells.Overlaps(program.LiveIn(loop.Header));

    /// <summary>环里直接改写的单元不计内容：在头处它们已经不用（见 <see cref="Carried"/>）。返回了的帧的单元也不计。</summary>
    private Turn State(SideState side, Program.Loop loop)
    {
        var frames = side.Frames.Select(f => f.Id).ToHashSet();
        bool Alive(Term cell) => cell.Root == RootKind.Cell && frames.Contains(cell.Aux);
        bool Held(Term cell) => Alive(cell) && !(cell.Aux == side.Top.Id && loop.Cells.Contains(TermTable.CellVariable(cell)));
        var cells = ImmutableDictionary.CreateBuilder<Term, object>(ReferenceEqualityComparer.Instance);
        foreach (var (location, value) in side.Writes) if (Held(location)) cells[location] = value;
        foreach (var (cell, version) in side.Settled) if (Held(cell)) cells[Terms.Address(cell)] = version;
        return new(side.Top.Env, side.Top.Arguments, side.Initialized, side.Version, side.Writes) { Cells = cells.ToImmutable(), Open = side.Exposed.Union(side.LeakedCells).Where(Alive).ToImmutableHashSet<Term>(ReferenceEqualityComparer.Instance) };
    }

    private static IEnumerable<Variable> Steady(Frame frame, Program.Loop loop) => frame.Program.LiveIn(loop.Header).Where(v => !loop.Modified.Contains(v));

    /// <summary>环里改写过、在头处还要用的局部与它此刻的值（代入绑定与路径条件，A 侧换成 B 侧的单元）。</summary>
    private IEnumerable<(bool A, LocalValue Local, Term? Value)> Items(JointPath path, Frame frame, Program.Loop loop, bool a) =>
        loop.Modified.Intersect(frame.Program.LiveIn(loop.Header)).Select(v => frame.Program.LocalOf(v)!).OrderBy(l => l.Variable.ToString(), StringComparer.Ordinal).Select(l =>
        {
            var value = frame.Env.GetValueOrDefault(l.Variable) ?? (frame.Id == 0 ? (a ? path.A : path.B).Entry?.Invoke(l) : null);
            return (a, l, value is null ? null : (Term?)Solver.Fold(path.Phi, a ? MapCells(Terms, path.CellMap, value) : value));
        });

    /// <summary>
    /// 发现：进入环时模板的初值可能是还没有绑定的形参，与调用方还没有对应的第一个局部对齐；已经分过组、绑定却撤掉重来时，与同组的对齐。
    /// 只是一次选择，复核再确认。
    /// </summary>
    private void Start(JointPath path, List<(bool A, LocalValue Local, Term? Value)> locals, Dictionary<(bool A, Variable Local), int>? groups)
    {
        if (mode != JointMode.Discovery) return;
        for (var i = 0; i < locals.Count; i++)
        {
            if (!locals[i].A || !locals[i].Value!.HasFormal) continue;
            var trial = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
            var other = locals.FirstOrDefault(l => !l.A && l.Local.Type.Equals(locals[i].Local.Type)
                && (groups is null ? !locals.Any(o => o.A && ReferenceEquals(o.Value, l.Value)) : groups[(true, locals[i].Local.Variable)] == groups[(false, l.Local.Variable)])
                && Solver.MatchUnder(path.Phi, locals[i].Value!, l.Value!, trial));
            if (other.Local is null) continue;
            Solver.Bind(trial);
            for (var j = 0; j < locals.Count; j++) locals[j] = locals[j] with { Value = Solver.Fold(path.Phi, locals[j].Value!) };
        }
    }

    /// <summary>第一次进入时的分组：值相同、同宽的在一组。</summary>
    private static Dictionary<(bool A, Variable Local), int> Pair(List<(bool A, LocalValue Local, Term? Value)> locals)
    {
        var groups = new Dictionary<(bool, Variable), int>();
        var ids = new Dictionary<(Term, int), int>();
        foreach (var (a, local, value) in locals)
            groups[(a, local.Variable)] = ids.TryGetValue((value!, local.Width), out var id) ? id : ids[(value!, local.Width)] = ids.Count;
        return groups;
    }

    private void Fork(JointPath path, Term[] alternatives, Stack<JointPath> stack, bool a)
    {
        Align(path, alternatives, a);
        var children = new List<JointPath>();
        foreach (var literal in alternatives)
        {
            if (Solver.Decide(path.Phi, literal) == false) continue;
            var child = path.Clone();
            child.Phi = child.Phi.Add(literal);
            if (a && mode == JointMode.Discovery) child.Asked = child.Asked.Push(literal);
            // 两侧对应的单元各有各的名字：一侧对它的内容做过的检查，另一侧也要认得。
            if (MapCells(Terms, a ? path.CellMap : path.CellMapInverse, literal) is var mirrored && !ReferenceEquals(mirrored, literal)) child.Phi = child.Phi.Add(mirrored);
            if (child.A.Stop?.Kind == StopKind.Fork) child.A.Stop = null;
            if (child.B.Stop?.Kind == StopKind.Fork) child.B.Stop = null;
            children.Add(child);
        }
        for (var i = children.Count - 1; i >= 0; i--) stack.Push(children[i]);
    }

    /// <summary>
    /// 两侧的同一个检查：分叉的条件与 Φ 中另一侧已有的文字只差未绑定的形参时，取使两者相同的绑定，这次分叉就由 Φ 判定。
    /// 从最近的文字开始找。绑定只是发现的选择，复核再确认。
    /// </summary>
    private void Align(JointPath path, Term[] alternatives, bool a)
    {
        if (mode != JointMode.Discovery || Align(path, alternatives, false, a) || Strict) return;
        Guessed |= Align(path, alternatives, true, a);
    }

    /// <param name="flags">只看单独一个真假形参的文字；它与任何条件都能对上，别的文字都对不上时才用。</param>
    /// <param name="a">分叉的是模板。模板自己前后两次检查形状相同时，不说明后一次的形参就是前一次检查的内容：也只当作猜测。</param>
    private bool Align(JointPath path, Term[] alternatives, bool flags, bool a)
    {
        for (var i = path.Phi.Count - 1; i >= entryLiterals; i--)
        {
            var known = Solver.Apply(path.Phi[i]);
            foreach (var alternative in alternatives)
            {
                var candidate = Solver.Apply(alternative);
                if (known.HasFormal == candidate.HasFormal) continue;
                var (pattern, target) = known.HasFormal ? (known, candidate) : (candidate, known);
                // 形参整体判空、判零的文字与任何这样的检查都能匹配，不说明两侧是同一个检查；与别的常量比较时，常量本身就说明了。
                if (Bare(pattern)) continue;
                if (((pattern.IsOp(OpCode.Not) ? pattern.Args[0] : pattern) is var asked && asked.IsOp(OpCode.ToBit) && asked.Args[0].IsAtom(AtomKind.Formal)) != flags) continue;
                var trial = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
                if (Solver.Match(pattern, target, trial) && trial.Count > 0)
                {
                    var own = a && path.Asked.Any(l => ReferenceEquals(l, path.Phi[i]));
                    if (own && Strict) continue;
                    Solver.Bind(trial);
                    Guessed |= own;
                    return true;
                }
            }
        }
        return false;
    }

    /// <summary>
    /// 发现：模板返回后，调用方的分叉由模板自己的检查判定。模板的条件写在形参上，形参往往到返回时才能绑定；
    /// 按返回值与写入绑定之后还判定不出时，与 Φ 中只差形参的文字对齐。绑定只是发现的选择，复核再确认。
    /// </summary>
    private Term? Repeats(JointPath path, Term[] alternatives)
    {
        Term? Decided() => alternatives.FirstOrDefault(l => Solver.Decide(path.Phi, l) == true);
        if (Decided() is { } known) return known;
        if (!path.Phi.Skip(entryLiterals).Any(l => Solver.Apply(l).HasFormal)) return null;
        Align(path, alternatives, false);
        return Decided();
    }

    /// <summary>分叉的条件与模板做过的某个检查只差形参还没有绑定。</summary>
    private bool Resembles(JointPath path, Term[] alternatives) => path.Phi.Skip(entryLiterals).Select(Solver.Apply)
        .Any(known => known.HasFormal && alternatives.Any(l => Solver.Match(known, Solver.Apply(l), new(ReferenceEqualityComparer.Instance))));

    /// <summary>分叉的条件就是返回值的真假。</summary>
    private bool Tests(Term? returned, Term[] alternatives)
    {
        if (returned is null or { Kind: TermKind.Tuple } or { IsConstant: true }) return false;
        var truth = Terms.ToBit(Solver.Apply(returned));
        return alternatives.Any(l => ReferenceEquals(Terms.ToBit(Solver.Apply(l)), truth));
    }

    private static bool Bare(Term literal)
    {
        static bool Zero(Term term) => term.IsConstant && term.Bits == 0;
        if (literal.IsOp(OpCode.Not)) literal = literal.Args[0];
        if (literal.IsAtom(AtomKind.Formal)) return true;
        return literal.IsOp(OpCode.Compare) && literal.Args.Length == 2
            && (literal.Args[0].IsAtom(AtomKind.Formal) && Zero(literal.Args[1]) || literal.Args[1].IsAtom(AtomKind.Formal) && Zero(literal.Args[0]));
    }

    // ---- 事件 ----

    /// <summary>IL2CPP 对引用类型实参共享代码：同一方法定义、类型实参相同或同为引用类型。</summary>
    public static bool SharedCode(MethodRef a, MethodRef b) => a.Method == b.Method
        && a.TypeArguments.Count == b.TypeArguments.Count && a.MethodArguments.Count == b.MethodArguments.Count
        && a.TypeArguments.Zip(b.TypeArguments).All(p => SharedType(p.First, p.Second))
        && a.MethodArguments.Zip(b.MethodArguments).All(p => SharedType(p.First, p.Second));

    public static bool SharedType(TypeRef a, TypeRef b) => a.Equals(b) || ManagedTypes.IsReferenceType(a) && ManagedTypes.IsReferenceType(b)
        || a is ArrayRef x && b is ArrayRef y && x.Rank == y.Rank && SharedType(x.Element, y.Element);

    /// <summary>两个虚调用解析到继承链上同一个虚表槽。</summary>
    internal static bool SameSlot(MethodDef a, MethodDef b)
    {
        if (!a.IsVirtual || !b.IsVirtual || a.Slot != b.Slot || a.Slot < 0) return false;
        static bool Derives(TypeDef type, TypeDef ancestor)
        {
            for (TypeDef? at = type; at is not null; at = (at.BaseType as DefinitionRef)?.Definition)
                if (ReferenceEquals(at, ancestor)) return true;
            return false;
        }
        return Derives(a.Owner, b.Owner) || Derives(b.Owner, a.Owner);
    }

    private bool SameIdentity(EventInfo a, EventInfo b) => (a.Identity, b.Identity) switch
    {
        (MethodRef x, MethodRef y) when Exact => x.Equals(y),
        (TypeRef x, TypeRef y) when Exact => TypeRefs.SameInstantiation(x, y),
        ((DefinitionRef, MethodRef, DelegateBinding), (DefinitionRef, MethodRef, DelegateBinding)) when Exact => Equals(a.Identity, b.Identity),
        (DefinitionRef x, DefinitionRef y) when a.Kind == EventKind.ClassInit && b.Kind == EventKind.ClassInit => TypeRefs.SameInstantiation(x, y),
        (MethodRef x, MethodRef y) => x.Equals(y) || SharedCode(x, y) || a.Virtual && b.Virtual && SameSlot(x.Method, y.Method),
        (TypeRef x, TypeRef y) => SharedType(x, y),
        (TypeDef x, TypeDef y) => ReferenceEquals(x, y),
        ((DefinitionRef dx, MethodRef mx, DelegateBinding bx), (DefinitionRef dy, MethodRef my, DelegateBinding by)) =>
            SharedType(dx, dy) && (mx.Equals(my) || SharedCode(mx, my)) && bx == by,
        _ => Equals(a.Identity, b.Identity),
    };

    internal static Term MapCells(TermTable terms, ImmutableDictionary<Term, Term> map, Term term)
    {
        if (map.Count == 0) return term;
        return terms.Replace(term, t =>
            // 方法自己的局部在区域入口的内容两侧相同，不随之后的对应关系改名。
            t is { Kind: TermKind.Read, Aux: 0, Location: { Root: RootKind.Cell, Aux: 0 } } ? t :
            t.Kind == TermKind.Location && t.Root == RootKind.Cell
            && map.TryGetValue(terms.CellRoot(t.Aux, TermTable.CellVariable(t), FieldPath.Empty), out var mapped)
                ? terms.CellRoot(mapped.Aux, TermTable.CellVariable(mapped), t.Path)
                : null,
            new(ReferenceEqualityComparer.Instance));
    }

    private static bool IsOut(EventInfo evt, int index) => evt.Identity is MethodRef method && index >= 0 && index < method.Method.Parameters.Count
        && (method.Method.Parameters[index].Attributes & System.Reflection.ParameterAttributes.Out) != 0;

    private bool TryPairFreshCell(JointPath path, EventInfo a, EventInfo b, int argIndex, Term x, Term y,
        Dictionary<Term, Term> cellTrial, Dictionary<Term, Term> cellInverseTrial)
    {
        if (a.Kind != EventKind.Call || b.Kind != EventKind.Call) return false;
        var xa = Solver.Apply(x);
        if (xa.Kind != TermKind.Address || xa.Location.Root != RootKind.Cell) return false;
        if (y.Kind != TermKind.Address || y.Location.Root != RootKind.Cell) return false;
        if (!ReferenceEquals(xa.Location.Path, y.Location.Path)) return false;
        var aCell = interpreter.CellOf(xa.Location);
        var bCell = interpreter.CellOf(y.Location);
        var (aLocal, bLocal) = (TermTable.CellVariable(aCell), TermTable.CellVariable(bCell));
        var (own, other) = (path.A.Frames[0].Program, path.B.Frames[0].Program);
        // 编号相同的帧里是同一个方法的局部。替换新引入的局部只在一侧有，和另一侧的局部对应没有歧义。
        if (aCell.Aux == bCell.Aux && other.LocalOf(aLocal) is not null && (mode == JointMode.Discovery || own.LocalOf(bLocal) is not null)) return false;
        if (path.A.LeakedCells.Contains(aCell) || path.B.LeakedCells.Contains(bCell)) return false;
        var isOutParam = IsOut(a, argIndex);
        // 进区域之前就有内容的局部也可以对应，内容由写入的比较核对；它的地址不能在这之前就留在别处，否则调用还能从那里碰到它。
        if (aCell.Aux == 0 && mode == JointMode.Validation && !path.A.WrittenCells.Contains(aCell) && !isOutParam && own.Escaped.Contains(aLocal)) return false;
        if (bCell.Aux == 0 && !path.B.WrittenCells.Contains(bCell) && !isOutParam && other.Escaped.Contains(bLocal)) return false;
        if (path.CellMap.TryGetValue(aCell, out var existingB)) return ReferenceEquals(existingB, bCell);
        if (path.CellMapInverse.TryGetValue(bCell, out var existingA)) return ReferenceEquals(existingA, aCell);
        if (cellTrial.TryGetValue(aCell, out var pendingB)) return ReferenceEquals(pendingB, bCell);
        if (cellInverseTrial.TryGetValue(bCell, out var pendingA)) return ReferenceEquals(pendingA, aCell);
        cellTrial[aCell] = bCell;
        cellInverseTrial[bCell] = aCell;
        return true;
    }

    /// <summary>
    /// 被调方只读实参所指的内容时，传哪个地址都一样，内容相同就对应：编译器会先把内联方法的 ref 实参读进局部，再传这个局部的地址。
    /// 传了指针、或返回引用的不算，它们能带出地址本身。
    /// </summary>
    private bool OnlyRead(JointPath path, EventInfo a, int operand, Term x, Term y, Dictionary<Term, Term> trial)
    {
        if (a is not { Kind: EventKind.Call, Identity: MethodRef method } || a.Virtual && method.Method.IsOverridable || method.Method.IsAbstract || ManagedTypes.Retains(method)) return false;
        var index = a.Receiver is null ? operand : operand - 1;
        var type = index < 0 ? method.Method.Owner.IsValueType ? method.DeclaringType : null : index < method.Method.Parameters.Count && method.Concrete(method.Method.Parameters[index].Type) is ByRefRef { Element: var element } ? element : null;
        if (type is null || Solver.Apply(x) is not { Kind: TermKind.Address, Location: var from } || y is not { Kind: TermKind.Address, Location: var to }) return false;
        if (ReadOnly is null || templates(method) is not { } template || !ReadOnly(template) || OnlyContents?.Invoke(template, index) != true) return false;
        var (left, right) = (interpreter.ReadValue(path.A, from, type, false), interpreter.ReadValue(path.B, to, type, false));
        return left is not null && right is not null && Solver.MatchUnder(path.Phi, MapCells(Terms, path.CellMap, left), right, trial);
    }

    /// <summary>复核：一对新对应的单元在调用时内容相同。没有在区域里写过的部分不在写入表里，要读出来比。</summary>
    private string? SameContent(JointPath path, Term a, Term b)
    {
        static TypeRef? Type(SideState side, Term cell) => side.Frames.FirstOrDefault(f => f.Id == cell.Aux)?.Program.LocalOf(TermTable.CellVariable(cell))?.Type;
        if ((Type(path.A, a) ?? Type(path.B, b)) is not { } type) return $"{a} 的类型未知";
        var (x, y) = (interpreter.ReadValue(path.A, a, type, false), interpreter.ReadValue(path.B, b, type, false));
        return x is not null && y is not null && ReferenceEquals(Solver.Fold(path.Phi, MapCells(Terms, path.CellMap, x)), Solver.Fold(path.Phi, y)) ? null : $"传出的内容不同（{x} 与 {y}）";
    }

    /// <summary>两侧事件对应时完成它们；不对应时返回原因（不改变状态）。</summary>
    private string? Match(JointPath path, EventInfo a, EventInfo b)
    {
        if (a.Kind != b.Kind || !SameIdentity(a, b)) return $"{Describe(new Stop(StopKind.Event) { Event = a })} 对应 {Describe(new Stop(StopKind.Event) { Event = b })}";
        if (a.Identity is MethodRef method && method.Method.IsOverridable && a.Virtual != b.Virtual) return "调用的分派方式不同";
        if ((a.Receiver is null) != (b.Receiver is null) || a.Arguments.Length != b.Arguments.Length) return "事件的操作数个数不同";
        var trial = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
        var cellTrial = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
        var cellInverseTrial = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
        // 只读的实参：两侧传的地址不必对应，也不会因为这次调用而能被别处碰到。
        var glanced = new HashSet<int>();
        // out 实参：传出时的内容没有用。
        var outs = new HashSet<Term>(ReferenceEqualityComparer.Instance);
        var pairs = a.Operands.Zip(b.Operands).ToArray();
        for (var i = 0; i < pairs.Length; i++)
        {
            var (x, y) = pairs[i];
            var mappedX = MapCells(Terms, path.CellMap, x);
            if (!Solver.MatchUnder(path.Phi, mappedX, y, trial))
            {
                var argIndex = a.Receiver is null ? i : i - 1;
                if (!TryPairFreshCell(path, a, b, argIndex, x, y, cellTrial, cellInverseTrial) && !(OnlyRead(path, a, i, x, y, trial) && glanced.Add(i)))
                    return $"事件的操作数不同（{Solver.Apply(x)} 与 {y}）";
                if (IsOut(a, argIndex) && Solver.Apply(x) is { Kind: TermKind.Address, Location: { Root: RootKind.Cell } location }) outs.Add(interpreter.CellOf(location));
            }
        }
        // 比较失败时撤回绑定、单元映射与逃逸：之后还可能改为展开调用。
        var binding = Solver.Mark;
        var saved = (path.A.Fresh, path.A.Exposed, path.A.CallCells, path.A.LeakedCells, path.B.Fresh, path.B.Exposed, path.B.CallCells, path.B.LeakedCells);
        var savedCells = (path.CellMap, path.CellMapInverse);
        if (trial.Count > 0) Solver.Bind(trial);
        if (cellTrial.Count > 0)
        {
            path.CellMap = path.CellMap.AddRange(cellTrial);
            path.CellMapInverse = path.CellMapInverse.AddRange(cellInverseTrial);
        }
        interpreter.HandOver(path.A, a, glanced);
        interpreter.HandOver(path.B, b, glanced);
        // 处理上下文只在可能抛出的点上要求相同（5.6）：不可能抛出的调用不是异常点。会不会抛出要恢复被调方法才知道，上下文不同时才问。
        if ((Contents() ?? SameHeap(path, false) ?? (SameContext(path) is { } context && !CannotThrow(a) ? $"在{Describe(new Stop(StopKind.Event) { Event = a })}处{context}" : null)) is { } different)
        {
            Solver.Undo(binding);
            (path.A.Fresh, path.A.Exposed, path.A.CallCells, path.A.LeakedCells, path.B.Fresh, path.B.Exposed, path.B.CallCells, path.B.LeakedCells) = saved;
            (path.CellMap, path.CellMapInverse) = savedCells;
            return different;
        }
        string? Contents() => mode != JointMode.Validation ? null : cellTrial.Where(p => !outs.Contains(p.Key)).Select(p => SameContent(path, p.Key, p.Value)).FirstOrDefault(d => d is not null);
        path.Last = b;
        var serial = ++path.Serial;
        var result = interpreter.Result(b.ResultType is not null ? b : a, serial);
        interpreter.Complete(path.A, a, result);
        interpreter.Complete(path.B, b, result);
        return null;
    }

    /// <summary>可以展开的事件：原生代码在此处内联了被调方法（已证成的内联调用、透明构造），分派静态唯一且有模板，展开深度未超限。</summary>
    private Program? Unfoldable(JointPath path, bool a, EventInfo evt)
    {
        var side = a ? path.A : path.B;
        if (side.Frames.Count > UnfoldDepth) return null;
        // 模板里的真实调用：单独编译时没有内联，在调用方里却可能一起内联了，各处的取舍不同。只展开调用方访问不到、要证的成员又在其中的；
        // 访问得到的那种，调用方里内联的部分会先折回成对它的调用，两侧直接对得上。
        if (!evt.Inlined && !((mode == JointMode.Discovery ? a : !a && side.Frames.Count > 1) && evt.Identity is MethodRef target && Opened.Contains(target))
            && !((mode == JointMode.Discovery ? !a : a) && side.Frames.Count == 1 && evt.Identity is MethodRef real && real.Equals(Kept))) return null;
        if (evt.Kind == EventKind.Call && evt.Identity is MethodRef method)
        {
            if (method.Method.IsAbstract || evt.Virtual && method.Method.IsOverridable && !ExactReceiver(side, evt.Receiver)) return null;
            return Usable(templates(method));
        }
        if (evt.Kind == EventKind.Construct && evt.Identity is MethodRef constructor) return Usable(templates(constructor));
        return null;

        Program? Usable(Program? template) => template is { Cyclic: true } && Loops is null ? null : template;
    }

    /// <summary>接收者是本路径上分配的对象：运行时类型就是分配的类型，虚调用在静态上唯一。</summary>
    private bool ExactReceiver(SideState side, Term? receiver) => false;

    private bool Unfold(JointPath path, bool a, EventInfo evt)
    {
        var side = a ? path.A : path.B;
        if (Unfoldable(path, a, evt) is not { } template) return false;
        Within |= a && !evt.Inlined;
        if (evt.Kind == EventKind.Construct) interpreter.BeginConstruct(side, template, evt);
        else interpreter.Unfold(side, template, evt, null);
        return true;
    }

    /// <summary>
    /// 两侧事件不对应时展开一侧的调用。复核时优先展开替换后的内联调用（就是要复核的那次调用），
    /// 发现时优先展开模板一侧（模板里的调用在调用方被内联了），再试另一侧。
    /// </summary>
    private bool TryUnfold(JointPath path, EventInfo a, EventInfo b)
    {
        var first = mode == JointMode.Validation ? false : true;
        if (mode == JointMode.Validation && path.B.Top.Program.Units[path.B.Top.Unit].Ops[path.B.Top.Op] is CallOp { Call.Inlined: true } && Unfold(path, false, b)) return true;
        return Unfold(path, first, first ? a : b) || Unfold(path, !first, first ? b : a);
    }

    /// <summary>一侧在事件、另一侧在结局：只能展开事件一侧。</summary>
    private bool TryUnfoldOne(JointPath path, bool a, EventInfo evt) => Unfold(path, a, evt);

    /// <summary>调用不可能抛出：分派静态唯一，被调方法的模板没有可能抛出的操作。</summary>
    private bool CannotThrow(EventInfo evt) =>
        evt is { Kind: EventKind.Call, Identity: MethodRef method } && !(evt.Virtual && method.Method.IsOverridable) && !method.Method.IsAbstract
        && templates(method) is { } template && template.Total;

    /// <summary>
    /// 停着的构造做的是 throw new E()：默认构造的异常，接着没有别的操作就抛出它。与运行时抛出的 E 是同一件事（见 <see cref="CheckOp"/>）：
    /// 库里专门抛异常的方法写成 throw new E()，IL2CPP 换成内建的地方（如 Span 的下标）直接由运行时抛出。
    /// 写入不是观察点，构造之后还改过公共存储或异常自己的，不是同一件事。At：走到抛出时的情形，抛出的地方与构造的地方可以不在同一个 try 里。
    /// </summary>
    private (ThrowInfo Thrown, JointPath At)? Raised(JointPath path, bool a, EventInfo evt)
    {
        if (evt is not { Kind: EventKind.Construct, Inlined: false, Arguments: [], Identity: MethodRef { DeclaringType: DefinitionRef type } }) return null;
        var at = path.Clone();
        var (side, made) = (a ? at.A : at.B, interpreter.Result(evt, path.Serial + 1));
        interpreter.Complete(side, evt, made);
        return interpreter.Advance(side, path.Phi) is { Kind: StopKind.Throw, Thrown: { ExceptionType: null, Exception: { } thrown } } && ReferenceEquals(thrown, made)
            && !PublicWrites(side).Any() && !side.Writes.Any(w => w.Location.Root == RootKind.Field && ReferenceEquals(w.Location.Args[0], made)) ? (new ThrowInfo(type.Definition.FullName, null), at) : null;
    }

    /// <summary>
    /// 走到了不返回的调用后面。编译器知道被调方只会抛出时，不在调用后面生成代码，恢复出来是抛出空对象；不知道时照常往下走。
    /// 两侧在这里的写法可以不同，但这条路径都不存在。
    /// </summary>
    private bool Unreachable(JointPath path, Stop stop) =>
        stop is { Kind: StopKind.Throw, Thrown: { ExceptionType: null, Exception: { IsConstant: true, Bits: 0 } } }
        && path.Last is { Kind: EventKind.Call, Identity: MethodRef method } last && !(last.Virtual && method.Method.IsOverridable) && !method.Method.IsAbstract
        && templates(method) is { ReturnPaths: 0 };

    /// <summary>
    /// 模板返回时试探绑定仍未确定的形参：模板写过的位置与调用方的写入对应，返回值与调用方求过的值对应。
    /// 结构体返回值整体对应不上时逐个字段对应：调用方可以只取返回值的部分字段。
    /// 绑定只是一种选择，出口与复核再确认；其他路径（如判空分叉出的路径）因此可以判定。
    /// </summary>
    private void BindAtReturn(JointPath path, Term? returned)
    {
        // 返回的新对象交给了调用方，模板写进它字段的内容在调用方有对应：接收者与实参往往只出现在这里。只为这次试探标记，路径的状态不变。
        var saved = (path.A.Fresh, path.A.Exposed, path.A.LeakedCells);
        if (returned is not null) interpreter.Escape(path.A, returned);
        BindWrites(path);
        (path.A.Fresh, path.A.Exposed, path.A.LeakedCells) = saved;
        // 没有返回值、或返回值里的形参都已绑定时，按值传递的结构体仍可能只绑定了模板用到的叶子。
        Siblings(path);
        if (returned is not null) returned = MapCells(Terms, path.CellMap, returned);
        if (returned is null || !Solver.Apply(returned).HasFormal) return;
        // 返回值多半是区域里算出来的：一进来就有的值（实参、局部）放在后面，否则原样的一份也能当成取从零开始的一段。
        var given = path.B.Frames[0].Arguments.Concat(path.B.Trace.FirstOrDefault()?.Env.Values ?? []).ToHashSet<Term>(ReferenceEqualityComparer.Instance);
        var candidates = path.B.Trace.SelectMany(p => p.Nodes.Values).Concat(path.B.Frames[0].Env.Values)
            .Where(c => !c.HasFormal && !c.IsConstant).Distinct(ReferenceEqualityComparer.Instance).Cast<Term>().OrderBy(given.Contains).ToArray();
        var parts = returned.Kind == TermKind.Tuple && returned.Key is DefinitionRef structure
            ? [returned, .. returned.Args.Where((_, i) => !Terms.IsView(structure, i))] : new[] { returned };
        foreach (var part in parts)
        {
            Siblings(path);
            if (!Solver.Apply(part).HasFormal) continue;
            if (candidates.Any(c => Solver.Unify(part, c))) continue;
            // 真假值：调用方判断的可能是它的反面。
            if (part.Bit && Terms.Not(part) is var negated && candidates.Where(c => c.Bit).Any(c => Solver.Unify(negated, Terms.ToBit(c)))) continue;
            // 窄值：返回值是扩展，调用方可能只持有它的低位（扩展在之后的使用处）。
            if (part.IsOp(OpCode.Convert) && part.Conv is ConvKind.ZeroExtend or ConvKind.SignExtend)
                foreach (var candidate in candidates)
                    if (Solver.Unify(part.Args[0], candidate)) break;
        }
    }

    /// <summary>
    /// 用模板的公共写入绑定形参。模板返回之后调用方还推进到了下一个观察点，途中可能又改了模板写过的位置（后面紧跟着另一次内联的调用），
    /// 调用方最后的内容因此对不上。这时沿它的轨迹取最早的一个时刻：两侧完成的事件一样多，模板的公共写入都已由调用方写过，内容在同一组绑定下全部相同。
    /// 没有这样的时刻时，仍按最后的内容绑定对得上的部分。
    /// </summary>
    private void BindWrites(JointPath path)
    {
        // 模板自己的局部在返回之后不再存在，不参加绑定。
        path = new JointPath { A = path.A.Clone(), B = path.B, Phi = path.Phi, CellMap = path.CellMap, CellMapInverse = path.CellMapInverse };
        path.A.Writes = path.A.Writes.RemoveAll(w => Own(w.Location) || Superseded && Rewritten(w));
        var mark = Solver.Mark;
        if (SameHeap(path, false) is null) return;
        Solver.Undo(mark);
        var writes = PublicWrites(path.A).ToArray();
        ImmutableList<(Term Location, Term Value)>? seen = null;
        foreach (var point in path.B.Trace)
        {
            if (point.Events != path.A.Events || ReferenceEquals(point.Writes, seen)) continue;
            seen = point.Writes;
            var then = new JointPath { A = path.A, B = RegionProver.Snapshot(point), Phi = path.Phi, CellMap = path.CellMap, CellMapInverse = path.CellMapInverse };
            // 没写过的位置也能读出内容（新对象的零值），那不是模板的写入；与路径条件矛盾的绑定只说明选错了时刻。
            if (SameHeap(then, false) is null && writes.All(w => Written(point, MapCells(Terms, path.CellMap, Solver.Fold(path.Phi, w.Location))))
                && !Solver.Infeasible(path.Phi)) return;
            Solver.Undo(mark);
        }
        SameHeap(path, false);

        static bool Written(TracePoint point, Term location) => point.Writes.Any(w => ReferenceEquals(w.Location, location));
        bool Rewritten((Term Location, Term Value) initial)
        {
            if (!Initial(Solver.Fold(path.Phi, initial.Value))) return false;
            var location = MapCells(Terms, path.CellMap, Solver.Fold(path.Phi, initial.Location));
            var last = path.B.Writes.LastOrDefault(w => ReferenceEquals(w.Location, location));
            return last.Location is not null && !ReferenceEquals(Solver.Fold(path.Phi, last.Value), Solver.Fold(path.Phi, initial.Value));
        }
    }

    /// <summary>
    /// 调用方拿着的某个同类型的整体值（实参、局部、求过的值），各叶子与形参已绑定的叶子都相同：其余叶子就是它的。
    /// 有几个不同的整体值都对得上时分不出是哪一个。
    /// </summary>
    private Dictionary<Term, Term>? Held(JointPath path, DefinitionRef structure, Term formal, Leaf[] leaves)
    {
        var bound = formal.Args.Select(Solver.Apply).ToArray();
        var open = Enumerable.Range(0, leaves.Length).Where(i => !Terms.IsView(structure, i) && bound[i].HasFormal).ToArray();
        if (open.Length == 0 || open.Any(i => !bound[i].IsAtom(AtomKind.Formal)) || !bound.Any(b => !b.HasFormal && !b.IsConstant)) return null;
        var values = path.B.Frames[0].Arguments.Concat(path.B.Frames[0].Env.Values).Concat(path.B.Trace.SelectMany(p => p.Nodes.Values))
            .Where(v => v.Kind == TermKind.Tuple && v.Args.Length == leaves.Length && structure.Equals(v.Key))
            .Where(v => Enumerable.Range(0, leaves.Length).All(i => open.Contains(i) || Terms.IsView(structure, i) || ReferenceEquals(Solver.Fold(path.Phi, v.Args[i]), Solver.Fold(path.Phi, bound[i]))))
            .Distinct(ReferenceEqualityComparer.Instance).Cast<Term>().ToArray();
        if (values is not [var only]) return null;
        var found = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
        foreach (var i in open) found[bound[i]] = only.Args[i];
        return found;
    }

    /// <summary>
    /// 按值传递的结构体形参是一个整体值：已绑定的叶子都是同一位置在同一时刻各字段的读取时，其余叶子绑定为这个位置其余字段在那一刻的内容。
    /// </summary>
    private void Siblings(JointPath path)
    {
        if (Formals is null) return;
        foreach (var formal in Formals)
        {
            if (formal.Kind != TermKind.Tuple || formal.Key is not DefinitionRef structure) continue;
            var leaves = interpreter.Leaves(structure);
            if (leaves.Length != formal.Args.Length || leaves.Any(l => l.Path.Count == 0)) continue;
            if (Held(path, structure, formal, leaves) is { } same)
            {
                Solver.Bind(same);
                continue;
            }
            Term? root = null;
            var version = -1;
            var consistent = true;
            var open = new List<int>();
            for (var i = 0; i < leaves.Length && consistent; i++)
            {
                if (Terms.IsView(structure, i)) continue;
                var bound = Solver.Apply(formal.Args[i]);
                if (bound.HasFormal) { open.Add(i); continue; }
                if (bound.Kind != TermKind.Read || TermTable.PathOf(bound.Args[0]) is var at && at.Count < leaves[i].Path.Count
                    || Terms.Truncate(bound.Args[0], at.Count - leaves[i].Path.Count) is not { } here
                    || !ReferenceEquals(Terms.Append(here, leaves[i].Path), bound.Args[0])
                    || root is not null && (!ReferenceEquals(root, here) || version != bound.Aux))
                { consistent = false; break; }
                root = here;
                version = bound.Aux;
            }
            if (!consistent || root is null || open.Count == 0) continue;
            if (path.B.Trace.FirstOrDefault(p => p.Version == version) is not { } point) continue;
            var heap = new SideState
            {
                Frames = [], Writes = point.Writes, Version = point.Version, Exposed = point.Exposed, Fresh = point.Fresh,
                Initialized = point.Initialized, ActiveCctors = point.ActiveCctors, Settled = point.Settled,
            };
            var trial = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
            foreach (var i in open)
            {
                if (interpreter.ReadScalar(heap, Terms.Append(root, leaves[i].Path), leaves[i], false) is not { } content) { trial.Clear(); break; }
                trial[formal.Args[i]] = content;
            }
            if (trial.Count > 0) Solver.Bind(trial);
        }
    }

    // ---- 堆与上下文 ----

    /// <summary>与实参和内存都无关的初值。</summary>
    internal static bool Initial(Term value) => value.IsConstant || value.IsAtom(AtomKind.Text);

    /// <summary>发现：位置在模板一侧展开出来的帧里（调用方的局部编号为 0）。</summary>
    internal static bool Own(Term location) => location.Root == RootKind.Cell && location.Aux != 0;

    private IEnumerable<(Term Location, Term Value)> PublicWrites(SideState side) =>
        side.Writes.Where(w => !TermTable.Immutable(w.Location) && !interpreter.Private(side, w.Location));

    private Term? ReadAs(SideState side, Term location, Term like) =>
        interpreter.ReadScalar(side, location, new Leaf(FieldPath.Empty, like.Hint ?? interpreter.Types.Int32, like.Width, like.Bit), false);

    /// <summary>
    /// 两侧公共存储相等。发现时以模板的写入为准：每个写入在调用方有相同位置、相同值（调用方多出的写入留给区域规划）；
    /// 复核时两侧任一侧写过的位置内容都要相等。live 不为空时比较全部存储（块入口）：方法自己的单元只比较其中活跃的局部。
    /// </summary>
    private string? SameHeap(JointPath path, bool all, IReadOnlySet<Variable>? live = null)
    {
        if (path.A.Version != path.B.Version) return "堆版本不同";
        var a = (all ? path.A.Writes.Where(w => Observable(w.Location, live)) : PublicWrites(path.A)).ToArray();
        var b = (all ? path.B.Writes.Where(w => Observable(w.Location, live)) : PublicWrites(path.B)).ToArray();
        if (mode == JointMode.Discovery)
        {
            foreach (var (location, value) in a)
            {
                var applied = MapCells(Terms, path.CellMap, Solver.Fold(path.Phi, location));
                var mappedValue = MapCells(Terms, path.CellMap, value);
                if (applied.HasFormal)
                {
                    var found = false;
                    // 经引用形参的写入可能落在调用方的私有单元（结构体局部）上：在调用方的全部写入里找。
                    foreach (var (other, otherValue) in path.B.Writes)
                    {
                        var trial = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
                        if (Solver.Match(applied, other, trial) && Solver.MatchUnder(path.Phi, mappedValue, otherValue, trial))
                        {
                            Solver.Bind(trial);
                            found = true;
                            break;
                        }
                    }
                    if (!found) return $"模板写入 {applied} 在调用方没有对应";
                    continue;
                }
                if (ReadAs(path.B, applied, mappedValue) is not { } actual) return $"调用方 {applied} 的内容不可判定";
                // 调用方没写过这个位置时，不用它的原内容去绑定未确定的形参：那只是一次空洞的猜测，θ 又在各路径间共享。
                // 事件正把它交给被调方时不同：被调方要读的就是这个内容。
                if (Solver.Apply(mappedValue).HasFormal && actual.Kind == TermKind.Read && ReferenceEquals(actual.Location, applied)
                    && !(applied.Root == RootKind.Cell && path.B.Exposed.Contains(interpreter.CellOf(applied))) && !path.B.Writes.Any(w => ReferenceEquals(w.Location, applied)))
                    return $"模板写入 {applied} 在调用方没有出现";
                if (!Solver.UnifyUnder(path.Phi, mappedValue, actual)) return $"写入不同（{applied}：{Solver.Apply(mappedValue)} 与 {actual}）";
            }
            return null;
        }
        var checkedLocs = new HashSet<Term>(ReferenceEqualityComparer.Instance);
        foreach (var (locA, valA) in a)
        {
            var locB = all ? locA : MapCells(Terms, path.CellMap, locA);
            if (!checkedLocs.Add(locB)) continue;
            var x = ReadAs(path.A, locA, valA);
            var y = ReadAs(path.B, locB, valA);
            if (x is null || y is null) return $"{locA} 的内容不可判定";
            if (!ReferenceEquals(Solver.Fold(path.Phi, MapCells(Terms, path.CellMap, x)), Solver.Fold(path.Phi, y)))
                return $"写入不同（{locA}：{x} 与 {y}）";
        }
        foreach (var (locB, valB) in b)
        {
            if (checkedLocs.Contains(locB)) continue;
            var locA = !all && locB.Root == RootKind.Cell && path.CellMapInverse.TryGetValue(interpreter.CellOf(locB), out var mappedA)
                ? Terms.CellRoot(mappedA.Aux, TermTable.CellVariable(mappedA), locB.Path) : locB;
            var x = ReadAs(path.A, locA, valB);
            var y = ReadAs(path.B, locB, valB);
            if (x is null || y is null) return $"{locB} 的内容不可判定";
            if (!ReferenceEquals(Solver.Fold(path.Phi, MapCells(Terms, path.CellMap, x)), Solver.Fold(path.Phi, y)))
                return $"写入不同（{locB}：{x} 与 {y}）";
        }
        return null;
    }

    /// <summary>块入口处之后还可能读到的存储：展开帧的单元在帧结束后不可见；方法自己的单元只在局部活跃时可见。</summary>
    private static bool Observable(Term location, IReadOnlySet<Variable>? live) =>
        location.Root != RootKind.Cell || location.Aux == 0 && (live is null || live.Contains(TermTable.CellVariable(location)));

    /// <summary>异常上下文：最内层 try 的处理块与其入口活跃局部的值。</summary>
    private (ulong? Handler, IReadOnlyDictionary<Variable, Term> Live) Context(SideState side)
    {
        if (side.OuterContext is { } outer) return outer;
        var bottom = side.Frames[0];
        var program = bottom.Program;
        var unit = program.Units[bottom.Unit];
        if (program.HandlerOf(unit.Source) is not { } region) return (null, new Dictionary<Variable, Term>());
        var live = new Dictionary<Variable, Term>();
        foreach (var variable in program.HandlerLiveIn(region))
        {
            if (region.Exception?.Variable.Equals(variable) == true) continue;
            if (bottom.Env.TryGetValue(variable, out var value)) live[variable] = value;
            else if (program.Cells.Contains(variable)) continue;
            else if (side.Entry is not null && Local(program, variable) is { } local) live[variable] = side.Entry(local);
        }
        return (region.HandlerEntry, live);
    }

    private static LocalValue? Local(Program program, Variable variable) => program.LocalOf(variable);

    /// <summary>可能抛出的事件处，两侧异常上下文相同；发现时只比较处理块（活跃局部由复核比较）。</summary>
    private string? SameContext(JointPath path)
    {
        var a = Context(path.A);
        var b = Context(path.B);
        if (a.Handler != b.Handler) return "异常处理上下文不同";
        if (mode == JointMode.Discovery || a.Handler is null) return null;
        foreach (var variable in a.Live.Keys.Union(b.Live.Keys))
            if (!a.Live.TryGetValue(variable, out var x) || !b.Live.TryGetValue(variable, out var y)
                || !ReferenceEquals(Solver.Fold(path.Phi, MapCells(Terms, path.CellMap, x)), Solver.Fold(path.Phi, y)))
                return $"处理块入口活跃的 {variable} 不同（{a.Live.GetValueOrDefault(variable)} 与 {b.Live.GetValueOrDefault(variable)}）";
        return HandlerCells(path);
    }

    /// <summary>
    /// 复核：处理块还要读的、以存储单元建模的局部。抛出时两侧的内容要相同；一侧正把它传给被调方、另一侧传的是别的单元时，被调方抛出之前可能改过它，也算不同。
    /// </summary>
    private string? HandlerCells(JointPath path)
    {
        if (path.A.Frames.Count == 0 || path.B.Frames.Count == 0) return null;
        var (old, now) = (path.A.Frames[0].Program, path.B.Frames[0].Program);
        IEnumerable<Variable> Read(Program program, Frame bottom) => program.HandlerOf(program.Units[bottom.Unit].Source) is { } region ? program.HandlerLiveIn(region) : [];
        foreach (var variable in Read(old, path.A.Frames[0]).Union(Read(now, path.B.Frames[0])))
        {
            if (!old.Cells.Contains(variable) && !now.Cells.Contains(variable) || Local(old, variable) is not { } local) continue;
            var cell = Terms.CellRoot(0, variable, FieldPath.Empty);
            if (path.CellMap.TryGetValue(cell, out var other) && !ReferenceEquals(other, cell) || path.CellMapInverse.TryGetValue(cell, out other) && !ReferenceEquals(other, cell))
                return $"处理块要读的 {variable} 只在一侧传给了被调方";
            var (x, y) = (interpreter.ReadValue(path.A, cell, local.Type, false), interpreter.ReadValue(path.B, cell, local.Type, false));
            if (x is null || y is null || !ReferenceEquals(Solver.Fold(path.Phi, MapCells(Terms, path.CellMap, x)), Solver.Fold(path.Phi, y))) return $"处理块要读的 {variable} 不同（{x} 与 {y}）";
        }
        return null;
    }

    /// <param name="at">抛出那一刻的情形，与 path 不同时给出，见 <see cref="Raised"/>。</param>
    private string? SameThrow(JointPath path, ThrowInfo a, ThrowInfo b, JointPath? at = null)
    {
        if (a.ExceptionType != b.ExceptionType) return $"抛出的异常不同（{a.ExceptionType ?? "对象"} 与 {b.ExceptionType ?? "对象"}）";
        if (a.Exception is not null && (b.Exception is null || !Solver.UnifyUnder(path.Phi, MapCells(Terms, path.CellMap, a.Exception), b.Exception))) return "抛出的异常对象不同";
        if (a.Exception is not null) { interpreter.Escape(path.A, a.Exception); interpreter.Escape(path.B, b.Exception!); }
        return SameHeap(path, false) ?? SameContext(at ?? path);
    }

    private string? SameReturn(JointPath path, Term? a, Term? b)
    {
        if ((a is null) != (b is null)) return "返回值有无不同";
        if (a is not null && !Solver.UnifyUnder(path.Phi, MapCells(Terms, path.CellMap, a), b!)) return $"返回值不同（{a} 与 {b}）";
        if (a is not null) { interpreter.Escape(path.A, a); interpreter.Escape(path.B, b!); }
        return SameHeap(path, false);
    }

    /// <summary>复核的同步点：同一未改动的块入口，活跃局部与全部存储相等。</summary>
    /// <summary>两侧在同一未改动的块入口的差异：堆或活跃局部不同；相同时为 null。</summary>
    /// <summary>
    /// 复核中一侧到达未改动的块入口：另一侧自上一对对应的事件以来到过这里、且当时的状态与这一侧此刻相同时，两侧在这里汇合
    /// （此后执行同样的代码；另一侧先到，已经往前走了）。否则记下这一侧此刻的状态。
    /// </summary>
    private bool Met(JointPath path, ulong block, bool a)
    {
        if ((a ? path.SeenB : path.SeenA).TryGetValue(block, out var earlier))
        {
            var pair = new JointPath
            {
                A = a ? path.A : earlier, B = a ? earlier : path.B, Phi = path.Phi,
                CellMap = path.CellMap, CellMapInverse = path.CellMapInverse,
            };
            if (Divergence(pair, block) is not { } divergence) return true;
            path.Divergence ??= $"块 0x{block:x}（先后到达）：{divergence}";
        }
        if (a) path.SeenA = path.SeenA.SetItem(block, path.A.Clone());
        else path.SeenB = path.SeenB.SetItem(block, path.B.Clone());
        return false;
    }

    /// <summary>
    /// 被调方经地址写过的单元不在写入表里：两侧都要读出来比较。一侧把局部传给了调用、另一侧传的是别的单元时，后者要另外写回这个局部。
    /// </summary>
    private string? CalledContent(JointPath path, Program program, Variable variable)
    {
        var cell = Terms.CellRoot(0, variable, FieldPath.Empty);
        if (!path.A.CallCells.Contains(cell) && !path.B.CallCells.Contains(cell)) return null;
        if (Local(program, variable) is not { } local) return null;
        var x = interpreter.ReadValue(path.A, cell, local.Type, false);
        var y = interpreter.ReadValue(path.B, cell, local.Type, false);
        if (x is null || y is null) return $"{variable} 的内容不可判定";
        return ReferenceEquals(Solver.Fold(path.Phi, MapCells(Terms, path.CellMap, x)), Solver.Fold(path.Phi, y)) ? null : $"调用写过的 {variable} 不同（{x} 与 {y}）";
    }

    private string? Divergence(JointPath path, ulong block)
    {
        if (path.A.Frames.Count != 1 || path.B.Frames.Count != 1) return "仍在展开的调用中";
        var program = path.A.Frames[0].Program;
        // 汇合之后还会再次走进改写过的区域，那里读的可能是原方法体此刻已经不用的局部：两侧的活跃局部都要相同。
        // 替换新引入的局部除外，区域的证明对它们的入口内容没有假设。
        var live = program.LiveIn(block).Union(path.B.Frames[0].Program.LiveIn(block).Where(v => program.LocalOf(v) is not null)).ToHashSet();
        if (SameHeap(path, true, live) is { } heap) return heap;
        foreach (var variable in live)
        {
            if (program.Cells.Contains(variable))
            {
                if (CalledContent(path, program, variable) is { } content) return content;
                continue;
            }
            var x = path.A.Frames[0].Env.GetValueOrDefault(variable);
            var y = path.B.Frames[0].Env.GetValueOrDefault(variable);
            if (x is null && y is null) continue;
            if (x is null || y is null)
            {
                var local = Local(program, variable) ?? Local(path.B.Frames[0].Program, variable);
                if (local is null || path.A.Entry is null) return $"活跃的 {variable} 只在一侧有值";
                x ??= path.A.Entry(local);
                y ??= path.B.Entry!(local);
            }
            if (!ReferenceEquals(Solver.Fold(path.Phi, MapCells(Terms, path.CellMap, x)), Solver.Fold(path.Phi, y))) return $"活跃的 {variable} 不同（{x} 与 {y}）";
        }
        return null;
    }
}

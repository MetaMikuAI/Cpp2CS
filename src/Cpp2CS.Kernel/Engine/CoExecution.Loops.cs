using System.Collections.Immutable;
using Cpp2CS.Kernel.Sources;
using Cpp2CS.Snapshot;

namespace Cpp2CS.Kernel.Engine;

public sealed partial class CoExecution
{
    private sealed record Invariant(BlockId Left, BlockId Right, ImmutableArray<(Term Left, Term Right)> Pairs,
        PathConditions Conditions);

    private (Side Left, Side Right)? witness;
    private long nextAtom;

    private Term LoopAtom(int width)
    {
        // 取池中尚不存在的原子，声明的操作数及图中已有的任意值均不能与它同名。
        nextAtom = Math.Max(nextAtom, terms.Count);
        int before = terms.Count;
        Term atom;
        do atom = terms.Arbitrary(-1, default, 0, 0, nextAtom++, width);
        while (terms.Count == before);
        return atom;
    }

    private static string Route(Side side) =>
        string.Join(" ", side.Route.Reverse().Select(e => e.ToString()).Append(side.Block.ToString()));

    private string Failure(Refuted error) => witness is { } s
        ? $"{error.Message}（现场 {Route(s.Left)} 在 {s.Left.Block}.{s.Left.Index}，模板 {Route(s.Right)} 在 {s.Right.Block}.{s.Right.Index}）"
        : error.Message;

    private void Trace(State state, bool swapped = false)
    {
        witness = state.Inducting ? swapped ? (state.Template, state.Native) : (state.Native, state.Template) : null;
    }

    private static void RequireReducible(params PlacedGraph[] graphs)
    {
        foreach (var graph in graphs)
            if (graph.Shape.IrreducibleEdges != 0)
                throw new Refuted(Verdict.Insufficient, $"图 {graph.Graph} 有不可归约的环：{graph.Shape.IrreducibleEdges} 条回边的目标不支配源块") { Unsupported = true };
    }

    // 分叉的各臂先构造实参行，选定可行的臂后才在这里处理到达。这样不可行的回边不产生反驳。
    private Event? Arrival(ref State state, Role role, PlacedGraph? graph, Side side)
    {
        bool again = side.Visits[side.Block.Index] > 1;
        if (graph is null || side.Callee || run is not null && role == Role.Template)
        {
            if (again) throw new Refuted(Verdict.Insufficient, $"展开的模板经过回边到 {side.Block}，缺少模板内的环证明") { Unsupported = true };
        }
        else if (run is not null)
        {
            bool reaches = run.Reaching[side.Block.Index] || state.Trail!.Tail;
            if (reaches && graph.Shape.InIrreducibleRegion(side.Block))
                throw new Refuted(Verdict.Insufficient, $"通往落点的路径经过不可归约的环：{Route(side)}") { Unsupported = true };
            if (reaches && graph.Shape.IsLoopHead(side.Block))
            {
                if (run.Peeking) return new Event(EventKind.LoopHead);
                if (again)
                {
                    if (state.Trail!.Entered)
                        throw new Refuted(Verdict.Insufficient, $"声明窗口内经过回边到 {side.Block}，模板没有对应的环；路径 {Route(side)}") { Unsupported = true };
                    // 已经从同一个头的任意到达状态探索过其后的所有路径。
                    return new Event(EventKind.Departed);
                }
                if (!state.Trail!.Entered)
                {
                    state = ContextAtHead(state);
                    return null;
                }
                if (graph.Shape.InNaturalLoop(side.Block, run.Claim.Landing.Block))
                    return new Event(EventKind.LoopHead);
            }
        }
        else
        {
            if (!side.Heads.IsEmpty && !graph.Shape.InNaturalLoop(side.Heads.Peek(), side.Block))
                return new Event(EventKind.LoopExit);
            if (graph.Shape.IsLoopHead(side.Block) && (!again || !side.Heads.IsEmpty && side.Heads.Peek() == side.Block))
                return new Event(EventKind.LoopHead);
        }
        if (again) throw new Refuted(Verdict.Insufficient, $"同一路径第二次进入 {side.Block} 而未配成切点对，图 {graph?.Graph} 路径 {Route(side)}") { Unsupported = true };
        state = Place(state, role, side with { Arrived = false });
        return null;
    }

    private State ContextAtHead(State state)
    {
        var side = state.Native;
        var env = side.Env;
        var generalized = new HashSet<Term>();
        foreach (var parameter in nativeGraph.Parameters(side.Block))
        {
            generalized.Add(env[parameter]);
            env = env.SetItem(parameter, LoopAtom(parameter.Width));
        }
        return Forget(state, generalized) with { Native = side with { Env = env, Arrived = false } };
    }

    private State Forget(State state, HashSet<Term> generalized)
    {
        // 帧对象的身份、暴露关系也属于活跃状态，只猜块参数的等式无法重建它们。
        if (!state.Objects.IsEmpty)
            throw new Refuted(Verdict.Insufficient, "切点处有模板帧对象，缺少帧地址与内容的不变式") { Unsupported = true };
        return state with
        {
            Conditions = state.Conditions.AtLoopHead(generalized), NativeWrites = [], TemplateWrites = [],
            Epoch = state.Epoch + 1, Serial = state.Serial + 1, Memory = state.Memory?.AtLoopHead(), PureCalls = [],
        };
    }

    // 双方停在块首后才提名。单侧的首次到达可以越过；已经配成对的回边与出口必须同步。
    private bool AtCut(State state, Event left, Event right)
    {
        static bool Boundary(Event e) => e.Kind is EventKind.LoopHead or EventKind.LoopExit;
        Trace(state);
        if (!Boundary(left) && !Boundary(right)) return false;
        witness = (state.Native, state.Template);
        var a = state.Native;
        var b = state.Template;
        bool newLeft = left.Kind == EventKind.LoopHead && a.Visits[a.Block.Index] == 1;
        bool newRight = right.Kind == EventKind.LoopHead && b.Visits[b.Block.Index] == 1;
        if (newLeft && newRight)
        {
            Explore(BeginInduction(state));
        }
        else if (newLeft || newRight)
        {
            Explore(newLeft ? state with { Native = a with { Arrived = false } }
                : state with { Template = b with { Arrived = false } });
        }
        else if (left.Kind == EventKind.LoopExit && right.Kind == EventKind.LoopExit)
        {
            Explore(state with
            {
                Cuts = state.Cuts.Pop(), Native = a with { Heads = a.Heads.Pop() }, Template = b with { Heads = b.Heads.Pop() },
            });
        }
        else if (left.Kind == EventKind.LoopHead && right.Kind == EventKind.LoopHead)
        {
            var invariant = state.Cuts.Peek();
            if (a.Block != invariant.Left || b.Block != invariant.Right)
                throw new Refuted(Verdict.Insufficient, "回边没有同时返回同一对切点");
            CompareWrites(ref state);
            foreach (var (x, y) in invariant.Pairs)
                if (!ReferenceEquals(state.Conditions.Evaluate(a.Env[x]), state.Conditions.Evaluate(b.Env[y])))
                    throw new Refuted(Verdict.Insufficient, $"切点归纳不成立：{x} 与 {y} 在回边上的值不同，现场 {a.Env[x]}，模板 {b.Env[y]}");
            if (!state.Conditions.Implies(invariant.Conditions))
                throw new Refuted(Verdict.Insufficient, "切点归纳不成立：回边不能推出保留的路径条件");
            if (!state.Objects.IsEmpty)
                throw new Refuted(Verdict.Insufficient, "回边带有切点未对应的模板帧对象");
            paths++;
        }
        else throw new Refuted(Verdict.Insufficient, $"环的去向不同：现场 {Name(left)}，模板 {Name(right)}");
        return true;
    }

    private State BeginInduction(State state)
    {
        CompareWrites(ref state);
        var left = state.Native;
        var right = state.Template;
        var rightParameters = templateGraph.Parameters(right.Block);
        var available = new Dictionary<Term, Queue<Term>>();
        foreach (var p in rightParameters)
        {
            var value = state.Conditions.Evaluate(right.Env[p]);
            if (!available.TryGetValue(value, out var choices)) available[value] = choices = new();
            choices.Enqueue(p);
        }
        var pairs = ImmutableArray.CreateBuilder<(Term, Term)>();
        var generalized = new HashSet<Term>();
        var leftEnv = left.Env;
        var rightEnv = right.Env;
        foreach (var p in (leftGraph ?? nativeGraph).Parameters(left.Block))
        {
            var value = state.Conditions.Evaluate(left.Env[p]);
            generalized.Add(left.Env[p]);
            var atom = LoopAtom(p.Width);
            leftEnv = leftEnv.SetItem(p, atom);
            if (available.TryGetValue(value, out var choices) && choices.TryDequeue(out var q))
            {
                pairs.Add((p, q));
                rightEnv = rightEnv.SetItem(q, atom);
            }
        }
        foreach (var q in rightParameters) generalized.Add(right.Env[q]);
        foreach (var choices in available.Values)
            foreach (var q in choices) rightEnv = rightEnv.SetItem(q, LoopAtom(q.Width));
        var next = Forget(state, generalized);
        return next with
        {
            Inducting = true,
            Native = left with { Env = leftEnv, Heads = left.Heads.Push(left.Block), Arrived = false },
            Template = right with { Env = rightEnv, Heads = right.Heads.Push(right.Block), Arrived = false },
            Cuts = state.Cuts.Push(new(left.Block, right.Block, pairs.ToImmutable(), next.Conditions)),
        };
    }
}

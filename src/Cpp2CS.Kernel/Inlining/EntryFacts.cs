using Cpp2CS.Ir;
using Cpp2CS.Recovery.Effects;

namespace Cpp2CS.Recovery.Inlining;

/// <summary>
/// 入口事实：程序点上成立、可以在该点重新求值的事实（前向必达数据流，汇合处取交集）。
/// 局部等于某个可重算的表达式（字段与元素读取、运算）；某个位置此刻存着某个可重算的值；路径上的分支条件；已解引用的局部非空；已初始化的类型。
/// 写入可能重叠的位置、调用与其他屏障使涉及内存的事实失效；局部被改写使提到它的事实失效；处理块入口只知道之前可能交出过哪些地址。
/// 内联认回的调用等价于它的模板：模板只读（摘要中没有事件、没有对外可见的写入）时这次调用不是屏障。
/// 这些事实描述证明入口的状态：两侧共同的初始堆与路径条件，以及调用方局部的值。
/// </summary>
internal sealed class EntryFacts
{
    internal sealed class State
    {
        public Dictionary<Variable, ManagedValue> Vars { get; init; } = [];
        public Dictionary<ManagedValue, ManagedValue> Known { get; init; } = [];
        public Dictionary<ManagedValue, bool> Literals { get; init; } = [];
        public HashSet<Variable> NonNull { get; init; } = [];
        public HashSet<int> NonNullArgs { get; init; } = [];
        public HashSet<Variable> Escaped { get; init; } = [];
        /// <summary>事实已作废，或程序点不可达：之前交出过哪些局部的地址不全在 Escaped 里。</summary>
        public bool Detached { get; set; }
        public HashSet<int> EscapedArgs { get; init; } = [];
        public HashSet<DefinitionRef> Initialized { get; init; } = new(InstantiationComparer.Instance);
        public State Copy() => new()
        {
            Vars = new(Vars), Known = new(Known), Literals = new(Literals),
            NonNull = [.. NonNull], NonNullArgs = [.. NonNullArgs],
            Detached = Detached, Escaped = [.. Escaped], EscapedArgs = [.. EscapedArgs],
            Initialized = new(Initialized, InstantiationComparer.Instance),
        };

        /// <summary>引用此刻已知非空：解引用过、是新对象，或判断过它。</summary>
        public bool NotNull(ManagedValue value) => IsKnownNonNull(value, this) || Literals.Any(l =>
            l.Key is ComparisonValue { Condition: Cond.Eq or Cond.Ne, Right: ConstantValue { Bits: 0 } } test && test.Left.Equals(value) && l.Value == (test.Condition == Cond.Ne));

        /// <summary>去掉由分支条件和检查得来的事实；交出过的地址、已做过的类初始化不是推测，照旧。</summary>
        public State Unconditioned()
        {
            var copy = Copy();
            copy.Known.Clear();
            copy.Literals.Clear();
            copy.NonNull.Clear();
            copy.NonNullArgs.Clear();
            return copy;
        }

        public bool Same(State other)
        {
            static bool Equal<K, V>(Dictionary<K, V> x, Dictionary<K, V> y) where K : notnull => x.Count == y.Count && x.All(p => y.TryGetValue(p.Key, out var v) && Equals(p.Value, v));
            return ReferenceEquals(this, other) || Detached == other.Detached && NonNull.SetEquals(other.NonNull) && NonNullArgs.SetEquals(other.NonNullArgs)
                && Escaped.SetEquals(other.Escaped) && EscapedArgs.SetEquals(other.EscapedArgs) && Initialized.SetEquals(other.Initialized)
                && Equal(Vars, other.Vars) && Equal(Literals, other.Literals) && Equal(Known, other.Known);
        }

        /// <summary>v 等于位置 e 此刻的内容：v 的定义就是 e，或 e 已知存着与 v 相同的值。</summary>
        private bool Holds(Variable variable, ManagedValue location) =>
            Vars.TryGetValue(variable, out var defined) && (defined.Equals(location) || Known.TryGetValue(location, out var content) && content.Equals(defined));

        public bool Narrow(State other)
        {
            var changed = false;
            foreach (var (k, v) in Vars.ToArray())
            {
                if (other.Vars.TryGetValue(k, out var o) && o.Equals(v)) continue;
                // 两侧定义不同，但都等于同一位置的内容：保留为该位置的读取。
                var location = o is FieldValue or StaticFieldValue or ArrayElementValue ? o : v is FieldValue or StaticFieldValue or ArrayElementValue ? v : null;
                if (o is not null && location is not null && Holds(k, location) && other.Holds(k, location))
                {
                    if (!v.Equals(location)) { Vars[k] = location; changed = true; }
                    continue;
                }
                Vars.Remove(k);
                changed = true;
            }
            foreach (var (k, v) in Known.ToArray())
                if (!other.Known.TryGetValue(k, out var o) || !o.Equals(v)) { Known.Remove(k); changed = true; }
            foreach (var (k, v) in Literals.ToArray())
                if (!other.Literals.TryGetValue(k, out var o) || o != v) { Literals.Remove(k); changed = true; }
            changed |= NonNull.RemoveWhere(v => !other.NonNull.Contains(v)) > 0;
            changed |= NonNullArgs.RemoveWhere(i => !other.NonNullArgs.Contains(i)) > 0;
            var escapedBefore = Escaped.Count;
            Escaped.UnionWith(other.Escaped);
            changed |= Escaped.Count != escapedBefore || other.Detached && !Detached;
            Detached |= other.Detached;
            var escapedArgsBefore = EscapedArgs.Count;
            EscapedArgs.UnionWith(other.EscapedArgs);
            changed |= EscapedArgs.Count != escapedArgsBefore;
            changed |= NonNull.RemoveWhere(Escaped.Contains) > 0;
            changed |= NonNullArgs.RemoveWhere(EscapedArgs.Contains) > 0;
            changed |= Initialized.RemoveWhere(t => !other.Initialized.Contains(t)) > 0;
            return changed;
        }
    }

    private readonly Program program;
    private readonly Func<ManagedCall, bool>? readOnly;
    private readonly Func<ManagedCall, bool>? nonNull;
    private readonly Func<ManagedCall, IReadOnlyList<TemplateSummaries.Post>>? posts;
    private readonly Func<MethodRef, bool>? onlyBuilds;
    private readonly Func<NewObjectValue, IReadOnlyList<TemplateSummaries.Post>>? created;
    private readonly Dictionary<ulong, State> entries = [];
    /// <summary>取过地址或被改写过的实参：它们的内容会变，其余按值传递的结构体实参在整个方法中不变。</summary>
    private readonly HashSet<int> changing = [];

    /// <summary>不动点迭代处理的块数（诊断）。</summary>
    public int Visits { get; }

    /// <param name="readOnly">折回的调用只读，不改变内存。</param>
    /// <param name="nonNull">折回的调用从不返回空。原生代码里内联的方法体说明了这一点，后面不再判空；折回之后要由被调方法得知。</param>
    /// <param name="posts">折回的调用返回时，它写过的字段里是什么。</param>
    /// <param name="onlyBuilds">构造函数只写正在构造的对象，不改变按引用传给它的内容。</param>
    /// <param name="created">构造函数返回时，它写过的字段里是什么。</param>
    public EntryFacts(Program program, Func<ManagedCall, bool>? readOnly = null, Func<ManagedCall, bool>? nonNull = null, Func<ManagedCall, IReadOnlyList<TemplateSummaries.Post>>? posts = null,
        Func<MethodRef, bool>? onlyBuilds = null, Func<NewObjectValue, IReadOnlyList<TemplateSummaries.Post>>? created = null)
    {
        this.program = program;
        this.readOnly = readOnly;
        this.nonNull = nonNull;
        this.posts = posts;
        this.onlyBuilds = onlyBuilds;
        this.created = created;
        var body = program.Body;
        foreach (var statement in body.Blocks.SelectMany(b => b.Statements))
        {
            var values = ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk).OfType<AddressValue>().Select(a => a.Target);
            foreach (var target in statement is ManagedStore store ? values.Append(store.Target) : values)
                if (RootArg(target) is { } argument) changing.Add(argument.Index);
        }
        var handlers = body.Regions.Select(r => r.HandlerEntry).Where(program.Blocks.ContainsKey).ToHashSet();
        var roots = new List<ulong> { body.Blocks[0].Address };
        roots.AddRange(handlers.Where(h => h != body.Blocks[0].Address));
        var rank = ReversePostorder(roots);
        // 按逆后序取块、队列去重：前驱大多先于后继处理，合流处的取交次数少。
        var pending = new SortedSet<(int Rank, ulong Block)>();
        void Enqueue(ulong block) => pending.Add((rank.GetValueOrDefault(block, int.MaxValue), block));
        var start = new State();
        if (body.Method.DeclaringType is DefinitionRef owner && (!owner.Definition.IsValueType || body.Method.Method.IsStatic))
            start.Initialized.Add(owner);
        entries[body.Blocks[0].Address] = start;
        foreach (var handler in roots.Skip(1)) entries[handler] = Exposed(handler);
        foreach (var root in roots) Enqueue(root);
        var limit = 64 * program.Blocks.Count + 1000;
        var visits = 0;
        while (pending.Count > 0 && visits++ < limit)
        {
            var next = pending.Min;
            pending.Remove(next);
            var address = next.Block;
            var facts = entries[address].Copy();
            var statements = program.Blocks[address].Statements;
            for (var i = 0; i < statements.Count; i++)
            {
                var statement = statements[i];
                if (i == statements.Count - 1)
                    foreach (var (edge, literal) in Outgoing(statement))
                    {
                        if (handlers.Contains(edge.Target)) continue;
                        var arriving = facts.Copy();
                        if (literal is var (condition, value)) Learn(condition, value, arriving);
                        Copies(edge, arriving);
                        if (!entries.TryGetValue(edge.Target, out var known))
                        {
                            entries[edge.Target] = arriving;
                            Enqueue(edge.Target);
                        }
                        else if (known.Narrow(arriving)) Enqueue(edge.Target);
                    }
                else Apply(statement, facts);
            }
        }
        // 没有到达不动点时，已有的事实不一定在所有路径上成立：全部作废。
        Visits = visits;
        if (pending.Count > 0)
            foreach (var address in entries.Keys.ToArray()) entries[address] = new State { Detached = true };
    }

    /// <summary>处理块入口的事实：控制到达它之前可能交出过地址的局部与实参。能沿正常边或异常边走到它的 try 块的语句都算上，不看先后。</summary>
    private State Exposed(ulong handler)
    {
        var state = new State();
        var seen = new HashSet<ulong>();
        IEnumerable<ulong> Guarded(ulong entry) => program.Body.Regions.Where(r => r.HandlerEntry == entry).SelectMany(r => r.Try);
        var pending = new Stack<ulong>(Guarded(handler));
        while (pending.TryPop(out var address))
        {
            if (!program.Blocks.TryGetValue(address, out var block) || !seen.Add(address)) continue;
            foreach (var statement in block.Statements)
            {
                Apply(statement, state);
                foreach (var edge in ManagedValues.Edges(statement)) Copies(edge, state);
            }
            foreach (var previous in program.Predecessors(address).Concat(Guarded(address))) pending.Push(previous);
        }
        return new() { Escaped = state.Escaped, EscapedArgs = state.EscapedArgs };
    }

    /// <summary>从各根出发的逆后序编号。</summary>
    private Dictionary<ulong, int> ReversePostorder(IReadOnlyList<ulong> roots)
    {
        var post = new List<ulong>();
        var visited = new HashSet<ulong>();
        foreach (var root in roots)
        {
            if (!visited.Add(root)) continue;
            var stack = new Stack<(ulong Block, IEnumerator<ulong> Next)>();
            stack.Push((root, Successors(root).GetEnumerator()));
            while (stack.Count > 0)
            {
                var (block, successors) = stack.Peek();
                if (successors.MoveNext())
                {
                    var target = successors.Current;
                    if (program.Blocks.ContainsKey(target) && visited.Add(target)) stack.Push((target, Successors(target).GetEnumerator()));
                    continue;
                }
                stack.Pop();
                post.Add(block);
            }
        }
        var rank = new Dictionary<ulong, int>();
        for (var i = 0; i < post.Count; i++) rank[post[post.Count - 1 - i]] = i;
        return rank;

        IEnumerable<ulong> Successors(ulong block) => program.Blocks[block].Statements is [.., var last] ? Outgoing(last).Select(o => o.Edge.Target) : [];
    }

    private static IEnumerable<(ManagedEdge Edge, (ManagedValue, bool)? Literal)> Outgoing(ManagedStatement statement) => statement switch
    {
        ManagedBranch b => [(b.Taken, (b.Condition, true)), (b.Fallthrough, (b.Condition, false))],
        _ => ManagedValues.Edges(statement).Select(e => (e, ((ManagedValue, bool)?)null)),
    };

    /// <summary>
    /// 第 index 条语句之前的事实。返回值由各次查询共用，调用者不得改动。证明会把同一个块里的每条语句都当作起点试一遍，
    /// 因此记下已求出的点，并每隔几条语句留一个检查点，下一个起点只需补推检查点之后的语句。
    /// </summary>
    public State At(ulong block, int index)
    {
        if (!entries.TryGetValue(block, out var entry)) return new State { Detached = true };
        if (index == 0) return entry;
        if (points.TryGetValue((block, index), out var known)) return known;
        var statements = program.Blocks[block].Statements;
        var from = Math.Min(index, statements.Count) / CheckpointStride * CheckpointStride;
        while (from > 0 && !points.ContainsKey((block, from))) from -= CheckpointStride;
        var facts = (from == 0 ? entry : points[(block, from)]).Copy();
        for (var i = from; i < index && i < statements.Count; i++)
        {
            if (i > from && i % CheckpointStride == 0) points[(block, i)] = facts.Copy();
            Apply(statements[i], facts);
        }
        return points[(block, index)] = facts;
    }

    private const int CheckpointStride = 8;
    private readonly Dictionary<(ulong Block, int Index), State> points = [];

    // ---- 转移 ----

    /// <summary>可在程序点重新求值、没有副作用的表达式（读取视为可重算：之前已求值过而未抛出）。</summary>
    public static bool Evaluable(ManagedValue value) => value switch
    {
        LocalValue or ArgumentValue or ConstantValue or StringValue or TypeHandleValue or SizeOfValue or FieldHandleValue or MethodHandleValue => true,
        // 经已证明访问器的读取就是字段读取（访问器的证明正是这一点）。
        FieldValue f => Evaluable(f.Receiver),
        StaticFieldValue => true,
        ArrayElementValue e => Evaluable(e.Array) && Evaluable(e.Index),
        ArrayLengthValue a => Evaluable(a.Array),
        StringLengthValue s => Evaluable(s.String),
        AddressValue a => Evaluable(a.Target),
        IndirectValue i => Evaluable(i.Address),
        BinaryValue { Op: not (BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem) } b => Evaluable(b.Left) && Evaluable(b.Right),
        UnaryValue u => Evaluable(u.Operand),
        ConversionValue c => Evaluable(c.Operand),
        ComparisonValue c => Evaluable(c.Left) && Evaluable(c.Right),
        BooleanValue b => Evaluable(b.Left) && Evaluable(b.Right),
        NegatedValue n => Evaluable(n.Operand),
        ChoiceValue c => Evaluable(c.Condition) && Evaluable(c.True) && Evaluable(c.False),
        IsInstValue i => Evaluable(i.Operand),
        _ => false,
    };

    private static bool Mentions(ManagedValue value, Variable variable) =>
        ManagedValues.Walk(value).Any(v => v is LocalValue l && l.Variable.Equals(variable));

    /// <summary>表达式中读内存（随写入与屏障变化）的子值；长度不变。</summary>
    /// <param name="at">给出时按程序点判断：取过地址的局部，在地址交出去之前也没有别处碰得到。</param>
    private IEnumerable<ManagedValue> MemoryReads(ManagedValue value, State? at = null) => ManagedValues.Walk(value).Where(v => v switch
    {
        FieldValue f => !(LocalRooted(f.Receiver) || at is { Detached: false } && RootLocal(f) is { } local && !at.Escaped.Contains(local.Variable)),
        StaticFieldValue or ArrayElementValue or IndirectValue => true,
        _ => false,
    });

    private bool LocalRooted(ManagedValue value) => value switch
    {
        LocalValue local => !program.AddressTaken.Contains(local.Variable) && local.Type is not (ByRefRef or PointerRef) && !ManagedTypes.IsReferenceType(local.Type),
        ArgumentValue argument => !changing.Contains(argument.Index) && argument.Type is not (ByRefRef or PointerRef) && !ManagedTypes.IsReferenceType(argument.Type),
        FieldValue f => !ManagedTypes.IsReferenceType(f.Receiver.Type) && f.Receiver.Type is not (ByRefRef or PointerRef) && LocalRooted(f.Receiver),
        _ => false,
    };

    private static bool Clobbers(ManagedValue target, ManagedValue read) =>
        MemoryFootprint.MayAlias(MemoryFootprint.Of(target), MemoryFootprint.Of(read));

    private void Kill(State facts, Func<ManagedValue, bool> stale)
    {
        foreach (var (k, v) in facts.Vars.ToArray()) if (stale(v)) facts.Vars.Remove(k);
        foreach (var (k, v) in facts.Known.ToArray()) if (stale(k) || stale(v)) facts.Known.Remove(k);
        foreach (var k in facts.Literals.Keys.ToArray()) if (stale(k)) facts.Literals.Remove(k);
    }

    private void Redefine(State facts, Variable variable)
    {
        facts.Vars.Remove(variable);
        facts.NonNull.Remove(variable);
        Kill(facts, v => Mentions(v, variable));
    }

    private void Barrier(State facts) => Kill(facts, v => MemoryReads(v, facts).Any());

    private static LocalValue? RootLocal(ManagedValue value) => value switch
    {
        LocalValue local => local,
        FieldValue f when !ManagedTypes.IsReferenceType(f.Receiver.Type) && f.Receiver.Type is not (ByRefRef or PointerRef) => RootLocal(f.Receiver),
        _ => null,
    };

    /// <summary>写入落在哪个局部或实参自己的存储里；字段的位置可以写成经它的地址。</summary>
    private static ManagedValue? Holder(ManagedValue target) => target switch
    {
        LocalValue or ArgumentValue => target,
        FieldValue { Receiver: AddressValue taken } => Holder(taken.Target),
        IndirectValue { Address: AddressValue taken } => Holder(taken.Target),
        FieldValue f when !ManagedTypes.IsReferenceType(f.Receiver.Type) && f.Receiver.Type is not (ByRefRef or PointerRef) => Holder(f.Receiver),
        _ => null,
    };

    /// <summary>值里整个用到这个局部，不是只读它的某个字段或只取地址：改写它的一个字段，这个值就变了。</summary>
    private static bool Whole(ManagedValue value, Variable variable) => value switch
    {
        LocalValue local => local.Variable.Equals(variable),
        FieldValue when RootLocal(value) is not null => false,
        AddressValue { Target: var target } when RootLocal(target) is not null => false,
        _ => ManagedValues.Children(value).Any(v => Whole(v, variable)),
    };

    private static void AddNonNull(State facts, Variable variable)
    {
        if (!facts.Escaped.Contains(variable)) facts.NonNull.Add(variable);
    }

    private static void AddNonNullArg(State facts, int argIndex)
    {
        if (!facts.EscapedArgs.Contains(argIndex)) facts.NonNullArgs.Add(argIndex);
    }

    private void EscapeArg(State facts, int argIndex)
    {
        facts.EscapedArgs.Add(argIndex);
        Reassign(facts, argIndex);
    }

    /// <summary>实参的内容可能变了：提到它的事实都作废。</summary>
    private void Reassign(State facts, int argIndex)
    {
        facts.NonNullArgs.Remove(argIndex);
        Kill(facts, v => ManagedValues.Walk(v).Any(w => w is ArgumentValue argument && argument.Index == argIndex));
    }

    /// <summary>值里读到的局部与实参没有别处拿着地址：拿着的话，中间的调用、经引用的写入都可能改到它，说过的事实随时不成立。只取地址的不算，地址本身不变。</summary>
    private static bool Settled(ManagedValue value, State facts) => (facts.Escaped.Count == 0 && facts.EscapedArgs.Count == 0) || value switch
    {
        LocalValue local => !facts.Escaped.Contains(local.Variable),
        ArgumentValue argument => !facts.EscapedArgs.Contains(argument.Index),
        AddressValue address when RootLocal(address.Target) is not null || RootArg(address.Target) is not null => true,
        _ => ManagedValues.Children(value).All(v => Settled(v, facts)),
    };

    private static ArgumentValue? RootArg(ManagedValue value) => value switch
    {
        ArgumentValue arg => arg,
        FieldValue f when !ManagedTypes.IsReferenceType(f.Receiver.Type) && f.Receiver.Type is not (ByRefRef or PointerRef) => RootArg(f.Receiver),
        _ => null,
    };

    /// <summary>值里取的地址流到了别处：存进局部、位置，或参与运算。只在语句内用掉的不算：经它读一个字段，或按 ref 传给留不下引用的构造函数。</summary>
    private void EscapeAddresses(ManagedValue value, State facts)
    {
        switch (value)
        {
            case FieldValue { Receiver: AddressValue used }:
                EscapeAddresses(used.Target, facts);
                return;
            case IndirectValue { Address: AddressValue used }:
                EscapeAddresses(used.Target, facts);
                return;
            case NewObjectValue created when !ManagedTypes.Retains(created.Constructor):
                for (var i = 0; i < created.Arguments.Count; i++)
                    if (created.Arguments[i] is AddressValue { Target: var lent } && i < created.Constructor.Method.Parameters.Count && created.Constructor.Concrete(created.Constructor.Method.Parameters[i].Type) is ByRefRef)
                    {
                        if (RootLocal(lent) is null && RootArg(lent) is null || onlyBuilds?.Invoke(created.Constructor) != true) Lend(lent, facts);
                    }
                    else EscapeAddresses(created.Arguments[i], facts);
                return;
            case AddressValue address:
                if (RootLocal(address.Target) is { } local)
                {
                    facts.Escaped.Add(local.Variable);
                    Redefine(facts, local.Variable);
                }
                else if (RootArg(address.Target) is { } arg) EscapeArg(facts, arg.Index);
                break;
        }
        foreach (var child in ManagedValues.Children(value)) EscapeAddresses(child, facts);
    }

    /// <summary>地址只在调用期间交出去：里面的内容可能变了，返回之后没有别处拿着它。</summary>
    private void Lend(ManagedValue target, State facts)
    {
        if (RootLocal(target) is { } local) Redefine(facts, local.Variable);
        else if (RootArg(target) is { } argument) Reassign(facts, argument.Index);
        else EscapeAddresses(target, facts);
    }

    /// <summary>判断过的条件此后成立：分支的一边，或检查没有抛出。</summary>
    private void Learn(ManagedValue condition, bool truth, State facts)
    {
        if (Evaluable(condition) && Settled(condition, facts)) facts.Literals[condition] = truth;
        // 条件先存进局部再判断时，局部定义里的比较同样成立。
        var known = Propagate(condition, facts);
        while (known is ComparisonValue { Condition: Cond.Eq or Cond.Ne, Left: var tested, Right: ConstantValue { Bits: 0 } } outer && tested is ComparisonValue or NegatedValue or BooleanValue)
            (known, truth) = (tested, truth == (outer.Condition == Cond.Ne));
        if (Evaluable(known) && Settled(known, facts)) facts.Literals[known] = truth;
        // 判断的正是某个位置刚写过的内容：对这个位置同样成立。合流之后各侧写进去的局部不同，判断的结果仍然相同。
        var (content, holds) = known is ComparisonValue { Condition: Cond.Eq or Cond.Ne, Left: LocalValue compared, Right: ConstantValue { Bits: 0 } } zero ? (compared, truth == (zero.Condition == Cond.Ne)) : (known, truth);
        if (content is LocalValue)
            foreach (var (location, _) in facts.Known.Where(k => k.Value.Equals(content) && Evaluable(k.Key)).ToArray()) facts.Literals[location] = holds;
        if (known is not ComparisonValue { Condition: Cond.Eq or Cond.Ne, Right: ConstantValue { Bits: 0 } } test || truth != (test.Condition == Cond.Ne) || !ManagedTypes.IsReferenceType(test.Left.Type)) return;
        foreach (var held in new[] { test.Left, (condition as ComparisonValue)?.Left })
            if (held is LocalValue local && ManagedTypes.IsReferenceType(local.Type)) AddNonNull(facts, local.Variable);
            else if (held is ArgumentValue argument && ManagedTypes.IsReferenceType(argument.Type)) AddNonNullArg(facts, argument.Index);
    }

    /// <summary>
    /// 交给调用的地址：局部可能被改写。按 ref 传给留不下引用的方法时，调用返回之后就没有别处能碰到它，此后的赋值与判断照常成立；其余的地址算逃逸。
    /// </summary>
    private void HandOver(ManagedInvocation invocation, State facts)
    {
        var (method, kept) = (invocation.Method, ManagedTypes.Retains(invocation.Method));
        void Pass(ManagedValue operand, TypeRef? declared)
        {
            if (kept || declared is not ByRefRef || operand is not AddressValue { Target: var target }) EscapeAddresses(operand, facts);
            else Lend(target, facts);
        }
        if (invocation.Receiver is { } receiver) Pass(receiver, method.Method.Owner.IsValueType ? new ByRefRef(method.DeclaringType) : null);
        for (var i = 0; i < invocation.Arguments.Count; i++)
            Pass(invocation.Arguments[i], i < method.Method.Parameters.Count ? method.Concrete(method.Method.Parameters[i].Type) : null);
    }

    /// <summary>
    /// 访问过数组元素：下标在界内。数组的长度不变，只记局部与实参里的，不必管存储后来怎样。
    /// 同一个数组的几个常量下标只留最大的，其余由它得出：逐字节解析缓冲区的方法里有几十个，每条都要参加后面的每次判断。
    /// </summary>
    private void Bounded(ManagedValue array, ManagedValue index, State facts)
    {
        var length = new ArrayLengthValue(array, new PrimitiveRef("int"), 32);
        index = Propagate(index, facts);
        if (!Evaluable(index) || MemoryReads(index).Any()) return;
        if (index is ConstantValue constant)
            foreach (var known in facts.Literals.Keys.ToArray())
                if (known is ComparisonValue { Condition: Cond.Ult, Left: ConstantValue other } bound && bound.Right.Equals(length))
                {
                    if (other.Bits >= constant.Bits) return;
                    facts.Literals.Remove(known);
                }
        var within = new ComparisonValue(Cond.Ult, index, length, new PrimitiveRef("bool"));
        if (Settled(within, facts)) facts.Literals[within] = true;
    }

    private static bool IsKnownNonNull(ManagedValue value, State facts) => value switch
    {
        NewObjectValue or NewArrayValue or DelegateValue or StringValue => true,
        BoxValue box => ManagedTypes.BoxesToObject(box.Boxed),
        LocalValue local => facts.NonNull.Contains(local.Variable),
        ArgumentValue arg => facts.NonNullArgs.Contains(arg.Index),
        CheckedCastValue cast => IsKnownNonNull(cast.Operand, facts),
        _ => false,
    };

    private static bool PreciseInit(TypeDef type) =>
        (type.Attributes & System.Reflection.TypeAttributes.BeforeFieldInit) == 0 && type.Methods.Any(m => m.Name == ".cctor");

    /// <summary>语句求值时必定解引用的引用。</summary>
    internal static IEnumerable<ManagedValue> Dereferenced(ManagedStatement statement) => ManagedValues.Of(statement).SelectMany(ManagedValues.WalkEvaluated).Select(value => value switch
    {
        FieldValue f when ManagedTypes.IsReferenceType(f.Receiver.Type) => f.Receiver,
        ArrayElementValue e => e.Array,
        ArrayLengthValue a => a.Array,
        StringLengthValue s => s.String,
        UnboxValue u => u.Operand,
        UnboxAddressValue u => u.Operand,
        _ => null,
    }).OfType<ManagedValue>();

    /// <summary>语句执行之后：必定求值到的解引用过的局部与实参非空，访问过的静态字段、精确静态调用、非值类型构造与 RunClassConstructor 的类型实例已初始化。</summary>
    private void Dereferenced(ManagedStatement statement, State facts)
    {
        foreach (var receiver in Dereferenced(statement))
            if (receiver is LocalValue local) AddNonNull(facts, local.Variable);
            else if (receiver is ArgumentValue arg) AddNonNullArg(facts, arg.Index);
        foreach (var value in ManagedValues.Of(statement).SelectMany(ManagedValues.WalkEvaluated))
        {
            if (value is ArrayElementValue { Array: LocalValue or ArgumentValue, Index: { Width: 32 } index } element && Evaluable(index)) Bounded(element.Array, index, facts);
            if (value is StaticFieldValue s2 && s2.Field.DeclaringType is DefinitionRef owner) facts.Initialized.Add(owner);
            if (value is NewObjectValue { Type: DefinitionRef created } && !created.Definition.IsValueType) facts.Initialized.Add(created);
        }
        if (statement is ManagedCall { Invocation: { Virtual: true, Receiver: LocalValue called } }) AddNonNull(facts, called.Variable);
        else if (statement is ManagedCall { Invocation: { Virtual: true, Receiver: ArgumentValue calledArg } }) AddNonNullArg(facts, calledArg.Index);
        if (statement is ManagedCall { Invocation: { Receiver: null, Method: var method, Arguments: var args } })
        {
            if (method.DeclaringType is DefinitionRef type && PreciseInit(type.Definition)) facts.Initialized.Add(type);
            if (Program.InitializesClass(((ManagedCall)statement).Invocation))
            {
                var arg = args[0] is LocalValue lv && facts.Vars.TryGetValue(lv.Variable, out var def) ? def : args[0];
                if (arg is TypeHandleValue { Target: DefinitionRef initializedType }) facts.Initialized.Add(initializedType);
            }
        }
    }

    private static bool HasEvent(ManagedValue value) =>
        ManagedValues.Walk(value).Any(v => v is StaticCallValue or NewObjectValue { Transparent: false } or NewObjectValue { Transparent: true });

    private void Apply(ManagedStatement statement, State facts)
    {
        switch (statement)
        {
            case ManagedAssignment a:
                {
                    if (HasEvent(a.Value)) Barrier(facts);
                    Dereferenced(statement, facts);
                    var variable = a.Target.Variable;
                    var value = Propagate(a.Value, facts);
                    // 判过非空的字段又读了一次：之后的调用可能改写字段，读进局部的这一份仍非空。
                    var nonNull = IsKnownNonNull(a.Value, facts) || a.Value.Width == 64 && facts.Literals.Any(l => l.Key is ComparisonValue { Condition: Cond.Eq or Cond.Ne, Right: ConstantValue { Bits: 0 } } test
                        && l.Value == (test.Condition == Cond.Ne) && test.Left.Equals(value));
                    var constValue = value is ConstantValue c ? c : null;
                    EscapeAddresses(a.Value, facts);
                    Redefine(facts, variable);
                    if (program.AddressTaken.Contains(variable))
                    {
                        if (!facts.Escaped.Contains(variable))
                        {
                            if (constValue is not null) facts.Vars[variable] = constValue;
                            if (nonNull) facts.NonNull.Add(variable);
                        }
                        break;
                    }
                    if (Evaluable(value) && !Mentions(value, variable) && Settled(value, facts)) facts.Vars[variable] = value;
                    if (nonNull) AddNonNull(facts, variable);
                    // 构造函数写过的字段：内联之后紧接着的代码知道里面是什么。
                    if (a.Value is NewObjectValue { Transparent: true } made && created is not null && ManagedTypes.IsReferenceType(a.Target.Type))
                    {
                        // 按值传进去的是调用之前的内容；同一个局部又按引用传给它、可能被它改写时，现在的已经不是那一份。
                        var lent = onlyBuilds?.Invoke(made.Constructor) == true ? [] : made.Arguments.OfType<AddressValue>().Select(l => (ManagedValue?)RootLocal(l.Target) ?? RootArg(l.Target)).OfType<ManagedValue>().ToArray();
                        foreach (var post in created(made))
                        {
                            if (post.Parameter >= 0) continue;
                            var field = new FieldValue(a.Target, post.Field, post.Type, post.Width);
                            if ((post.Constant is { } bits ? new ConstantValue(bits, post.Type, post.Width) : post.Argument is { } i && made.Arguments[i].Width == post.Width ? made.Arguments[i] : null) is { } content
                                && Evaluable(content) && !Mentions(content, variable) && !MemoryReads(content).Any() && Settled(content, facts) && !ManagedValues.Walk(content).Any(lent.Contains)) facts.Known[field] = content;
                        }
                    }
                    break;
                }
            case ManagedStore s:
                {
                    if (HasEvent(s.Value)) Barrier(facts);
                    Dereferenced(statement, facts);
                    if (s.Target is ArgumentValue argTarget)
                    {
                        EscapeAddresses(s.Value, facts);
                        Reassign(facts, argTarget.Index);
                        Kill(facts, v => MemoryReads(v).Any(read => Clobbers(s.Target, read)));
                        break;
                    }
                    if (s.Target is LocalValue local)
                    {
                        var value = Propagate(s.Value, facts);
                        var nonNull = IsKnownNonNull(s.Value, facts);
                        var constValue = value is ConstantValue c ? c : null;
                        EscapeAddresses(s.Value, facts);
                        Redefine(facts, local.Variable);
                        if (!facts.Escaped.Contains(local.Variable))
                        {
                            if (constValue is not null) facts.Vars[local.Variable] = constValue;
                            if (nonNull) AddNonNull(facts, local.Variable);
                        }
                        break;
                    }
                    if (s.Target is FieldValue f0 && RootLocal(f0) is not null && LocalRooted(f0))
                    {
                        // 结构体局部的字段：局部被改写。
                        EscapeAddresses(s.Value, facts);
                        var root = ManagedValues.Walk(s.Target).OfType<LocalValue>().LastOrDefault();
                        if (root is not null) Redefine(facts, root.Variable);
                        break;
                    }
                    EscapeAddresses(s.Value, facts);
                    EscapeAddresses(s.Target, facts);
                    var holder = Holder(s.Target);
                    if (holder is LocalValue whole)
                    {
                        if (s.Target is IndirectValue) Redefine(facts, whole.Variable);
                        facts.Vars.Remove(whole.Variable);
                        Kill(facts, v => Whole(v, whole.Variable));
                    }
                    Kill(facts, v => MemoryReads(v, holder is LocalValue ? null : facts).Any(read => Clobbers(s.Target, read)));
                    foreach (var key in facts.Known.Keys.Where(k => Clobbers(s.Target, k)).ToArray()) facts.Known.Remove(key);
                    if (holder is ArgumentValue holding) Reassign(facts, holding.Index);
                    if (Evaluable(s.Target) && Evaluable(s.Value) && s.Target is not IndirectValue && Settled(s.Target, facts) && Settled(s.Value, facts)) facts.Known[s.Target] = s.Value;
                    break;
                }
            case ManagedCall call:
                {
                    if (!(call.Inlined && readOnly?.Invoke(call) == true)) Barrier(facts);
                    Dereferenced(statement, facts);
                    if (call.Result is { } result) Redefine(facts, result.Variable);
                    HandOver(call.Invocation, facts);
                    if (call is { Inlined: true, Result: { } made } && ManagedTypes.IsReferenceType(made.Type) && nonNull?.Invoke(call) == true) AddNonNull(facts, made.Variable);
                    foreach (var post in call.Inlined && posts is not null ? posts(call) : [])
                    {
                        if (post.Argument is not null) continue;
                        var holder = post.Parameter < 0 ? call.Invocation.Receiver : call.Invocation.Arguments[post.Parameter];
                        // 持有它的局部又被这次调用改写时，说的就不是同一个对象了。
                        if (holder is not (LocalValue or ArgumentValue) || holder is ArgumentValue given && changing.Contains(given.Index) || holder is LocalValue local && (local.Variable.Equals(call.Result?.Variable) || program.AddressTaken.Contains(local.Variable))) continue;
                        ManagedValue? content = post.Constant is { } bits ? new ConstantValue(bits, post.Type, post.Width) : call.Result is { } returned && !program.AddressTaken.Contains(returned.Variable) && returned.Type.Equals(post.Type) ? returned : null;
                        if (content is not null) facts.Known[new FieldValue(holder, post.Field, post.Type, post.Width)] = content;
                    }
                    break;
                }
            case ManagedCheck check:
                Dereferenced(statement, facts);
                EscapeAddresses(check.Condition, facts);
                Learn(check.Condition, false, facts);
                break;
            default:
                Dereferenced(statement, facts);
                foreach (var value in ManagedValues.Of(statement)) EscapeAddresses(value, facts);
                break;
        }
    }

    private void Copies(ManagedEdge edge, State facts)
    {
        var values = edge.Copies.Select(c => Propagate(c.Value, facts)).ToArray();
        var nonNull = edge.Copies.Select(c => IsKnownNonNull(c.Value, facts)).ToArray();
        foreach (var copy in edge.Copies)
        {
            EscapeAddresses(copy.Value, facts);
            Redefine(facts, copy.Target.Variable);
        }
        for (var i = 0; i < values.Length; i++)
        {
            var target = edge.Copies[i].Target.Variable;
            if (!program.AddressTaken.Contains(target) && Evaluable(values[i]) && Settled(values[i], facts) && edge.Copies.All(c => !Mentions(values[i], c.Target.Variable)))
                facts.Vars[target] = values[i];
            if (nonNull[i]) AddNonNull(facts, target);
        }
    }

    /// <summary>
    /// 复制传播：值里读到的局部换成它已知的定义（常量、实参、其他局部或小表达式），事实就不再随这个局部的重新赋值失效。
    /// 代入后的表达式此刻与原值相等；其中的内存读取照常由写入与屏障失效。
    /// </summary>
    private ManagedValue Propagate(ManagedValue value, State facts)
    {
        ManagedValue Visit(ManagedValue v) => v is LocalValue local && facts.Vars.TryGetValue(local.Variable, out var known)
            && (known is ConstantValue or ArgumentValue or StringValue or LocalValue || ManagedValues.Walk(known).Count() <= 6)
            ? known : ManagedValues.Map(v, Visit);
        return Visit(value);
    }
}

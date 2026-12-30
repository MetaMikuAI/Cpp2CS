using System.Collections.Immutable;
using System.Reflection;
using Cpp2CS.Ir;

namespace Cpp2CS.Recovery.Inlining;

internal enum ReplacementKind
{
    /// <summary>区域换成对模板方法的调用。</summary>
    Call,
    /// <summary>待证构造：分配与区域换成 newobj。</summary>
    Construct,
    /// <summary>构造函数中缺少的基类构造：区域换成 base(...)。</summary>
    BaseConstructor,
}

/// <summary>一次替换的模板：方法、编好的模板方法体与替换的种类；构造时 Constructed 是新对象所在的局部。</summary>
internal sealed record Candidate(MethodRef Method, Program Template, ReplacementKind Kind, LocalValue? Constructed = null)
{
    /// <summary>
    /// 复核时泛型实例按类型实参完全相同比较，不按共享代码。候选只由元数据槽见证时，函数里可能还引用了只差引用类型实参的另一个实例，
    /// 共享代码分不出它们。
    /// </summary>
    public bool Exact { get; init; }
    /// <summary>见 <see cref="Joint.Kept"/>。</summary>
    public MethodRef? Kept { get; init; }
    /// <summary>
    /// 模板写过常量初值的位置，调用方在区域里已经改写成别的值也算数：构造函数内联之后，初值紧接着被覆盖，编译器只留下后一次写入。
    /// 写回时后一次写入留在调用之后。只用于必定调用过某个构造函数的替换；普通方法没有这个前提，不能凭一个对不上的值认定调用过。
    /// </summary>
    public bool Superseded { get; init; }
    /// <summary>模板或它内联的方法里有环。</summary>
    public bool Loops { get; init; }
}

/// <summary>证明的入口：调用方在起点的状态（局部的值、共同的初始堆、路径条件、已初始化类型、实参）。</summary>
internal sealed class EntryState
{
    public required Term[] Arguments { get; init; }
    public required ImmutableList<Term> Phi { get; init; }
    public required ImmutableHashSet<DefinitionRef> Initialized { get; init; }
    public ImmutableHashSet<Variable> Escaped { get; init; } = ImmutableHashSet<Variable>.Empty;
    /// <summary>见 <see cref="EntryFacts.State.Detached"/>。</summary>
    public bool Detached { get; init; }
    public required Func<LocalValue, Term> Value { get; init; }
    public required Dictionary<Variable, Term> Evaluated { get; init; }
    public required SideState Heap { get; init; }
    /// <summary>可重算的表达式在入口状态下的值。</summary>
    public required Func<ManagedValue, Term?> Evaluate { get; init; }
}

/// <summary>
/// 区域的证明：以模板与调用方共同执行发现区域与出口（只提出候选），据此合成替换程序（调用前、调用、调用后、续接），
/// 再以复核（原方法体与展开调用后的新方法体共同执行）决定是否采纳。复核是采纳的唯一依据。
/// </summary>
internal sealed class RegionProver(ManagedTypes types, InlineEvidence evidence, Func<MethodRef, Program?> templates, Func<TypeRef, LocalValue> newLocal,
    Func<FieldRef, TypeRef, bool, TypeRef?, FieldAccessor?> accessor)
{
    public sealed record Outcome(ManagedBody? Body, string? Failure, int Progress, string Form)
    {
        /// <summary>这次尝试用掉的步数与各阶段耗时（诊断）。</summary>
        public long Steps { get; init; }
        public string Profile { get; init; } = "";
        /// <summary>各方案的结果（诊断）。</summary>
        public ImmutableList<string> Plans { get; init; } = [];
        /// <summary>发现阶段就失败时走过的调用方的块：失败只由它们与起点的事实决定。走到了出口的为 null，那时还看后面用到什么。</summary>
        public IReadOnlySet<ulong>? Visited { get; init; }
        /// <summary>区域里走到的返回路径比模板的少：模板的一些判断在起点之前已经做过，更早的起点可以把那些判断也包括进来。</summary>
        public bool Decided { get; init; }
        /// <summary>按方法入口到这里已知的事实，这里根本走不到。</summary>
        public bool Unreachable { get; init; }
        /// <summary>没有证成，有个真假形参在调用方里看不出传的是什么。</summary>
        public int? Open { get; init; }
        /// <summary>没有证成，但有出口只差在模板写过的几个位置被调用方改写过：可以按 <see cref="Candidate.Superseded"/> 再试。</summary>
        public int? Superseded { get; init; }
    }

    /// <summary>见 <see cref="Joint.ReadOnly"/>。</summary>
    public Func<Program, bool>? ReadOnly { get; init; }
    /// <summary>见 <see cref="Joint.OnlyContents"/>。</summary>
    public Func<Program, int, bool>? OnlyContents { get; init; }
    /// <summary>见 <see cref="Joint.Opened"/>。</summary>
    public IReadOnlySet<MethodRef> Opened { get; init; } = new HashSet<MethodRef>();
    /// <summary>发现：模板停在对它的真实调用上对不上时，能不能改为展开；能时加进 <see cref="Opened"/>。</summary>
    /// <remarks>第二个参数：这个调用之后只有抛出。</remarks>
    public Func<MethodRef, bool, bool>? Openable { get; init; }
    /// <summary>值类型构造的证明：给定各叶子的值，解出构造函数与实参（9.2）。</summary>
    public Func<DefinitionRef, IReadOnlyList<(IReadOnlyList<FieldRef> Path, ManagedValue Value)>, ValueConstruction?>? ValueConstruction { get; init; }

    /// <summary>在当前区域的起点调用一个方法，它触发的类初始化是不是原来就有（<see cref="InlineEvidence.Settled"/>）。</summary>
    private Func<MethodRef, bool> settled = _ => true;

    /// <summary>一次尝试的总步数上限。</summary>
    public const long AttemptSteps = 200_000;

    // ---- 入口 ----

    private static EntryState BuildEntry(Interpreter interpreter, Program caller, EntryFacts.State facts)
    {
        var terms = interpreter.Terms;
        var method = caller.Method;
        var definition = method.Method;
        var arguments = new Term[definition.Parameters.Count + 1];
        if (!definition.IsStatic)
        {
            var self = definition.Owner.IsValueType ? (TypeRef)new ByRefRef(method.DeclaringType) : method.DeclaringType;
            arguments[0] = interpreter.Atom(AtomKind.Argument, -1, self);
        }
        else arguments[0] = terms.Zero64;
        for (var i = 0; i < definition.Parameters.Count; i++)
            arguments[i + 1] = interpreter.Atom(AtomKind.Argument, i, method.Concrete(definition.Parameters[i].Type));
        var heap = new SideState { Frames = [] };
        var evaluated = new Dictionary<Variable, Term>();
        var active = new HashSet<Variable>();
        Term Local(LocalValue local)
        {
            if (evaluated.TryGetValue(local.Variable, out var known)) return known;
            Term value;
            if (caller.Cells.Contains(local.Variable))
                value = interpreter.ReadValue(heap, terms.CellRoot(0, local.Variable, FieldPath.Empty), local.Type, false) ?? interpreter.Atom(AtomKind.Entry, local.Variable, local.Type);
            else if (facts.Vars.TryGetValue(local.Variable, out var fact) && active.Add(local.Variable))
            {
                // 与解释器的局部同样按存储宽度保存（0/1 值存入 bool 局部时扩宽）。
                value = Evaluate(fact) is { } v ? interpreter.Stored(v, local.Type) : interpreter.Atom(AtomKind.Entry, local.Variable, local.Type);
                active.Remove(local.Variable);
            }
            else value = interpreter.Atom(AtomKind.Entry, local.Variable, local.Type);
            return evaluated[local.Variable] = value;
        }
        Term? Locate(ManagedValue value)
        {
            switch (value)
            {
                case FieldValue field when field.Receiver.Type is ByRefRef or PointerRef:
                    return Evaluate(field.Receiver) is { } address ? terms.ReferenceRoot(address, terms.Path([field.Field])) : null;
                case FieldValue field when ManagedTypes.IsReferenceType(field.Receiver.Type):
                    return Evaluate(field.Receiver) is { } obj ? terms.FieldRoot(obj, terms.Path([field.Field])) : null;
                case FieldValue field:
                    return Locate(field.Receiver) is { } inner && inner.Kind == TermKind.Location ? terms.Append(inner, terms.Path([field.Field])) : null;
                case StaticFieldValue field:
                    return terms.StaticRoot(terms.Path([field.Field]));
                case ArrayElementValue element:
                    return Evaluate(element.Array) is { } array && Evaluate(element.Index) is { } index ? terms.ElementRoot(array, index, FieldPath.Empty) : null;
                case IndirectValue indirect:
                    return Evaluate(indirect.Address) is { } target ? terms.ReferenceRoot(target, FieldPath.Empty) : null;
                case LocalValue local when caller.Cells.Contains(local.Variable):
                    return terms.CellRoot(0, local.Variable, FieldPath.Empty);
                default:
                    return null;
            }
        }
        Term? Evaluate(ManagedValue value)
        {
            Term? result;
            switch (value)
            {
                case LocalValue local:
                    return Local(local);
                case ArgumentValue argument:
                    return arguments[argument.Index + 1];
                case ConstantValue constant:
                    return interpreter.IsStruct(constant.Type) ? interpreter.Zero(constant.Type) : terms.Constant(constant.Bits, constant.Width);
                case StringValue text:
                    return terms.Atom(AtomKind.Text, text.Text, 64);
                case TypeHandleValue or SizeOfValue or FieldHandleValue or MethodHandleValue:
                    return terms.Atom(AtomKind.Token, value, value.Width);
                // 按值拿着的结构体（没有取过地址的局部、实参，以及它们里面的结构体字段）：取值里的字段，不读内存。
                case FieldValue field when interpreter.IsStruct(field.Receiver.Type) && Held(field.Receiver):
                    return Evaluate(field.Receiver) is { } whole ? interpreter.Project(whole, [field.Field], field.Type) : null;
                case FieldValue or StaticFieldValue or ArrayElementValue or IndirectValue:
                    result = Locate(value) is { } location ? interpreter.ReadValue(heap, location, value.Type, false) : null;
                    break;
                case ArrayLengthValue length:
                    result = Evaluate(length.Array) is { } array ? terms.Read(0, terms.LengthRoot(array), 32, false) : null;
                    if (result is not null && length.Width != 32) result = terms.Convert(ConvKind.ZeroExtend, result, length.Width);
                    break;
                case StringLengthValue length:
                    result = Evaluate(length.String) is { } text2 ? terms.Read(0, terms.StringLengthRoot(text2), 32, false) : null;
                    break;
                case AddressValue address:
                    result = Locate(address.Target) is { } target ? terms.Address(target) : null;
                    break;
                case BinaryValue binary:
                    result = Evaluate(binary.Left) is { } l && Evaluate(binary.Right) is { } r ? terms.Binary(binary.Op, l, r, binary.Width) : null;
                    break;
                case UnaryValue unary:
                    result = Evaluate(unary.Operand) is { } u ? terms.Unary(unary.Op, u, unary.Width) : null;
                    break;
                case ConversionValue conversion:
                    result = Evaluate(conversion.Operand) is { } c ? terms.Convert(conversion.Kind, c, conversion.Width) : null;
                    break;
                case ComparisonValue comparison:
                    result = Evaluate(comparison.Left) is { } cl && Evaluate(comparison.Right) is { } cr ? terms.Compare(comparison.Condition, cl, cr) : null;
                    break;
                case BooleanValue boolean:
                    result = Evaluate(boolean.Left) is { } bl && Evaluate(boolean.Right) is { } br ? boolean.IsAnd ? terms.And(bl, br) : terms.Or(bl, br) : null;
                    break;
                case NegatedValue negated:
                    result = Evaluate(negated.Operand) is { } n ? terms.Not(n) : null;
                    break;
                case ChoiceValue choice:
                    result = Evaluate(choice.Condition) is { } cc && Evaluate(choice.True) is { } ct && Evaluate(choice.False) is { } cf
                        ? terms.Choice(cc, ct, cf, choice.Width) : null;
                    break;
                case IsInstValue isinst:
                    result = Evaluate(isinst.Operand) is { } o ? interpreter.Certain(isinst.Operand.Type, isinst.Target) ? o : terms.Operation(OpCode.IsInst, 0, 64, isinst.Target, o) : null;
                    break;
                default:
                    return null;
            }
            if (result is not null) result.Hint ??= value.Type;
            return result;
        }
        bool Held(ManagedValue value) => value switch
        {
            LocalValue local => !caller.Cells.Contains(local.Variable),
            ArgumentValue => true,
            FieldValue inner => interpreter.IsStruct(inner.Receiver.Type) && Held(inner.Receiver),
            _ => false,
        };
        void Know(Term location, Term value, TypeRef type)
        {
            if (value.Kind == TermKind.Tuple && interpreter.IsStruct(type))
            {
                var leaves = interpreter.Leaves(type);
                if (leaves.Length == value.Args.Length)
                    for (var i = 0; i < leaves.Length; i++)
                        if (!terms.IsView((DefinitionRef)type, i)) terms.Know(leaves[i].Path.Count == 0 ? location : terms.Append(location, leaves[i].Path), value.Args[i]);
                return;
            }
            if (value.Kind != TermKind.Tuple) terms.Know(location, value);
        }
        // 入口知识：按定义已知内容的结构体单元，与已知的存储内容。
        foreach (var (variable, fact) in facts.Vars)
            if (caller.Cells.Contains(variable) && caller.LocalOf(variable) is { } cell && active.Add(variable))
            {
                if (Evaluate(fact) is { } content) Know(terms.CellRoot(0, variable, FieldPath.Empty), interpreter.Stored(content, cell.Type), cell.Type);
                active.Remove(variable);
            }
        foreach (var (location, content) in facts.Known)
            if (Locate(location) is { } at && Evaluate(content) is { } v) Know(at, v, location.Type);
        var phi = ImmutableList<Term>.Empty;
        if (!definition.IsStatic && !definition.Owner.IsValueType)
            phi = phi.Add(terms.Not(terms.Compare(Cond.Eq, arguments[0], terms.Zero64)));
        foreach (var (condition, holds) in facts.Literals)
            if (Evaluate(condition) is { } c && !c.IsConstant) phi = phi.Add(holds ? terms.ToBit(c) : terms.Not(c));
        foreach (var variable in facts.NonNull)
            if (caller.LocalOf(variable) is { } local && ManagedTypes.IsReferenceType(local.Type) && Local(local) is { Width: 64 } v)
                phi = phi.Add(terms.Not(terms.Compare(Cond.Eq, v, terms.Zero64)));
        foreach (var argIndex in facts.NonNullArgs)
            if (argIndex >= 0 && argIndex + 1 < arguments.Length && ManagedTypes.IsReferenceType(method.Concrete(definition.Parameters[argIndex].Type)))
                phi = phi.Add(terms.Not(terms.Compare(Cond.Eq, arguments[argIndex + 1], terms.Zero64)));
        phi = ImmutableList.CreateRange(phi.Where(l => !l.IsConstant).Distinct(ReferenceEqualityComparer.Instance).Cast<Term>());
        return new EntryState
        {
            Arguments = arguments, Phi = phi, Initialized = facts.Initialized.ToImmutableHashSet(InstantiationComparer.Instance),
            Escaped = facts.Escaped.ToImmutableHashSet(), Detached = facts.Detached,
            Value = Local, Evaluated = evaluated, Heap = heap, Evaluate = Evaluate,
        };
    }

    /// <summary>程序点上局部的值与某个表达式此刻的值是否为同一个项（入口状态的性质，供模型检查）。</summary>
    internal static bool SameAtEntry(ManagedTypes types, InlineEvidence evidence, ManagedBody body, ulong block, int index, LocalValue local, ManagedValue value)
    {
        var program = Program.Compile(body, types);
        var interpreter = new Interpreter(types, new Solver(new TermTable(types), types), evidence);
        var entry = BuildEntry(interpreter, program, new EntryFacts(program).At(block, index));
        return entry.Evaluate(value) is { } expected && ReferenceEquals(entry.Value(local), expected);
    }

    // ---- 发现 ----

    private sealed class Attempt
    {
        public required TermTable Terms { get; init; }
        public required Solver Solver { get; init; }
        public required Interpreter Interpreter { get; init; }
        public required EntryState Entry { get; init; }
        public required Program Caller { get; init; }
        public required ulong Block { get; init; }
        public required int Index { get; init; }
        public required Candidate Candidate { get; init; }
        /// <summary>模板的形参（下标 0 为 this）。</summary>
        public Term[] Formals { get; set; } = [];
        /// <summary>有出口只差在模板写过的位置被调用方改写过时，这样的位置最少有几个。</summary>
        public int? Superseded { get; set; }
        /// <summary>
        /// 传新局部地址的 out 形参（按形参序号）。调用方只用取回的值、不把它放在内存里时，内联后 out 的写入就没有了，在调用方找不到对应的位置。
        /// 值类型的构造函数同样只写它的接收者（序号 -1）：新值整个放在寄存器里，或直接拼进别的值里，没有自己的位置。
        /// </summary>
        public IReadOnlyDictionary<int, LocalValue> Outputs { get; init; } = new Dictionary<int, LocalValue>();
        /// <summary>
        /// 传新局部地址、调用之前先写好内容的引用形参与值类型的接收者（序号 -1）。源码在临时值上调用方法、或局部整个放在寄存器里时，
        /// 内联之后内存里没有这个值，形参找不到对应的位置；它的各叶子作为未知量由共同执行解出。
        /// </summary>
        public IReadOnlyDictionary<int, LocalValue> Inputs { get; init; } = new Dictionary<int, LocalValue>();
        /// <summary>发现时走过的调用方的块。</summary>
        public HashSet<ulong> Visited { get; } = [];
        /// <summary>见 <see cref="Joint.Strict"/>。</summary>
        public bool Strict { get; init; }
        /// <summary>见 <see cref="Outcome.Open"/>。</summary>
        public int? Open { get; set; }
        /// <summary>各个 Inputs 局部交出时的内容，用形参的叶子表示。</summary>
        public Dictionary<int, Term> Contents0 { get; } = [];
        public IEnumerable<LocalValue> Supplied => Outputs.Values.Concat(Inputs.Values);
        public Term OutputCell(LocalValue output) => Terms.CellRoot(0, output.Variable, FieldPath.Empty);
        /// <summary>区域必须覆盖的语句（待证访问、待证构造的基类构造调用）；出口语句满足时须改写。</summary>
        public required Func<TracePoint, bool> Anchor { get; init; }
        /// <summary>已求出的出口时刻，按求解器的绑定版本区分。</summary>
        public Dictionary<(Exit Exit, LocalValue? Result, int Version), Moment> Moments { get; } = [];
        /// <summary>入口处各存储单元的内容（第一次查找时求出）。</summary>
        public Dictionary<Term, List<CellHolder>>? Contents { get; set; }
    }

    /// <summary>存储单元的一个叶子（Index 为负时是整个结构体），它在入口的内容各是 Contents 中的项。</summary>
    private readonly record struct CellHolder(LocalValue Local, Leaf[] Leaves, Term?[] Contents, LeafAccess Fields, int Index);

    private static int FirstOp(Program program, ulong block, int index)
    {
        var ops = program.Units[program.BlockUnits[block]].Ops;
        for (var i = 0; i < ops.Length; i++)
            if (ops[i].Statement >= index) return i;
        return ops.Length;
    }

    private static bool HasPending(ManagedStatement statement) => InlineProof.HasPending(statement);

    private SideState CallerSide(Attempt attempt, Program program, bool tracing)
    {
        var frame = new Frame
        {
            Program = program, Id = 0, Unit = program.BlockUnits[attempt.Block], Op = FirstOp(program, attempt.Block, attempt.Index),
            Arguments = attempt.Entry.Arguments, Temps = new Term[Math.Max(1, program.Temps)],
        };
        var activeCctors = program.Method.Method.Name == ".cctor" && program.Method.DeclaringType is DefinitionRef cctorOwner
            ? ImmutableHashSet.Create(InstantiationComparer.Instance, cctorOwner)
            : ImmutableHashSet.Create<DefinitionRef>(InstantiationComparer.Instance);
        // 起点之前就交出过、别处还拿着的地址：中间的调用和经引用的写入都可能改到它。说不清交出过哪些时，取过地址的都算。
        var leaked = attempt.Entry.Escaped.Concat(attempt.Entry.Detached ? program.AddressTaken : []).Select(v => attempt.Terms.CellRoot(0, v, FieldPath.Empty)).ToImmutableHashSet<Term>(ReferenceEqualityComparer.Instance);
        var side = new SideState
        {
            Frames = [frame], Initialized = attempt.Entry.Initialized, ActiveCctors = activeCctors, Entry = attempt.Entry.Value,
            LeakedCells = leaked, Exposed = leaked,
            Tracing = tracing, PendingAt = tracing ? (b, i) => HasPending(program.Blocks[b].Statements[i]) : null,
        };
        if (attempt.Candidate is { Kind: ReplacementKind.Construct, Constructed: { } local })
        {
            side.AllocationTarget = local;
            side.Stop = new Stop(StopKind.Event) { Event = new EventInfo(EventKind.Allocate, local.Type, null, [], false) { ResultType = local.Type } };
        }
        return side;
    }

    private SideState TemplateSide(Attempt attempt)
    {
        var interpreter = attempt.Interpreter;
        var method = attempt.Candidate.Method;
        var definition = method.Method;
        var formals = new Term[definition.Parameters.Count + 1];
        formals[0] = attempt.Terms.Zero64;
        if (!definition.IsStatic && attempt.Candidate.Kind == ReplacementKind.Call)
            formals[0] = interpreter.Atom(AtomKind.Formal, -1, definition.Owner.IsValueType ? new ByRefRef(method.DeclaringType) : method.DeclaringType);
        if (attempt.Candidate.Kind == ReplacementKind.BaseConstructor) formals[0] = attempt.Entry.Arguments[0];
        // 模板从不提到接收者时，哪个非空对象都一样，执行中也绑定不出来。能在 this 上调用时就取 this，它不会是空的。
        else if (!definition.IsStatic && attempt.Candidate.Kind == ReplacementKind.Call && !definition.Owner.IsValueType && !attempt.Caller.Method.Method.IsStatic
            && !attempt.Caller.Method.Method.Owner.IsValueType && !Mentioned(attempt.Candidate.Template.Body, -1) && types.IsAssignable(attempt.Caller.Method.DeclaringType, method.DeclaringType))
            formals[0] = attempt.Entry.Arguments[0];
        for (var i = 0; i < definition.Parameters.Count; i++)
            formals[i + 1] = attempt.Outputs.TryGetValue(i, out var output) || attempt.Inputs.TryGetValue(i, out output) ? attempt.Terms.Address(attempt.OutputCell(output))
                : interpreter.Atom(AtomKind.Formal, i, method.Concrete(definition.Parameters[i].Type));
        if (attempt.Inputs.TryGetValue(-1, out var held) || attempt.Outputs.TryGetValue(-1, out held)) formals[0] = attempt.Terms.Address(attempt.OutputCell(held));
        attempt.Formals = formals;
        var program = attempt.Candidate.Template;
        // 调用点的异常上下文：模板中的抛出都从调用处传出。
        var region = attempt.Caller.HandlerOf(attempt.Block);
        var live = new Dictionary<Variable, Term>();
        var activeCctors = attempt.Caller.Method.Method.Name == ".cctor" && attempt.Caller.Method.DeclaringType is DefinitionRef cctorOwner
            ? ImmutableHashSet.Create(InstantiationComparer.Instance, cctorOwner)
            : ImmutableHashSet.Create<DefinitionRef>(InstantiationComparer.Instance);
        var side = new SideState
        {
            Frames = [], Initialized = attempt.Entry.Initialized, ActiveCctors = activeCctors,
            OuterContext = (region?.HandlerEntry, live),
        };
        var evt = new EventInfo(attempt.Candidate.Kind == ReplacementKind.Construct ? EventKind.Construct : EventKind.Call, method,
            definition.IsStatic || attempt.Candidate.Kind == ReplacementKind.Construct ? null : formals[0], formals.Skip(1).ToArray(), false);
        if (attempt.Candidate.Kind == ReplacementKind.Construct) interpreter.BeginConstruct(side, program, evt);
        else
        {
            interpreter.Unfold(side, program, evt, null);
            // newobj 先把新值清零。
            if (attempt.Outputs.TryGetValue(-1, out var made)) interpreter.Write(side, attempt.OutputCell(made), interpreter.Zero(made.Type), made.Type);
            foreach (var (index, local) in attempt.Inputs)
                interpreter.Write(side, attempt.OutputCell(local), attempt.Contents0[index] = interpreter.Atom(AtomKind.Formal, index, local.Type), local.Type);
            // callvirt 先对接收者判空。
            if (!definition.IsStatic && !definition.Owner.IsValueType && attempt.Candidate.Kind == ReplacementKind.Call) side.EntryCheck = formals[0];
        }
        return side;
    }

    /// <summary>发现：模板与调用方共同执行；有路径因绑定太晚或形参被常量折叠而失败时，带着绑定与缩窄重试。</summary>
    private List<PathOutcome>? Discover(Attempt attempt, out string? failure, out IReadOnlyList<PathOutcome> failed, out bool guessed)
    {
        guessed = false;
        failed = [];
        var seed = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
        if (assumed.Count > 0) _ = TemplateSide(attempt);
        foreach (var (formal, bits) in assumed) seed[attempt.Formals[formal + 1]] = attempt.Terms.Constant(bits, attempt.Formals[formal + 1].Width);
        // 模板中在调用方被内联的调用点：路径因等待而失败、模板停在可展开的事件上时，下一轮在那里立即展开。
        var eager = new HashSet<(Program, int, int)>();
        List<PathOutcome>? outcomes = null;
        failure = null;
        var (loops, turns) = (attempt.Candidate.Loops ? new LoopPlan() : null, 0);
        for (var round = 0; round < 6; round++)
        {
            attempt.Solver.Reset(seed);
            attempt.Solver.Allocations.Clear();
            var path = new JointPath { A = TemplateSide(attempt), B = CallerSide(attempt, attempt.Caller, true), Phi = attempt.Entry.Phi };
            string? unsettled = null;
            var joint = new Joint(attempt.Interpreter, templates, JointMode.Discovery)
            {
                Loops = loops,
                Settled = p => Exits(attempt, new PathOutcome(p, null), out unsettled, true).Count > 0,
                Eager = new HashSet<(Program, int, int)>(eager),
                Strict = attempt.Strict,
                Superseded = attempt.Candidate.Superseded,
                ReadOnly = ReadOnly, OnlyContents = OnlyContents,
                Opened = Opened, Kept = attempt.Candidate.Kept,
                Formals = [.. attempt.Formals, .. attempt.Contents0.Values],
                Produced = attempt.Outputs.TryGetValue(-1, out var made) ? a => attempt.Interpreter.ReadValue(a, attempt.OutputCell(made), made.Type, false) : null,
            };
            // 第一条失败路径就足以推出缩窄；其余路径在重试中再走。
            outcomes = joint.Run(path, true);
            guessed |= joint.Guessed;
            attempt.Visited.UnionWith(outcomes.SelectMany(o => o.Path.B.Trace).Select(p => p.Block));
            if (unsettled is not null)
                outcomes = outcomes.Select(o => o.Failure is { } f && f.StartsWith("联合路径超过预算", StringComparison.Ordinal) ? o with { Failure = $"{f}（模板返回时没有出口：{unsettled}）" } : o).ToList();
            var unproved = outcomes.Where(o => !o.Success).ToArray();
            failed = unproved;
            // 发现后的绑定下不可行的路径不存在（较早的路径在绑定确定之前走过），不参与出口。
            if (unproved.Length == 0)
            {
                var proved = outcomes.Where(o => !o.Vacuous && !attempt.Solver.Infeasible(o.Path.Phi)).ToList();
                // 模板的写入在调用方找不到的路径，多半是调用方不会走的一边：判断的形参是常量，内联时折叠掉了。
                unproved = proved.Where(o => o.Path.A.Stop?.Kind == StopKind.Return && o.Path.B.Stop?.Kind != StopKind.Throw && Exits(attempt, o, out _, true).Count == 0).ToArray();
                if (unproved.Length == 0 || unproved.Length == proved.Count || !Narrowing(attempt, unproved).Any()) return proved;
            }
            failure = unproved[0].Failure ?? "有路径没有出口";
            // 换成展开的假设后重来：这一轮的绑定建立在另一种假设上，不沿用。
            if (loops is { Changed: true })
            {
                loops.Changed = false;
                if (++turns < MaxTurns) round--;
                continue;
            }
            if (unproved.Where(o => o.Path.Stalled).Select(o => o.Path.Waiting).OfType<(Program, int, int)>().Count(eager.Add) > 0) continue;
            if (unproved.Select(o => o.Path.Blocked).OfType<(MethodRef Method, bool Ending)>().Distinct().Count(b => Openable?.Invoke(b.Method, b.Ending) == true) > 0) continue;
            var next = attempt.Solver.Snapshot();
            foreach (var (formal, value) in Narrowing(attempt, unproved)) next.TryAdd(formal, value);
            // 对象形参传的是 null 时，用到它的一边在调用方没有了。没有别的线索才这样猜：它可能只是还没有绑定。
            // 展开过模板的真实调用时不猜：那次调用在调用方里没有留下痕迹，多半根本没有发生（只读了它维护的字段）。
            if (next.Count == seed.Count && !joint.Within)
                foreach (var formal in Unequal(attempt, unproved)) next.TryAdd(formal, attempt.Terms.Zero64);
            if (next.Count == seed.Count) return null;
            seed = next;
        }
        return null;
    }

    /// <summary>形参的缩窄：失败路径的条件里只含未绑定形参的文字，取使它不成立的常量。</summary>
    private static IEnumerable<KeyValuePair<Term, Term>> Narrowing(Attempt attempt, PathOutcome[] failed)
    {
        var terms = attempt.Terms;
        foreach (var outcome in failed)
            foreach (var raw in outcome.Path.Phi)
            {
                var literal = attempt.Solver.Apply(raw);
                if (!literal.HasFormal) continue;
                var negated = literal.IsOp(OpCode.Not);
                var atom = negated ? literal.Args[0] : literal;
                if (atom.IsOp(OpCode.ToBit) && atom.Args[0].IsAtom(AtomKind.Formal))
                    yield return new(atom.Args[0], terms.Constant(negated ? 1UL : 0UL, atom.Args[0].Width));
                else if (atom.IsAtom(AtomKind.Formal) && atom.Width == 1)
                    yield return new(atom, terms.Constant(negated ? 1UL : 0UL, 1));
                else if (atom.IsOp(OpCode.Compare) && atom.Cond == Cond.Eq && atom.Args[0].IsAtom(AtomKind.Formal) && atom.Args[1].IsConstant)
                {
                    // 失败路径假设 F == k：取另一个值只对布尔有意义；假设 F != k（negated）：取 k。
                    if (negated) yield return new(atom.Args[0], atom.Args[1]);
                    else if (atom.Args[0].Bit) yield return new(atom.Args[0], terms.Constant(atom.Args[1].Bits == 0 ? 1UL : 0UL, atom.Args[0].Width));
                }
            }
    }

    /// <summary>失败路径假设不是 null 的、还没有绑定的对象形参。接收者不算：对 null 调用实例方法已经抛出，猜了会盖住真正缺的内容（见 <see cref="MissingStorage"/>）。</summary>
    private static IEnumerable<Term> Unequal(Attempt attempt, PathOutcome[] failed) => failed.SelectMany(o => o.Path.Phi).Select(attempt.Solver.Apply)
        .Where(l => l.IsOp(OpCode.Compare) && l.Cond == Cond.Ne && l.Args[0].IsAtom(AtomKind.Formal) && l.Args[0] is { Key: not -1, Width: 64, Hint: { } type } && ManagedTypes.IsReferenceType(type) && l.Args[1] is { IsConstant: true, Bits: 0 })
        .Select(l => l.Args[0]);

    // ---- 出口 ----

    /// <summary>一条返回路径的出口：调用方轨迹中的语句位置。</summary>
    /// <summary>路径上的出口；Covered 为区域覆盖的待证访问数（出口语句是可改写的待证读取时算上它）。</summary>
    private sealed record Exit(PathOutcome Path, int Trace, TracePoint Point, Term? Returned)
    {
        public int Covered { get; init; }
    }

    internal static SideState Snapshot(TracePoint point) => new()
    {
        Frames = [], Writes = point.Writes, Version = point.Version, Exposed = point.Exposed, Fresh = point.Fresh,
        Initialized = point.Initialized, ActiveCctors = point.ActiveCctors, Settled = point.Settled,
    };

    /// <summary>
    /// 路径上的出口（按轨迹顺序）：调用方完成模板的全部事件、模板的公共写入都已出现、（经过锚点的路径）覆盖锚点的轨迹点。
    /// 出口语句是待证读取时它被改写（5.5），出口可以就在这里；待证写入不能改写，出口要么在它之前（它留在续接里）、要么在它之后。
    /// strict 时写入必须在已提交的绑定下相同（共同执行中途判断是否已到出口，未绑定的形参不能当场试探成任意值）。
    /// </summary>
    private static List<Exit> Exits(Attempt attempt, PathOutcome outcome, out string? failure, bool strict = false)
    {
        var template = outcome.Path.A;
        var caller = outcome.Path.B;
        var interpreter = attempt.Interpreter;
        var exits = new List<Exit>();
        // 模板自己的局部（包括它内联的方法的）在返回之后不再存在，地址交出过也不用在调用方找。
        var writes = template.Writes.Where(w => !TermTable.Immutable(w.Location) && !interpreter.Private(template, w.Location) && !Joint.Own(w.Location)).ToArray();
        // 经过锚点的路径，出口在锚点之后（区域要覆盖待证访问）；不经过锚点的路径不受此约束，进展由整个替换判定。
        var covered = !caller.Trace.Any(attempt.Anchor);
        var passed = 0;
        failure = null;
        string? missing = null;
        var reached = false;
        for (var j = 0; j < caller.Trace.Count; j++)
        {
            var point = caller.Trace[j];
            if (point.Events == template.Events)
            {
                reached = true;
                var snapshot = Snapshot(point);
                var phi = outcome.Path.Phi;
                bool Differs((Term Location, Term Value) w)
                {
                    var location = Joint.MapCells(attempt.Terms, outcome.Path.CellMap, attempt.Solver.Fold(phi, w.Location));
                    if (strict && location.HasFormal) return true;
                    var mappedValue = Joint.MapCells(attempt.Terms, outcome.Path.CellMap, w.Value);
                    // 新对象没写过的字段读出来是零，那不是构造函数写进去的实参。
                    if (attempt.Candidate.Kind == ReplacementKind.Construct && mappedValue.HasFormal && !snapshot.Writes.Any(o => ReferenceEquals(o.Location, location))) return true;
                    var actual = interpreter.ReadScalar(snapshot, location, new Leaf(FieldPath.Empty, HintOf(mappedValue), mappedValue.Width, mappedValue.Bit), false);
                    var trial = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
                    return actual is null || !attempt.Solver.MatchUnder(phi, mappedValue, actual, trial) || strict && trial.Count > 0;
                }
                bool Rewritten((Term Location, Term Value) w)
                {
                    var location = Joint.MapCells(attempt.Terms, outcome.Path.CellMap, attempt.Solver.Fold(phi, w.Location));
                    return Joint.Initial(attempt.Solver.Fold(phi, w.Value)) && !location.HasFormal && snapshot.Writes.Any(o => ReferenceEquals(o.Location, location));
                }
                var differs = writes.FirstOrDefault(w => Differs(w) && !(attempt.Candidate.Superseded && Rewritten(w)));
                if (differs.Location is not null && !strict && attempt.Candidate is { Superseded: false, Kind: ReplacementKind.Construct or ReplacementKind.BaseConstructor }
                    && writes.Where(Differs).ToArray() is var lost && lost.All(Rewritten)) attempt.Superseded = Math.Min(attempt.Superseded ?? int.MaxValue, lost.Length);
                if (differs.Location is not null)
                {
                    var location = attempt.Solver.Fold(phi, differs.Location);
                    var actual = interpreter.ReadScalar(snapshot, location, new Leaf(FieldPath.Empty, HintOf(differs.Value), differs.Value.Width, differs.Value.Bit), false);
                    // 不可判定时给出挡住读取的写入。
                    var blocking = actual is null ? snapshot.Writes.LastOrDefault(w => !ReferenceEquals(w.Location, location) && interpreter.MayOverlap(snapshot, w.Location, location)).Location : null;
                    missing = $"模板写入 {location} = {attempt.Solver.Fold(phi, differs.Value)} 在调用方 {point.Block:x}:{point.Statement} 处没有出现（调用方此处为 {(actual is null ? $"不可判定，可能重叠的写入 {blocking}" : attempt.Solver.Fold(phi, actual))}）";
                }
                // 中途判断（strict）只认已覆盖之后的出口：停在待证读取上的出口要靠改写才有用，不能用来截断区域。
                else
                {
                    var rewritten = point.Pending && PendingRead(attempt.Caller.Blocks[point.Block].Statements[point.Statement]);
                    if (covered || rewritten && !strict) exits.Add(new Exit(outcome, j, point, template.Stop?.Value) { Covered = passed + (rewritten ? 1 : 0) });
                }
            }
            covered |= attempt.Anchor(point);
            if (point.Pending) passed++;
        }
        if (exits.Count > 0) return exits;
        failure = !reached ? $"调用方没有完成模板的 {template.Events} 个事件（轨迹 {caller.Trace.Count} 个语句）"
            : missing ?? "区域不含待证访问";
        return exits;

        static TypeRef HintOf(Term t) => t.Hint ?? new PrimitiveRef("int");
    }

    /// <summary>语句里有可以改写成调用后的值的待证内容：待证读取，或按叶子组成的结构体值。</summary>
    private static bool PendingRead(ManagedStatement statement) => ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk)
        .Any(v => v is FieldValue { Pending.Write: false } or StaticFieldValue { Pending.Write: false } or ComposedValue { Pending: not null } or NewObjectValue { Pending: not null, Transparent: true });

    // ---- 写回 ----

    /// <summary>写回的时刻：调用前（入口状态）或调用后（模板在这条路径上的最终状态与返回值）。</summary>
    private sealed record Moment
    {
        public required SideState Heap { get; init; }
        public Term? Result { get; init; }
        public LocalValue? ResultLocal { get; init; }
        /// <summary>此刻持有某个值的局部。</summary>
        public required Dictionary<Term, ManagedValue> Locals { get; init; }
        /// <summary>
        /// 此刻的存储单元（结构体局部）也持有它们在入口的内容，由 HeldByCell 按需查找，排在 Locals 之后；为空时不使用单元。
        /// 单元是否仍是入口的内容以这里的状态为准（调用前就是入口状态）。
        /// </summary>
        public SideState? Cells { get; init; }
        /// <summary>可以写在调用之前的语句（只在调用前的时刻有）：值的写法需要先有语句时（对象初始化器）加在这里。</summary>
        public List<ManagedStatement>? Prelude { get; init; }
        /// <summary>调用前语句的地址。</summary>
        public ulong At { get; init; }
        /// <summary>调用方区域内多出的写入：纯读取重算不得跨越与这些写入重叠的位置。</summary>
        public ImmutableList<(Term Location, Term Value)>? CallerExtraWrites { get; init; }
    }

    private TypeRef FieldType(FieldRef field) => field.DeclaringType is DefinitionRef owner ? field.Field.Type.Substitute(owner.Arguments, []) : field.Field.Type;

    private ManagedValue? Reify(Attempt attempt, Moment moment, Term term, TypeRef? want) =>
        ReifyTerm(attempt, moment, term, want) is not { } value ? null
        // 已转成 T 的类型测试结果分不出“类型不符”和 default(T)：不能再当作对象引用使用。
        : want is not GenericParameterRef && value.Type is GenericParameterRef { IsReferenceConstrained: false } && term.IsOp(OpCode.IsInst) ? null
        : want is GenericParameterRef { IsReferenceConstrained: false } parameter && value.Type is not GenericParameterRef && ManagedTypes.IsReferenceType(value.Type) ? AsParameter(value, parameter, types)
        : value;

    /// <summary>
    /// 对象引用写在没有引用约束的 T 的位置：引用共享的代码里 T 的空值与 default(T) 是同一个项，写出的定义同样由值类型的实例执行，
    /// 对空引用拆箱会抛出，因此空值取 default(T)。值要求两次求值相同；不是局部或对它们的类型测试时写不出。
    /// </summary>
    internal static ManagedValue? AsParameter(ManagedValue value, GenericParameterRef parameter, ManagedTypes types)
    {
        var width = types.ValueWidth(parameter);
        switch (value)
        {
            case ConstantValue { Bits: 0 }:
                return new ComposedValue(parameter, []);
            case ChoiceValue choice:
                return AsParameter(choice.True, parameter, types) is { } yes && AsParameter(choice.False, parameter, types) is { } no ? new ChoiceValue(choice.Condition, yes, no, parameter, width) : null;
            case LocalValue or ArgumentValue or IsInstValue { Operand: LocalValue or ArgumentValue }:
                return new ChoiceValue(new ComparisonValue(Cond.Ne, value, new ConstantValue(0, value.Type, 64), types.Boolean), new UnboxValue(value, parameter, width), new ComposedValue(parameter, []), parameter, width);
            default:
                return null;
        }
    }

    private ManagedValue? ReifyTerm(Attempt attempt, Moment moment, Term term, TypeRef? want)
    {
        var terms = attempt.Terms;
        // 常量写成常量本身：返回常量的路径上同值的常量不一定是返回值（各路径的写法由 Expression 合并）。
        if (moment.Result is { } result && moment.ResultLocal is { } resultLocal && !term.IsConstant)
        {
            if (ReferenceEquals(term, result)) return Returned(want);
            // 0/1 值：等于返回值或其取反（规范形下取反是同一个项的否定）。
            if (term.Bit && result.Bit && result.Kind != TermKind.Tuple)
            {
                var bit = terms.ToBit(result);
                if (ReferenceEquals(term, bit)) return Returned(want);
                if (ReferenceEquals(terms.Not(term), bit)) return Returned(types.Boolean) is { } positive ? new NegatedValue(positive, types.Boolean) : null;
            }
            // 窄值：返回值的低位（返回值是它的扩展，截断后就是它）。
            if (result.Kind != TermKind.Tuple && term.Width is 8 or 16 or 32 && term.Width < result.Width && ReferenceEquals(terms.Convert(ConvKind.Truncate, result, term.Width), term))
                return new ConversionValue(ConvKind.Truncate, resultLocal, want ?? term.Hint ?? types.Integer(term.Width, false), term.Width);
            if (result.Kind == TermKind.Tuple && result.Key is DefinitionRef structure)
            {
                var leaves = attempt.Interpreter.Leaves(structure);
                for (var i = 0; i < leaves.Length; i++)
                    if (ReferenceEquals(result.Args[i], term) && leaves[i].Path.Count > 0 && Chain(resultLocal, leaves[i].Path.Fields) is { } field) return field;
                // 窄值：返回值某个字段的低位。
                for (var i = 0; i < leaves.Length; i++)
                    if (leaves[i].Path.Count > 0 && term.Width is 8 or 16 or 32 && term.Width < result.Args[i].Width
                        && ReferenceEquals(terms.Convert(ConvKind.Truncate, result.Args[i], term.Width), term) && Chain(resultLocal, leaves[i].Path.Fields) is { } field)
                        return new ConversionValue(ConvKind.Truncate, field, want ?? term.Hint ?? types.Integer(term.Width, false), term.Width);
            }
        }
        // 返回值原样用在承接处，声明的返回类型含类型形参时，承接处的类型说明它是哪个实例；类型不符时不写成返回值。
        ManagedValue? Returned(TypeRef? place) =>
            place is null || Fits(attempt, attempt.Candidate.Method.Method.ReturnType, moment.ResultLocal!.Type, place) ? moment.ResultLocal : null;
        // 实参在整个方法中不变，直接写成实参（结构体实参是它的叶子元组）。
        if (term.IsAtom(AtomKind.Argument) && Argument(attempt, term) is { } argument) return argument;
        if (term.Kind == TermKind.Tuple)
            for (var i = 1; i < attempt.Entry.Arguments.Length; i++)
                if (ReferenceEquals(attempt.Entry.Arguments[i], term)) return ArgumentRoot(attempt, i - 1);
        if (moment.Locals.TryGetValue(term, out var held) || (held = HeldByCell(attempt, moment, term)) is not null) return held;
        switch (term.Kind)
        {
            case TermKind.Constant:
                {
                    var type = want ?? term.Hint ?? (term.Width == 1 ? types.Boolean : types.Integer(term.Width <= 32 ? 32 : 64, true));
                    // 结构体类型的零值（类型形参按约束是结构体时它是一个标量项）写成 default。
                    if (attempt.Interpreter.IsStruct(type)) return ReferenceEquals(term, attempt.Interpreter.Zero(type)) ? new ComposedValue(type, []) : null;
                    return new ConstantValue(term.Bits, type, term.Width);
                }
            case TermKind.Atom:
                return term.Atom switch
                {
                    AtomKind.Entry => EntryLocal(attempt, term),
                    AtomKind.Argument => Argument(attempt, term),
                    AtomKind.Text => new StringValue((string)term.Key!, types.String),
                    AtomKind.Token => term.Key as ManagedValue,
                    _ => null,
                };
            case TermKind.Read:
                {
                    if (moment.CallerExtraWrites is { } extra && extra.Any(w => ReferenceEquals(w.Location, term.Location) || attempt.Interpreter.MayOverlap(moment.Heap, w.Location, term.Location)))
                        return null;
                    var leaf = new Leaf(FieldPath.Empty, term.Hint ?? types.Int32, term.Width, term.Bit);
                    var reread = attempt.Interpreter.ReadScalar(moment.Heap, term.Location, leaf, false);
                    if (ReferenceEquals(reread, term)) return Location(attempt, moment, term.Location);
                    if (reread is not null) reread = attempt.Solver.Apply(reread);
                    // 此刻的内容是原内容加或异或一个常量：原内容由此刻的读取反解。
                    if (reread is { Kind: TermKind.Operation, Op: OpCode.Binary, BinOp: BinOp.Add or BinOp.Xor } && reread.Args[1].IsConstant
                        && ReferenceEquals(reread.Args[0], term) && Location(attempt, moment, term.Location) is { } now)
                    {
                        var k = reread.Args[1].Bits & TermTable.Mask(term.Width);
                        var negated = (0 - k) & TermTable.Mask(term.Width);
                        var (op, constant) = reread.BinOp == BinOp.Xor ? (BinOp.Xor, k) : negated <= k ? (BinOp.Add, negated) : (BinOp.Sub, k);
                        return new BinaryValue(op, now, new ConstantValue(constant, now.Type, term.Width), now.Type, term.Width);
                    }
                    return null;
                }
            case TermKind.Address:
                return Location(attempt, moment, term.Location, Use.Address) is { } target ? new AddressValue(target) : null;
            case TermKind.Tuple:
                return Composite(attempt, moment, term);
            case TermKind.Operation:
                return Operation(attempt, moment, term, want);
            default:
                return null;
        }
    }

    private ManagedValue? Operation(Attempt attempt, Moment moment, Term term, TypeRef? want)
    {
        ManagedValue? Sub(int i, TypeRef? type = null) => Reify(attempt, moment, term.Args[i], type);
        switch (term.Op)
        {
            case OpCode.Binary:
                {
                    if (Sub(0) is not { } l || Sub(1, l.Type) is not { } r) return null;
                    // 引用加偏移不是能写的值：指针取自结构体的字段时可以这样算，换成调用返回的引用就不行了。
                    if (l.Type is ByRefRef || r.Type is ByRefRef) return null;
                    return new BinaryValue(term.BinOp, l, r, term.Hint ?? want ?? l.Type, term.Width);
                }
            case OpCode.Unary:
                return Sub(0) is { } u ? new UnaryValue((UnOp)term.Aux, u, term.Hint ?? want ?? u.Type, term.Width) : null;
            case OpCode.Convert:
                {
                    // 0/1 值按 bool 的存储宽度保存（局部、字段、返回值）：写成 bool 时就是这个值本身。
                    if (term.Conv == ConvKind.ZeroExtend && term.Args[0].Width == 1 && (want is null || want == types.Boolean)) return Sub(0, types.Boolean);
                    if (Sub(0) is not { } c) return null;
                    var type = term.Hint ?? want ?? (term.Width == 1 ? types.Boolean : types.Integer(term.Width <= 32 ? 32 : 64, term.Conv == ConvKind.SignExtend));
                    return new ConversionValue(term.Conv, c, type, term.Width);
                }
            case OpCode.Compare:
                {
                    if (Sub(0) is not { } l || Sub(1, l.Type) is not { } r) return null;
                    return new ComparisonValue(term.Cond, l, r, types.Boolean);
                }
            case OpCode.And:
            case OpCode.Or:
                return Sub(0) is { } a && Sub(1) is { } b ? new BooleanValue(term.Op == OpCode.And, a, b, types.Boolean) : null;
            case OpCode.Not:
                return Sub(0) is { } n ? new NegatedValue(n, types.Boolean) : null;
            case OpCode.ToBit:
                return Sub(0);
            case OpCode.Choice:
                {
                    if (Sub(0) is not { } c || Sub(1, want) is not { } t || Sub(2, t.Type) is not { } f) return null;
                    return new ChoiceValue(c, t, f, t.Type, term.Width);
                }
            case OpCode.IsInst:
                return Sub(0) is { } o ? new IsInstValue(o, (TypeRef)term.Key!, Runtime.RuntimeOps.BoxedResult((TypeRef)term.Key!, types)) : null;
            default:
                return null;
        }
    }

    private ManagedValue? Composite(Attempt attempt, Moment moment, Term tuple)
    {
        var structure = (DefinitionRef)tuple.Key!;
        var leaves = attempt.Interpreter.Leaves(structure);
        // 只看主叶子：视图由主叶子拼成。
        var own = Enumerable.Range(0, Math.Min(leaves.Length, tuple.Args.Length)).Where(i => !attempt.Terms.IsView(structure, i)).ToArray();
        // 同一位置的全部叶子：整体读取。
        if (own.All(i => tuple.Args[i].Kind == TermKind.Read) && leaves.Length == tuple.Args.Length)
        {
            var first = tuple.Args[own[0]].Location;
            var path = TermTable.PathOf(first);
            if (path.Count >= leaves[own[0]].Path.Count)
            {
                var root = attempt.Terms.Truncate(first, path.Count - leaves[own[0]].Path.Count);
                if (root is not null && own.All(i => ReferenceEquals(tuple.Args[i].Location, attempt.Terms.Append(root, leaves[i].Path))
                    && ReferenceEquals(attempt.Interpreter.ReadScalar(moment.Heap, tuple.Args[i].Location, leaves[i], false), tuple.Args[i])))
                    return Location(attempt, moment, root);
            }
        }
        // 同一局部的全部叶子。
        if (own.All(i => tuple.Args[i].IsAtom(AtomKind.Entry)) && tuple.Args[own[0]].Key is TermTable.LeafKey { Root: Variable variable }
            && attempt.Caller.LocalOf(variable) is { } local && ReferenceEquals(attempt.Entry.Value(local), tuple))
            return local;
        if (Inside(attempt, tuple, tuple.Args[own[0]]) is { } inner) return inner;
        // 逐叶子组成，缺的叶子为零。
        var parts = new List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)>();
        var whole = new HashSet<FieldRef>();
        foreach (var i in own)
        {
            if (tuple.Args[i].IsConstant && tuple.Args[i].Bits == 0 || leaves[i].Path.Count > 0 && whole.Contains(leaves[i].Path.Fields[0])) continue;
            if (leaves[i].Path.Count > 0 && Reify(attempt, moment, tuple.Args[i], leaves[i].Type) is { } value) parts.Add((leaves[i].Path.Fields, value));
            else if (leaves[i].Path.Count > 1 && Nested(leaves[i].Path.Fields[0]) is { } nested)
            {
                parts.RemoveAll(p => p.Path[0].Equals(leaves[i].Path.Fields[0]));
                parts.Add(([leaves[i].Path.Fields[0]], nested));
                whole.Add(leaves[i].Path.Fields[0]);
            }
            else return null;
        }
        return Compose(structure, parts, moment);

        // 内层结构体的叶子单独写不出（字段不可访问）时，整个内层结构体可能就是某个局部或位置的值。
        ManagedValue? Nested(FieldRef field)
        {
            if (FieldType(field) is not DefinitionRef inner || !attempt.Interpreter.IsStruct(inner)) return null;
            var inside = Enumerable.Range(0, leaves.Length).Where(i => leaves[i].Path.Count > 0 && leaves[i].Path.Fields[0].Equals(field)).Select(i => tuple.Args[i]);
            return Reify(attempt, moment, attempt.Terms.Tuple(inner, inside.ToArray()), inner);
        }
    }

    /// <summary>
    /// 结构体值的托管写法：字段都可访问时逐字段组成；否则以值类型构造的摘要证明 new S(args)（9.2）；叶子都是直接字段时写成对象初始化器；
    /// 再把内层结构体的叶子收拢成直接字段的值后重试。
    /// </summary>
    private ManagedValue? Compose(DefinitionRef structure, List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> parts, Moment moment)
    {
        if (parts.All(p => p.Path.All(f => evidence.Accessible(f, f.DeclaringType)
            && (f.Field.Attributes & System.Reflection.FieldAttributes.InitOnly) == 0))) return new ComposedValue(structure, parts);
        if (ValueConstruction?.Invoke(structure, parts) is { } construction && construction.Arguments.All(Writable))
        {
            // 不可访问的构造函数照旧等待证明：换出来的方法体里还剩多少待证内容，决定几个都成立的替换里取哪一个。
            if (!construction.Factory) return new NewObjectValue(construction.Constructor, construction.Arguments)
            {
                Transparent = true, ProofBody = construction.Body,
                Pending = evidence.CallFailure(construction.Constructor, null, null) is { } denied ? new PendingAccess(moment.At, $"内存 构造 {structure}：{denied}", false) : null,
            };
            if (moment.Prelude is { } before)
            {
                var made = newLocal(structure);
                before.Add(construction.Call(moment.At, construction.Arguments, made));
                return made;
            }
        }
        if (parts.All(p => p.Path.Count == 1)) return Initializer(structure, parts, moment);
        var direct = new List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)>();
        foreach (var group in parts.GroupBy(p => p.Path[0]))
        {
            if (group.Count() == 1 && group.First().Path.Count == 1) { direct.Add(group.First()); continue; }
            if (FieldType(group.Key) is not DefinitionRef nested
                || Compose(nested, group.Select(p => ((IReadOnlyList<FieldRef>)p.Path.Skip(1).ToArray(), p.Value)).ToList(), moment) is not { } whole) return null;
            direct.Add(([group.Key], whole));
        }
        return Compose(structure, direct, moment);

        // 部分是整个内层结构体时，构造函数的实参可能取自它里面不可访问的字段，写不出。
        bool Writable(ManagedValue argument) => ManagedValues.Walk(argument).All(v => v is not FieldValue { Accessor: null } field || evidence.Accessible(field.Field, field.Receiver.Type));
    }

    /// <summary>
    /// 对象初始化器 new S { A = a, B = b }：initobj 之后逐个写字段，不可访问的字段经证明过的 setter。setter 内联后只留下字段写入，
    /// 所以与按叶子组成等价。需要先有语句，只在调用之前的时刻可用：语句加到 Prelude，值是写好的局部。
    /// </summary>
    private ManagedValue? Initializer(DefinitionRef structure, List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> parts, Moment moment)
    {
        if (moment.Prelude is not { } prelude) return null;
        var receiver = new ByRefRef(structure);
        if (parts.Any(p => (p.Path[0].Field.Attributes & System.Reflection.FieldAttributes.InitOnly) != 0
            || !evidence.Accessible(p.Path[0], receiver) && accessor(p.Path[0], FieldType(p.Path[0]), true, receiver) is null)) return null;
        var copy = newLocal(structure);
        var statements = new List<ManagedStatement> { new ManagedAssignment(moment.At, copy, new ComposedValue(structure, [])) };
        foreach (var (path, value) in parts)
        {
            if (Step(new AddressValue(copy), path[0], true, Use.Write) is not { } place) return null;
            statements.Add(new ManagedStore(moment.At, place, value));
        }
        prelude.AddRange(statements);
        return copy;
    }

    /// <summary>值的字段链（读取）：每一层都要对调用方可访问或经已证明的 getter，否则写不出。</summary>
    private ManagedValue? Chain(ManagedValue root, IReadOnlyList<FieldRef> path)
    {
        for (var i = 0; i < path.Count; i++)
        {
            if (Step(root, path[i], i == path.Count - 1, Use.Read) is not { } next) return null;
            root = next;
        }
        return root;
    }

    /// <summary>按值拿着的更大的结构体（实参、局部）里的内层结构体：first 是它的一片叶子，由此知道是哪个实参或局部。</summary>
    private ManagedValue? Inside(Attempt attempt, Term tuple, Term first)
    {
        if (!first.IsAtom(AtomKind.Argument) && !first.IsAtom(AtomKind.Entry) || first.Key is not TermTable.LeafKey key) return null;
        ManagedValue? holder = key.Root switch { int index => ArgumentRoot(attempt, index), Variable variable => attempt.Caller.LocalOf(variable), _ => null };
        if (holder is null || !attempt.Interpreter.IsStruct(holder.Type)
            || (holder is ArgumentValue argument ? attempt.Entry.Arguments[argument.Index + 1] : attempt.Entry.Value((LocalValue)holder)) is not { } whole
            || attempt.Interpreter.Leaves(holder.Type).FirstOrDefault(l => l.Path.Id == key.Path) is not { } leaf) return null;
        for (var depth = 1; depth < leaf.Path.Count; depth++)
        {
            var path = leaf.Path.Fields.Take(depth).ToArray();
            if (ReferenceEquals(attempt.Interpreter.Project(whole, path, (DefinitionRef)tuple.Key!), tuple)) return Chain(holder, path);
        }
        return null;
    }

    private ManagedValue? EntryLocal(Attempt attempt, Term atom)
    {
        var (variable, pathId) = atom.Key switch { Variable v => (v, 0), TermTable.LeafKey { Root: Variable v } p => (v, p.Path), _ => (null!, -1) };
        if (pathId < 0 || attempt.Caller.LocalOf(variable) is not { } local) return null;
        if (pathId == 0) return local;
        var leaf = attempt.Interpreter.Leaves(local.Type).FirstOrDefault(l => l.Path.Id == pathId);
        return leaf is null ? null : Chain(local, leaf.Path.Fields);
    }

    private ManagedValue? Argument(Attempt attempt, Term atom)
    {
        var (index, pathId) = atom.Key switch { int i => (i, 0), TermTable.LeafKey { Root: int i } p => (i, p.Path), _ => (int.MinValue, -1) };
        if (pathId < 0) return null;
        var argument = ArgumentRoot(attempt, index);
        if (pathId == 0) return argument;
        var leaf = attempt.Interpreter.Leaves(argument.Type).FirstOrDefault(l => l.Path.Id == pathId);
        return leaf is null ? null : Chain(argument, leaf.Path.Fields);
    }

    private ArgumentValue ArgumentRoot(Attempt attempt, int index)
    {
        var method = attempt.Caller.Method;
        var type = index < 0 ? method.Method.Owner.IsValueType ? new ByRefRef(method.DeclaringType) : method.DeclaringType
            : method.Concrete(method.Method.Parameters[index].Type);
        return new ArgumentValue(index, type, types.ValueWidth(type));
    }

    /// <summary>位置写成托管的位置表达式（字段、静态字段、元素、经引用、局部）；不可访问的字段不能写回。</summary>
    private enum Use { Read, Write, Address }

    private ManagedValue? Location(Attempt attempt, Moment moment, Term location, Use use = Use.Read)
    {
        var path = TermTable.PathOf(location).Fields;
        ManagedValue? root;
        int skip;
        switch (location.Root)
        {
            case RootKind.Field:
                {
                    if (Reify(attempt, moment, location.Args[0], null) is not { } obj || path.Length == 0) return null;
                    root = obj;
                    skip = 0;
                    break;
                }
            case RootKind.Static:
                {
                    if (path.Length == 0) return null;
                    root = Step(null, path[0], path.Length == 1, use);
                    skip = 1;
                    break;
                }
            case RootKind.Element:
                {
                    if (Reify(attempt, moment, location.Args[0], null) is not { Type: ArrayRef array } arr
                        || Reify(attempt, moment, location.Args[1], types.Int32) is not { } index) return null;
                    root = new ArrayElementValue(arr, index, array.Element, types.ValueWidth(array.Element));
                    skip = 0;
                    break;
                }
            case RootKind.Reference:
                {
                    if (Reify(attempt, moment, location.Args[0], null) is not { Type: ByRefRef reference } address) return null;
                    if (path.Length == 0) return new IndirectValue(address, reference.Element, types.ValueWidth(reference.Element));
                    root = address;
                    skip = 0;
                    break;
                }
            case RootKind.Cell when location.Aux == 0:
                {
                    if (attempt.Caller.LocalOf(TermTable.CellVariable(location)) is not { } local) return null;
                    root = local;
                    skip = 0;
                    break;
                }
            case RootKind.Length:
                return Reify(attempt, moment, location.Args[0], null) is { } a ? new ArrayLengthValue(a, types.Int32, 32) : null;
            case RootKind.StringLength:
                return Reify(attempt, moment, location.Args[0], null) is { } s ? new StringLengthValue(s, types.Int32) : null;
            default:
                return null;
        }
        for (var i = skip; i < path.Length && root is not null; i++) root = Step(root, path[i], i == path.Length - 1, use);
        return root;
    }

    /// <summary>
    /// 访问一层字段。不可访问的字段经已证明的访问器：读取时每一层都可以经 getter（结构体值按复制取下去）；
    /// 写入只有最后一层可以经 setter；取地址不能经过访问器。写回的实参在区域起点求值，访问器触发的类初始化也要原来就在那里。
    /// </summary>
    private ManagedValue? Step(ManagedValue? receiver, FieldRef field, bool last, Use use)
    {
        // 路径中的字段可能取自共享实例（引用类型实参为 object）：按接收者的静态类型还原声明类型。
        if ((receiver?.Type is ByRefRef byRef ? byRef.Element : receiver?.Type) is DefinitionRef owner && field.DeclaringType is DefinitionRef declared
            && ReferenceEquals(owner.Definition, declared.Definition) && !owner.Equals(declared))
            field = field with { DeclaringType = owner };
        var type = FieldType(field);
        var width = types.ValueWidth(type);
        ManagedValue access = receiver is null ? new StaticFieldValue(field, type, width) : new FieldValue(receiver, field, type, width);
        if (evidence.Accessible(field, receiver?.Type)) return access;
        var write = use == Use.Write && last;
        if (use == Use.Address || use == Use.Write && !last || accessor(field, type, write, receiver?.Type) is not { } proven || !settled(proven.Method)) return null;
        return access switch
        {
            FieldValue f => f with { Accessor = proven },
            StaticFieldValue f => f with { Accessor = proven },
            _ => null,
        };
    }

    // ---- 合成与复核 ----

    /// <summary>
    /// 证明一次替换：发现、选出口、合成替换程序、复核。progress 是失败时比较走得多远（覆盖的调用方语句数），用于挑选诊断。
    /// </summary>
    /// <param name="useful">替换是否有进展（覆盖了要证的内容）；没有进展的替换不算成立，继续试其他出口与方案。</param>
    public Outcome Prove(Program caller, EntryFacts facts, ulong block, int index, Candidate candidate, Func<TracePoint, bool> anchor, Func<ManagedBody, bool>? useful = null)
    {
        settled = method => evidence.Settled(method, caller, facts, block, index);
        conditioned = true;
        assumed = NoAssumptions;
        var outcome = Prove(caller, facts, block, index, candidate, anchor, useful, false, out var guessed);
        // 原来的代码在这里又判了一次已经判过的条件，编译器没有去掉走不到的一侧。写法照样要还原：不用条件带来的事实再证一次。
        if (outcome.Unreachable)
        {
            conditioned = false;
            outcome = Prove(caller, facts, block, index, candidate, anchor, useful, false, out guessed);
        }
        if (outcome.Body is null && guessed) outcome = Better(outcome, Prove(caller, facts, block, index, candidate, anchor, useful, true, out _), "不对齐真假形参");
        return outcome.Body is null && outcome.Open is { } open ? Suppose(outcome, open, 2) : outcome;

        // 模板按真假形参选做一部分，传的是常量时，那次判断在内联时折叠掉了：两种取值下都可能对得上，调用方里看不出传的是什么。各试一次，先试做得多的。
        Outcome Suppose(Outcome before, int formal, int depth)
        {
            var known = assumed;
            foreach (var bits in new[] { 1UL, 0UL })
            {
                assumed = new Dictionary<int, ulong>(known) { [formal] = bits };
                var tried = Prove(caller, facts, block, index, candidate, anchor, useful, true, out _);
                if (tried.Body is null && tried.Open is { } next && !assumed.ContainsKey(next) && depth > 1) tried = Suppose(tried, next, depth - 1);
                before = Better(before, tried, $"实参 {formal} 取 {bits} ");
                if (before.Body is not null) break;
            }
            assumed = known;
            return before;
        }
    }

    /// <summary>假设的真假形参（按形参序号）：值只决定模板走哪一边，见 Prove。</summary>
    private static readonly IReadOnlyDictionary<int, ulong> NoAssumptions = new Dictionary<int, ulong>();
    private IReadOnlyDictionary<int, ulong> assumed = NoAssumptions;

    private Outcome Prove(Program caller, EntryFacts facts, ulong block, int index, Candidate candidate, Func<TracePoint, bool> anchor, Func<ManagedBody, bool>? useful, bool strict, out bool guessed)
    {
        var none = new Dictionary<int, LocalValue>();
        var outcome = Prove(caller, facts, block, index, candidate, anchor, useful, none, none, strict, out var missing, out guessed);
        if (missing.Count == 0) return outcome;
        Dictionary<int, LocalValue> Supply(bool filled) => missing.Where(p => p.Value.Filled == filled).ToDictionary(p => p.Key, p => newLocal(p.Value.Type));
        var retried = Prove(caller, facts, block, index, candidate, anchor, useful, Supply(false), Supply(true), strict, out _, out var again);
        guessed |= again;
        return Better(outcome, retried, "补上存储");
    }

    /// <summary>换一种假设再试过：成立的、走得更远的那次作为结果，步数算在一起；另一次的结局留作诊断。</summary>
    private static Outcome Better(Outcome first, Outcome second, string how) => second.Body is not null || second.Progress > first.Progress
        ? second with { Steps = first.Steps + second.Steps } : first with { Steps = first.Steps + second.Steps, Open = second.Open ?? first.Open, Visited = first.Visited is { } one && second.Visited is { } two ? one.Union(two).ToHashSet() : null, Plans = first.Plans.Add($"{how}再试：{second.Failure}") };

    /// <summary>
    /// 没有绑定到调用方位置的引用形参与值类型的接收者：序号（接收者为 -1）、被引用的类型，以及调用之前要不要先写好内容。
    /// out 形参只在失败的路径上模板写过它时算，构造函数的接收者总由它写成；其余的模板要读到它的内容才算。
    /// </summary>
    private static Dictionary<int, (TypeRef Type, bool Filled)> MissingStorage(Attempt attempt, IEnumerable<PathOutcome> failed)
    {
        var (method, missing) = (attempt.Candidate.Method, new Dictionary<int, (TypeRef, bool)>());
        // 构造函数写成的值直接存进字段、静态字段或引用所指的位置时，接收者绑定到那个位置；源码是先构造再赋值，位置的地址本来就没有出现过。
        bool Assigned() => method.Method.Name == ".ctor" && attempt.Solver.Apply(attempt.Formals[0]) is { HasFormal: false } bound && bound is not { Kind: TermKind.Address, Location.Root: RootKind.Cell };
        if (attempt.Candidate.Kind == ReplacementKind.Call && !method.Method.IsStatic && method.Method.Owner.IsValueType && (Unbound(0) || Assigned()) && Mentioned(attempt.Candidate.Template.Body, -1))
            missing.Add(-1, (method.DeclaringType, method.Method.Name != ".ctor"));
        // 绑定到某个局部也算：内联时可能在一条分支里临时复制了一份再传它的地址，别的路径上看到的是原来的值，局部里还什么也没有。
        bool Unbound(int formal) => attempt.Solver.Apply(attempt.Formals[formal]) is var bound && (bound.IsAtom(AtomKind.Formal) || bound is { Kind: TermKind.Address, Location.Root: RootKind.Cell });
        var written = failed.SelectMany(o => o.Path.A.Writes).Where(w => w.Location.Root == RootKind.Reference).Select(w => attempt.Solver.Apply(w.Location.Args[0])).ToHashSet<Term>(ReferenceEqualityComparer.Instance);
        for (var i = 0; i < method.Method.Parameters.Count; i++)
            if ((method.Method.Parameters[i].Attributes & (System.Reflection.ParameterAttributes.In | System.Reflection.ParameterAttributes.Out)) == System.Reflection.ParameterAttributes.Out
                && method.Concrete(method.Method.Parameters[i].Type) is ByRefRef { Element: var element } && written.Contains(attempt.Formals[i + 1]))
                missing.Add(i, (element, false));
            else if (attempt.Candidate.Kind == ReplacementKind.Call && method.Concrete(method.Method.Parameters[i].Type) is ByRefRef { Element: var content }
                && (method.Method.Parameters[i].Attributes & System.Reflection.ParameterAttributes.Out) == 0 && Unbound(i + 1) && Mentioned(attempt.Candidate.Template.Body, i))
                missing.Add(i, (content, true));
        return missing;
    }

    private bool conditioned = true;
    /// <summary>环里局部的对应最多重新分几次组。</summary>
    private const int MaxTurns = 12;

    private Outcome Prove(Program caller, EntryFacts facts, ulong block, int index, Candidate candidate, Func<TracePoint, bool> anchor, Func<ManagedBody, bool>? useful,
        IReadOnlyDictionary<int, LocalValue> outputs, IReadOnlyDictionary<int, LocalValue> inputs, bool strict, out Dictionary<int, (TypeRef Type, bool Filled)> missing, out bool guessed)
    {
        missing = [];
        var terms = new TermTable(types) { Exact = candidate.Exact };
        var solver = new Solver(terms, types);
        var meter = new Meter(AttemptSteps);
        var interpreter = new Interpreter(types, solver, evidence) { Meter = meter };
        var entry = BuildEntry(interpreter, caller, conditioned ? facts.At(block, index) : facts.At(block, index).Unconditioned());
        var attempt = new Attempt
        {
            Terms = terms, Solver = solver, Interpreter = interpreter, Entry = entry, Caller = caller, Block = block, Index = index, Candidate = candidate,
            Anchor = anchor, Outputs = outputs, Inputs = inputs, Strict = strict,
        };
        var clock = System.Diagnostics.Stopwatch.StartNew();
        var (discovered, exited, synthesized, validated) = (0L, 0L, 0L, 0L);
        var (syntheses, validations) = (0, 0);
        var notes = new List<string>();
        Outcome Done(Outcome outcome) => outcome with
        {
            Steps = meter.Used,
            Superseded = attempt.Superseded, Open = attempt.Open,
            Plans = notes.ToImmutableList(),
            Profile = $"发现 {discovered} 出口 {exited - discovered} 合成 {syntheses}/{synthesized} 复核 {validations}/{validated} ms",
        };
        var outcomes = Discover(attempt, out var failure, out var failed, out guessed);
        discovered = exited = clock.ElapsedMilliseconds;
        if (outcomes is null && outputs.Count + inputs.Count == 0) missing = MissingStorage(attempt, failed);
        if (outcomes is null) return Done(new(null, failure ?? "比对失败", 0, "") { Visited = attempt.Visited });
        notes.Add($"绑定 {string.Join("，", attempt.Formals.Select((f, i) => $"{(i == 0 ? "this" : (i - 1).ToString())}={solver.Apply(f)}"))}");
        var progress = outcomes.Count == 0 ? 0 : outcomes.Max(o => o.Path.B.Trace.Count);
        var returning = outcomes.Where(o => o.Path.A.Stop?.Kind == StopKind.Return).ToArray();
        if (outcomes.Count == 0) return Done(new(null, "按已知的事实走不到这里", 0, "") { Unreachable = true });
        if (returning.Length == 0) return Done(new(null, "模板在每条路径上都抛出", progress, ""));
        // 模板返回后调用方抛出的路径不需要出口：替换后它在调用处（求接收者与实参时）或续接里同样抛出，由复核确认。
        // 出口只从继续执行的路径中选，否则这些路径会把区域截在抛出之前。
        if (returning.Where(o => o.Path.B.Stop?.Kind != StopKind.Throw).ToArray() is { Length: > 0 } continuing) returning = continuing;
        var exits = new List<Exit>[returning.Length];
        for (var i = 0; i < returning.Length; i++)
        {
            exits[i] = Exits(attempt, returning[i], out var noExit);
            exited = clock.ElapsedMilliseconds;
            if (InlineTrace.Lines is not null)
                notes.Add($"路径 {i} 轨迹 {string.Join(" ", returning[i].Path.B.Trace.Select(p => $"{p.Block:x}:{p.Statement}{(p.Pending ? "P" : "")}e{p.Events}"))}（模板事件 {returning[i].Path.A.Events}） 条件 {string.Join("，", returning[i].Path.Phi.Skip(attempt.Entry.Phi.Count).Select(solver.Apply))}");
            if (noExit is not null)
            {
                if (outputs.Count + inputs.Count == 0) missing = MissingStorage(attempt, outcomes);
                return Done(new(null, $"没有出口：{noExit}", progress, ""));
            }
        }
        string? last = null;
        foreach (var chosen in Choices(exits))
        {
            notes.Add($"出口 {string.Join(" ", chosen.Select(e => $"{e.Point.Block:x}:{e.Point.Statement}/{e.Covered}"))}");
            foreach (var (plan, handed) in from plan in Plans(attempt, chosen) from handed in Prepared(attempt, chosen) select (plan, handed))
            {
                var before = clock.ElapsedMilliseconds;
                syntheses++;
                var replaced = Synthesize(attempt, chosen, plan, handed, out var form, out var why);
                synthesized += clock.ElapsedMilliseconds - before;
                if (replaced is null) { last = why; notes.Add($"{plan.Form}：{why}"); continue; }
                if (useful?.Invoke(replaced) == false) { last = "替换没有覆盖要证的内容"; notes.Add($"{form}：{last}"); continue; }
                before = clock.ElapsedMilliseconds;
                validations++;
                var invalid = Validate(attempt, replaced);
                validated += clock.ElapsedMilliseconds - before;
                if (invalid is not null)
                {
                    last = $"复核不成立：{invalid}";
                    notes.Add($"{form}：{last}");
                    // 诊断：替换后的起点块。
                    if (InlineTrace.Lines is { } print)
                        foreach (var line in print(replaced with { Blocks = replaced.Blocks.Where(b => b.Address == attempt.Block).ToArray(), Regions = [] }))
                            notes.Add($"  替换为 {line}");
                    continue;
                }
                return Done(new(replaced, null, progress, form) { Decided = returning.Select(o => o.Path.Returned).Distinct().Count() < candidate.Template.ReturnPaths });
            }
        }
        if (outputs.Count + inputs.Count == 0) missing = MissingStorage(attempt, outcomes);
        return Done(new(null, last ?? "没有可合成的替换", progress, ""));
    }

    /// <summary>
    /// 各路径出口的组合。每条路径的出口按覆盖的待证访问从多到少、同样多时从早到晚排列：区域覆盖调用方与模板对应的全部待证访问，
    /// 不多吞调用方自己的代码。先取所有路径共有的出口（续接只有一份），再逐个推后各路径的出口
    /// （例如出口处活跃的局部写不出，推后到它最后一次使用之后）。
    /// </summary>
    private static IEnumerable<Exit[]> Choices(List<Exit>[] found)
    {
        var exits = found.Select(list => list.OrderByDescending(e => e.Covered).ThenBy(e => e.Trace).ToList()).ToArray();
        var seen = new HashSet<string>();
        var common = exits[0].Select(e => (e.Point.Block, e.Point.Statement))
            .Where(p => exits.All(list => list.Any(e => (e.Point.Block, e.Point.Statement) == p))).Take(2);
        foreach (var point in common)
        {
            var chosen = exits.Select(list => list.First(e => (e.Point.Block, e.Point.Statement) == point)).ToArray();
            if (seen.Add(string.Join(",", chosen.Select(e => e.Trace)))) yield return chosen;
        }
        for (var shift = 0; shift < exits.Max(e => e.Count); shift++)
        {
            var chosen = exits.Select(e => e[Math.Min(shift, e.Count - 1)]).ToArray();
            if (seen.Add(string.Join(",", chosen.Select(e => e.Trace)))) yield return chosen;
        }
    }

    /// <summary>
    /// 续接的方案：出口分成组，每组一个目标。只有一组时调用后直接接上目标；两组时调用后按条件分派，条件在每条路径上已定
    /// （真的一组走第一个目标），且能写成调用后的表达式。
    /// </summary>
    private sealed record Plan(IReadOnlyList<(ulong Block, int Index)> Targets, IReadOnlyList<Exit[]> Groups, Func<Exit, Term>? Condition, string Form)
    {
        /// <summary>按调用返回值的条件表达式；参数是代表调用结果的项，取值后得到分支条件。</summary>
        public Func<Term, Term>? Branch { get; init; }
    }

    private const int DispatchLiterals = 4;

    /// <summary>
    /// 方案依次为：所有路径的出口相同（exit）；按返回值分派到两个出口（branch）；按路径条件分派（dispatch：Φ 中把出口分成两组的文字，
    /// 两组可以去同一个目标、带不同的复制，对应调用后调用方自己的分支）；保留其中一个出口的续接（duplicated，复核确认它在各路径上成立）。
    /// </summary>
    private IEnumerable<Plan> Plans(Attempt attempt, Exit[] chosen)
    {
        (ulong, int) PointOf(Exit e) => (e.Point.Block, e.Point.Statement);
        var points = chosen.Select(PointOf).Distinct().ToArray();
        if (points.Length == 1) yield return new Plan(points, [chosen], null, "exit");
        var terms = attempt.Terms;
        var solver = attempt.Solver;
        // 条件把出口分成两组；两个出口时分组须与出口一致。
        Plan? Split(Func<Exit, Term> condition, string form, Func<Term, Term>? branch = null)
        {
            var decided = chosen.Select(e => solver.Decide(e.Path.Path.Phi, condition(e))).ToArray();
            if (decided.Any(d => d is null) || decided.All(d => d == true) || decided.All(d => d == false)) return null;
            var yes = chosen.Where((_, i) => decided[i] == true).ToArray();
            var no = chosen.Where((_, i) => decided[i] == false).ToArray();
            var targets = new[] { yes.Select(PointOf).Distinct().ToArray(), no.Select(PointOf).Distinct().ToArray() };
            if (targets.Any(t => t.Length != 1)) return null;
            if (points.Length == 2 && targets[0][0] == targets[1][0]) return null;
            return new Plan([targets[0][0], targets[1][0]], [yes, no], condition, form) { Branch = branch };
        }
        if (points.Length == 2 && chosen.All(e => e.Returned is { Width: > 0 }))
        {
            if (Split(e => terms.ToBit(e.Returned!), "branch", r => terms.ToBit(r)) is { } truth) yield return truth;
            if (Split(e => terms.Compare(Cond.Eq, e.Returned!, terms.Constant(0, e.Returned!.Width)), "branch",
                r => terms.Compare(Cond.Eq, r, terms.Constant(0, r.Width))) is { } zero) yield return zero;
        }
        if (points.Length <= 2)
        {
            var literals = chosen.SelectMany(e => e.Path.Path.Phi).Select(solver.Apply)
                .Select(l => l.IsOp(OpCode.Not) ? l.Args[0] : l).Where(l => !l.IsConstant && !l.HasFormal)
                .Distinct(ReferenceEqualityComparer.Instance).Cast<Term>();
            var tried = 0;
            foreach (var literal in literals)
            {
                if (Split(_ => literal, "dispatch") is not { } plan) continue;
                yield return plan;
                if (++tried == DispatchLiterals) break;
            }
        }
        if (points.Length == 1) yield break;
        foreach (var point in points.OrderByDescending(p => chosen.Count(e => PointOf(e) == p)))
            yield return new Plan([point], [chosen], null, "duplicated");
    }

    /// <summary>调用前写回实参：形参的绑定写成入口状态下可求值的表达式。</summary>
    private Moment Before(Attempt attempt)
    {
        var locals = new Dictionary<Term, ManagedValue>(ReferenceEqualityComparer.Instance);
        foreach (var (variable, term) in attempt.Entry.Evaluated)
            if (attempt.Caller.LocalOf(variable) is { } local && !attempt.Caller.Cells.Contains(variable)) Hold(attempt, locals, term, local);
        return new Moment { Heap = attempt.Entry.Heap, Locals = locals, Cells = attempt.Entry.Heap };
    }

    /// <summary>
    /// 结构体局部（存储单元）在入口的各叶子内容也由局部写出：叶子是局部的字段，全部叶子合起来是局部本身（全是常量的值照常写成常量）。
    /// 调用后只在区域内没有改写这个单元时成立。大结构体的叶子很多而用到的很少，因此先按内容查，查到再核对此刻的内容。
    /// </summary>
    private ManagedValue? HeldByCell(Attempt attempt, Moment moment, Term term)
    {
        if (moment.Cells is not { } now) return null;
        attempt.Contents ??= CellContents(attempt);
        if (!attempt.Contents.TryGetValue(term, out var holders)) return null;
        bool Unchanged(CellHolder holder, int leaf) => ReferenceEquals(now, attempt.Entry.Heap)
            || ReferenceEquals(attempt.Interpreter.ReadScalar(now, attempt.Terms.CellRoot(0, holder.Local.Variable, holder.Leaves[leaf].Path), holder.Leaves[leaf], false), holder.Contents[leaf]);
        foreach (var holder in holders)
        {
            if (holder.Index >= 0)
            {
                if (Unchanged(holder, holder.Index) && holder.Fields.Get(holder.Index, holder.Leaves[holder.Index]) is { } field) return field;
            }
            else if (Enumerable.Range(0, holder.Leaves.Length).All(i => Unchanged(holder, i))) return holder.Local;
        }
        return null;
    }

    private Dictionary<Term, List<CellHolder>> CellContents(Attempt attempt)
    {
        var found = new Dictionary<Term, List<CellHolder>>(ReferenceEqualityComparer.Instance);
        void Add(Term content, CellHolder holder)
        {
            if (!found.TryGetValue(content, out var holders)) found[content] = holders = [];
            holders.Add(holder);
        }
        foreach (var variable in attempt.Caller.Cells)
        {
            if (attempt.Caller.LocalOf(variable) is not { } local || local.Type is not DefinitionRef structure || !attempt.Interpreter.IsStruct(structure)) continue;
            var leaves = attempt.Interpreter.Leaves(structure);
            var contents = new Term?[leaves.Length];
            var fields = LeafFields(local, structure, leaves.Length);
            for (var i = 0; i < leaves.Length; i++)
            {
                contents[i] = attempt.Interpreter.ReadScalar(attempt.Entry.Heap, attempt.Terms.CellRoot(0, variable, leaves[i].Path), leaves[i], false);
                if (contents[i] is { IsConstant: false } content && leaves[i].Path.Count > 0) Add(content, new(local, leaves, contents, fields, i));
            }
            if (leaves.Length > 0 && leaves[0].Path.Count > 0 && contents.All(c => c is not null) && contents.Any(c => !c!.IsConstant))
                Add(attempt.Terms.Tuple(structure, contents!), new(local, leaves, contents, fields, -1));
        }
        return found;
    }

    /// <summary>局部持有的值：标量就是局部；结构体局部的各叶子是局部的字段（不重读局部的来源，重读会带来原代码没有的隐式抛出）。</summary>
    private void Hold(Attempt attempt, Dictionary<Term, ManagedValue> locals, Term term, LocalValue local)
    {
        // 类型测试的结果优先由保留为对象引用的局部给出。
        if (term.IsOp(OpCode.IsInst) && local.Type is not GenericParameterRef && locals.TryGetValue(term, out var held) && held.Type is GenericParameterRef) locals[term] = local;
        else locals.TryAdd(term, local);
        if (term.Kind != TermKind.Tuple || term.Key is not DefinitionRef structure) return;
        var leaves = attempt.Interpreter.Leaves(structure);
        var fields = LeafFields(local, structure, leaves.Length);
        for (var i = 0; i < leaves.Length && i < term.Args.Length; i++)
            if (!term.Args[i].IsConstant && leaves[i].Path.Count > 0 && !locals.ContainsKey(term.Args[i]) && fields.Get(i, leaves[i]) is { } field) locals.Add(term.Args[i], field);
    }

    /// <summary>
    /// 结构体局部的各叶子写成的字段访问。它只取决于局部、结构体类型和调用方的访问权限，与证明的状态无关：
    /// 大结构体有上百个叶子，同一个调用方要尝试上千次，因此按需求出后一直复用。
    /// </summary>
    private LeafAccess LeafFields(LocalValue local, DefinitionRef structure, int count) =>
        leafFields.TryGetValue((local, structure), out var known) ? known : leafFields[(local, structure)] = new(this, local, count);

    private readonly Dictionary<(LocalValue, DefinitionRef), LeafAccess> leafFields = [];

    private sealed class LeafAccess(RegionProver prover, LocalValue local, int count)
    {
        private readonly ManagedValue?[] values = new ManagedValue?[count];
        private readonly bool[] resolved = new bool[count];

        public ManagedValue? Get(int index, Leaf leaf)
        {
            if (!resolved[index]) (resolved[index], values[index]) = (true, prover.Chain(local, leaf.Path.Fields));
            return values[index];
        }
    }

    /// <summary>
    /// 只由元数据槽见证的候选：声明里含类型形参的位置上，值的类型要能不经转换放进去。模板的行为可能只体现出类型实参的宽度，
    /// 几个实例都能通过复核（读一个 bool 与读一个 byte），两侧的类型才说明是哪一个。
    /// </summary>
    private bool Fits(Attempt attempt, TypeRef declared, TypeRef from, TypeRef to) => !attempt.Candidate.Exact || !declared.ContainsGenericParameter()
        || TypeRefs.SameInstantiation(from, to) || ManagedTypes.IsReferenceType(from) && ManagedTypes.IsReferenceType(to) && types.IsAssignable(from, to);

    /// <summary>
    /// 接收者是同一个泛型类型的另一个实例。引用类型实参共享代码，共同执行按共享代码比较，分不出两个实例；接收者的静态类型说明了是哪一个，
    /// 在它上面调用另一个实例的方法在 IL 上不合法。
    /// </summary>
    private static bool OtherInstance(TypeRef held, TypeRef declaring) => held is DefinitionRef x && declaring is DefinitionRef y
        && ReferenceEquals(x.Definition, y.Definition) && !x.Equals(y);

    /// <summary>
    /// 模板不读的叶子解不出来，单看它不知道原来是什么。包着它的结构体里，解出的叶子都读自同一处的对应字段时，传进去的就是那里的整个结构体，
    /// 没解出的也从那里取。看最里面一层有解出叶子的结构体；各叶子不在同一处时原样返回。
    /// </summary>
    private static Term Unread(Attempt attempt, Term content)
    {
        if (content is not { Kind: TermKind.Tuple, HasFormal: true, Key: DefinitionRef structure } || attempt.Interpreter.Leaves(structure) is var leaves && leaves.Length != content.Args.Length) return content;
        var terms = attempt.Terms;
        var parts = content.Args.ToArray();
        for (var i = 0; i < parts.Length; i++)
        {
            if (!content.Args[i].HasFormal) continue;
            if (terms.IsView(structure, i) || !content.Args[i].IsAtom(AtomKind.Formal)) return content;
            var fields = leaves[i].Path.Fields;
            for (var depth = fields.Length - 1; depth >= 0 && ReferenceEquals(parts[i], content.Args[i]); depth--)
            {
                var solved = Enumerable.Range(0, parts.Length).Where(k => !content.Args[k].HasFormal && leaves[k].Path.Count > depth && leaves[k].Path.Fields.Take(depth).SequenceEqual(fields.Take(depth))).ToArray();
                if (solved.Length == 0) continue;
                var places = solved.Select(k => Place(content.Args[k], leaves[k].Path.Fields.Skip(depth).ToArray())).Distinct().ToArray();
                if (places is not [{ } place]) return content;
                parts[i] = terms.Read(place.Version, terms.Append(place.Location, terms.Path(fields.Skip(depth).ToArray())), leaves[i].Width, leaves[i].Bit);
            }
            if (ReferenceEquals(parts[i], content.Args[i])) return content;
        }
        return terms.Tuple(structure, parts);

        // 读的是哪个结构体的 inner 字段：结构体的位置与读取的时刻。
        (Term Location, int Version)? Place(Term leaf, FieldRef[] inner)
        {
            if (leaf is not { Kind: TermKind.Read, Location: var location } || location.Root is RootKind.Length or RootKind.StringLength or RootKind.Bound
                || TermTable.PathOf(location) is var path && !(path.Count >= inner.Length && path.Fields.Skip(path.Count - inner.Length).SequenceEqual(inner))) return null;
            return terms.Truncate(location, path.Count - inner.Length) is { } whole ? (whole, leaf.Aux) : null;
        }
    }

    private ManagedBody? Synthesize(Attempt attempt, Exit[] chosen, Plan plan, IReadOnlyList<(LocalValue Local, Term Content)> handed, out string form, out string? failure)
    {
        form = plan.Form;
        failure = null;
        var caller = attempt.Caller;
        var candidate = attempt.Candidate;
        var method = candidate.Method;
        var definition = method.Method;
        var start = caller.Blocks[attempt.Block];
        var at = start.Statements[attempt.Index].Address;
        var before = Before(attempt) with { Prelude = [], At = at };
        // 实参。
        var arguments = new ManagedValue[definition.Parameters.Count];
        for (var i = 0; i < definition.Parameters.Count; i++)
        {
            var type = method.Concrete(definition.Parameters[i].Type);
            if (attempt.Outputs.TryGetValue(i, out var output)) { arguments[i] = new AddressValue(output); continue; }
            if (attempt.Inputs.TryGetValue(i, out var input))
            {
                if (Filled(i, input) is not { } filled) { failure = $"实参 {i} 的内容不能写回调用之前（{attempt.Solver.Apply(attempt.Contents0[i])}）"; return null; }
                arguments[i] = filled;
                continue;
            }
            var formal = attempt.Formals[i + 1];
            var bound = attempt.Solver.Apply(formal);
            if (!bound.HasFormal)
            {
                if (Reify(attempt, before, bound, type) is not { } value) { failure = $"实参 {i} 不能写回调用之前（{bound}）"; return null; }
                if (!Fits(attempt, definition.Parameters[i].Type, value.Type, type)) { failure = $"实参 {i} 的类型 {value.Type} 与形参的 {type} 不符"; return null; }
                arguments[i] = value;
            }
            else if (!Mentioned(candidate.Template.Body, i) && type is not ByRefRef)
                arguments[i] = attempt.Interpreter.IsStruct(type) ? new ComposedValue(type, []) : new ConstantValue(0, type, types.ValueWidth(type));
            // 构造函数只在某个选项下才用到的对象（附加到父任务时的父任务）：选项已定、用不到它，传的是 null。传别的行为也一样，由复核确认。
            else if (candidate.Kind is ReplacementKind.Construct or ReplacementKind.BaseConstructor && ManagedTypes.IsReferenceType(type))
                arguments[i] = new ConstantValue(0, type, 64);
            else
            {
                if (type.Equals(types.Boolean)) attempt.Open = i;
                failure = $"实参 {i} 没有确定";
                return null;
            }
        }
        // 新局部在调用之前写好内容，再传它的地址。每片叶子都要解出。
        ManagedValue? Filled(int index, LocalValue local)
        {
            var content = Unread(attempt, attempt.Solver.Apply(attempt.Contents0[index]));
            if (content.HasFormal || Reify(attempt, before, content, local.Type) is not { } value) return null;
            before.Prelude!.Add(new ManagedAssignment(at, local, value));
            return new AddressValue(local);
        }
        ManagedValue? receiver = null;
        if (attempt.Inputs.TryGetValue(-1, out var temporary))
        {
            if ((receiver = Filled(-1, temporary)) is null) { failure = $"接收者的内容不能写回调用之前（{attempt.Solver.Apply(attempt.Contents0[-1])}）"; return null; }
        }
        else if (attempt.Outputs.TryGetValue(-1, out var constructed)) receiver = new AddressValue(constructed);
        else if (!definition.IsStatic && candidate.Kind == ReplacementKind.Call)
        {
            var bound = attempt.Solver.Apply(attempt.Formals[0]);
            // 模板不读接收者时，行为上看不出它是谁；async 的 Start 由编译器固定写成对状态机自己的构建器字段调用，选定之后同样要通过复核。
            var self = !bound.HasFormal ? Reify(attempt, before, bound, null) ?? Copied(bound)
                : arguments is [var machine] ? Cpp2CS.Recovery.Control.AsyncForms.Starter(method, machine, types) : null;
            if (self is null) { failure = "接收者不能写回"; return null; }
            var instance = self.Type is ByRefRef { Element: var element } ? element : self.Type;
            if (!Fits(attempt, MethodRef.Open(definition).DeclaringType, instance, method.DeclaringType) || OtherInstance(instance, method.DeclaringType))
            { failure = $"接收者的类型 {instance} 与 {method.DeclaringType} 不符"; return null; }
            receiver = self;
        }
        // 接收者是取不到地址的结构体值（如枚举器的 Current，字段只能经 getter 读）：源码在这样的值上调用方法时，先复制到临时局部。
        // 方法写了自己的字段时写到的是副本，与原代码不同，由复核否定。
        ManagedValue? Copied(Term address)
        {
            if (!definition.Owner.IsValueType || address.Kind != TermKind.Address || Location(attempt, before, address.Location) is not { } value) return null;
            var copy = newLocal(value.Type);
            before.Prelude!.Add(new ManagedAssignment(at, copy, value));
            return new AddressValue(copy);
        }
        if (candidate.Kind == ReplacementKind.BaseConstructor) receiver = new ArgumentValue(-1, caller.Method.DeclaringType, 64);
        // 调用。
        var returnType = method.Concrete(definition.ReturnType);
        LocalValue? result = candidate.Kind == ReplacementKind.Call && !ManagedTypes.IsVoid(returnType) ? newLocal(returnType) : null;
        ManagedStatement call;
        switch (candidate.Kind)
        {
            case ReplacementKind.Construct:
                // 证出的构造函数不可访问，或只由别的方法新建时，它又在别的方法里：再找包着它的工厂方法。
                call = new ManagedAssignment(at, candidate.Constructed!, new NewObjectValue(method, arguments)
                {
                    Transparent = true, ProofBody = candidate.Template.Body,
                    Pending = evidence.CallFailure(method, method.DeclaringType, null) is { } denied ? new PendingAccess(at, $"内存 构造 {method.DeclaringType}：{denied}", false)
                        : Cpp2CS.Recovery.Control.IteratorForms.StartedElsewhere(method, caller.Method) ? new PendingAccess(at, $"内存 构造 {method.DeclaringType} 只由启动方法新建", false) : null,
                });
                break;
            case ReplacementKind.BaseConstructor:
                call = new ManagedCall(at, new ManagedInvocation(method, receiver, arguments, false), null) { Inlined = true, ProofBody = candidate.Template.Body };
                break;
            case ReplacementKind.Call when attempt.Outputs.TryGetValue(-1, out var constructed):
                call = new ManagedAssignment(at, constructed, new NewObjectValue(method, arguments) { Transparent = true, ProofBody = candidate.Template.Body });
                break;
            default:
                if (Legality.Dispatched(types, method, receiver) is not { } dispatched) { failure = $"{definition.Name} 可能被重写，调用不一定到这个方法体"; return null; }
                call = new ManagedCall(at, new ManagedInvocation(method, receiver, arguments, dispatched), result) { Inlined = true, ProofBody = candidate.Template.Body };
                break;
        }
        // 续接：每个目标的调用后赋值（活跃局部）、多出的写入与出口语句的改写。
        // 调用方多出的写入在每条路径上都发生在第一个事件之前、且能在入口写出时，放到调用之前：之后的事件可能读到它。
        var moved = new HashSet<Term>(ReferenceEqualityComparer.Instance);
        var early = new List<ManagedStatement>();
        // 与续接相同，覆盖结构体字段全部叶子的写入按整体写出（叶子可能不可访问）；整体写入的每个叶子都要在第一个事件之前。
        foreach (var (location, value) in Whole(attempt, OwnWrites(attempt, chosen[0]).ToList()))
        {
            var parts = Parts(attempt, location, value);
            // 模板自己也写的位置，调用方是在改写它的初值，只能留在调用之后。
            if (attempt.Candidate.Superseded && parts.Any(p => chosen.Any(e => Overwrites(attempt, e, p.Location)))) continue;
            if (!chosen.All(e => parts.All(p => Early(e, p.Location, p.Value))) || Location(attempt, before, location, Use.Write) is not { } place
                || Reify(attempt, before, value, place.Type) is not { } written) continue;
            moved.Add(location);
            foreach (var part in parts) moved.Add(part.Location);
            early.Add(new ManagedStore(at, place, written));
        }
        foreach (var (local, content) in handed)
            if (Reify(attempt, before, content, local.Type) is { } written) early.Add(new ManagedAssignment(at, local, written));
        if (early.Count > 0) form += "+early";
        // 异常边赋值（5.6）：处理块入口活跃的局部在区域内第一个事件（可能抛出）处已与入口不同时，在调用之前赋好。
        if (caller.HandlerOf(attempt.Block) is { } region)
        {
            var guarded = new List<ManagedCopy>();
            foreach (var variable in caller.HandlerLiveIn(region).OrderBy(v => v.ToString(), StringComparer.Ordinal))
            {
                if (caller.LocalOf(variable) is not { } local || caller.Cells.Contains(variable)) continue;
                // 没有事件的路径上调用不会因区域内的事件抛出，不约束这个值。
                var values = chosen.Select(e => AtFirstEvent(e.Path.Path.B.Trace, variable)).OfType<Term>().Distinct(ReferenceEqualityComparer.Instance).ToArray();
                if (values is not [Term value]) continue;
                if (chosen[0].Path.Path.B.Trace[0].Env.TryGetValue(variable, out var entry) && ReferenceEquals(entry, value)) continue;
                if (Reify(attempt, before, value, local.Type) is { } written) guarded.Add(new ManagedCopy(local, written));
            }
            if (guarded.Count > 0)
            {
                early.AddRange(Sequential(guarded, at));
                form += "+handler";
            }
        }
        var statements = new List<ManagedStatement>();
        var edges = new List<ManagedEdge>();
        IReadOnlyList<ManagedStatement>? tail = null;
        // 分派时接在出口后面的块，与它取代的出口块（同在一个异常处理上下文中）。
        var added = new Dictionary<ulong, (ulong Exit, ManagedBlock Block)>();
        List<ManagedCopy>? prior = null;
        for (var t = 0; t < plan.Targets.Count; t++)
        {
            var target = plan.Targets[t];
            var group = plan.Groups[t];
            if (target.Block == attempt.Block && target.Index < attempt.Index) { failure = "出口回到起点之前"; return null; }
            if (Continuation(attempt, group, target, result, moved, out var priors, out var copies, out var stores, out var rewritten, out var why) is false)
            {
                failure = why;
                return null;
            }
            // 调用前的赋值只有一份：各目标须相同。
            if (prior is null) prior = priors;
            else if (prior.Count != priors.Count || prior.Zip(priors).Any(p => !p.First.Target.Variable.Equals(p.Second.Target.Variable) || !Cpp2CS.Managed.ManagedStructure.Value(p.First.Value, p.Second.Value)))
            { failure = "调用前的赋值在各目标上不同"; return null; }
            if (copies.Count > 0) form += "+copies";
            if (stores.Count > 0) form += "+writes";
            // 出口与起点在同一块时接上块里余下的语句：跳到这个块会回到起点，重复执行区域。
            var needsTail = target.Index > 0 || target.Block == attempt.Block || rewritten is not null || stores.Count > 0;
            if (needsTail)
            {
                // 按路径条件分派时条件要在调用之后再算一遍，不为它拆块：之后还有不重复计算的方案。
                if (plan.Targets.Count > 1 && plan.Branch is null) { failure = "按条件分派的出口在块中间"; return null; }
                // 出口块余下的语句并入起点块，须在同一个异常处理上下文中：不把语句搬进或搬出 try。
                if (caller.HandlerOf(target.Block)?.HandlerEntry != caller.HandlerOf(attempt.Block)?.HandlerEntry)
                { failure = "出口块与起点块的异常处理上下文不同，余下的语句不能并入起点块"; return null; }
                // 出口在块中间（或在起点块、出口语句要改写）：调用后依次赋值，接上出口块余下的语句；分派的出口把它们放进新的块。
                var rest = caller.Blocks[target.Block].Statements.Skip(target.Index).ToList();
                if (rewritten is not null) rest[0] = rewritten;
                rest.InsertRange(0, [.. Sequential(copies, at), .. stores]);
                if (plan.Targets.Count == 1)
                {
                    tail = rest;
                    edges.Add(null!);
                    continue;
                }
                var address = caller.Blocks[target.Block].Statements[target.Index].Address;
                while (caller.Blocks.ContainsKey(address) || added.ContainsKey(address)) address++;
                added.Add(address, (target.Block, new ManagedBlock(address, rest)));
                edges.Add(new ManagedEdge(address, []));
            }
            else edges.Add(new ManagedEdge(target.Block, copies));
        }
        // 值的写法需要的语句（对象初始化器）按入口值写，放在提前的写入之前。
        if (before.Prelude!.Count > 0)
        {
            early.InsertRange(0, before.Prelude);
            form += "+initializer";
        }
        // 调用前赋值的局部（5.4 的调用前写法）不能是实参、提前的写入里按入口值用到的局部：赋值放在它们之前。
        if (prior is { Count: > 0 })
        {
            var uses = early.Append(call).SelectMany(Program.Uses).ToHashSet();
            if (prior.FirstOrDefault(c => uses.Contains(c.Target.Variable)) is { } clash)
            { failure = $"调用前赋值的 {clash.Target.Variable} 在调用或提前的写入中按入口值用到"; return null; }
            early.InsertRange(0, Sequential(prior, at));
            form += "+prior";
        }
        statements.InsertRange(0, start.Statements.Take(attempt.Index).Concat(early).Append(call));
        if (tail is not null) statements.AddRange(tail);
        else if (plan.Branch is { } branch)
        {
            // 按返回值分派：模板返回常量时各路径的条件在项上是常量，分支条件改写成新调用结果的表达式。
            if (result is null) { failure = "按返回值分派缺少调用结果局部"; return null; }
            var synthetic = attempt.Terms.Atom(AtomKind.Result, new object(), result.Width, types.Kind(returnType) == TypeKind.Bool);
            var term = branch(synthetic);
            var held = new Dictionary<Term, ManagedValue>(ReferenceEqualityComparer.Instance) { [synthetic] = result };
            if (term.IsConstant || Reify(attempt, After(attempt, chosen[0], result) with { Locals = held, Cells = null }, term, types.Boolean) is not { } written)
            { failure = $"分派条件不能写成调用后的值（{term}）"; return null; }
            statements.Add(new ManagedBranch(at, written, edges[0], edges[1]));
        }
        else if (plan.Condition is { } condition)
        {
            // 条件在各路径上写成同一个调用后的表达式（在条件取常量的路径上它就是那个常量，不写）。分派在出口边的复制之前，
            // 此时局部仍是区域入口的值（调用前赋过的除外）。
            var assigned = early.SelectMany(Program.Definitions).ToHashSet();
            var held = new Dictionary<Term, ManagedValue>(ReferenceEqualityComparer.Instance);
            foreach (var (variable, term) in attempt.Entry.Evaluated)
                if (caller.LocalOf(variable) is { } local && !caller.Cells.Contains(variable) && !assigned.Contains(variable)) Hold(attempt, held, term, local);
            ManagedValue? written = null;
            foreach (var exit in chosen)
            {
                var term = attempt.Solver.Apply(condition(exit));
                if (term.IsConstant) continue;
                if (Reify(attempt, After(attempt, exit, result) with { Locals = held, Cells = attempt.Entry.Heap }, term, types.Boolean) is not { } value) { failure = $"分派条件不能写成调用后的值（{term}）"; return null; }
                if (written is null) written = value;
                else if (!Cpp2CS.Managed.ManagedStructure.Value(written, value)) { failure = "分派条件在各路径上的写法不同"; return null; }
            }
            if (written is null) { failure = "分派条件在各路径上都是常量"; return null; }
            statements.Add(new ManagedBranch(at, written, edges[0], edges[1]));
        }
        else statements.Add(new ManagedJump(at, edges[0]));
        // 见证的候选返回类型形参的值，而这个值没有相容的承接处：原代码可能把它读到了别处，看不出是哪个实例。
        if (candidate.Exact && result is { } unused && definition.ReturnType.ContainsGenericParameter() && !statements.SelectMany(Program.Uses).Contains(unused.Variable))
        { failure = $"返回值没有用到，看不出是不是 {method}"; return null; }
        var blocks = caller.Body.Blocks.SelectMany(b => b.Address == attempt.Block ? added.Values.Select(a => a.Block).Prepend(new ManagedBlock(b.Address, statements)) : [b]).ToList();
        IReadOnlyList<ulong> With(IReadOnlyList<ulong> region) => added.Count == 0 ? region : [.. region, .. added.Where(a => region.Contains(a.Value.Exit)).Select(a => a.Key)];
        return Prune(caller.Body with { Blocks = blocks, Regions = caller.Body.Regions.Select(r => r with { Try = With(r.Try), Handler = With(r.Handler) }).ToArray() });
    }

    /// <summary>轨迹中第一个事件语句处局部的值；没有事件时为 null。</summary>
    private static Term? AtFirstEvent(IReadOnlyList<TracePoint> trace, Variable variable)
    {
        for (var i = 0; i + 1 < trace.Count; i++)
            if (trace[i + 1].Events > trace[i].Events) return trace[i].Env.GetValueOrDefault(variable);
        return null;
    }

    private static bool Mentioned(ManagedBody body, int index) => body.Blocks.SelectMany(b => b.Statements)
        .SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk)
        .Any(v => v is ArgumentValue argument && argument.Index == index);

    /// <summary>调用后的时刻：模板在这条路径上的最终堆、返回值与未在区域内改写的局部。</summary>
    private Moment After(Attempt attempt, Exit exit, LocalValue? result)
    {
        // 一个出口要为每个活跃的局部和每处写入各用一次；绑定没有变化时是同一个时刻。
        var key = (exit, result, attempt.Solver.Version);
        if (!attempt.Moments.TryGetValue(key, out var known)) attempt.Moments[key] = known = AfterExit(attempt, exit, result);
        return known;
    }

    private Moment AfterExit(Attempt attempt, Exit exit, LocalValue? result)
    {
        var locals = new Dictionary<Term, ManagedValue>(ReferenceEqualityComparer.Instance);
        foreach (var (variable, term) in attempt.Entry.Evaluated)
            if (attempt.Caller.LocalOf(variable) is { } local && !attempt.Caller.Cells.Contains(variable)
                && (!exit.Point.Env.TryGetValue(variable, out var now) || ReferenceEquals(now, term)))
                Hold(attempt, locals, term, local);
        if (attempt.Candidate is { Kind: ReplacementKind.Construct, Constructed: { } constructed } && exit.Point.Env.TryGetValue(constructed.Variable, out var created))
            locals[created] = constructed;
        foreach (var output in attempt.Supplied)
            if (attempt.Interpreter.ReadValue(Applied(attempt.Solver, exit.Path.Path.A), attempt.OutputCell(output), output.Type, false) is { IsConstant: false } content)
                Hold(attempt, locals, Joint.MapCells(attempt.Terms, exit.Path.Path.CellMap, attempt.Solver.Apply(content)), output);
        return new Moment
        {
            Heap = Applied(attempt.Solver, exit.Path.Path.A),
            Result = exit.Returned is { } r ? attempt.Solver.Apply(Joint.MapCells(attempt.Terms, exit.Path.Path.CellMap, r)) : null,
            ResultLocal = result, Locals = locals, Cells = Snapshot(exit.Point),
            CallerExtraWrites = ImmutableList.CreateRange(OwnWrites(attempt, exit)),
        };
    }

    /// <summary>代入绑定后的模板状态：写入表中的形参换成调用方的值。代入之后落在同一位置的，后写的有效。</summary>
    internal static SideState Applied(Solver solver, SideState side) => new()
    {
        Frames = [], Version = side.Version, Exposed = side.Exposed, Settled = side.Settled, Fresh = side.Fresh, Initialized = side.Initialized, ActiveCctors = side.ActiveCctors,
        Writes = [.. side.Writes.Select(w => (Location: solver.Apply(w.Location), Value: solver.Apply(w.Value))).Reverse().DistinctBy(w => w.Location, ReferenceEqualityComparer.Instance).Reverse()],
    };

    private static bool Overwrites(Attempt attempt, Exit exit, Term location) => exit.Path.Path.A.Writes
        .Any(w => ReferenceEquals(Joint.MapCells(attempt.Terms, exit.Path.Path.CellMap, attempt.Solver.Fold(exit.Path.Path.Phi, w.Location)), location));

    /// <summary>
    /// 一个出口的续接：出口处活跃、在区域内被改写的局部写成调用后的表达式（各路径必须一致）；调用方在区域内多出的写入移到调用之后；
    /// 出口语句含待证访问时以调用后的值改写。
    /// </summary>
    private bool Continuation(Attempt attempt, Exit[] group, (ulong Block, int Index) target, LocalValue? result, IReadOnlySet<Term> moved,
        out List<ManagedCopy> priors, out List<ManagedCopy> copies, out List<ManagedStatement> stores, out ManagedStatement? rewritten, out string? failure)
    {
        priors = [];
        copies = [];
        stores = [];
        rewritten = null;
        failure = null;
        var caller = attempt.Caller;
        var interpreter = attempt.Interpreter;
        var statement = caller.Blocks[target.Block].Statements[target.Index];
        var at = statement.Address;
        // 续接由停在目标处的出口写出；保留一个出口的续接（duplicated）时，其他路径在复核中确认。
        var present = group.Where(e => (e.Point.Block, e.Point.Statement) == target).ToArray();
        if (present.Length == 0) { failure = "没有路径停在续接的目标处"; return false; }
        // 每个出口处活跃的局部在调用后的写法；写不出的（区域内算出、调用后取不到的值）先记下。
        var expressions = new Dictionary<Variable, ManagedValue?>();
        var prior = new Dictionary<Variable, ManagedValue>();
        var blocked = new Dictionary<Variable, string>();
        foreach (var variable in caller.LiveBefore(target.Block, target.Index).OrderBy(v => v.ToString(), StringComparer.Ordinal))
        {
            if (caller.LocalOf(variable) is not { } local) continue;
            if (Expression(attempt, present, local, result, out var reason) is var (changed, value, early) && reason is null)
            {
                if (early) prior[variable] = value!;
                else expressions[variable] = changed ? value : null;
            }
            else blocked[variable] = reason!;
        }
        // 出口语句里用到写不出的局部或待证访问：这些子值换成调用后的表达式（如返回值），局部就不再需要。
        if (blocked.Count > 0 || HasPending(statement))
        {
            ManagedStatement? first = null;
            foreach (var exit in present)
            {
                if (RewriteExit(attempt, exit, statement, blocked.Keys.ToHashSet(), result, out var why) is not { } mapped) { failure = why; return false; }
                if (first is null) first = mapped;
                else if (!Cpp2CS.Managed.ManagedStructure.Same(first, mapped)) { failure = "出口语句在各路径上的改写不同"; return false; }
            }
            rewritten = first;
            var live = caller.LiveThrough(target.Block, target.Index);
            foreach (var defined in Program.Definitions(statement)) live.Remove(defined);
            live.UnionWith(Program.Uses(rewritten!));
            if (blocked.FirstOrDefault(b => live.Contains(b.Key)) is { Value: { } reason }) { failure = reason; return false; }
            foreach (var variable in expressions.Keys.Where(v => !live.Contains(v)).ToArray()) expressions.Remove(variable);
            foreach (var variable in prior.Keys.Where(v => !live.Contains(v)).ToArray()) prior.Remove(variable);
            if (ReferenceEquals(rewritten, statement) || Cpp2CS.Managed.ManagedStructure.Same(rewritten!, statement)) rewritten = null;
        }
        foreach (var (variable, expression) in expressions)
            if (expression is not null && !(expression is LocalValue same && same.Variable.Equals(variable)))
                copies.Add(new ManagedCopy(caller.LocalOf(variable)!, expression));
        foreach (var (variable, expression) in prior)
            if (!(expression is LocalValue same && same.Variable.Equals(variable)))
                priors.Add(new ManagedCopy(caller.LocalOf(variable)!, expression));
        // 调用方多出的公共写入（已放到调用之前的除外）移到调用之后：取停在目标处的出口的区域。出口更远的路径在区域里多做的写入
        // 由续接再做一次，不在调用后重复写出。
        foreach (var exit in present)
        {
            var moment = After(attempt, exit, result);
            foreach (var (location, value) in Whole(attempt, OwnWrites(attempt, exit).ToList()))
            {
                if (moved.Contains(location)) continue;
                // 出口处活跃的局部已经整个赋值（或没有变），地址在别处的也一样，不重复写。
                if (location.Root == RootKind.Cell && location.Aux == 0 && TermTable.CellVariable(location) is var held && (expressions.ContainsKey(held) || prior.ContainsKey(held))) continue;
                if (location.Root == RootKind.Cell && location.Aux == 0
                    && exit.Path.Path.CellMapInverse.ContainsKey(attempt.Interpreter.CellOf(location))
                    && !caller.LiveBefore(target.Block, target.Index).Contains(TermTable.CellVariable(location)))
                    continue;
                if (Location(attempt, moment, location, Use.Write) is not { } place)
                { failure = $"调用方在区域内对 {location} 的写入不能移到调用之后（位置写不出）"; return false; }
                if (Reify(attempt, moment, value, place.Type) is not { } written)
                { failure = $"调用方在区域内对 {location} 的写入不能移到调用之后（值 {value} 写不出）"; return false; }
                var store = new ManagedStore(at, place, written);
                if (exit != present[0] && !stores.Any(s => Cpp2CS.Managed.ManagedStructure.Same(s, store))) { failure = "调用方多出的写入在各路径上不同"; return false; }
                if (exit == present[0]) stores.Add(store);
            }
        }
        return true;
    }

    /// <summary>
    /// 局部在各出口处的值写成调用后的表达式；在区域内没有改变时 Changed 为假。各路径须是同一个写法；
    /// 写法不同时取唯一依赖返回值或 out 结果的那个（返回常量的路径上它就等于那个常量，例如 res != 0 在返回 1 的路径上为真），由复核确认。
    /// </summary>
    private (bool Changed, ManagedValue? Value, bool Prior) Expression(Attempt attempt, Exit[] group, LocalValue local, LocalValue? result, out string? failure)
    {
        failure = null;
        var caller = attempt.Caller;
        var variable = local.Variable;
        var entryValue = attempt.Entry.Value(local);
        var written = new List<ManagedValue>();
        var changed = false;
        // 地址早就在别处、哪条路径上区域都没有写过它：内容就在原处，由各次调用留下，不用写回。
        if (caller.Cells.Contains(variable) && attempt.Terms.CellRoot(0, variable, FieldPath.Empty) is var place
            && group.All(e => e.Point.Exposed.Contains(place) && !e.Point.Writes.Any(w => w.Location.Root == RootKind.Cell && ReferenceEquals(attempt.Interpreter.CellOf(w.Location), place)))) return (false, null, false);
        foreach (var exit in group)
        {
            Term now;
            var cellRoot = caller.Cells.Contains(variable) ? attempt.Terms.CellRoot(0, variable, FieldPath.Empty) : null;
            if (cellRoot is not null)
            {
                if (attempt.Interpreter.ReadValue(Snapshot(exit.Point), cellRoot, local.Type, false) is not { } content)
                { failure = $"局部 {variable} 的内容不可判定"; return default; }
                now = content;
            }
            else now = exit.Point.Env.TryGetValue(variable, out var assigned) ? assigned : entryValue;
            if (ReferenceEquals(now, entryValue) && !changed) continue;
            // 模板自己写出的单元内容不用再写。
            if (cellRoot is not null && !exit.Path.Path.CellMapInverse.ContainsKey(cellRoot)
                && attempt.Interpreter.ReadValue(After(attempt, exit, result).Heap, cellRoot, local.Type, false) is { } produced
                && ReferenceEquals(attempt.Solver.Fold(exit.Path.Path.Phi, produced), attempt.Solver.Fold(exit.Path.Path.Phi, now)))
                continue;
            changed = true;
            if (Reify(attempt, After(attempt, exit, result), now, local.Type) is not { } value)
            {
                // 调用后写不出（例如读取的位置之后经过屏障）时取调用前的写法：各路径上是同一个入口可求值的项，在调用之前赋值。
                if (Prior(attempt, group, local) is { } prior) return (true, prior, true);
                failure = $"出口处活跃的 {variable} 不能写成调用后的值（{now}）";
                return default;
            }
            if (!written.Any(w => Cpp2CS.Managed.ManagedStructure.Value(w, value))) written.Add(value);
        }
        if (written.Count <= 1) return (changed, written.FirstOrDefault(), false);
        var results = attempt.Supplied.Concat(result is null ? [] : [result]).Select(l => l.Variable).ToHashSet();
        var general = written.Where(w => ManagedValues.Walk(w).OfType<LocalValue>().Any(l => results.Contains(l.Variable))).ToArray();
        if (general.Length != 1) { failure = $"出口处活跃的 {variable} 在各路径上不同"; return default; }
        return (changed, general[0], false);
    }

    /// <summary>局部在各出口处是同一个项、且能在入口写出时，它在调用前的写法（5.4）。取址的局部不提前：模板可能经地址观察它。</summary>
    private ManagedValue? Prior(Attempt attempt, Exit[] group, LocalValue local)
    {
        if (attempt.Caller.Cells.Contains(local.Variable)) return null;
        var entryValue = attempt.Entry.Value(local);
        var values = group.Select(e => e.Point.Env.TryGetValue(local.Variable, out var now) ? now : entryValue).Distinct(ReferenceEqualityComparer.Instance).ToArray();
        return values is [Term only] ? Reify(attempt, Before(attempt), only, local.Type) : null;
    }

    /// <summary>
    /// 出口语句的改写：读到写不出的局部或待证访问的子值，按这条路径上求得的项写成调用后的表达式（取最大的子值）。
    /// 改写后仍读到它们时失败。
    /// </summary>
    private ManagedStatement? RewriteExit(Attempt attempt, Exit exit, ManagedStatement statement, IReadOnlySet<Variable> blocked, LocalValue? result, out string? failure)
    {
        var moment = After(attempt, exit, result);
        string? why = null;
        bool Blocked(ManagedValue value) => ManagedValues.Walk(value).Any(v => v is LocalValue local && blocked.Contains(local.Variable));
        bool Needs(ManagedValue value) => Blocked(value) || ManagedValues.Walk(value).Any(v => v is FieldValue { Pending: not null } or StaticFieldValue { Pending: not null } or ComposedValue { Pending: not null } or NewObjectValue { Pending: not null, Transparent: true });
        // 写不出的局部必须消去；待证访问能写成调用后的值就写（用处替换），写不出时原样留给之后的证明。
        ManagedValue Rewrite(ManagedValue value)
        {
            if (why is not null || !Needs(value)) return value;
            if (exit.Point.Nodes.TryGetValue(value, out var term) && Reify(attempt, moment, attempt.Solver.Apply(term), value.Type) is { } replaced && !Blocked(replaced))
                return replaced;
            if (value is LocalValue) { why = $"出口语句中的 {value} 不能写成调用后的值"; return value; }
            return ManagedValues.Map(value, Rewrite);
        }
        ManagedValue Target(ManagedValue target) => !Blocked(target) || target is LocalValue ? target : ManagedValues.Map(target, Rewrite);
        var mapped = ManagedValues.Map(statement, Rewrite, Target);
        failure = why;
        return why is null ? mapped : null;
    }

    /// <summary>调用方在区域内多出的公共写入：出口处调用方写过、而模板（代入绑定后）在这条路径上没有同样写入（Φ 下相同）的位置。</summary>
    private IEnumerable<(Term Location, Term Value)> OwnWrites(Attempt attempt, Exit exit)
    {
        var interpreter = attempt.Interpreter;
        var template = Applied(attempt.Solver, exit.Path.Path.A);
        var snapshot = Snapshot(exit.Point);
        var phi = exit.Path.Path.Phi;
        // 正在构造的对象还没有交给别处，但区域之后就靠它：构造函数之外写的字段照样要写出来。
        var created = attempt.Candidate is { Kind: ReplacementKind.Construct, Constructed: { } constructed } ? exit.Point.Env.GetValueOrDefault(constructed.Variable) : null;
        foreach (var (location, value) in exit.Point.Writes)
        {
            if (TermTable.Immutable(location) || interpreter.Private(snapshot, location) && !(created is not null && location.Root == RootKind.Field && ReferenceEquals(location.Args[0], created))) continue;
            var templateLocation = Joint.MapCells(attempt.Terms, exit.Path.Path.CellMapInverse, attempt.Solver.Fold(phi, location));
            var templateValue = Joint.MapCells(attempt.Terms, exit.Path.Path.CellMapInverse, value);
            var leaf = new Leaf(FieldPath.Empty, value.Hint ?? types.Int32, value.Width, value.Bit);
            if (interpreter.ReadScalar(template, templateLocation, leaf, false) is { } written
                && ReferenceEquals(attempt.Solver.Fold(phi, written), attempt.Solver.Fold(phi, templateValue))) continue;
            yield return (location, value);
        }
    }

    /// <summary>
    /// 结构体的整体写入在执行中拆成各叶子的写入；写回时，覆盖某个结构体字段全部叶子的写入合成对这个字段的一次整体写入（取最外层的结构体字段），
    /// 写在其中第一个叶子的位置。
    /// </summary>
    private List<(Term Location, Term Value)> Whole(Attempt attempt, List<(Term Location, Term Value)> writes)
    {
        var terms = attempt.Terms;
        var interpreter = attempt.Interpreter;
        var values = new Dictionary<Term, Term>(ReferenceEqualityComparer.Instance);
        foreach (var (location, value) in writes) values.TryAdd(location, value);
        var consumed = new HashSet<Term>(ReferenceEqualityComparer.Instance);
        var result = new List<(Term, Term)>();
        foreach (var (location, value) in writes)
        {
            if (consumed.Contains(location)) continue;
            var path = TermTable.PathOf(location);
            (Term, Term)? grouped = null;
            for (var keep = 1; keep < path.Count && grouped is null; keep++)
            {
                if (FieldType(path.Fields[keep - 1]) is not DefinitionRef structure || !interpreter.IsStruct(structure)) continue;
                if (terms.Truncate(location, keep) is not { } root) continue;
                var leaves = interpreter.Leaves(structure);
                var parts = new Term[leaves.Length];
                var all = true;
                for (var i = 0; i < leaves.Length && all; i++)
                    all = leaves[i].Path.Count > 0 && values.TryGetValue(terms.Append(root, leaves[i].Path), out parts[i]!);
                if (!all) continue;
                foreach (var leaf in leaves) consumed.Add(terms.Append(root, leaf.Path));
                grouped = (root, terms.Tuple(structure, parts));
            }
            if (grouped is { } whole) result.Add(whole);
            else
            {
                consumed.Add(location);
                result.Add((location, value));
            }
        }
        return result;
    }

    /// <summary>整体写入（Whole 合成的结构体值）拆回各叶子的写入；其他写入就是它本身。</summary>
    private static List<(Term Location, Term Value)> Parts(Attempt attempt, Term location, Term value) =>
        value.Kind == TermKind.Tuple && value.Key is DefinitionRef structure
            ? attempt.Interpreter.Leaves(structure).Select((leaf, i) => (attempt.Terms.Append(location, leaf.Path), value.Args[i]))
                .Where((_, i) => !attempt.Terms.IsView(structure, i)).ToList()
            : [(location, value)];

    /// <summary>这条路径上调用方的这次写入发生在第一个事件之前。</summary>
    private static bool Early(Exit exit, Term location, Term value)
    {
        var trace = exit.Path.Path.B.Trace;
        for (var j = 0; j <= exit.Trace && j < trace.Count; j++)
            if (trace[j].Writes.Contains((location, value))) return trace[j].Events == 0;
        return false;
    }

    /// <summary>
    /// 调用之前要先写好的局部，每项是一种试法。模板自己也写这个局部时，交出时的内容可能就是它写的（先改 r 再把 r 传出去），先试不写；
    /// 模板也可能在交出之后才写，不写的复核不成立时再试写。
    /// </summary>
    private IEnumerable<IReadOnlyList<(LocalValue Local, Term Content)>> Prepared(Attempt attempt, Exit[] chosen)
    {
        var handed = attempt.Formals.Select((f, i) => (Index: i - 1, Local: attempt.Solver.Apply(f) is { Kind: TermKind.Address, Location: { Root: RootKind.Cell, Aux: 0 } storage } ? attempt.Caller.LocalOf(TermTable.CellVariable(storage)) : null))
            .Where(f => f.Local is not null).GroupBy(f => f.Local!.Variable)
            .Select(g => (Local: g.First().Local!, Written: g.Any(f => Writes(attempt.Candidate.Template.Body, f.Index)), Content: HandedOver(attempt, chosen, g.First().Local!)))
            .Where(h => h.Content is not null).ToArray();
        if (handed.Any(h => h.Written)) yield return handed.Where(h => !h.Written).Select(h => (h.Local, h.Content!)).ToArray();
        yield return handed.Select(h => (h.Local, h.Content!)).ToArray();

        // 模板经这个形参写入，或把它传给自己内联的方法。
        static bool Writes(ManagedBody template, int index) => template.Blocks.SelectMany(b => b.Statements).Any(s =>
            (s is ManagedStore store ? [store.Target] : s is ManagedCall { Inlined: true } call ? ManagedValues.Of(call.Invocation) : Enumerable.Empty<ManagedValue>())
                .SelectMany(ManagedValues.Walk).Any(v => v is ArgumentValue argument && argument.Index == index));
    }

    /// <summary>
    /// 实参是调用方局部的地址，而这个局部到区域里才写好、然后第一次交出地址：交出时的内容，要在调用之前写好；调用之后它的内容由被调方决定，
    /// 不在多出的写入里。交出之前途中的事件看不到这个局部，提前写不改变行为；异常处理块读到它时除外（复核在事件处不比较局部单元的内容）。
    /// 地址在区域之前就交出（或不能确定没有）、区域里没有交出、内容与入口相同时为 null；各路径的内容是否一致由复核检查。
    /// </summary>
    private Term? HandedOver(Attempt attempt, Exit[] chosen, LocalValue local)
    {
        if (attempt.Entry.Detached || attempt.Entry.Escaped.Contains(local.Variable)
            || attempt.Caller.HandlerOf(attempt.Block) is { } region && attempt.Caller.HandlerLiveIn(region).Contains(local.Variable)) return null;
        var cell = attempt.Terms.CellRoot(0, local.Variable, FieldPath.Empty);
        var trace = chosen[0].Path.Path.B.Trace;
        var first = trace.FindIndex(p => p.Handed(cell));
        return first > 0 && attempt.Interpreter.ReadValue(Snapshot(trace[first - 1]), cell, local.Type, false) is { } content
            && !ReferenceEquals(content, attempt.Entry.Value(local)) ? content : null;
    }

    /// <summary>并行赋值写成依次赋值：目标在其他值中被读到时先存入临时局部。</summary>
    private List<ManagedStatement> Sequential(List<ManagedCopy> copies, ulong at)
    {
        var result = new List<ManagedStatement>();
        var targets = copies.Select(c => c.Target.Variable).ToHashSet();
        var direct = new List<ManagedCopy>();
        foreach (var copy in copies)
        {
            var interferes = copies.Any(other => other != copy && ManagedValues.Walk(other.Value).OfType<LocalValue>().Any(l => l.Variable.Equals(copy.Target.Variable)));
            if (!interferes) { direct.Add(copy); continue; }
            var temp = newLocal(copy.Target.Type);
            result.Add(new ManagedAssignment(at, temp, copy.Value));
            direct.Add(copy with { Value = temp });
        }
        result.AddRange(direct.Select(c => new ManagedAssignment(at, c.Target, c.Value)));
        return result;
    }

    /// <summary>删去不可达的块（从入口与仍有 try 块的处理块出发），清理区域列表。</summary>
    private static ManagedBody Prune(ManagedBody body)
    {
        var blocks = body.Blocks.ToDictionary(b => b.Address);
        var reachable = new HashSet<ulong>();
        var pending = new Stack<ulong>();
        void Reach(ulong address) { if (blocks.ContainsKey(address) && reachable.Add(address)) pending.Push(address); }
        Reach(body.Blocks[0].Address);
        for (var changed = true; changed;)
        {
            changed = false;
            while (pending.TryPop(out var address))
                foreach (var edge in blocks[address].Statements.SelectMany(ManagedValues.Edges)) Reach(edge.Target);
            foreach (var region in body.Regions)
                if (region.Try.Any(reachable.Contains) && !reachable.Contains(region.HandlerEntry) && blocks.ContainsKey(region.HandlerEntry))
                {
                    Reach(region.HandlerEntry);
                    changed = true;
                }
        }
        return body with
        {
            Blocks = body.Blocks.Where(b => reachable.Contains(b.Address)).ToArray(),
            Regions = body.Regions.Where(r => r.Try.Any(reachable.Contains)).Select(r => r with
            {
                Try = r.Try.Where(reachable.Contains).ToArray(),
                Handler = r.Handler.Where(reachable.Contains).ToArray(),
            }).ToArray(),
        };
    }

    /// <summary>复核：原方法体与新方法体从起点共同执行（新调用展开为模板），每条路径都要在同一未改动的块入口状态相等，或同样返回、同样抛出。</summary>
    private string? Validate(Attempt attempt, ManagedBody replaced)
    {
        var oldProgram = attempt.Caller;
        var newProgram = Program.Compile(replaced, types);
        var unchanged = new HashSet<ulong>(replaced.Blocks.Where(b => b.Address != attempt.Block && oldProgram.Blocks.TryGetValue(b.Address, out var old) && ReferenceEquals(old, b))
            .Select(b => b.Address));
        if (Introduced(oldProgram, newProgram, unchanged) is { } unfaithful) return unfaithful;
        var failure = Settle(false, out var whole);
        return failure is not null && whole && Settle(true, out _) is null ? null : failure;

        // 环的对应分得更细之后重新走，见 LoopPlan。
        string? Settle(bool expand, out bool whole)
        {
            var loops = attempt.Candidate.Loops ? new LoopPlan() : null;
            for (var turn = 0; ; turn++)
            {
                var result = Compare(expand, loops, out whole);
                if (loops is not { Changed: true }) return result;
                if (turn == MaxTurns) return result ?? "环里局部的对应一直分不定";
                loops.Changed = false;
            }
        }

        string? Compare(bool expand, LoopPlan? loops, out bool whole)
        {
            var solver = new Solver(attempt.Terms, types);
            var interpreter = new Interpreter(types, solver, evidence) { Meter = attempt.Interpreter.Meter };
            var validation = new Attempt
            {
                Terms = attempt.Terms, Solver = solver, Interpreter = interpreter, Entry = attempt.Entry, Caller = oldProgram, Block = attempt.Block,
                Index = attempt.Index, Candidate = attempt.Candidate, Anchor = attempt.Anchor,
            };
            var oldSide = CallerSide(validation, oldProgram, false);
            var newSide = CallerSide(validation, newProgram, false);
            // 新方法体中构造由 newobj 完成，不需要合成的分配。
            newSide.AllocationTarget = null;
            newSide.Stop = null;
            // 区域之前的语句没有改时，回到起点所在块的入口也是汇合点：两侧状态相同，就又从同一个起点走进区域，正是这里要证的。
            // 否则循环里没有别的未改动的块时，两侧会一直绕下去。
            var (before, after) = (oldProgram.Blocks[attempt.Block].Statements, newProgram.Blocks[attempt.Block].Statements);
            var shared = after.Count >= attempt.Index && Enumerable.Range(0, attempt.Index).All(i => ReferenceEquals(before[i], after[i])) ? [.. unchanged, attempt.Block] : unchanged;
            var path = new JointPath
            {
                A = WithUnchanged(oldSide, shared), B = WithUnchanged(newSide, shared), Phi = attempt.Entry.Phi,
            };
            var joint = new Joint(interpreter, templates, JointMode.Validation) { Loops = loops, PathBudget = 512, Exact = attempt.Candidate.Exact, Expand = expand, ReadOnly = ReadOnly, OnlyContents = OnlyContents, Opened = Opened, Kept = attempt.Candidate.Kept };
            var outcomes = joint.Run(path, true);
            whole = joint.Whole;
            return outcomes.FirstOrDefault(o => !o.Success)?.Failure;
        }
    }

    /// <summary>
    /// 替换的结构约束：新引入的语句都要有用。赋给局部、之后不再被读到、求值又没有事件的值（死赋值、死复制），与一串新写入中同一位置写了两次，
    /// 不影响等价、复核看不出，但不是原代码的写法。原有的赋值与复制按来源认：同一地址的语句给同一局部赋值（改写过的出口语句保留地址与目标）。
    /// </summary>
    private static string? Introduced(Program oldProgram, Program newProgram, IReadOnlySet<ulong> unchanged)
    {
        var old = oldProgram.Body.Blocks.SelectMany(b => b.Statements).ToArray();
        var assigned = old.SelectMany(s => Program.Definitions(s).Select(v => (s.Address, v))).ToHashSet();
        var copied = old.SelectMany(s => ManagedValues.Edges(s).SelectMany(e => e.Copies.Select(c => (s.Address, e.Target, c.Target.Variable)))).ToHashSet();
        var statementsAt = old.ToLookup(s => s.Address);
        bool Original(ManagedStatement statement) => statementsAt[statement.Address].Any(o => ReferenceEquals(o, statement) || Cpp2CS.Managed.ManagedStructure.Same(o, statement));
        foreach (var block in newProgram.Body.Blocks)
        {
            if (unchanged.Contains(block.Address)) continue;
            var statements = block.Statements;
            var run = new List<ManagedStore>();
            for (var i = 0; i < statements.Count; i++)
            {
                var statement = statements[i];
                if (statement is ManagedAssignment assignment && !assigned.Contains((statement.Address, assignment.Target.Variable))
                    && newProgram.EventsAt(block.Address, i) == 0 && !newProgram.LiveThrough(block.Address, i).Contains(assignment.Target.Variable))
                    return $"替换引入死赋值 {assignment.Target.Variable}";
                foreach (var edge in ManagedValues.Edges(statement))
                    foreach (var copy in edge.Copies)
                        if (!copied.Contains((statement.Address, edge.Target, copy.Target.Variable)) && !newProgram.LiveIn(edge.Target).Contains(copy.Target.Variable))
                            return $"替换引入死复制 {copy.Target.Variable}";
                if (statement is not ManagedStore store || Original(statement)) { run.Clear(); continue; }
                if (run.Any(r => Cpp2CS.Managed.ManagedStructure.Value(r.Target, store.Target))) return $"替换对 {store.Target} 连续写了两次";
                run.Add(store);
            }
        }
        return null;
    }

    internal static SideState WithUnchanged(SideState side, IReadOnlySet<ulong> unchanged) => new()
    {
        Frames = side.Frames, Version = side.Version, Writes = side.Writes, Initialized = side.Initialized, ActiveCctors = side.ActiveCctors, Entry = side.Entry, Unchanged = unchanged,
        AllocationTarget = side.AllocationTarget, Stop = side.Stop, Exposed = side.Exposed, LeakedCells = side.LeakedCells,
    };
}

/// <summary>写出的调用的合法性：分派、访问权限。</summary>
internal static class Legality
{
    /// <summary>
    /// 还原的调用是否写成 callvirt；不能写成分派调用时为 null。证明说的是这个方法体本身，调用不能分派到别的方法体：
    /// 值类型定义的方法在托管地址上直接调用，不判空也不分派；非虚方法的 callvirt 只多一次判空；
    /// 接收者是调用方的 this 时写成非虚调用；其他接收者须没有可能的重写。
    /// </summary>
    public static bool? Dispatched(ManagedTypes types, MethodRef method, ManagedValue? receiver)
    {
        var definition = method.Method;
        if (definition.IsStatic || definition.Name == ".ctor") return false;
        if (definition.Owner.IsValueType) return false;
        if (!definition.IsVirtual || (definition.Attributes & MethodAttributes.Final) != 0) return true;
        if (receiver is ArgumentValue { Index: -1 }) return false;
        return receiver?.Type is DefinitionRef type && !Overridden(types, definition, type.Definition) ? true : null;
    }

    private static bool Overridden(ManagedTypes types, MethodDef method, TypeDef receiver)
    {
        static bool Reaches(TypeDef type, TypeDef ancestor)
        {
            for (TypeRef? at = type.BaseType; at is DefinitionRef definition; at = definition.Definition.BaseType)
                if (ReferenceEquals(definition.Definition, ancestor)) return true;
            return false;
        }
        bool Redefines(TypeDef type) => type.Methods.Any(m => m.IsVirtual && m.Slot == method.Slot);
        for (var at = receiver; !ReferenceEquals(at, method.Owner); at = at.BaseType is DefinitionRef parent ? parent.Definition : method.Owner)
            if (Redefines(at)) return true;
        return types.Model.Types.Any(t => Reaches(t, receiver) && Redefines(t));
    }
}

using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Lowering;

namespace Cpp2CS.Recovery.Inlining;

/// <summary>新对象上还没有证出来的构造。Base 是看得见的基类构造调用；它也内联没了时为 null，Address 是分配处。</summary>
internal sealed record PendingConstruction(ulong Address, DefinitionRef Allocated, MethodRef? Base)
{
    /// <summary>分配所在的块与分配的地址。</summary>
    public ulong? Block { get; init; }
    public ulong Allocation { get; init; }
    /// <summary>这个块里在分配之前执行的语句的地址：分配自己不在方法体里，由它们定出原来的位置。</summary>
    public IReadOnlySet<ulong> Earlier { get; init; } = new HashSet<ulong>();
}

/// <summary>内联逆的结果；Rules 是按原生代码直接写出的访问（inline.unfolded）与成立的内联证明（inline.proof）。</summary>
internal sealed record TemplateResult(ManagedBody Body, IReadOnlyList<RecoveryHole> Holes, IReadOnlyList<Cpp2CS.Diagnostics.RuleTrace> Rules);

/// <summary>
/// 没有通过发布核对的模板。Proof 是原来采用的模板；Published 是待发布的定义按模板的实参代入后的方法体，重证时以它为模板，
/// 证明成立时折回的正是将要发布的调用。Published 为 null 时方法不再作模板。
/// </summary>
internal sealed record ReplacedTemplate(ManagedBody Proof, ManagedBody? Published);

/// <summary>
/// 内联逆（模型见 docs 的内联证明理论）：调用方中一段代码与一次调用的行为等价时，把它换成这次调用。
/// 锚点是待证访问（对调用方不可访问的字段）与待证构造；候选模板来自 <see cref="InlineEvidence"/>；
/// 每个候选替换都经复核（原方法体与展开新调用后的方法体共同执行）才采用。访问器与值类型构造按模板的语义摘要判定。
/// 证明不成立的访问在收尾时按原生代码写出（同程序集或被发布核对拒绝）或记为洞。
/// </summary>
internal sealed class InlineProof
{
    internal const string UnfoldedRule = "inline.unfolded";
    internal const string ProofRule = "inline.proof";

    private readonly ManagedTypes types;
    private readonly MethodRef caller;
    private readonly Func<MethodRef, MethodRecoveryResult?> summaries;
    private readonly InlineEvidence evidence;
    private readonly TemplateSummaries semantic;
    private readonly Dictionary<MethodRef, Program?> programs = [];
    private readonly List<RecoveryHole> holes = [];
    private readonly List<Cpp2CS.Diagnostics.RuleTrace> rules = [];
    private readonly Dictionary<ulong, string> failures = [];
    private int nextLocal;

    private readonly IReadOnlyDictionary<MethodRef, ReplacedTemplate>? replaced;
    private readonly HashSet<FieldRef>? retained;

    public InlineProof(ManagedTypes types, MethodRef caller, Func<MethodRef, MethodRecoveryResult?> summaries, InlineEvidence evidence,
        IReadOnlyDictionary<MethodRef, ReplacedTemplate>? replaced = null)
    {
        this.replaced = replaced;
        retained = replaced?.Values.SelectMany(r => r.Proof.Blocks).SelectMany(b => b.Statements)
            .SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s))
                .Concat(s is ManagedStore store ? [store.Target] : Array.Empty<ManagedValue>()))
            .SelectMany(ManagedValues.Walk).Select(FieldAccessor.FieldOf).OfType<FieldRef>().ToHashSet();
        (this.types, this.caller, this.summaries, this.evidence) = (types, caller, summaries, evidence);
        semantic = new TemplateSummaries(types, evidence);
    }

    // ---- 模板 ----

    /// <summary>
    /// 方法的模板：它自身原生代码的恢复体，或发布核对后换用的发布体。summaries 只给出与恢复上下文无关的结果（见 <see cref="MethodDecompiler.Template"/>），
    /// 模板的使用关系按完成次序无环；换用的发布体里没有折回的调用。方法不以自身为模板；含异常区域或环的方法体不作模板。
    /// 发现、展开与复核都用这同一个模板。
    /// </summary>
    private Program? Template(MethodRef method)
    {
        if (programs.TryGetValue(method, out var known)) return known;
        programs[method] = null;
        if (method.Method == caller.Method) return null;
        var replacement = replaced?.GetValueOrDefault(method);
        var summary = replacement is null ? summaries(method) : null;
        var source = replacement is null ? summary?.Body : replacement.Published;
        if (source is { Regions.Count: 0 } body && Acyclic(body)) return programs[method] = Program.Compile(body, types);
        if (InlineTrace.For(caller.Method))
            InlineTrace.Write($"  不作模板 {method}：{(source is not null ? source.Regions.Count > 0 ? "有异常处理" : "有循环" : summary?.Holes is [var hole, ..] ? hole.Reason : "没有方法体")}");
        return null;
    }

    private readonly Dictionary<MethodRef, Program?> looping = [];

    /// <summary>
    /// 有环的模板：两侧的环一圈对一圈地比较（<see cref="LoopPlan"/>）。单独执行模板得到的摘要（访问器、只读、返回之后的事实）对它没有意义，
    /// 所以与 <see cref="Template"/> 分开，只用在区域的证明里。
    /// </summary>
    private Program? Looping(MethodRef method)
    {
        if (Template(method) is not null || method.Method == caller.Method) return null;
        if (looping.TryGetValue(method, out var known)) return known;
        var source = replaced?.GetValueOrDefault(method) is { } replacement ? replacement.Published : summaries(method)?.Body;
        return looping[method] = source is { Regions.Count: 0 } body && body.Blocks.Sum(b => b.Statements.Count) <= MaxLooping
            && Program.Compile(body, types) is { Loops.Count: > 0 } program ? program : null;
    }

    private const int MaxLooping = 160;

    private Program? Any(MethodRef method) => Template(method) ?? Looping(method);

    /// <summary>模板自己或它内联的方法里有环。</summary>
    private bool Loops(Program template)
    {
        var seen = new HashSet<Program>(ReferenceEqualityComparer.Instance) { template };
        var pending = new Stack<Program>([template]);
        while (pending.TryPop(out var program))
        {
            if (program.Cyclic) return true;
            foreach (var (method, inlined) in program.Callees)
                if ((inlined || opened.Contains(method)) && Any(method) is { } inner && seen.Add(inner)) pending.Push(inner);
        }
        return false;
    }

    private static bool Acyclic(ManagedBody body)
    {
        var blocks = body.Blocks.ToDictionary(b => b.Address);
        var state = new Dictionary<ulong, int>();
        var stack = new Stack<(ulong Address, int Edge)>();
        stack.Push((body.Blocks[0].Address, 0));
        state[body.Blocks[0].Address] = 1;
        while (stack.TryPop(out var top))
        {
            var edges = blocks.TryGetValue(top.Address, out var block) ? block.Statements.SelectMany(ManagedValues.Edges).ToArray() : [];
            if (top.Edge >= edges.Length) { state[top.Address] = 2; continue; }
            stack.Push((top.Address, top.Edge + 1));
            var target = edges[top.Edge].Target;
            if (!state.TryGetValue(target, out var s)) { state[target] = 1; stack.Push((target, 0)); }
            else if (s == 1) return false;
        }
        return true;
    }

    /// <summary>
    /// 模板里有没有要找的成员：看模板自己，以及它调用的、调用方访问不到的方法——那次调用在模板里已经折回，或者单独编译时没有内联，
    /// 不可访问的成员要到被调的方法里看。被调的方法访问得到时不再往里看：它自己就是候选，不需要更外层的。
    /// 没有内联的调用只看一层，被调的方法没有环，并且要访问得到这个成员：每看一个方法都要先恢复它，沿着真实调用一直看下去会牵出大半个程序。
    /// </summary>
    private bool Within(Program template, Func<MethodRef, bool> reaches, Func<Program, bool> found)
    {
        var seen = new HashSet<Program>(ReferenceEqualityComparer.Instance) { template };
        var pending = new Queue<(Program, MethodRef?)>([(template, null)]);
        while (pending.TryDequeue(out var next))
        {
            var (program, through) = next;
            if (found(program))
            {
                if (through is not null) opened.Add(through);
                return true;
            }
            foreach (var (method, inlined) in program.Callees)
                if (Hidden(method) && (inlined || through is null && evidence.Opens(method) && reaches(method)) && (inlined ? Any(method) : Template(method)) is { } inner && seen.Add(inner)) pending.Enqueue((inner, inlined ? through : method));
        }
        return false;
    }

    /// <summary>见 <see cref="Joint.Opened"/>。</summary>
    private readonly HashSet<MethodRef> opened = [];

    /// <summary>template 单独编译时把 target 内联了：它自己不调用 target，却做了只有 target 才做得到的调用。</summary>
    private bool Swallows(Program template, MethodRef target) => evidence.Opens(target) && !template.Callees.Any(c => SameMethod(c.Method, target))
        && Template(target) is { } inner && inner.Callees.Any(c => Hidden(c.Method) && template.Callees.Any(t => SameMethod(t.Method, c.Method)));
    /// <summary>
    /// 模板在这次真实调用之前都对得上：调用方里可能连它也内联了。访问得到的那种，调用方里内联的部分会先折回成对它的调用；
    /// 只为抛异常而有的方法（ending）除外，内联之后只剩抛出，没有什么可以折回；它们不调用别的什么，恢复模板时也可以展开。
    /// </summary>
    private bool Openable(MethodRef method, bool ending) => (ending ? evidence.Brief(method) : Hidden(method) && evidence.Opens(method)) && Template(method) is not null && opened.Add(method);

    private readonly Dictionary<MethodRef, bool> hidden = [];
    /// <summary>调用方访问不到的方法。</summary>
    private bool Hidden(MethodRef method) => hidden.TryGetValue(method, out var known) ? known
        : hidden[method] = !ManagedAccess.Method(types, caller.Method.Owner, method, null);

    private LocalValue NewLocal(TypeRef type) => new(new Variable(Storage.Temp(1000 + nextLocal++), 1), type, types.ValueWidth(type));

    private RegionProver Prover() => new(types, evidence, Any, NewLocal, Accessor) { Openable = Openable, ValueConstruction = ProveValueConstruction, ReadOnly = semantic.IsReadOnly, OnlyContents = semantic.UsesOnlyContents, Opened = opened };

    // ---- 预算 ----

    /// <summary>
    /// 一个方法的证明搜索总步数上限（各次尝试的步数之和）。尝试数是待证内容、候选、起点与重试轮数之积，单次尝试另有上限；
    /// 每项待证内容（访问与构造）分得同样的步数，方法至少有 MethodSteps。用尽后不再尝试，剩下的待证内容记为预算用尽。
    /// 按步数而非时间计，结果可复现。
    /// </summary>
    private const long MethodSteps = 1_500_000;
    private const long ItemSteps = 30_000;
    private const string Exhausted = "内联证明的步数预算用尽";
    private long spent;
    /// <summary>试只由槽见证的候选用去的步数，单独限额：其他候选能用的步数不因它们减少。</summary>
    private long witnessed;
    /// <summary>试这些候选的步数上限。</summary>
    internal long WitnessSteps { get; init; } = MethodSteps;
    private long budget = MethodSteps;

    private bool Spent => spent >= budget;

    /// <summary>
    /// 从一个起点试一个候选。区域要覆盖什么（anchor）和替换有没有用（useful）只由方法体决定，只针对某条语句时由 site 指明；
    /// 所以同一方法体上换一个待证访问来试，结果相同，直接复用。
    /// </summary>
    private RegionProver.Outcome Prove(RegionProver prover, Program program, EntryFacts facts, ulong block, int index, Candidate candidate, Func<TracePoint, bool> anchor,
        Func<ManagedBody, bool>? useful = null, (ulong Block, int Index)? site = null)
    {
        var key = (candidate.Method, candidate.Kind, candidate.Constructed?.Variable, block, index, candidate.Exact, candidate.Superseded, candidate.Kept, site);
        var at = facts.At(block, index);
        if (memo.TryGetValue(key, out var known) && (ReferenceEquals(known.Body, program.Body) || Holds(known))) return known.Outcome with { Steps = 0 };
        var outcome = prover.Prove(program, facts, block, index, candidate, anchor, useful);
        spent += outcome.Steps;
        memo[key] = new(program.Body, outcome, at, outcome.Visited?.Select(v => (v, program.Blocks[v])).ToArray());
        return outcome;

        // 方法体改过之后：两侧还没有走到模板返回就对不上的尝试，只看起点的事实和走过的块，这些没有变时结局也不变。
        bool Holds(Attempted earlier) => earlier.Visited is { } visited && earlier.Facts.Same(at) && visited.All(v => program.Blocks.TryGetValue(v.Address, out var now) && ReferenceEquals(now, v.Block));
    }

    private IReadOnlyList<MethodRef> witnesses = [];
    private sealed record Attempted(ManagedBody Body, RegionProver.Outcome Outcome, EntryFacts.State Facts, (ulong Address, ManagedBlock Block)[]? Visited);
    private readonly Dictionary<(MethodRef, ReplacementKind, Variable?, ulong, int, bool, bool, MethodRef?, (ulong, int)?), Attempted> memo = [];

    // ---- 入口 ----

    /// <param name="unwritable">下降已经留了洞，方法无论如何写不出：不再试只由元数据槽见证的候选，它们只会改变洞的说明。</param>
    public TemplateResult Run(ManagedBody body, IReadOnlyDictionary<Variable, PendingConstruction> constructions, int firstLocal, bool unwritable = false)
    {
        // 构造函数写剩的字段可能属于包着构造的方法，先留着让它们领出那个方法；领不出来的，再换写得更全的构造函数重做一遍，剩下的更少才采用。
        fuller = new HashSet<Variable>();
        var (first, left, leaving) = Pass(body, constructions, firstLocal, unwritable);
        if (leaving.Count == 0) return first;
        fuller = leaving;
        var (second, fewer, _) = Pass(body, constructions, firstLocal, unwritable);
        return fewer < left ? second : first;
    }

    private IReadOnlySet<Variable> fuller = new HashSet<Variable>();

    /// <returns>结果、没有证出的待证内容个数，以及构造已写回、调用方却还在写它引用不到的字段的新对象。</returns>
    private (TemplateResult Result, int Left, IReadOnlySet<Variable> Leaving) Pass(ManagedBody body, IReadOnlyDictionary<Variable, PendingConstruction> constructions, int firstLocal, bool unwritable)
    {
        witnesses = unwritable ? [] : evidence.Witnessed;
        holes.Clear();
        rules.Clear();
        if (replaced is not null)
            foreach (var (method, replacement) in replaced)
                rules.Add(new(ProofRule, body.Blocks[0].Address, Cpp2CS.Diagnostics.RewriteStatus.Blocked,
                    replacement.Published is null ? "publication" : "publication.template",
                    $"内联模板 {method} 没有相同的发布体{(replacement.Published is null ? "" : "，换用发布体重证")}", null));
        failures.Clear();
        memo.Clear();
        constructed.Clear();
        (spent, witnessed) = (0, 0);
        budget = Math.Max(MethodSteps, ItemSteps * (Pending(body).Count() + constructions.Count + DirectCalls(body).Count()));
        nextLocal = firstLocal;
        if (InlineTrace.For(caller.Method)) InlineTrace.Before?.Invoke(body);
        body = ResolveAccessors(body);
        body = BaseConstructor(body);
        var constructionFailures = new Dictionary<Variable, string>();
        body = Constructions(body, constructions, constructionFailures);
        if (body.Blocks.SelectMany(b => b.Statements).Any(s => s is ManagedCall { ConstructorProofOnly: true }))
        {
            // 只有构造模板能消解待证事件。失败时先封闭新对象的所有使用，再封闭剩余的越级调用。
            body = SealConstructions(body, constructions, constructionFailures);
            body = body with { Blocks = body.Blocks.Select(b => b with { Statements = b.Statements.Select(SealAncestor).ToArray() }).ToArray() };
        }
        body = Accesses(body);
        body = Constrained(DeadPendingReads(OverlaidReads(body)));
        var pendings = Pending(body).Count();
        var leaving = constructed.Where(v => LeftWrites(body, v) > 0).ToHashSet();
        // 没有折回的调用与构造照原样写出，过不了访问检查；原因和字段访问一样要留下。
        foreach (var left in Pending(body).Where(a => a.Call is not null || a.Access is NewObjectValue))
            rules.Add(new(UnfoldedRule, left.Pending.Address, Cpp2CS.Diagnostics.RewriteStatus.Applied, "call", Reason(left.Pending), null));
        body = Seal(ClearCallAccess(body));
        body = SealConstructions(body, constructions, constructionFailures);
        body = ReturnedLocals.WidenAccessors(RestoreBaseCalls(body), types);
        return (new(body, holes.ToArray(), rules.ToArray()), pendings, leaving);
    }

    /// <summary>对新对象里引用不到的字段（含值类型字段的叶子）的写入个数。</summary>
    private static int LeftWrites(ManagedBody body, Variable created)
    {
        return body.Blocks.SelectMany(b => b.Statements).Count(s => s is ManagedStore { Target: FieldValue target } && Denied(target));

        bool Denied(FieldValue field) => Inner(field) is var inner && field.Pending is not null && Root(field) || inner is not null && Denied(inner);
        bool Root(FieldValue field) => field.Receiver is LocalValue local ? local.Variable.Equals(created) : Inner(field) is { } inner && Root(inner);
        static FieldValue? Inner(FieldValue field) => (field.Receiver is AddressValue address ? address.Target : field.Receiver) is FieldValue inner && !ManagedTypes.IsReferenceType(inner.Type) ? inner : null;
    }

    private ManagedStatement SealAncestor(ManagedStatement statement)
    {
        if (statement is not ManagedCall { ConstructorProofOnly: true } call) return statement;
        var reason = $"构造 祖先调用 {call.Invocation.Method} 未能证回直接基类构造";
        holes.Add(new(call.Address, reason));
        return new ManagedHole(call.Address, reason, false);
    }

    // 非当前实例上的可重写方法直调也可能同时是待证访问，统一在这里检查候选的唯一性。
    private static bool NeedsForwarder(ManagedCall call) => call is
        { Inlined: false, Invocation: { Virtual: false, Constraint: null, Method.Method: { IsStatic: false, IsOverridable: true },
            Receiver: { Type: DefinitionRef { Definition.IsValueType: false } } and not ArgumentValue { Index: -1 } } };

    private static IEnumerable<(ulong Block, int Index, ManagedCall Call)> DirectCalls(ManagedBody body)
    {
        foreach (var block in body.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is ManagedCall call && NeedsForwarder(call))
                    yield return (block.Address, i, call);
    }

    private ManagedBody RestoreBaseCalls(ManagedBody body)
    {
        // 替换可能重组块和局部，每次成功后从新方法体重新定位尚未处理的直调。
        var pending = DirectCalls(body).ToList();
        while (pending.Count > 0)
        {
            var site = pending[^1];
            pending.RemoveAt(pending.Count - 1);
            var call = site.Call;
            var count = DirectCalls(body).Count();
            var ambiguous = false;
            var target = call.Invocation.Method;
            var receiver = (DefinitionRef)call.Invocation.Receiver!.Type;
            var prover = Prover();
            (MethodRef Method, ManagedBody Body)? found = null;
            foreach (var method in evidence.Forwarders(receiver, target))
            {
                if (Spent) break;
                if (Template(method) is not { } template || !template.Reach(Template, opened).Contains(target)
                    || !PreservesInvocation(template, target)) continue;
                var (program, facts) = Analysis(body);
                var calls = template.Reach(Template, opened);
                foreach (var (block, index, _) in Starts(program, site.Block, site.Index, template.EventBound(Template, opened), s => Possible(s, calls)))
                {
                    if (Spent) break;
                    var outcome = Prove(prover, program, facts, block, index, new Candidate(method, template, ReplacementKind.Call),
                        p => p.Block == site.Block && p.Statement == site.Index,
                        replaced => DirectCalls(replaced).Count() < count, (site.Block, site.Index));
                    if (outcome.Body is not { } replaced) continue;
                    if (found is { } first)
                    {
                        rules.Add(new RuleTrace(ProofRule, call.Address, RewriteStatus.Conflict, "base-forward",
                            $"转发候选不唯一：{first.Method}、{method}", null));
                        ambiguous = true;
                    }
                    else found = (method, replaced);
                    break;
                }
                if (ambiguous) break;
            }
            if (Spent)
            {
                rules.Add(new RuleTrace(ProofRule, call.Address, RewriteStatus.Blocked, "base-forward", Exhausted, null));
                return body;
            }
            if (!ambiguous && found is { } only)
            {
                body = Adopt(only.Body, call.Address, "base-forward", only.Method);
                pending = DirectCalls(body).ToList();
            }
        }
        return body;
    }

    // 区域发现可以反解实参，甚至交换两个同型参数来适配调用方。先以固定的符号输入联合执行，
    // 核对模板在所有路径上都按原顺序传参、直调原目标并原样返回，再由区域证明核对调用现场和异常上下文。
    private bool PreservesInvocation(Program template, MethodRef target)
    {
        var method = template.Method;
        var self = new ArgumentValue(-1, method.DeclaringType, 64);
        var parameters = method.Method.Parameters.Select(p => method.Concrete(p.Type)).ToArray();
        var args = parameters.Select((t, i) => new ArgumentValue(i, t, types.ValueWidth(t))).ToArray();
        var type = method.Concrete(method.Method.ReturnType);
        var result = ManagedTypes.IsVoid(type) ? null : new LocalValue(new Variable(Storage.Temp(0), 1), type, types.ValueWidth(type));
        var direct = new ManagedCall(0, new ManagedInvocation(target, self, args, false), result);
        return Agrees(Program.Compile(new ManagedBody(method, [new ManagedBlock(0, [direct, new ManagedReturn(0, result)])]), types), template);
    }

    /// <summary>
    /// 同一个方法实例的两份方法体整体相符：实参同名，联合执行的每条路径上事件、存储、返回与抛出都相同。含异常区域或环的比不了，不算相符。
    /// 两份的类型实参都已代入，事件的方法与类型按完全相同比较：共用机器码的实例只是原生代码相同，新建的 int[] 与 object[]、类型实参不同的调用行为不同。
    /// </summary>
    internal bool Agrees(ManagedBody left, ManagedBody right) => left.Regions.Count + right.Regions.Count == 0 && Acyclic(left) && Acyclic(right)
        && Agrees(Program.Compile(left, types), Program.Compile(right, types), exact: true);

    private bool Agrees(Program left, Program right, bool exact = false)
    {
        var method = left.Method;
        var terms = new TermTable(types);
        var meter = new Meter(RegionProver.AttemptSteps);
        var interpreter = new Interpreter(types, new Solver(terms, types), evidence) { Meter = meter };
        var receiver = method.Method.IsStatic ? null : interpreter.Atom(AtomKind.Argument, -1, method.Method.Owner.IsValueType ? new ByRefRef(method.DeclaringType) : method.DeclaringType);
        var inputs = method.Method.Parameters.Select((p, i) => interpreter.Atom(AtomKind.Argument, i, method.Concrete(p.Type))).ToArray();
        var entry = new EventInfo(EventKind.Call, method, receiver, inputs, false);
        SideState Start(Program program)
        {
            var state = new SideState { Frames = [] };
            interpreter.Unfold(state, program, entry, null);
            return state;
        }
        var path = new JointPath
        {
            A = Start(left), B = Start(right), Phi = receiver is null ? [] : [terms.Not(terms.Compare(Cond.Eq, receiver, terms.Zero64))],
        };
        var outcomes = new Joint(interpreter, Template, JointMode.Validation) { Exact = exact }.Run(path, true);
        spent += meter.Used;
        return outcomes.Count > 0 && outcomes.All(o => o.Success);
    }

    private ManagedBody Adopt(ManagedBody replaced, ulong at, string form, MethodRef method)
    {
        rules.Add(new Cpp2CS.Diagnostics.RuleTrace(ProofRule, at, Cpp2CS.Diagnostics.RewriteStatus.Applied, form,
            $"{method.Method.Owner.FullName}.{method.Method.Name}", null));
        return replaced;
    }

    // ---- 待证访问 ----

    internal static PendingAccess? PendingOf(ManagedValue value) => value switch
    {
        FieldValue field => field.Pending,
        StaticFieldValue field => field.Pending,
        ComposedValue composed => composed.Pending,
        NewObjectValue created => created.Pending,
        ArrayDataValue data => data.Pending,
        _ => null,
    };

    private sealed record Anchor(ulong Block, int Index, ManagedValue? Access, ManagedCall? Call, PendingAccess Pending);

    /// <summary>
    /// 泛型方法的原生实例直接调用类型实参自己的方法：定义里写的是经约束的接口调用，实参类型的可见性与它无关，不是内联了某个包装。
    /// 为它找包装只会恢复实参所在类的全部方法，还会绕回正在恢复的方法。方法是封闭实例时看实参，是取自值类型实例的定义时接收者的类型是类型形参。
    /// 只有值类型自己实现或重写的方法才会这样直接调用：引用类型上受约束调用总要分派，非虚的私有方法则是内联了实参的公开方法。
    /// </summary>
    private static bool OnTypeArgument(MethodRef method, ManagedInvocation invocation) =>
        invocation.Method.Method is { IsVirtual: true, Owner.IsValueType: true } && (invocation.Receiver?.Type is GenericParameterRef or ByRefRef { Element: GenericParameterRef } || method.TypeArguments.Concat(method.MethodArguments).Any(a => a.Equals(invocation.Method.DeclaringType)));

    private static IEnumerable<Anchor> Pending(ManagedBody body)
    {
        foreach (var block in body.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                if (statement is ManagedCall { Pending: { } callPending } call && !NeedsForwarder(call) && !OnTypeArgument(body.Method, call.Invocation))
                    yield return new Anchor(block.Address, i, null, call, callPending);
                foreach (var value in ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk))
                    if (PendingOf(value) is { } pending) yield return new Anchor(block.Address, i, value, null, pending);
            }
    }

    /// <summary>
    /// 证明的进展：待证访问数，其次是读入待证访问的局部的使用数（一次读取可能被多个内联共用）。待证的构造里由局部的引用偏移得来的指针也算一次：
    /// 它原来取自结构体自己的指针字段（span.Slice(1) 里的 new Span(ref _pointer + 1, …)），换成别的调用返回的引用之后，没有模板能对上这个构造。
    /// </summary>
    private static (int Pending, int Uses) Progress(ManagedBody body)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var held = Holding(body);
        return (Pending(body).Count(), statements.SelectMany(Program.Uses).Count(held.Contains) + Pending(body).Select(p => p.Access).OfType<NewObjectValue>()
            .Count(n => n.Arguments.SelectMany(ManagedValues.Walk).Any(v => v is PointerOffsetValue { Pointer: LocalValue { Type: ByRefRef } or AddressValue { Target: IndirectValue { Address: LocalValue { Type: ByRefRef } } } })));
    }

    /// <summary>一次证成的替换。Primary：待证访问减少；否则只减少了读入待证访问的局部的使用。</summary>
    private sealed record Replacement(ManagedBody Body, (int, int, int) Key, string Form, MethodRef Method, ulong At, bool Primary);

    /// <summary>
    /// 对方法体反复寻找可证明的内联区域，直到一轮没有新的证明。待证访问从后往前处理：区域的入口知识来自它之前的原代码，
    /// 前面的区域先换成调用会变成屏障，丢掉后面区域依赖的已知内容；后面的区域换成调用后，它用到的值在前面区域的出口也不再活跃。
    /// 进展分两级：待证访问减少的替换立即采纳；只减少读入值的使用的替换，只在一轮都没有前者时采纳最优的一个。
    /// 只覆盖使用的区域可能是更大内联体的一部分，过早换成调用会把那个内联体切碎。
    /// </summary>
    private ManagedBody Accesses(ManagedBody body)
    {
        body = Settle(body);
        // 结构体先构造好再整个抄进另一个局部：模板已经合并过这样的副本，两侧各经一次引用交出时对不上。合并之后证出更多才采用。
        if (!Spent && Pending(body).Any() && Copied(body) && LocalCoalescing.Run(body) is var merged && !ReferenceEquals(merged, body)) body = Better(merged, again => again);
        if (Spent || !Pending(body).Any() || LeafLocals.Split(body, types, NewLocal) is not var (split, leaves)) return body;
        // 还有没证出的访问：结构体局部按用到的字段拆开再试一遍，证出更多才采用。
        return Better(split, again => LeafLocals.Join(again, leaves));

        // 有结构体抄进另一个局部，两份的地址都交出过，还没有证出的访问用到其中一份。
        static bool Copied(ManagedBody body)
        {
            var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
            var lent = statements.SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<AddressValue>().Select(a => a.Target).OfType<LocalValue>().Select(l => l.Variable).ToHashSet();
            var waiting = statements.Where(HasPending).SelectMany(Program.Uses).ToHashSet();
            return statements.Any(s => s is ManagedAssignment { Target: { Width: 0 } copy, Value: LocalValue source } && lent.Contains(copy.Variable) && lent.Contains(source.Variable)
                && (waiting.Contains(copy.Variable) || waiting.Contains(source.Variable)));
        }

        ManagedBody Better(ManagedBody other, Func<ManagedBody, ManagedBody> back)
        {
            var kept = rules.ToArray();
            var again = Settle(other);
            if (Pending(again).Count() < Pending(body).Count()) return back(again);
            rules.Clear();
            rules.AddRange(kept);
            return body;
        }
    }

    private ManagedBody Settle(ManagedBody body)
    {
        // 失败按（语句，待证内容）记：同一语句里的另一个待证访问可能有别的候选。
        var failed = new HashSet<(ManagedStatement, object)>(Identity.Instance);
        var progressed = false;
        // 当前循环中方法体未变时得到的次级替换。
        Replacement? secondary = null;
        while (true)
        {
            var statements = body.Blocks.ToDictionary(b => b.Address, b => b.Statements);
            var next = Pending(body).Reverse().FirstOrDefault(p => !failed.Contains((statements[p.Block][p.Index], p.Access ?? (object?)p.Call!)));
            if (next is null)
            {
                if (!progressed && secondary is { } chosen)
                {
                    body = Adopt(chosen);
                    progressed = true;
                }
                if (!progressed) break;
                progressed = false;
                failed.Clear();
                secondary = null;
                continue;
            }
            var found = Inline(body, next);
            if (found is { Primary: true })
            {
                body = Adopt(found);
                progressed = true;
                secondary = null;
                continue;
            }
            failed.Add((statements[next.Block][next.Index], next.Access ?? (object?)next.Call!));
            if (found is not null && (secondary is null || found.Key.CompareTo(secondary.Key) < 0)) secondary = found;
        }
        return body;
    }

    private ManagedBody Adopt(Replacement replacement) => Adopt(replacement.Body, replacement.At, replacement.Form, replacement.Method);

    private sealed class Identity : IEqualityComparer<(ManagedStatement, object)>
    {
        public static readonly Identity Instance = new();
        public bool Equals((ManagedStatement, object) x, (ManagedStatement, object) y) =>
            ReferenceEquals(x.Item1, y.Item1) && ReferenceEquals(x.Item2, y.Item2);
        public int GetHashCode((ManagedStatement, object) key) =>
            HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Item1), System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Item2));
    }

    /// <summary>
    /// 锚点的候选起点：锚点所在块中锚点及之前的语句（从后往前）、支配链上的块、读入待证访问的局部之后的使用点。
    /// 唯一前驱就是直接支配者；合流块往回到直接支配者，两者之间的块都在区域里，各路径由共同执行探索。
    /// Covered 是起点到锚点之间含待证访问或使用其读入值的语句数（使用点为 0）。起点只影响能否找到证明，不影响正确性。
    /// </summary>
    private static List<(ulong Block, int Index, int Covered)> Starts(Program program, ulong block, int index, int events, Func<ManagedStatement, bool>? possible = null)
    {
        // 区域里的调用方事件都要与模板的事件对应：往回跨过的事件多于模板可能的事件数时，更早的起点不可能成立。
        var starts = new List<(ulong, int, int)>();
        var seen = new HashSet<(ulong, int)>();
        var holding = Holding(program.Body);
        var covered = 0;
        var crossed = 0;
        var current = block;
        var visited = new HashSet<ulong> { block };
        for (var i = index; ; )
        {
            for (; i >= 0 && crossed <= events; i--)
            {
                var statement = program.Blocks[current].Statements[i];
                // 锚点语句里的调用在待证访问（接收者、实参）之后，区域可以止于它，不算跨过。
                var anchor = current == block && i == index;
                // 区域里调用方的事件都要对应模板的事件：跨过模板不可能做的调用后，更早的起点都不成立。
                if (!anchor && possible?.Invoke(statement) == false) { crossed = int.MaxValue; break; }
                if (HasPending(statement) || Program.Uses(statement).Any(holding.Contains)) covered++;
                if (seen.Add((current, i))) starts.Add((current, i, covered));
                if (!anchor) crossed += program.EventsAt(current, i);
            }
            if (crossed > events || starts.Count >= 40) break;
            if (program.Predecessors(current) is [var predecessor]) { if (!visited.Add(predecessor)) break; current = predecessor; }
            else if (Between(program, current, possible, holding) is var (dominator, least, inside) && visited.Add(dominator))
            {
                crossed += least;
                covered += inside;
                current = dominator;
            }
            else break;
            i = program.Blocks[current].Statements.Count - 1;
        }
        // 共用的读取：读入局部之后的使用点。
        if (program.Blocks[block].Statements[index] is ManagedAssignment { Value: var value, Target.Variable: var held } && PendingOf(value) is not null)
        {
            var statements = program.Blocks[block].Statements;
            for (var i = index + 1; i < statements.Count && starts.Count < 48; i++)
                if (Program.Uses(statements[i]).Contains(held) && seen.Add((block, i))) starts.Add((block, i, 0));
        }
        return starts.Take(48).ToList();
    }

    /// <summary>
    /// 有环的模板的起点：锚点与支配它的各处，从近到远。锚点可能就在环里，起点在环之前；两侧的环能不能对应由共同执行判断。
    /// </summary>
    private static List<(ulong Block, int Index, int Covered)> LoopStarts(Program program, ulong block, int index, Func<ManagedStatement, bool> possible)
    {
        var starts = new List<(ulong, int, int)>();
        var holding = Holding(program.Body);
        var covered = 0;
        for (var (current, last) = ((ulong?)block, index); current is { } at && starts.Count < 48; current = program.Dominator(at), last = current is { } next ? program.Blocks[next].Statements.Count - 1 : 0)
        {
            for (var i = last; i >= 0; i--)
            {
                var statement = program.Blocks[at].Statements[i];
                if ((at, i) != (block, index) && !possible(statement)) return starts;
                if (HasPending(statement) || Program.Uses(statement).Any(holding.Contains)) covered++;
                starts.Add((at, i, covered));
            }
        }
        return starts;
    }

    /// <summary>
    /// 合流块与它的直接支配者之间：返回支配者、各路径中最少跨过的事件数（含模板不可能做的调用的块不可走）、中间含待证访问或其读入值使用的语句数。
    /// 中间有环（区域里不能有调用方自己的循环）、合流块也可从支配者以外进入、或每条路径都跨过模板不可能做的调用时为 null。
    /// </summary>
    private static (ulong Dominator, int Events, int Covered)? Between(Program program, ulong block, Func<ManagedStatement, bool>? possible, HashSet<Variable> holding)
    {
        if (program.Dominator(block) is not { } dominator) return null;
        var inside = new HashSet<ulong>();
        var stack = new Stack<ulong>(program.Predecessors(block));
        while (stack.TryPop(out var b))
        {
            if (b == block || program.Predecessors(b).Count == 0 && b != dominator) return null;
            if (b == dominator || !inside.Add(b)) continue;
            foreach (var p in program.Predecessors(b)) stack.Push(p);
        }
        const int blocked = 1 << 20;
        int Cost(ulong b)
        {
            var statements = program.Blocks[b].Statements;
            var events = 0;
            for (var i = 0; i < statements.Count; i++)
            {
                if (possible?.Invoke(statements[i]) == false) return blocked;
                events += program.EventsAt(b, i);
            }
            return events;
        }
        // 按拓扑序求从支配者出口到各块入口最少的事件数；排不出拓扑序即有环。
        var least = new Dictionary<ulong, int>();
        var waiting = inside.ToDictionary(b => b, b => program.Predecessors(b).Count(inside.Contains));
        var ready = new Queue<ulong>(waiting.Where(w => w.Value == 0).Select(w => w.Key));
        while (ready.TryDequeue(out var b))
        {
            least[b] = program.Predecessors(b).Min(p => p == dominator ? 0 : Math.Min(blocked, least[p] + Cost(p)));
            foreach (var target in program.Blocks[b].Statements.SelectMany(ManagedValues.Edges).Select(e => e.Target).Distinct())
                if (waiting.ContainsKey(target) && --waiting[target] == 0) ready.Enqueue(target);
        }
        if (least.Count < inside.Count) return null;
        var events = program.Predecessors(block).Min(p => p == dominator ? 0 : Math.Min(blocked, least[p] + Cost(p)));
        if (events >= blocked) return null;
        var covered = inside.Sum(b => program.Blocks[b].Statements.Count(s => HasPending(s) || Program.Uses(s).Any(holding.Contains)));
        return (dominator, events, covered);
    }

    /// <summary>读入待证访问的局部：区域覆盖它的使用也是进展（读取随之成为死代码）。</summary>
    private static HashSet<Variable> Holding(ManagedBody body) => body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>()
        .Where(a => PendingOf(a.Value) is not null).Select(a => a.Target.Variable).ToHashSet();

    internal static bool HasPending(ManagedStatement statement) =>
        statement is ManagedCall { Pending: not null }
        || ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk).Any(v => PendingOf(v) is not null);

    private (ManagedBody Body, Program Program, EntryFacts Facts)? analysis;
    private readonly HashSet<(ManagedBody, ulong, int)> traced = [];

    /// <summary>方法体的程序与起点事实；方法体不变时复用。</summary>
    private (Program Program, EntryFacts Facts) Analysis(ManagedBody body)
    {
        if (analysis is { } known && ReferenceEquals(known.Body, body)) return (known.Program, known.Facts);
        var program = Program.Compile(body, types);
        var facts = new EntryFacts(program, call => Template(call.Invocation.Method) is { } template && semantic.IsReadOnly(template),
            call => !(call.Invocation is { Virtual: true, Method.Method.IsOverridable: true }) && Template(call.Invocation.Method) is { } template && semantic.NeverNull(template, Template),
            call => !(call.Invocation is { Virtual: true, Method.Method.IsOverridable: true }) && Template(call.Invocation.Method) is { } template ? semantic.Posts(template, Template) : [],
            constructor => Template(constructor) is { } template && semantic.OnlyBuilds(template),
            made => Template(made.Constructor) is { } template ? semantic.Posts(template, Template) : []);
        analysis = (body, program, facts);
        return (program, facts);
    }

    /// <summary>方法体里有没有写这个字段的地方：对它的写入，或按叶子拼出的值。</summary>
    private static bool Writes(ManagedBody body, FieldRef field) => body.Blocks.SelectMany(b => b.Statements).Any(s =>
        s is ManagedStore { Target: var target } && ManagedValues.Walk(target).Any(v => FieldAccessor.FieldOf(v) is { } f && f.Field == field.Field)
        || ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)).SelectMany(ManagedValues.Walk).Any(v => v is ComposedValue composed && composed.Leaves.Any(l => l.Path.Any(f => f.Field == field.Field))));

    /// <summary>锚点上覆盖最多的替换；没有待证访问减少的替换时记下失败原因（次级替换仍返回，由调用者决定是否采纳）。</summary>
    private Replacement? Inline(ManagedBody body, Anchor anchor)
    {
        // 数组的数据区没有自己的候选：取它的方法由包着它的构造或调用找出来。
        if (anchor.Access is ArrayDataValue) return null;
        var composedAccess = anchor.Access as ComposedValue;
        var createdAccess = anchor.Access as NewObjectValue;
        var (field, receiver) = anchor.Access switch
        {
            FieldValue access => (access.Field, access.Receiver.Type),
            StaticFieldValue access => (access.Field, (TypeRef?)null),
            _ when anchor.Call is not null || anchor.Access is ComposedValue or NewObjectValue => ((FieldRef?)null, (TypeRef?)null),
            _ => throw new InvalidOperationException(anchor.Access?.ToString() ?? "null"),
        };
        if (Spent)
        {
            failures.TryAdd(anchor.Pending.Address, Exhausted);
            return null;
        }
        var (program, facts) = Analysis(body);
        var before = Progress(body);
        // 区域要覆盖的语句：待证访问，或使用读入它的局部的语句（与进展的度量一致）。
        var holding = Holding(body);
        // 同类里内联的启动方法：写状态机字段的语句访问得到，不是待证访问，出口取早了它们会留在调用后面。区域要覆盖全部写入，和访问不到时一样。
        var machine = createdAccess is not null && Nearby(createdAccess) && program.Blocks[anchor.Block].Statements[anchor.Index] is ManagedAssignment { Value: NewObjectValue, Target.Variable: var held } ? held : (Variable?)null;
        bool Unfinished(ManagedBody replaced) => machine is { } started && replaced.Blocks.SelectMany(b => b.Statements).OfType<ManagedStore>()
            .Any(s => ManagedValues.Walk(s.Target).Any(v => v is FieldValue { Receiver: LocalValue local } && local.Variable.Equals(started)));
        bool Gains(ManagedBody replaced)
        {
            if (Unfinished(replaced)) return false;
            var after = Progress(DeadPendingReads(replaced));
            return after.Pending < before.Pending || after.Pending == before.Pending && after.Uses < before.Uses;
        }
        bool Covers(TracePoint point) => point.Pending || Program.Uses(program.Blocks[point.Block].Statements[point.Statement]).Any(holding.Contains);
        var prover = Prover();
        var reasons = new List<(string Reason, int Progress)>();
        (ManagedBody Body, (int, int, int) Key, string Form, MethodRef Method, ulong At)? best = null;
        IReadOnlyList<(MethodRef Method, Program Template)> Found(bool loops) => anchor.Call is { } pendingCall
            ? CallCandidates(pendingCall.Invocation.Method, pendingCall.Invocation.Receiver?.Type, loops)
            : createdAccess is not null ? CreatedCandidates(createdAccess, loops).ToArray()
            : composedAccess is not null ? ComposedCandidates(composedAccess, loops) : Candidates(field!, receiver!, loops);
        var candidates = Found(false);
        // 首字符的地址接着交给一次调用：接字符串、转给它的重载（RawText(string) 之于 RawText(char*, char*)）也可能是原来写的那个，先试。
        var taken = field?.DeclaringType.Equals(types.String) == true
            ? program.Blocks[anchor.Block].Statements.Skip(anchor.Index).OfType<ManagedCall>().FirstOrDefault(c => !c.Inlined)?.Invocation : null;
        var forwarding = taken is null ? [] : Wrapping(evidence.CallReferrers(taken.Method, taken.Receiver?.Type, out _), taken.Method, taken.Receiver?.Type);
        candidates = [.. forwarding, .. candidates.Where(c => !forwarding.Any(w => w.Method.Equals(c.Method)))];
        // 值类型的构造函数写它的全部字段：方法体里没有写这个字段的地方时，读取不会来自它。
        if (field is { Field.IsStatic: false } && !anchor.Pending.Write && candidates.Any(c => c.Method.Method.Name == ".ctor") && !Writes(body, field))
            candidates = candidates.Where(c => c.Method.Method.Name != ".ctor").ToArray();
        var label = anchor.Call is { } labelled ? $"调用 {labelled.Invocation.Method.Method.Name}"
            : createdAccess is not null ? $"构造 {createdAccess.Constructor.DeclaringType}"
            : composedAccess is not null ? $"构造 {composedAccess.StructType}" : field!.Field.Name;
        if (InlineTrace.For(caller.Method)) InlineTrace.Write($"  锚点 {label}@0x{anchor.Block:x}:{anchor.Index} 候选 {candidates.Count}：{string.Join("，", candidates.Take(12).Select(c => $"{c.Method.Method.Owner.Name}.{c.Method.Method.Name}"))}");
        // 一处最多用掉剩下步数的四分之一：候选多、模板大的类型里，前几处用光之后，后面连最小的包装也没有步数去试。
        var share = spent + Math.Max(ItemSteps, (budget - spent) / 4);
        // 只由元数据槽见证的候选放在最后，其他来源已有减少待证访问的替换时不再试。它们要全部试完：同一处有几个都成立时分不出是哪一个。
        var plain = best;
        var proven = new List<(MethodRef Method, (int, int, int) Key)>();
        var creating = new List<(MethodRef Method, (int, int, int) Key)>();
        IEnumerable<(MethodRef Method, Program Template)> Witnessed()
        {
            plain = best;
            if (best is { } found && found.Key.Item1 < before.Pending) yield break;
            foreach (var witness in anchor.Call is { } call ? Wrapping(witnesses, call.Invocation.Method, call.Invocation.Receiver?.Type)
                : createdAccess is not null ? Wrapping(witnesses, createdAccess.Constructor, null)
                : field is not null ? Touching(witnesses, field, receiver) : [])
            {
                if (witnessed >= WitnessSteps) yield break;
                if (!candidates.Any(c => c.Method.Equals(witness.Method))) yield return witness;
            }
        }
        // 有环的模板排在没有环的之后：已有减少待证访问的替换时不再试。
        IEnumerable<(MethodRef Method, Program Template)> Looped()
        {
            if (best is { } found && found.Key.Item1 < before.Pending) yield break;
            foreach (var candidate in Found(true)) yield return candidate;
        }
        foreach (var (method, template, exact) in candidates.Select(c => (c.Method, c.Template, false)).Concat(Looped().Select(c => (c.Method, c.Template, false))).Concat(Witnessed().Select(c => (c.Method, c.Template, true))))
        {
            if (Spent || !exact && spent >= share) { reasons.Add((Exhausted, int.MaxValue)); if (Spent) break; continue; }
            var used = spent;
            var candidateReceiver = forwarding.Any(w => w.Method.Equals(method)) ? (method.Method.IsStatic ? null : AnchorReceiverType(taken!.Receiver?.Type, method)) : anchor.Call is null ? (composedAccess is not null ? null : createdAccess is not null ? method.Method.IsStatic || method.Method.Owner.IsValueType && method.Method.Name == ".ctor" ? null : method.DeclaringType : receiver)
                : method.Method.IsStatic ? null : AnchorReceiverType(anchor.Call.Invocation.Receiver?.Type, method);
            // 引用类型的实例构造只能作为构造函数自身的 this/base 初始化调用；普通方法体里不能写成 call Foo..ctor。
            if (method.Method.IsReferenceConstructor
                && !(caller.Method.Name == ".ctor" && !caller.Method.IsStatic
                    && candidateReceiver is not null
                    && anchor.Call?.Invocation.Receiver is ArgumentValue { Index: -1 }))
            {
                reasons.Add(($"{method.Method.Owner.Name}.{method.Method.Name}：引用类型构造函数不能作为普通调用", -1));
                continue;
            }
            var initialized = composedAccess is not null ? method.DeclaringType
                : createdAccess is not null ? createdAccess.Constructor.DeclaringType
                : anchor.Call is null
                ? (receiver is null ? field!.DeclaringType : null)
                : (method.Method.IsStatic && method.DeclaringType.Equals(anchor.Call.Invocation.Method.DeclaringType) ? method.DeclaringType : null);
            var initializedTypes = facts.At(anchor.Block, anchor.Index).Initialized;
            if (evidence.CallFailure(method, candidateReceiver, initialized, initializedTypes) is { } illegal)
            {
                if (InlineTrace.For(caller.Method)) InlineTrace.Write($"  不试 {method}：{illegal}");
                reasons.Add((illegal, -1));
                continue;
            }
            var (nearest, distance) = ((string?)null, -1);
            var reached = -1;
            // 模板的一些判断在起点之前已经做过：继续往前，直到包括全部判断和给出它们的读取。(decided：还有判断在外面；finishing：最早的判断所在的块。)
            var (decided, finishing, size) = (false, (ulong?)null, 0);
            var needed = new HashSet<Variable>();
            var (starts, impossible, uninitialized) = (0, 0, 0);
            var initializes = evidence.Initializes(method);
            // 只转一次手的模板调用的是自己字段上的方法（awaiter.IsCompleted 就是 _value.IsCompleted）：两层一起内联时，折回里面那一层写不出接收者。
            if (template.Forwarded is { } inner && evidence.Opens(inner) && Template(inner) is not null) opened.Add(inner);
            var calls = template.Reach(Any, opened);
            var kept = anchor.Call?.Invocation.Method is { } target && !calls.Any(c => SameMethod(c, target)) && Swallows(template, target) ? target : null;
            if (kept is not null) calls = [.. calls, kept];
            var silent = template.Silent(Any, opened);
            var loops = Loops(template);
            foreach (var (block, index, covered) in loops ? LoopStarts(program, anchor.Block, anchor.Index, s => Possible(s, calls)) : Starts(program, anchor.Block, anchor.Index, template.EventBound(Any, opened), s => Possible(s, calls)))
            {
                starts++;
                // 已有成立的区域时，更远的起点只有多含待证访问、或能包括模板在起点之前做过的判断，才可能更优。
                var extends = covered <= reached;
                var statement = program.Blocks[block].Statements[index];
                // 往前只包括区域里用得到的语句；给别处用的局部赋值是调用方自己的代码，到它为止。
                if (extends && Program.Definitions(statement).Any(v => !needed.Contains(v))) (decided, finishing) = (false, null);
                needed.UnionWith(Program.Uses(statement));
                if (extends && !decided && block != finishing) continue;
                // 模板一定发出事件时，调用方从起点出发的第一个事件要能对应模板的事件。
                if (!silent && program.FirstEventsImpossible(block, index, op => Matchable(op, calls))) { impossible++; continue; }
                // 调用会触发声明类型的初始化时，原代码从起点开始就要有这次初始化：起点处已初始化，或第一个有副作用的操作自己触发。
                if (!evidence.Settled(method, program, facts, block, index)) { uninitialized++; continue; }
                if (Spent || !exact && spent >= share) break;
                if (InlineTrace.For(caller.Method) && traced.Add((body, block, index)))
                {
                    var at = facts.At(block, index);
                    InlineTrace.Write($"  事实 0x{block:x}:{index}（迭代 {facts.Visits}/{program.Blocks.Count} 块） 局部 {string.Join("，", at.Vars.Select(v => $"{v.Key}={v.Value}"))} 存储 {string.Join("，", at.Known.Select(k => $"{k.Key}={k.Value}"))}");
                }
                var started = System.Diagnostics.Stopwatch.GetTimestamp();
                var outcome = Prove(prover, program, facts, block, index, new Candidate(method, template, ReplacementKind.Call) { Exact = exact, Kept = kept, Loops = loops }, Covers, Gains);
                (ManagedBody Body, (int, int, int) Key)? gained = null;
                var typed = outcome.Body is { } replaced ? ReturnedLocals.Widen(replaced, method, types) : null;
                if (outcome.Body is not null && typed is null)
                    outcome = outcome with { Body = null, Failure = $"承接返回值的局部有使用处要求比 {method.Concrete(method.Method.ReturnType)} 更具体的类型" };
                if (typed is not null && Misfit(typed, body, types) is { } misfit) (typed, outcome) = (null, outcome with { Body = null, Failure = misfit });
                if (typed is not null)
                {
                    var next = DeadPendingReads(typed);
                    var after = Progress(next);
                    // 取覆盖最多的区域：剩下的待证访问最少，其次读入的使用最少，再次区域最长。较小的区域会把同一个调用切成片段。
                    if (after.Pending < before.Pending || after.Pending == before.Pending && after.Uses < before.Uses)
                        gained = (next, (after.Pending, after.Uses, -outcome.Progress));
                    else outcome = outcome with { Failure = $"证明成立但待证访问没有减少（{before.Pending}/{before.Uses} → {after.Pending}/{after.Uses}）" };
                }
                InlineTrace.Template(caller.Method, template.Body);
                if (InlineTrace.For(caller.Method))
                    InlineTrace.Write($"  内联 {label}@0x{anchor.Block:x}:{anchor.Index} {method.Method.Owner.Name}.{method.Method.Name} 起点 0x{block:x}:{index} 进度 {outcome.Progress} 步 {outcome.Steps} {System.Diagnostics.Stopwatch.GetElapsedTime(started).TotalMilliseconds:F0} ms（{outcome.Profile}）：{outcome.Failure ?? outcome.Form}");
                foreach (var note in InlineTrace.For(caller.Method) ? outcome.Plans : []) InlineTrace.Write($"    方案 {note}");
                var statements = gained?.Body.Blocks.Sum(b => b.Statements.Count) ?? 0;
                // 往前延伸要让调用方少写语句，否则吞进来的是调用方自己的代码。
                if (extends && statements >= size) continue;
                if (gained is { } g)
                {
                    if (best is null || g.Key.CompareTo(best.Value.Key) is var order && (order < 0 || order == 0 && Wrapped(method) && !Wrapped(best.Value.Method)))
                        best = (g.Body, g.Key, outcome.Form, method, program.Blocks[block].Statements[index].Address);
                    if (exact) proven.Add((method, g.Key));
                    if (ReturnedLocals.Creates(template.Body)) creating.Add((method, g.Key));
                    reached = Math.Max(reached, covered);
                    if (decided && !outcome.Decided) finishing = block;
                    (decided, size) = (outcome.Decided, statements);
                    continue;
                }
                if (outcome.Progress > distance) (nearest, distance) = (outcome.Failure, outcome.Progress);
            }
            nearest ??= uninitialized > 0 ? $"会额外触发 {initializes} 的静态初始化" : starts == 0 ? "没有起点（锚点语句含模板不可能发出的调用）"
                : impossible > 0 ? $"{impossible} 个起点的第一个事件都不能对应模板的事件" : null;
            if (reached < 0 && distance < 0 && InlineTrace.For(caller.Method)) InlineTrace.Write($"  没有证明 {label}@0x{anchor.Block:x}:{anchor.Index} {method}：{nearest}");
            reasons.Add(($"{method.Method.Owner.Name}.{method.Method.Name}：{nearest}", distance));
            if (exact) (witnessed, spent) = (witnessed + spent - used, used);
        }
        // 见证只说明函数里引用过这个实例：同一处还有别的见证覆盖得一样多，就不采用。
        if (best is { } top && proven.Any(p => p.Method.Equals(top.Method))
            && proven.FirstOrDefault(p => !p.Method.Equals(top.Method) && p.Key == top.Key).Method is { } rival)
        {
            reasons.Add(($"{top.Method} 与 {rival} 都成立，分不出是哪一个", int.MaxValue));
            best = plain;
        }
        // 新建同一种对象、写同样字段再返回的方法有两个时（两个方法启动同一个状态机），行为上分不出原来调用的是哪一个。
        if (best is { } made && creating.Any(c => c.Method.Equals(made.Method))
            && creating.FirstOrDefault(c => !c.Method.Equals(made.Method) && c.Key == made.Key).Method is { } twin)
        {
            reasons.Add(($"{made.Method} 与 {twin} 都新建并返回这个对象，分不出是哪一个", int.MaxValue));
            best = null;
        }
        var result = best is { } chosen ? new Replacement(chosen.Body, chosen.Key, chosen.Form, chosen.Method, chosen.At, chosen.Key.Item1 < before.Pending) : null;
        if (result is not { Primary: true })
            failures.TryAdd(anchor.Pending.Address, reasons.Count == 0 ? "没有可作模板的方法"
                : string.Join("；", reasons.OrderByDescending(r => r.Progress).Take(3).Select(r => r.Reason)));
        return result;
    }

    /// <summary>
    /// 替换写出的语句里，值与它放进去的地方不是同一个值类型，或者一边是引用、一边不是。共同执行只看机器上的内容：引用类型实参共用代码的几个实例、
    /// 模板没有读到的实参都比不出差别，写出来的却不是原来的调用。原因说明是哪两种类型；都放得进去时为 null。句柄（ldtoken）按机器上的整数记类型，写出来就是要的那种句柄，不查。
    /// </summary>
    internal static string? Misfit(ManagedBody replaced, ManagedBody original, ManagedTypes types)
    {
        var kept = original.Blocks.SelectMany(b => b.Statements).ToHashSet<ManagedStatement>(ReferenceEqualityComparer.Instance);
        return replaced.Blocks.SelectMany(b => b.Statements).Where(s => !kept.Contains(s)).SelectMany(Places).Where(p => Clash(p.Value, p.Declared))
            .Select(p => $"{p.Value.Type} 的值放不进 {p.Declared}").FirstOrDefault();

        static IEnumerable<(ManagedValue Value, TypeRef Declared)> Places(ManagedStatement statement)
        {
            if (statement is ManagedAssignment assignment) yield return (assignment.Value, assignment.Target.Type);
            var calls = ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk).OfType<NewObjectValue>().Select(n => (n.Constructor, n.Arguments));
            foreach (var (method, arguments) in statement is ManagedCall { Invocation: var made } ? calls.Append((made.Method, made.Arguments)) : calls)
                foreach (var (argument, parameter) in arguments.Zip(method.Method.Parameters)) yield return (argument, method.Concrete(parameter.Type));
        }

        bool Clash(ManagedValue value, TypeRef declared)
        {
            var (from, to) = value.Type is ByRefRef held && declared is ByRefRef wanted ? (held.Element, wanted.Element) : (value.Type, declared);
            if (value is ConstantValue or HoleValue or TypeHandleValue or FieldHandleValue or MethodHandleValue || from is not DefinitionRef && to is not DefinitionRef || from.ContainsGenericParameter() || to.ContainsGenericParameter()) return false;
            return types.Kind(from) == TypeKind.Struct || types.Kind(to) == TypeKind.Struct ? !TypeRefs.SameInstantiation(from, to) : ManagedTypes.IsReferenceType(from) != ManagedTypes.IsReferenceType(to);
        }
    }

    private readonly Dictionary<MethodRef, bool> wrapped = [];

    /// <summary>
    /// 函数引用过的方法里有没有调用它的。几个方法的方法体相同时（OnCompleted 与 UnsafeOnCompleted）行为上分不出是哪一个；
    /// 引用过的 AwaitUnsafeOnCompleted 调用其中一个，说明源码经它走到这里，选那一个外层才折得回来。
    /// </summary>
    private bool Wrapped(MethodRef method) => wrapped.TryGetValue(method, out var known) ? known
        : wrapped[method] = evidence.Witnessed.Any(w => Template(w) is { } template && template.Callees.Any(c => c.Method.Equals(method)));

    private static TypeRef AnchorReceiverType(TypeRef? receiver, MethodRef wrapper)
    {
        if (receiver is ByRefRef byRef) receiver = byRef.Element;
        return receiver ?? wrapper.DeclaringType;
    }

    /// <summary>调用方语句里的调用模板都可能做（或可展开、或是虚调用）。</summary>
    /// <summary>调用方的事件能否对应模板的事件：调用方内联的调用（可展开）、可重写的虚调用、模板可能发出的调用，以及非调用的事件。</summary>
    private static bool Matchable(MicroOp op, HashSet<MethodRef> calls)
    {
        bool In(MethodRef method) => calls.Any(m => m.Equals(method) || Joint.SharedCode(m, method));
        return op switch
        {
            CallOp call => call.Call.Inlined || Program.InitializesClass(call.Call.Invocation) || call.Call.Invocation.Virtual && call.Call.Invocation.Method.Method.IsOverridable || In(call.Call.Invocation.Method),
            ValueEventOp { Node: StaticCallValue value } => value.Inlined || In(value.Method),
            ValueEventOp { Node: NewObjectValue created } => created.Transparent || In(created.Constructor),
            _ => true,
        };
    }

    private static bool Possible(ManagedStatement statement, HashSet<MethodRef> calls) =>
        statement is not ManagedCall { Inlined: false } call || Program.InitializesClass(call.Invocation) || call.Invocation.Virtual && call.Invocation.Method.Method.IsOverridable
        || calls.Any(m => m.Equals(call.Invocation.Method) || Joint.SharedCode(m, call.Invocation.Method)) || MathFunctions.Operation(call.Invocation.Method) is not null;

    private readonly Dictionary<(FieldRef, TypeRef?, bool), IReadOnlyList<(MethodRef, Program)>> candidates = [];

    /// <summary>
    /// 访问该字段的候选模板：共同候选（<see cref="InlineEvidence.Candidates"/>）中方法体提到该字段的非泛型方法；
    /// 值类型的字段另加该类型带参数的构造函数（x = new T(...) 是对 x 的实例调用）。先试含写入的、再按方法体从小到大。
    /// </summary>
    /// <param name="loops">只要有环的模板（<see cref="Looping"/>）；否则只要没有环的。</param>
    private IReadOnlyList<(MethodRef Method, Program Template)> Candidates(FieldRef field, TypeRef? receiver, bool loops = false)
    {
        if (candidates.TryGetValue((field, receiver, loops), out var known)) return known;
        var extra = evidence.FieldReferrers(field, receiver, out var clipped);
        if (clipped > 0 && !loops)
            rules.Add(new(ProofRule, 0, Cpp2CS.Diagnostics.RewriteStatus.Blocked, "candidates-cap",
                $"字段 {field.Field.Owner.FullName}.{field.Field.Name} 的反向候选超过上限 {MemberReferrers.MaxPerMember}，截断 {clipped} 个", null));
        var methods = evidence.Candidates(field, receiver).Where(m => m.MethodArguments.Count == 0 || m.IsClosed);
        if (field.DeclaringType is DefinitionRef owner && types.Kind(owner) == TypeKind.Struct && !field.Field.IsStatic)
            methods = methods.Concat(owner.Definition.Methods.Where(m => m.Name == ".ctor" && m.GenericParameters.Count == 0 && m.Parameters.Count > 0)
                .Select(m => new MethodRef(m, owner.Arguments, [])));
        return candidates[(field, receiver, loops)] = Touching(methods, field, receiver, loops);
    }

    /// <summary>可访问、方法体提到该字段的方法，先含写入的、再按方法体从小到大。</summary>
    private IReadOnlyList<(MethodRef Method, Program Template)> Touching(IEnumerable<MethodRef> methods, FieldRef field, TypeRef? receiver, bool loops = false)
    {
        var found = new List<(MethodRef, Program)>();
        foreach (var method in methods)
        {
            if (method.Method.Name != ".ctor" && !ManagedAccess.Method(types, caller.Method.Owner, method, method.Method.IsStatic ? null : receiver)) continue;
            if ((loops ? Looping(method) : Template(method)) is not { } template) continue;
            var touches = Within(template, m => ManagedAccess.Field(types, m, field, null), p => p.Body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)))
                .SelectMany(ManagedValues.Walk).Any(v => FieldAccessor.FieldOf(v) is { } f && f.Field == field.Field));
            if (touches) found.Add((method, template));
        }
        return found
            .OrderByDescending(f => f.Item2.Body.Blocks.SelectMany(b => b.Statements).Any(s => s is ManagedStore))
            .ThenBy(f => f.Item2.Body.Blocks.Sum(b => b.Statements.Count))
            .ThenBy(f => $"{f.Item1.Method.Owner.FullName}.{f.Item1.Method.Name}", StringComparer.Ordinal).ToArray();
    }

    private readonly Dictionary<(TypeRef, string, bool), IReadOnlyList<(MethodRef Method, Program Template)>> composedCandidates = [];

    /// <summary>结构体值的候选：声明类型上返回同一结构体的静态方法与带参数的构造函数，模板访问该值的某个叶子字段。</summary>
    private IReadOnlyList<(MethodRef Method, Program Template)> ComposedCandidates(ComposedValue composed, bool loops = false) =>
        ComposedCandidates(composed.StructType, composed.Leaves.SelectMany(l => l.Path).Select(f => f.Field).ToHashSet(), loops);

    /// <summary>调用方访问得到、由别的方法启动的状态机：待证的只有新建这一处。</summary>
    private bool Nearby(NewObjectValue created) => ManagedAccess.Method(types, caller.Method.Owner, created.Constructor, null)
        && Cpp2CS.Recovery.Control.IteratorForms.StartedElsewhere(created.Constructor, caller);

    /// <summary>
    /// 不可访问的构造：包装它的方法；构造的是值类型时，还有别的构造函数与工厂方法。只写字段的构造在原生代码里只剩拼出来的值，
    /// 写成哪个构造函数是由值反推的，源码调用的往往是带检查的那一个。
    /// </summary>
    private IEnumerable<(MethodRef Method, Program Template)> CreatedCandidates(NewObjectValue created, bool loops = false)
    {
        // 启动方法写在状态机的名字里，不必恢复整个类来找。
        if (Nearby(created)) return Wrapping(Cpp2CS.Recovery.Control.IteratorForms.Starters(created.Type), created.Constructor, null, loops);
        var wrapping = CallCandidates(created.Constructor, null, loops);
        if (created.Type is not DefinitionRef { Definition.IsValueType: true } structure) return wrapping;
        // 类型转换运算符与工厂方法常常只是包着构造函数，两者都成立时取构造函数。
        return wrapping.Concat(ComposedCandidates(structure, structure.Definition.Fields.Where(f => !f.IsStatic).ToHashSet(), loops)).DistinctBy(c => c.Method)
            .OrderBy(c => c.Method.Method.Name == ".ctor" ? 0 : 1);
    }

    private IReadOnlyList<(MethodRef Method, Program Template)> ComposedCandidates(TypeRef type, HashSet<FieldDef> fields, bool loops = false)
    {
        if (type is not DefinitionRef structure) return [];
        var key = (type, string.Join(",", fields.Select(f => f.Index).OrderBy(i => i)), loops);
        if (composedCandidates.TryGetValue(key, out var known)) return known;
        var found = new List<(MethodRef, Program)>();
        foreach (var definition in structure.Definition.Methods)
        {
            if (definition.GenericParameters.Count != 0 || definition.Name == ".cctor") continue;
            var method = new MethodRef(definition, structure.Arguments, []);
            // 结构体自己的工厂方法构造本类型时不再寻回同类工厂，避免工厂之间互相以对方的模板作证明；构造函数不受限制。
            var produces = definition.Name == ".ctor" ? definition.Parameters.Count > 0
                : definition.IsStatic && structure.Definition != caller.Method.Owner && method.Concrete(definition.ReturnType).Equals(structure);
            if (!produces || method.Method == caller.Method) continue;
            if ((loops ? Looping(method) : Template(method)) is not { } template) continue;
            var touches = template.Body.Blocks.SelectMany(b => b.Statements)
                .SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)).SelectMany(ManagedValues.Walk))
                .Any(v => FieldAccessor.FieldOf(v) is { } f ? fields.Contains(f.Field)
                    : v is ComposedValue c && c.Leaves.Any(l => l.Path.Any(f => fields.Contains(f.Field))));
            if (touches) found.Add((method, template));
        }
        IReadOnlyList<(MethodRef, Program)> sorted = found
            .OrderBy(f => f.Item2.Body.Blocks.Sum(b => b.Statements.Count))
            .ThenBy(f => $"{f.Item1.Method.Owner.FullName}.{f.Item1.Method.Name}", StringComparer.Ordinal).ToArray();
        return composedCandidates[key] = sorted;
    }

    private readonly Dictionary<(MethodRef, TypeRef?, bool), IReadOnlyList<(MethodRef Method, Program Template)>> callCandidates = [];

    /// <summary>包装待证调用的可访问候选：模板存在且方法体里调用目标方法的候选，按方法体大小排序。</summary>
    private IReadOnlyList<(MethodRef Method, Program Template)> CallCandidates(MethodRef target, TypeRef? receiver, bool loops = false)
    {
        if (callCandidates.TryGetValue((target, receiver, loops), out var known)) return known;
        var list = evidence.CallCandidates(target, receiver, out var clipped);
        if (clipped > 0 && !loops)
            rules.Add(new(ProofRule, 0, Cpp2CS.Diagnostics.RewriteStatus.Blocked, "candidates-cap",
                $"方法 {target.Method.Owner.FullName}.{target.Method.Name} 的反向候选超过上限 {MemberReferrers.MaxPerMember}，截断 {clipped} 个", null));
        return callCandidates[(target, receiver, loops)] = Wrapping(list, target, receiver, loops);
    }

    /// <summary>可访问、方法体里调用目标方法（直接、经它自己内联的方法，或已经把目标内联了）的方法，按方法体从小到大。</summary>
    private IReadOnlyList<(MethodRef Method, Program Template)> Wrapping(IEnumerable<MethodRef> methods, MethodRef target, TypeRef? receiver, bool loops = false)
    {
        var found = new List<(MethodRef, Program)>();
        foreach (var method in methods)
        {
            if (method.Method == target.Method || method.Method == caller.Method || (method.MethodArguments.Count > 0 && !method.IsClosed)) continue;
            var accessReceiver = method.Method.IsStatic ? null : (receiver ?? method.DeclaringType);
            if (!ManagedAccess.Method(types, caller.Method.Owner, method, accessReceiver)) continue;
            if ((loops ? Looping(method) : Template(method)) is not { } template) continue;
            if (!Within(template, m => ManagedAccess.Method(types, m.Method.Owner, target, null), p => p.Callees.Any(c => SameMethod(c.Method, target))) && !Swallows(template, target)) continue;
            found.Add((method, template));
        }
        return found
            .OrderBy(f => f.Item2.Body.Blocks.Sum(b => b.Statements.Count))
            .ThenBy(f => $"{f.Item1.Method.Owner.FullName}.{f.Item1.Method.Name}", StringComparer.Ordinal).ToArray();
    }

    private static bool SameMethod(MethodRef a, MethodRef b) =>
        a.Equals(b) || Joint.SharedCode(a, b) || Joint.SameSlot(a.Method, b.Method);

    /// <summary>没有折回的直接调用里，值类型显式实现的接口方法写成受约束的接口调用（<see cref="ManagedInvocation.ThroughInterface"/>）；接口也引用不到时照旧。</summary>
    private ManagedBody Constrained(ManagedBody body) => body with
    {
        Blocks = body.Blocks.Select(b => b with
        {
            Statements = b.Statements.Select(s => s is ManagedCall { Pending: not null } call && !OnTypeArgument(body.Method, call.Invocation) && call.Invocation.ThroughInterface() is { } through
                && ManagedAccess.Method(types, caller.Method.Owner, through.Method, null) && ManagedAccess.Type(types, caller.Method.Owner, through.Constraint!)
                ? call with { Invocation = through, Pending = null } : s).ToArray(),
        }).ToArray(),
    };

    /// <summary>证明未成立的待证调用与构造去掉待证标记，保留原调用并按普通权限检查写出。</summary>
    private static ManagedBody ClearCallAccess(ManagedBody body)
    {
        static ManagedValue Cleared(ManagedValue value)
        {
            var mapped = ManagedValues.Map(value, Cleared);
            return mapped is NewObjectValue { Pending: not null } created ? created with { Pending = null } : mapped;
        }
        return body with
        {
            Blocks = body.Blocks.Select(b => b with
            {
                Statements = b.Statements.Select(s => ManagedValues.Map(s is ManagedCall { Pending: not null } call ? call with { Pending = null } : s, Cleared)).ToArray(),
            }).ToArray(),
        };
    }

    // ---- 构造 ----

    private static (ulong Block, int Index)? PendingCall(ManagedBody body, Variable variable, MethodRef parent)
    {
        foreach (var block in body.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is ManagedCall { Inlined: false, Invocation: { Receiver: LocalValue local } invocation }
                    && local.Variable.Equals(variable) && invocation.Method.Equals(parent))
                    return (block.Address, i);
        return null;
    }

    /// <summary>已经写回 newobj 的对象。写回之后它可能又随外层对象的构造一起收走，方法体里不一定还看得见。</summary>
    private readonly HashSet<Variable> constructed = [];

    /// <summary>
    /// 新对象的全部使用之前必经的、最靠后的一处：对象最晚在这里已经分配。从分配所在的块沿正常的边算，在处理块里分配的也一样；
    /// 没有使用，或者有使用只经异常到达时为 null。
    /// </summary>
    private static (ulong Block, int Index)? FirstUse(Program program, Variable variable, ulong allocation)
    {
        var uses = new Dictionary<ulong, int>();
        foreach (var block in program.Body.Blocks)
            for (var i = 0; i < block.Statements.Count && !uses.ContainsKey(block.Address); i++)
                if (Program.Uses(block.Statements[i]).Contains(variable)) uses.Add(block.Address, i);
        if (uses.Count == 0) return null;
        var dominators = program.Dominators(allocation);
        List<ulong>? shared = null;
        foreach (var block in uses.Keys)
        {
            if (!dominators.ContainsKey(block)) return null;
            var above = new List<ulong> { block };
            while (above[^1] != allocation) above.Add(dominators[above[^1]]);
            shared = shared is null ? above : shared.Where(above.Contains).ToList();
        }
        var nearest = shared![0];
        return (nearest, uses.TryGetValue(nearest, out var index) ? index : program.Blocks[nearest].Statements.Count - 1);
    }

    /// <summary>区域可能的起点：从 at 往前，经支配它的块一直到分配所在的块。构造函数开头先求值的部分（另一个 new、静态字段）在第一次用到对象之前。</summary>
    private static IEnumerable<(ulong Block, int Index)> Before(Program program, (ulong Block, int Index) at, ulong allocation)
    {
        const int limit = 64;
        var dominators = program.Dominators(allocation);
        var count = 0;
        for (var (block, index) = at; ; (block, index) = (dominators[block], program.Blocks[dominators[block]].Statements.Count - 1))
        {
            for (var i = index; i >= 0; i--)
            {
                if (count++ == limit) yield break;
                yield return (block, i);
            }
            if (block == allocation || !dominators.ContainsKey(block)) yield break;
        }
    }

    /// <summary>分配一次之后这个块可能执行好几次：分配在循环外、使用在循环里，不能在这里写 newobj。经处理块绕回来也算。</summary>
    private static bool Repeats(Program program, ulong block, ulong allocation)
    {
        if (block == allocation) return false;
        var pending = new Stack<ulong>([block]);
        var seen = new HashSet<ulong>();
        while (pending.TryPop(out var at))
            foreach (var next in program.Onward(at))
            {
                if (next == block) return true;
                if (next != allocation && seen.Add(next)) pending.Push(next);
            }
        return false;
    }

    /// <summary>原生的分配在方法体里的位置：分配所在的块里第一条不在它之前的语句。写回了的 newobj 按各自分配的先后算。</summary>
    private static (ulong Block, int Index) Allocated(Program program, PendingConstruction pending, IReadOnlyDictionary<Variable, PendingConstruction> all)
    {
        bool Before(ManagedStatement statement) => pending.Earlier.Contains(statement is ManagedAssignment { Target.Variable: var target, Value: NewObjectValue } && all.GetValueOrDefault(target) is { } other && other.Block == pending.Block
            ? other.Allocation : statement.Address);
        var block = pending.Block is { } at && program.Blocks.ContainsKey(at) ? at : program.Entry;
        var statements = program.Blocks[block].Statements;
        return (block, Math.Min(statements.Count - 1, statements.TakeWhile(Before).Count()));
    }

    /// <summary>
    /// 在 start 写 newobj 与在原来的位置分配有什么不同；没有时为 null。替换的证明从 start 开始，看不到分配与 start 之间，也看不到不经过 start 的路径：
    /// 异常去向相同；对象的每次使用之前必经 start，途中抛出的也算；分配一次只构造一次；
    /// 分配会触发静态构造时，两处之间没有能看出先后的操作。
    /// </summary>
    private static string? Misplaced(Program program, EntryFacts facts, Variable variable, PendingConstruction pending, (ulong Block, int Index) allocation, (ulong Block, int Index) start)
    {
        if (program.HandlerOf(allocation.Block)?.HandlerEntry != program.HandlerOf(start.Block)?.HandlerEntry) return "分配与构造的异常去向不同";
        if (Repeats(program, start.Block, allocation.Block)) return "分配一次而构造会做好几次";
        var ahead = start.Block == allocation.Block && start.Index <= allocation.Index;
        if (!ahead && program.UsedWithout(variable, allocation, start)) return "有的路径不经过构造就用到对象";
        if (ClassInitialization.TriggersOnNewObject(pending.Allocated) && !ClassInitialization.ConstructedAtStartup(pending.Allocated.Definition)
            && !facts.At(allocation.Block, allocation.Index).Initialized.Contains(pending.Allocated)
            && !(ahead ? program.Quiet(start, allocation) : program.Quiet(allocation, start))) return $"{pending.Allocated} 的静态构造与途中的操作换了先后";
        return null;
    }

    /// <summary>构造函数里什么也没有，最多调用同样是空的 object 构造函数：内联之后不留痕迹。</summary>
    private static bool LeavesNothing(Program template) => template.Body.Blocks.SelectMany(b => b.Statements)
        .All(s => s is ManagedReturn or ManagedJump || s is ManagedCall { Invocation.Method: { Method.Name: ".ctor", DeclaringType: DefinitionRef { Definition.FullName: "System.Object" } } });

    /// <summary>
    /// 待证构造：分配与分配类型的构造函数内联后剩下的区域，等于某个构造函数的 newobj 时，写成 newobj（透明）。
    /// 区域从分配处开始：新对象在第一次使用之前分配。基类的构造调用看得见时区域必须盖住它；看不见时必须盖住第一次使用。
    /// 都证不出、又有什么也不做的无参构造函数时，内联了它本来就不留痕迹，直接在第一次使用之前或原来分配的地方写 newobj。
    /// </summary>
    private ManagedBody Constructions(ManagedBody body, IReadOnlyDictionary<Variable, PendingConstruction> constructions, Dictionary<Variable, string> failed)
    {
        // 构造函数里又分配别的对象时，里面那个后分配；它先写回 newobj，外面的模板才对得上。所以从后往前认，有一个认出来就把剩下的再试一遍。
        for (var before = body; ; before = body)
        {
            body = Construct(body, constructions, failed);
            if (ReferenceEquals(before, body) || Spent) return body;
        }
    }

    private ManagedBody Construct(ManagedBody body, IReadOnlyDictionary<Variable, PendingConstruction> constructions, Dictionary<Variable, string> failed)
    {
        foreach (var (variable, pending) in constructions.Reverse())
        {
            if (constructed.Contains(variable) || pending.Base is { } parent && PendingCall(body, variable, parent) is null) continue;
            var (program, facts) = Analysis(body);
            var allocation = Allocated(program, pending, constructions);
            var allocated = allocation.Block;
            // 起点：基类构造所在的块里第一次用到对象的地方；更早的块里已经用到时，再从那里试。
            var starts = new List<(ulong Block, int Index)>();
            var called = pending.Base is { } own ? PendingCall(body, variable, own) : null;
            if (called is var (calledBlock, calledIndex)) starts.Add((calledBlock, program.Blocks[calledBlock].Statements.Take(calledIndex + 1).ToList().FindIndex(s => Program.Uses(s).Contains(variable))));
            if (FirstUse(program, variable, allocated) is { } use && !starts.Contains(use)) starts.Add(use);
            // 分配在循环外、第一次使用在循环里：构造在分配所在的块里就做完了，区域从那里算起。
            starts = starts.Select(s => Repeats(program, s.Block, allocated) ? (allocated, program.Blocks[allocated].Statements.Count - 1) : s).Distinct().ToList();
            var anchor = called ?? starts.FirstOrDefault();
            var local = program.LocalOf(variable)!;
            var prover = Prover();
            // 对象上再没有别的构造调用：几条路径各有一次基类构造时，只收进一次不算写回。
            bool Whole(ManagedBody replaced) => !replaced.Blocks.SelectMany(b => b.Statements)
                .Any(s => s is ManagedCall { Invocation: { Method.Method.Name: ".ctor", Receiver: LocalValue receiver } } && receiver.Variable.Equals(variable));
            var reasons = new List<string>();
            var done = false;
            MethodRef? empty = null;
            var superseded = new List<(int Count, Candidate Candidate, ulong Block, int Start)>();
            // 要换写得更全的构造函数时（见 Run）：接着找，都不行时取剩得最少的；构造函数自己引用不到时同样写不出，排在引用得到的后面。
            ((bool Hidden, int Left) Rank, Action Accept)? partial = null;
            foreach (var definition in pending.Allocated.Definition.Methods.Where(m => m.Name == ".ctor" && !m.IsStatic))
            {
                var method = new MethodRef(definition, pending.Allocated.Arguments, []);
                if (Any(method) is not { } template) { reasons.Add(definition.Address == 0 ? "构造函数没有原生代码" : "构造函数不能作模板"); continue; }
                if (pending.Base is null && definition.Parameters.Count == 0 && !template.Cyclic && LeavesNothing(template) && Whole(body) && evidence.CallFailure(method, pending.Allocated, null) is null) { empty = method; continue; }
                string? nearest = starts.Count == 0 ? "说不清对象从哪里开始使用" : null;
                // 内联的构造函数紧接着分配开始，先从那里试；只从第一次用到的地方往前试，构造函数开头的内存屏障会留在 newobj 之前。
                foreach (var (block, start) in starts.SelectMany(s => Before(program, s, allocated)).Prepend(allocation).Take(starts.Count == 0 ? 0 : int.MaxValue).Distinct())
                {
                    if (Spent) { reasons.Add(Exhausted); break; }
                    if (Misplaced(program, facts, variable, pending, allocation, (block, start)) is { } misplaced) { nearest ??= misplaced; continue; }
                    var candidate = new Candidate(method, template, ReplacementKind.Construct, local) { Loops = Loops(template) };
                    var outcome = Try(candidate, block, start);
                    if (outcome.Body is not null) break;
                    if (outcome.Superseded is { } count) superseded.Add((count, candidate with { Superseded = true }, block, start));
                    nearest ??= outcome.Failure;
                }
                if (done) break;
                reasons.Add($"{definition.Name}({definition.Parameters.Count})：{nearest}");
            }
            if (!done) partial?.Accept();
            if (!done && empty is not null)
            {
                // 写在第一次使用之前；那里与原来的分配不一样时，原来在哪里分配就写在哪里。
                var (block, first) = starts.Where(s => Misplaced(program, facts, variable, pending, allocation, s) is null).Append(allocation).First();
                var made = new ManagedAssignment(program.Blocks[block].Statements[first].Address, local, new NewObjectValue(empty, []) { Transparent = true, ProofBody = Template(empty)!.Body });
                body = Adopt(body with { Blocks = body.Blocks.Select(b => b.Address != block ? b : b with { Statements = [.. b.Statements.Take(first), made, .. b.Statements.Skip(first)] }).ToArray() },
                    made.Address, "construct+empty", empty);
                done = true;
            }
            // 没有写入全部对得上的构造函数，才接受只差在写过的位置又被改写的。
            foreach (var (_, candidate, block, start) in superseded.OrderBy(s => s.Count))
            {
                if (done || Spent) break;
                Try(candidate, block, start);
                if (!done) partial?.Accept();
            }
            if (done) constructed.Add(variable);
            else failed[variable] = reasons.Count == 0 ? "没有构造函数" : string.Join("；", reasons.Distinct().Take(3));

            RegionProver.Outcome Try(Candidate candidate, ulong block, int start)
            {
                var (method, template) = (candidate.Method, candidate.Template);
                var outcome = Prove(prover, program, facts, block, start, candidate, point => point.Block == anchor.Block && point.Statement == anchor.Index, Whole, anchor);
                if (InlineTrace.For(caller.Method))
                {
                    InlineTrace.Template(caller.Method, template.Body);
                    InlineTrace.Write($"  构造 {pending.Allocated} {method.Method.Name}({method.Method.Parameters.Count}) 起点 0x{block:x}:{start} 进度 {outcome.Progress} 步 {outcome.Steps}：{outcome.Failure ?? outcome.Form}");
                    foreach (var note in outcome.Plans) InlineTrace.Write($"    方案 {note}");
                }
                if (outcome.Body is { } replaced)
                {
                    void Accept()
                    {
                        body = Adopt(replaced, program.Blocks[block].Statements[start].Address, $"construct+{outcome.Form}", method);
                        done = true;
                    }
                    if (!fuller.Contains(variable)) Accept();
                    else if ((evidence.CallFailure(method, pending.Allocated, null) is not null, LeftWrites(replaced, variable)) is var rank && rank is (false, 0)) Accept();
                    else if (partial is not { } best || rank.CompareTo(best.Rank) < 0) partial = (rank, Accept);
                }
                return outcome;
            }
        }
        return body;
    }

    /// <summary>未证明的构造：基类构造调用与新对象的使用保留缺口。</summary>
    private ManagedBody SealConstructions(ManagedBody body, IReadOnlyDictionary<Variable, PendingConstruction> constructions, Dictionary<Variable, string> failed)
    {
        foreach (var (variable, pending) in constructions)
        {
            if (constructed.Contains(variable) || holes.Any(h => h.Address == pending.Address && h.Reason.StartsWith($"构造 {pending.Allocated} 的构造函数", StringComparison.Ordinal))) continue;
            var call = pending.Base is { } parent ? PendingCall(body, variable, parent) : null;
            if (pending.Base is not null && call is null) continue;
            var reason = $"构造 {pending.Allocated} 的构造函数{(pending.Base is null ? "整个内联了" : $"被内联为 {pending.Base}")}：{failed.GetValueOrDefault(variable) ?? "没有构造函数"}";
            holes.Add(new RecoveryHole(pending.Address, reason));
            if (call is var (block, index)) body = body with
            {
                Blocks = body.Blocks.Select(b => b.Address != block ? b : b with
                {
                    Statements = b.Statements.Select((s, i) => i != index ? s : new ManagedHole(pending.Address, $"构造 {pending.Allocated} 的构造函数被内联", false)).ToArray(),
                }).ToArray(),
            };
            ManagedValue Uninitialized(ManagedValue value) => value is LocalValue local && local.Variable == variable
                ? new HoleValue(reason, local.Type, local.Width) : ManagedValues.Map(value, Uninitialized);
            body = ManagedValues.Map(body, Uninitialized);
        }
        return body;
    }

    /// <summary>
    /// 构造函数中缺少直接基类（或本类）的构造调用：基类构造被内联了。与直接基类某个构造函数等价的区域写成 base(...)；
    /// 更远祖先的构造在比较中按模板展开。
    /// </summary>
    /// <summary>
    /// 构造函数的每条路径恰好调用一次本类或直接基类的构造函数：替换后对 this 调用的更上层祖先的构造函数（被内联的父类构造留下的）
    /// 必须已被区域吸收，否则 this 会被初始化两次。
    /// </summary>
    private static bool Single(ManagedBody replaced)
    {
        if (replaced.Method.DeclaringType is not DefinitionRef owner || owner.Definition.BaseType?.Substitute(owner.Arguments, []) is not DefinitionRef parent) return true;
        return !replaced.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Invocation is { Method.Method.Name: ".ctor", Receiver: ArgumentValue { Index: -1 } }
            && !c.Invocation.Method.DeclaringType.Equals(parent) && !c.Invocation.Method.DeclaringType.Equals(owner));
    }

    private ManagedBody BaseConstructor(ManagedBody body)
    {
        if (body.Method.Method is not { Name: ".ctor", IsStatic: false, Owner.IsValueType: false }
            || body.Method.DeclaringType is not DefinitionRef owner
            || owner.Definition.BaseType?.Substitute(owner.Arguments, []) is not DefinitionRef parent) return body;
        if (body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Invocation is { Method.Method.Name: ".ctor", Receiver: ArgumentValue { Index: -1 } }
            && (c.Invocation.Method.DeclaringType.Equals(parent) || c.Invocation.Method.DeclaringType.Equals(owner)))) return body;
        if (parent.Definition.FullName == "System.Object") return EmptyBaseConstructor(body, parent);
        var (program, facts) = Analysis(body);
        var prover = Prover();
        var starts = new List<(ulong, int)>();
        var current = program.Entry;
        var visited = new HashSet<ulong>();
        while (visited.Add(current) && starts.Count < 48)
        {
            starts.AddRange(Enumerable.Range(0, program.Blocks[current].Statements.Count).Select(i => (current, i)));
            if (program.Blocks[current].Statements[^1] is not ManagedJump { Edge.Target: var next }) break;
            current = next;
        }
        var candidates = parent.Definition.Methods.Where(m => m.Name == ".ctor" && !m.IsStatic).Select(m => new MethodRef(m, parent.Arguments, []))
            .Where(m => evidence.CallFailure(m, new ArgumentValue(-1, owner, 64).Type, null) is null)
            .SelectMany(m => Any(m) is { } template ? starts.Select(s => (Candidate: new Candidate(m, template, ReplacementKind.BaseConstructor) { Loops = Loops(template) }, Start: s)) : []);
        // 先找写入全部对得上的；都没有时，才接受只差在写过的位置又被改写的。
        var superseded = new List<(int Count, Candidate Candidate, (ulong, int) Start)>();
        return Search(candidates) ?? Search(superseded.OrderBy(s => s.Count).Select(s => (s.Candidate, s.Start)).ToArray()) ?? body;

        ManagedBody? Search(IEnumerable<(Candidate Candidate, (ulong, int) Start)> tries)
        {
            foreach (var (candidate, (block, index)) in tries)
            {
                if (Spent) return null;
                var (method, template) = (candidate.Method, candidate.Template);
                var outcome = Prove(prover, program, facts, block, index, candidate, _ => true, Single);
                if (InlineTrace.For(caller.Method))
                {
                    InlineTrace.Template(caller.Method, template.Body);
                    InlineTrace.Write($"  基类构造 {parent} {method.Method.Parameters.Count} 起点 0x{block:x}:{index} 进度 {outcome.Progress} 步 {outcome.Steps}：{outcome.Failure ?? outcome.Form}");
                    foreach (var note in outcome.Plans) InlineTrace.Write($"    方案 {note}");
                }
                if (outcome.Body is { } replaced) return Adopt(replaced, program.Blocks[block].Statements[index].Address, $"base+{outcome.Form}", method);
                if (outcome.Superseded is { } count) superseded.Add((count, candidate with { Superseded = true }, (block, index)));
            }
            return null;
        }
    }

    /// <summary>object 的构造函数什么也不做，内联之后不留痕迹：在入口补上对它的调用。入口还会再走到时补在那里就不止一次。</summary>
    private ManagedBody EmptyBaseConstructor(ManagedBody body, DefinitionRef parent)
    {
        if (parent.Definition.Methods.FirstOrDefault(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters.Count == 0) is not { } definition) return body;
        var method = new MethodRef(definition, [], []);
        var entry = body.Blocks[0];
        if (Template(method) is not { } template || !LeavesNothing(template)
            || body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Edges).Any(e => e.Target == entry.Address)) return body;
        var call = new ManagedCall(entry.Address, new ManagedInvocation(method, new ArgumentValue(-1, body.Method.DeclaringType, 64), [], false), null) { Inlined = true, ProofBody = template.Body };
        return Adopt(body with { Blocks = [entry with { Statements = [call, .. entry.Statements] }, .. body.Blocks.Skip(1)] }, entry.Address, "base+empty", method);
    }

    // ---- 访问器与值类型构造 ----

    private readonly Dictionary<(FieldRef, TypeRef, bool, TypeRef?), FieldAccessor?> accessors = [];
    private readonly Dictionary<(FieldRef, TypeRef, bool, TypeRef?), string> accessorFailures = [];

    /// <summary>候选方法按语义摘要恰为该字段的读取（getter）或写入（setter），且调用合法。</summary>
    public FieldAccessor? Accessor(FieldRef field, TypeRef valueType, bool write, TypeRef? receiver)
    {
        var key = (field, valueType, write, receiver);
        if (accessors.TryGetValue(key, out var known)) return known;
        accessors[key] = null;
        var owner = (DefinitionRef)field.DeclaringType;
        var isStatic = field.Field.IsStatic;
        FieldAccessor? found = null;
        var reasons = new List<string>();
        foreach (var method in evidence.Candidates(field, receiver))
        {
            var definition = method.Method;
            var receiverParameter = definition.IsStatic && !isStatic;
            var shape = write
                ? definition.Parameters.Count == 1 && ManagedTypes.IsVoid(definition.ReturnType) && definition.IsStatic == isStatic
                : !ManagedTypes.IsVoid(definition.ReturnType) && (receiverParameter
                    ? ManagedTypes.IsReferenceType(owner) && definition.Parameters.Count == 1 && method.Concrete(definition.Parameters[0].Type).Equals(owner)
                    : definition.Parameters.Count == 0 && definition.IsStatic == isStatic);
            if (!shape) continue;
            var declared = method.Concrete(write ? definition.Parameters[0].Type : definition.ReturnType);
            var compatible = declared.Equals(valueType)
                || !write && (types.WideningInteger(valueType, declared) || types.Kind(valueType) == TypeKind.Int && declared.Equals(types.Boolean)
                    || ManagedTypes.IsReferenceType(valueType) && ManagedTypes.IsReferenceType(declared) && types.IsAssignable(valueType, declared));
            if (!compatible) continue;
            if (evidence.CallFailure(method, receiver, isStatic ? field.DeclaringType : null) is { } illegal) { reasons.Add(illegal); continue; }
            // 没有通过发布核对的方法只能以发布体为依据，不退回按库约定给出的访问器。
            if (replaced?.ContainsKey(method) == true && Template(method) is null) continue;
            if (Template(method) is not { } template)
            {
                // 总被内联的库访问器：方法体按库的源码给出；自动属性的访问器按编译器的生成方式给出。
                if (!receiverParameter && (LibraryAccessors.IsAutoProperty(definition, field.Field, write) || !write && LibraryAccessors.IsRead(definition, field.Field)))
                {
                    found = new FieldAccessor(method, field, valueType, types.ValueWidth(valueType), write);
                    break;
                }
                reasons.Add(method.Method == caller.Method ? $"{definition.Name} 是调用方自身"
                    : summaries(method) is null ? $"{definition.Name} 没有原生入口" : $"{definition.Name} 不能作模板");
                continue;
            }
            var kind = semantic.IsAccessor(template, field, write, receiverParameter, declared);
            if (kind == TemplateSummaries.AccessorKind.None) { reasons.Add($"{definition.Name} 不是单一字段访问"); continue; }
            found = new FieldAccessor(method, field, valueType, types.ValueWidth(valueType), write) { BoolTest = kind == TemplateSummaries.AccessorKind.BoolTest, ProofBody = template.Body };
            break;
        }
        accessorFailures[key] = reasons.Count == 0 ? "没有签名匹配的方法" : string.Join("；", reasons.Distinct().Take(3));
        return accessors[key] = found;
    }

    /// <summary>待证访问中有访问器的换成对访问器的调用（表达式级替换）；其余保持待证，并记下访问器失败的原因。</summary>
    private ManagedBody ResolveAccessors(ManagedBody body)
    {
        // 值类型的访问器在调用点触发声明类型的初始化，原生代码内联之后只剩字段读写。这次初始化原来不在这里时，原来的调用也不在这里
        // （读出的值先存着，检查和使用都在后面），照样写成访问器会让静态构造提前运行。
        var original = body;
        var (block, index) = (0UL, 0);
        bool Settled(FieldAccessor accessor)
        {
            var (program, facts) = Analysis(original);
            return evidence.Settled(accessor.Method, program, facts, block, index);
        }
        ManagedBody Each(ManagedBody source, Func<ManagedStatement, ManagedStatement> rewrite) => source with
        {
            Blocks = source.Blocks.Select(b => b with { Statements = b.Statements.Select((s, i) => { (block, index) = (b.Address, i); return rewrite(s); }).ToArray() }).ToArray(),
        };
        // 布尔测试访问器只在与零比较的位置替换：对整数字段 x，(x != 0) 的布尔值与 0 比较和 x 与 0 比较同义。
        ManagedValue BooleanOperand(ManagedValue operand)
        {
            var (field, type, receiver) = operand switch
            {
                FieldValue { Pending: { Write: false } } f => (f.Field, f.Type, f.Receiver.Type),
                StaticFieldValue { Pending: { Write: false } } f => (f.Field, f.Type, (TypeRef?)null),
                _ => ((FieldRef?)null, (TypeRef?)null, (TypeRef?)null),
            };
            if (field is null || type is null) return operand;
            return Accessor(field, type, false, receiver) is { BoolTest: true } accessor && Settled(accessor)
                ? operand switch
                {
                    FieldValue f => f with { Accessor = accessor, Pending = null },
                    StaticFieldValue sf => sf with { Accessor = accessor, Pending = null },
                    _ => operand,
                } : operand;
        }
        ManagedValue RewriteComparisons(ManagedValue value)
        {
            value = ManagedValues.Map(value, RewriteComparisons);
            if (value is ComparisonValue { Condition: Cond.Eq or Cond.Ne } comparison)
            {
                static bool Zero(ManagedValue operand) => operand is ConstantValue { Bits: 0 };
                var left = Zero(comparison.Right) ? BooleanOperand(comparison.Left) : comparison.Left;
                var right = Zero(comparison.Left) ? BooleanOperand(comparison.Right) : comparison.Right;
                if (!ReferenceEquals(left, comparison.Left) || !ReferenceEquals(right, comparison.Right))
                    value = comparison with { Left = left, Right = right };
            }
            return value;
        }
        body = Each(body, s => ManagedValues.Map(s, RewriteComparisons));
        // 取地址要的是存储本身，访问器只给得出内容：保持待证，由内联的逆去找取这个地址的方法。
        ManagedValue Storage(ManagedValue value) => value switch
        {
            FieldValue field when types.Kind(field.Receiver.Type) == TypeKind.Struct => field with { Receiver = Storage(field.Receiver) },
            _ => ManagedValues.Map(value, child => Resolve(child, false)),
        };
        ManagedValue Resolve(ManagedValue value, bool target)
        {
            if (value is AddressValue address) return address with { Target = Storage(address.Target) };
            value = ManagedValues.Map(value, child => Resolve(child, false));
            return value switch
            {
                FieldValue { Pending: { } pending } field when pending.Write == target =>
                    Accessor(field.Field, field.Type, pending.Write, field.Receiver.Type) is { } accessor && !(accessor.BoolTest && !target)
                        ? Settled(accessor) ? field with { Accessor = accessor, Pending = null }
                            : field with { Pending = pending with { Reason = $"{pending.Reason}，{accessor.Method.Method.Name} 会在这里多触发一次类初始化" } }
                        : field with { Pending = WithAccessorFailure(pending, field.Field, field.Type, field.Receiver.Type) },
                StaticFieldValue { Pending: { } pending } field when pending.Write == target =>
                    Accessor(field.Field, field.Type, pending.Write, null) is { } accessor && !(accessor.BoolTest && !target)
                        ? field with { Accessor = accessor, Pending = null }
                        : field with { Pending = WithAccessorFailure(pending, field.Field, field.Type, null) },
                _ => value,
            };
        }
        return Each(body, s => ManagedValues.Map(s, v => Resolve(v, false), t => Resolve(t, true)));
    }

    private PendingAccess WithAccessorFailure(PendingAccess pending, FieldRef field, TypeRef type, TypeRef? receiver) =>
        pending with { Reason = $"{pending.Reason}，没有可证明的访问器（{accessorFailures.GetValueOrDefault((field, type, pending.Write, receiver))}）" };

    public bool CanConstructValue(DefinitionRef structure) => semantic.CanConstructValue(structure, Template);

    public ValueConstruction? ProveValueConstruction(DefinitionRef structure, IReadOnlyList<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves) =>
        semantic.Prove(structure, leaves, Template);

    // ---- 收尾 ----

    /// <summary>
    /// 结果不再使用的待证读取只剩接收者为空时的异常：写成原位置的判空（或保留接收者的求值）。
    /// 读的可以是待证字段里内嵌的结构体的一个字段；中间隔着对象引用时还要对它判空，不在此列。
    /// </summary>
    private ManagedBody DeadPendingReads(ManagedBody body)
    {
        var used = body.Blocks.SelectMany(b => b.Statements).SelectMany(Program.Uses).ToHashSet();
        var nullConstructor = new MethodRef(types.Corlib("System.NullReferenceException").Definition.Methods
            .Single(m => m.Name == ".ctor" && m.Parameters.Count == 0), [], []);
        ManagedStatement Rewrite(ManagedStatement statement)
        {
            if (statement is not ManagedAssignment { Target: var target, Value: FieldValue field } || used.Contains(target.Variable)) return statement;
            while (field is { Pending: null, Accessor: null, Receiver: FieldValue outer } && types.Kind(outer.Type) == TypeKind.Struct) field = outer;
            if (field.Pending is null) return statement;
            var receiver = field.Receiver;
            if (ManagedTypes.IsReferenceType(receiver.Type))
                return new ManagedCheck(statement.Address, new ComparisonValue(Cond.Eq, receiver, new ConstantValue(0, receiver.Type, 64), types.Boolean), nullConstructor);
            if (receiver.Type is ByRefRef reference) receiver = new IndirectValue(receiver, reference.Element, types.ValueWidth(reference.Element));
            return new ManagedAssignment(statement.Address, NewLocal(receiver.Type), receiver);
        }
        return body with { Blocks = body.Blocks.Select(b => b with { Statements = b.Statements.Select(Rewrite).ToArray() }).ToArray() };
    }

    /// <summary>显式布局中不可访问字段的一段位片恰是另一个可访问字段时，读的是同一块存储，写成那个字段。</summary>
    private ManagedBody OverlaidReads(ManagedBody body)
    {
        static (FieldValue Field, int Shift)? Slice(ManagedValue value, int width) => value switch
        {
            FieldValue { Pending: not null } field => (field, 0),
            BinaryValue { Op: BinOp.And, Left: var left, Right: ConstantValue mask } when width < 64 && (mask.Bits & ((1UL << width) - 1)) == (1UL << width) - 1 => Slice(left, width),
            BinaryValue { Op: BinOp.LShr, Left: FieldValue { Pending: not null } field, Right: ConstantValue shift } => (field, (int)shift.Bits),
            _ => null,
        };
        ManagedValue Visit(ManagedValue value)
        {
            if (value is ConversionValue { Kind: ConvKind.Truncate } truncate && Slice(truncate.Operand, truncate.Width) is var (field, shift)
                && field.Field.DeclaringType is DefinitionRef owner && types.Kind(owner) == TypeKind.Struct
                && types.Fields(owner).FirstOrDefault(f => f.Path[0].Equals(field.Field)) is { } whole
                && types.Project(owner, whole.Bit + shift, truncate.Width) is { Path: [var other] } overlaid && !other.Equals(field.Field)
                && overlaid.Type.Equals(truncate.Type) && evidence.Accessible(other, field.Receiver.Type))
                return new FieldValue(field.Receiver, other, truncate.Type, truncate.Width);
            return ManagedValues.Map(value, Visit);
        }
        return ManagedValues.Map(body, Visit);
    }

    /// <summary>
    /// 泛型定义的方法体取自共享实例，类型里可能还留着共享实参 object。按原生代码直接写出的访问不经过证明，
    /// 调用方有类型形参、而字段所在的类型以 object 作类型实参时不直接写出。
    /// </summary>
    internal static bool SharedArgument(MethodRef caller, params TypeRef[] types)
    {
        if (caller.Method.Owner.GenericParameters.Count == 0 && caller.Method.GenericParameters.Count == 0) return false;
        static bool Mentions(TypeRef type) => type switch
        {
            DefinitionRef d => d.Arguments.Any(a => a is DefinitionRef { Definition.FullName: "System.Object" } || Mentions(a)),
            ArrayRef a => Mentions(a.Element),
            ByRefRef r => Mentions(r.Element),
            PointerRef p => Mentions(p.Element),
            _ => false,
        };
        return types.Any(Mentions);
    }

    // 被撤回的调用保留原字段操作，跨程序集访问仍由 ILVerify 判定。
    public bool Retain(FieldRef field) => retained?.Contains(field) == true;
    private bool Direct(FieldRef field) => (field.Field.Owner.Assembly == caller.Method.Owner.Assembly || Retain(field))
        && !SharedArgument(caller, field.DeclaringType);

    private ManagedValue? Unfold(ManagedValue value) => value switch
    {
        FieldValue field when Direct(field.Field)
            => field with { Pending = null, Unfolded = true },
        StaticFieldValue field when Direct(field.Field)
            => field with { Pending = null, Unfolded = true },
        _ => null,
    };

    private string Reason(PendingAccess pending) =>
        $"{pending.Reason}，也不在可证明的内联方法体中{(failures.TryGetValue(pending.Address, out var failure) ? $"；内联证明：{failure}" : "")}";

    /// <summary>
    /// fixed 语句取字符串首字符的地址，原生代码里只是对象地址加固定偏移。字段引用不到、又没有折回时，写成公开方法取的引用（<see cref="UnsafeMethods.StringSpan"/>）：
    /// 地址相同，空引用同样在这里抛出。两次调用要放在语句之前，所以只处理必定求值、语句里没有别的效果的。
    /// </summary>
    private ManagedBody StringReferences(ManagedBody body)
    {
        FieldValue? First(ManagedValue value) => value is AddressValue { Target: FieldValue { Pending.Write: false, Accessor: null, Receiver: LocalValue or ArgumentValue
            or FieldValue { Pending: null, Accessor: null, Receiver: LocalValue or ArgumentValue } } field } && field.Field is { DeclaringType: var owner, Field.Type: PrimitiveRef { Name: "char" } or DefinitionRef { Definition: { Namespace: "System", Name: "Char" } } } && owner.Equals(types.String) ? field : null;
        // 前面的求值最多抛同样的空引用，提前取地址看不出区别。
        bool Plain(ManagedValue value) => !ManagedValues.Walk(value).Any(v => v is ChoiceValue or BooleanValue)
            && ManagedEffects.Value(value, v => First(v) is null ? null : EffectSummary.None) is var effect
            && (effect.Kinds & ~EffectKind.Read) == 0 && (effect.Exceptions & ~ExceptionEffect.NullReference) == 0;
        // 取的引用对空引用会抛出，原生代码只算出一个地址，取地址不算解引用：之前判过空，或接着没有别的效果就解引用它时，两者才一样。
        ManagedValue Loaded(ManagedValue value) => value is AddressValue { Target: FieldValue } ? new ConstantValue(0, value.Type, 64) : ManagedValues.Map(value, Loaded);
        bool Checked(ManagedBlock block, int index, ManagedValue text)
        {
            if (Analysis(body).Facts.At(block.Address, index).NotNull(text)) return true;
            foreach (var next in block.Statements.Skip(index))
            {
                if (!ManagedValues.Of(next).All(Plain)) return false;
                if (EntryFacts.Dereferenced(ManagedValues.Map(next, Loaded)).Contains(text)) return true;
                if (next is not ManagedAssignment { Target: var target } || ManagedValues.Walk(text).Contains(target)) return false;
            }
            return false;
        }
        IEnumerable<ManagedStatement> Written(ManagedBlock block, ManagedStatement statement, int index)
        {
            var found = ManagedValues.Of(statement).SelectMany(ManagedValues.Walk).Where(v => First(v) is not null).Distinct().ToArray();
            if (found.Length == 0 || UnsafeMethods.StringSpan(types, caller.Method.Owner) is not var (span, reference) || !ManagedValues.Of(statement).All(Plain) || !found.All(v => Checked(block, index, First(v)!.Receiver))) return [statement];
            var output = new List<ManagedStatement>();
            var written = new Dictionary<ManagedValue, ManagedValue>();
            foreach (var value in found)
            {
                var (field, at) = (First(value)!, statement.Address);
                var view = NewLocal(span.Method.ReturnType);
                var place = NewLocal(value.Type);
                output.Add(new ManagedCall(at, new ManagedInvocation(span, null, [field.Receiver, new ConstantValue(0, types.Int32, 32), new StringLengthValue(field.Receiver, types.Int32)], false), view) { Inlined = true });
                output.Add(new ManagedCall(at, new ManagedInvocation(reference, null, [view], false), place) { Inlined = true });
                written[value] = place;
                rules.Add(new(UnfoldedRule, field.Pending!.Address, Cpp2CS.Diagnostics.RewriteStatus.Applied, "string-span", Reason(field.Pending), null));
            }
            ManagedValue Replace(ManagedValue value) => written.TryGetValue(value, out var place) ? place : ManagedValues.Map(value, Replace);
            return [.. output, ManagedValues.Map(statement, Replace)];
        }
        return body with { Blocks = body.Blocks.Select(b => b with { Statements = b.Statements.SelectMany((s, i) => Written(b, s, i)).ToArray() }).ToArray() };
    }

    /// <summary>未证明的访问按原生代码保留或记洞。</summary>
    private ManagedBody Seal(ManagedBody body)
    {
        body = StringReferences(body);
        ManagedValue Visit(ManagedValue value)
        {
            // 只有已标记为 Unfolded（同程序集或发布回退）的只读结构体组成才保持按叶子写出；未证明的跨程序集组成转为洞。
            if (value is ComposedValue { Pending: not null } composed)
            {
                var composedReason = Reason(composed.Pending);
                if (composed.Unfolded)
                {
                    var code = composed.Leaves.SelectMany(l => l.Path).Any(Retain) ? "publication-leaves" : "same-assembly-leaves";
                    rules.Add(new Cpp2CS.Diagnostics.RuleTrace(UnfoldedRule, composed.Pending.Address, Cpp2CS.Diagnostics.RewriteStatus.Applied, code, composedReason, null));
                    return composed with { Pending = null };
                }
                holes.Add(new RecoveryHole(composed.Pending.Address, composedReason));
                return new HoleValue(composedReason, composed.Type, composed.Width);
            }
            // 写入经过的不可访问值类型字段没有证明：取不到它的地址，经过它的整个位置是洞。
            if (PendingOf(value) is null && ManagedValues.Walk(value).OfType<AddressValue>().Select(a => a.Target)
                .OfType<FieldValue>().FirstOrDefault(f => f.Pending is { Write: true } && Unfold(f) is null) is { Pending: { } through })
            {
                var throughReason = Reason(through);
                holes.Add(new RecoveryHole(through.Address, throughReason));
                return new HoleValue(throughReason, value.Type, value.Width);
            }
            if (PendingOf(value) is { } pending)
            {
                var reason = Reason(pending);
                if (Unfold(value) is { } direct)
                {
                    var code = Retain(FieldAccessor.FieldOf(value)!) ? "publication" : "same-assembly";
                    rules.Add(new Cpp2CS.Diagnostics.RuleTrace(UnfoldedRule, pending.Address, Cpp2CS.Diagnostics.RewriteStatus.Applied, code, reason, null));
                    return ManagedValues.Map(direct, Visit);
                }
                holes.Add(new RecoveryHole(pending.Address, reason));
                return new HoleValue(reason, value.Type, value.Width);
            }
            return ManagedValues.Map(value, Visit);
        }
        return ManagedValues.Map(body, Visit);
    }
}

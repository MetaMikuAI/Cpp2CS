using System.Collections.Concurrent;
using Cpp2CS.Calls;
using Cpp2CS.Diagnostics;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Shape;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery;

/// <summary>一次方法分析的各层产物，供下降与检查使用。</summary>
public sealed record MethodAnalysis(MethodRef Method, ulong Entry, MachineSignature Signature, MachineFunction Function,
    IdiomResult Idioms, MemoryLayout Memory, ValueModel Values)
{
    internal EdgeTrace? Trace { get; init; }
    internal MethodEnvironment Environment { get; init; } = null!;
    internal IReadOnlyDictionary<CallSite, MethodRef>? ConstructorInputs { get; init; }
    internal MethodRef? ConstructorInput(Call call) => ConstructorInputs?.GetValueOrDefault(call.Site);

    /// <summary>路径拆分复制的合流块数。</summary>
    public int Splits { get; init; }
    /// <summary>直接调用代码折叠候选的核对与消歧结果。</summary>
    internal IReadOnlyDictionary<CallSite, CallBinding> FoldedCalls { get; init; } = new Dictionary<CallSite, CallBinding>();
    /// <summary>下降时发现折叠决胜选的结构体构造，结果却要原样用作另一种结构体的调用点。</summary>
    internal List<(CallSite Site, DefinitionRef Wanted)> Misused { get; } = [];

    /// <summary>
    /// 按下降时看到的去向改选构造：每处的去向是同一种结构体，它的构造恰好有一个也说得通、机器签名又相同。每个调用点只改选一次。
    /// 改选之后不再有矛盾，就是各处去向都原样合它的类型，算证据定下；仍有矛盾照旧留洞。原来的次序里已经用过别的证据，
    /// 或者候选是保底留下的，去向就只是互相矛盾的几条之一，照改选的写出而封顶。
    /// </summary>
    internal MethodAnalysis? Reselect(IManagedAbi abi)
    {
        var chosen = new Dictionary<CallSite, CallBinding>();
        foreach (var uses in Misused.GroupBy(m => m.Site, m => m.Wanted))
        {
            if (!FoldedCalls.TryGetValue(uses.Key, out var binding) || binding is not { Method: { } current, SurvivingCandidates: { } candidates, Layer2Rule: not ByDestination }
                || uses.Any(w => !TypeRefs.SameInstantiation(w, uses.First()))
                || candidates.Where(c => c.Method is { Name: ".ctor", IsStatic: false } && TypeRefs.SameInstantiation(c.DeclaringType, uses.First())).ToArray() is not [var fit]
                || abi.Machine(current, out _) is not { } before || abi.Machine(fit, out _) is not { } after || !CallShapes.SameShape(before, after)) return null;
            var disputed = binding.Layer1Fallbacks is not null || binding.Tier == FoldTier.Settled || binding.Layer2Rule?.Split('>').Any(rule => rule is "MethodInfo" or "内容" or "同槽") == true;
            chosen.Add(uses.Key, binding with
            {
                Method = fit, FoldedAmbiguous = disputed, Tier = disputed ? FoldTier.Ambiguous : FoldTier.Settled, Reason = disputed ? FoldTier.AmbiguousNote : FoldTier.SettledNote,
                Layer2Rule = ByDestination, SurvivingIndices = null,
            });
        }
        if (chosen.Count == 0) return null;
        var function = Function.Copy(call => chosen.TryGetValue(call.Site, out var binding) ? call with { Resolved = binding.Method } : call);
        return new MethodAnalysis(Method, Entry, Signature, function, Idioms, Memory, ValueModel.Build(function, Environment))
        {
            Environment = Environment, Splits = Splits, Trace = Trace,
            FoldedCalls = FoldedCalls.ToDictionary(p => p.Key, p => chosen.GetValueOrDefault(p.Key) ?? p.Value),
        };
    }

    private const string ByDestination = "构造结果的去向";
}

/// <summary>
/// 单个托管方法的恢复入口：签名 → 提升 → L2 → 符号值 → 类型 → 下降。
/// 实例不是线程安全的，并行时每个线程各用一个。
/// </summary>
public sealed class MethodDecompiler
{
    private readonly ProgramFacts facts;
    private readonly ManagedTypes types;
    private readonly FunctionLifter lifter;
    private readonly IdiomRewriter rewriter;
    private readonly IManagedAbi abi;
    private readonly CallShapes shapes;
    private readonly NativeMethodFacts native;
    /// <summary>顶层（允许查反向候选）已完成的恢复，可以跨线程共用。</summary>
    private readonly ConcurrentDictionary<MethodRequest, MethodRecoveryResult> finished;
    /// <summary>摘要（禁止查反向候选）已完成的恢复，可以跨线程共用；与顶层缓存严格隔离。</summary>
    private readonly ConcurrentDictionary<MethodRequest, MethodRecoveryResult> summaryFinished;
    /// <summary>本线程恢复中的方法（值为 null），以及依赖递归截断、只在本线程有效的结果。</summary>
    private readonly Dictionary<MethodRequest, MethodRecoveryResult?> summaries = [];
    /// <summary>读到 <see cref="summaries"/> 的次数。一次恢复期间没有增加，结果才可以放进缓存。</summary>
    private int cuts;
    private int summaryDepth;
    private MethodEntries? entries;

    public MethodDecompiler(ProgramFacts facts, ManagedTypes types,
        ConcurrentDictionary<MethodRequest, MethodRecoveryResult>? finished = null,
        ConcurrentDictionary<MethodRequest, MethodRecoveryResult>? summaryFinished = null)
    {
        this.facts = facts;
        this.types = types;
        this.finished = finished ?? [];
        this.summaryFinished = summaryFinished ?? [];
        lifter = new FunctionLifter(facts) { InlinesClosures = true };
        rewriter = new IdiomRewriter(facts) { RecoverUnusedInputs = true, Without = facts.Options.WithoutRules ?? new HashSet<string>() };
        abi = facts.Abi;
        shapes = new CallShapes(facts, abi, rewriter.UnusedInput, readsStack: rewriter.NativeCallees.ReadsStack);
        native = new NativeMethodFacts(facts, lifter, rewriter);
    }

    public ManagedTypes Types => types;
    public ProgramFacts Facts => facts;
    public CallShapes Shapes => shapes;

    public MethodRecoveryResult Recover(MethodRef method, ulong entry) => Reused(method, entry);

    /// <summary>恢复泛型类型或泛型方法的封闭实例，方法体以封闭类型表达。</summary>
    public MethodRecoveryResult RecoverInstance(MethodRef method, ulong entry) => Reused(method, entry);

    /// <summary>从已知原生实例恢复开放泛型体：类型参数带上实例的原生绑定，输出保留类型参数。</summary>
    public MethodRecoveryResult RecoverShared(MethodRef instance, ulong entry) => Reused(BindShared(instance, entry), entry);

    private MethodRecoveryResult Reused(MethodRef method, ulong entry)
    {
        var allowReferrers = summaryDepth == 0;
        var cache = allowReferrers ? finished : summaryFinished;
        var request = new MethodRequest(method, entry, RecoveryMode.Instance);
        if (cache.TryGetValue(request, out var known)) return known;
        var before = cuts;
        var savedDepth = summaryDepth;
        try
        {
            var result = Declaration(method, entry) ?? PlatformInvoke(method, entry) ?? Run(method, entry, allowReferrers: allowReferrers);
            if (cuts == before) cache.TryAdd(request, result);
            return result;
        }
        finally
        {
            summaryDepth = savedDepth;
        }
    }

    /// <summary>开放泛型的托管身份及当前入口提供的原生布局见证。</summary>
    public MethodRef BindShared(MethodRef instance, ulong entry)
    {
        var open = MethodRef.Open(instance.Method);
        return open with
        {
            TypeArguments = open.TypeArguments.Zip(instance.TypeArguments, Bind).ToArray(),
            MethodArguments = open.MethodArguments.Zip(instance.MethodArguments, Bind).ToArray(),
        };
        TypeRef Bind(TypeRef parameter, TypeRef actual) => parameter is GenericParameterRef g
            ? g with
            {
                Binding = new(FieldLayouts.IsFullyShared(actual) ? NativeBindingKind.Shared
                    : ManagedTypes.IsReferenceType(actual) ? NativeBindingKind.Reference
                    : types.Kind(actual) == TypeKind.Struct ? NativeBindingKind.Aggregate : NativeBindingKind.Scalar, actual, entry)
            } : parameter;
    }

    private static MethodRecoveryResult? Declaration(MethodRef method, ulong entry) =>
        (method.Method.ImplAttributes & System.Reflection.MethodImplAttributes.InternalCall) != 0
            ? new(method, entry, null, []) { Declaration = RuntimeDeclarationKind.InternalCall }
            : DelegateFacts.IsRuntimeMethod(method.Method)
                ? new(method, entry, null, []) { Declaration = RuntimeDeclarationKind.Delegate } : null;

    /// <summary>extern 方法没有 CIL 方法体，原生入口只是解析并转发的桩：结果是一条带库名与入口的声明。</summary>
    private MethodRecoveryResult? PlatformInvoke(MethodRef method, ulong entry)
    {
        if ((method.Method.Attributes & System.Reflection.MethodAttributes.PinvokeImpl) == 0) return null;
        var lifted = lifter.Lift(entry, null, null, simplify: true, promoteFrameSlots: false);
        if (!lifted.Succeeded) return new(method, entry, null, [new(entry, $"提升 {lifted.Errors[0]}")]);
        var idioms = rewriter.Run(lifted.Function, method);
        var effects = new CallMemoryEffects(shapes.Of, abi);
        MethodRecoveryResult result = PlatformInvokeStub.Read(lifted.Function, facts.Model.Image, effects) is { } import
            ? new(method, entry, null, []) { Declaration = RuntimeDeclarationKind.PlatformInvoke, PlatformImport = import }
            : new(method, entry, null, [new(entry, "运行时 P/Invoke 桩的描述符不能识别")]);
        return facts.Options.Diagnostics.PassHits ? result with { Passes = idioms.Passes } : result;
    }

    internal IReadOnlyList<NativeMethodEntry> Instances(MethodDef method) => (entries ??= new MethodEntries(facts, types)).Instances(method);

    // 发布约束只对本次输出有效，重证结果不能进入按原生入口复用的模板缓存。
    internal MethodRecoveryResult Reprove(MethodRecoveryResult original, IReadOnlyDictionary<MethodRef, ReplacedTemplate> replaced) =>
        SourceForm(Run(original.Method, original.Entry, replaced, allowReferrers: summaryDepth == 0));

    /// <summary>实例的两份方法体整体相符，见 <see cref="InlineProof.Agrees(ManagedBody, ManagedBody)"/>。</summary>
    internal bool Agrees(NativeMethodEntry entry, ManagedBody left, ManagedBody right) =>
        new InlineProof(types, entry.Instance, m => Template(m, entry.Address), InlineEvidence.For(facts, types, entry.Instance, entry.Address, Summary, [], outermost: false))
            .Agrees(left with { Method = entry.Instance }, right with { Method = entry.Instance });

    private MethodRecoveryResult Run(MethodRef method, ulong entry, IReadOnlyDictionary<MethodRef, ReplacedTemplate>? replaced = null, bool allowReferrers = false)
    {
        List<PassStep>? passes = facts.Options.Diagnostics.PassHits ? [] : null;
        var waist = new List<Cpp2CS.Diagnostics.WaistViolation>();
        MethodRecoveryResult result = Analyze(method, entry, null, passes, waist: waist).TryGet(out var analysis, out var failure)
            ? Lower(analysis, types, facts, Summary, m => Template(m, entry), replaced, allowReferrers: allowReferrers) with { Rejections = Attribution(analysis.Idioms) }
            : new(method, entry, null, [new(failure.Address, failure.Reason)]);
        result = result with { Waist = waist };
        return passes is null ? result : result with { Passes = passes };
    }

    /// <summary>L2 留下的归因线索：证明被拒绝的规则，以及没有归一的运行时痕迹。</summary>
    private static Cpp2CS.Diagnostics.RuleRejection[] Attribution(IdiomResult idioms) => idioms.Rejections
        .Concat(idioms.Residuals.Select(r => new Cpp2CS.Diagnostics.RuleRejection("residual", r.Address, r.Category))).ToArray();

    /// <summary>类型与下降。</summary>
    public MethodRecoveryResult Lower(MethodAnalysis analysis) => Lower(analysis, types, facts, Summary, m => Template(m, analysis.Entry), allowReferrers: summaryDepth == 0);

    internal static MethodRecoveryResult Lower(MethodAnalysis analysis, ManagedTypes types, ProgramFacts facts,
        Func<MethodRef, MethodRecoveryResult?> summary, Func<MethodRef, MethodRecoveryResult?> template,
        IReadOnlyDictionary<MethodRef, ReplacedTemplate>? replaced = null, bool allowReferrers = false)
    {
        var result = LowerOnce(analysis, types, facts, summary, template, replaced, allowReferrers);
        return result.Body is null && analysis.Reselect(facts.Abi) is { } again ? Lower(again, types, facts, summary, template, replaced, allowReferrers) : result;
    }

    private static MethodRecoveryResult LowerOnce(MethodAnalysis analysis, ManagedTypes types, ProgramFacts facts,
        Func<MethodRef, MethodRecoveryResult?> summary, Func<MethodRef, MethodRecoveryResult?> template,
        IReadOnlyDictionary<MethodRef, ReplacedTemplate>? replaced, bool allowReferrers)
    {
        var oracle = new TypeOracle(types, facts, analysis.Method, analysis.Environment.Shape, analysis.Values, analysis.Memory);
        var uses = new TypeUseAnalysis(analysis, oracle).Run();
        if (uses.State != TypeSolveState.Stable)
            return new(analysis.Method, analysis.Entry, null, [new(analysis.Entry,
                uses.State == TypeSolveState.Cycle ? "类型 φ 类型求解循环" : "类型 φ 类型求解超过预算")]);
        var referenced = analysis.Function.Blocks.SelectMany(b => b.Statements).SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk)
            .OfType<Symbol>().Where(s => s.Kind == SymbolKind.Method).Select(s => (MethodRef)s.Value).Distinct().ToArray();
        var fields = InlineEvidence.For(facts, types, analysis.Method, analysis.Entry, summary, referenced, allowReferrers);
        MethodRecoveryResult Attempt(MethodAnalysis input) =>
            Prove(input, oracle, uses, fields, new InlineProof(types, input.Method, template, fields, replaced));
        var pending = analysis.FoldedCalls.Where(p => p.Value.ConstructorInputs.Count > 0).ToArray();
        if (pending.Length == 0) return Attempt(analysis);

        // 联合执行按确切的事件身份比较。每种祖先假设只进入临时下降，不写入 Resolved 或类型解。
        const int maxTrials = 32;
        var trials = 1;
        foreach (var site in pending)
        {
            if (site.Value.ConstructorInputs.Count > maxTrials / trials)
                return new(analysis.Method, analysis.Entry, null, [new(analysis.Entry, "构造 内联证明候选组合超过预算")]);
            trials *= site.Value.ConstructorInputs.Count;
        }

        MethodRecoveryResult? firstFailure = null, proved = null;
        for (var trial = 0; trial < trials; trial++)
        {
            var inputs = new Dictionary<CallSite, MethodRef>();
            var index = trial;
            foreach (var site in pending)
            {
                var candidates = site.Value.ConstructorInputs;
                inputs.Add(site.Key, candidates[index % candidates.Count]);
                index /= candidates.Count;
            }
            var result = Attempt(analysis with { ConstructorInputs = inputs });
            if (result.Body is null) { firstFailure ??= result; continue; }
            if (proved is not null)
                return new(analysis.Method, analysis.Entry, null, [new(analysis.Entry, "构造 多组祖先调用均能通过内联证明")])
                    { Calls = result.Calls };
            proved = result;
        }
        return proved ?? firstFailure!;
    }

    private static MethodRecoveryResult Prove(MethodAnalysis analysis, TypeOracle oracle, TypeUsePlan uses, InlineEvidence fields, InlineProof templates)
    {
        var types = oracle.Types;
        var lowered = BodyBuilder.Build(analysis, oracle, uses, fields, templates);
        if (lowered.Body is null) return new(analysis.Method, analysis.Entry, null, lowered.Holes);
        var recovered = templates.Run(lowered.Body, lowered.Constructions, lowered.NextLocal, unwritable: lowered.Holes.Count > 0);
        analysis.Trace?.Managed("inline", recovered.Body);
        var body = ConstrainedReceivers.Run(ReferenceViews.Run(LeafCopies.Run(LocalCoalescing.Run(recovered.Body), types), types), types);
        analysis.Trace?.Managed("locals", body);
        var holes = lowered.Holes.Concat(recovered.Holes).DistinctBy(h => (h.Address, h.Reason)).ToArray();
        return holes.Length == 0
            ? new(analysis.Method, analysis.Entry, body, [])
            {
                Rules = recovered.Rules,
                Calls = lowered.Calls,
                HasAmbiguousFoldedCall = lowered.HasAmbiguousFoldedCall,
            }
            : new(analysis.Method, analysis.Entry, null, holes)
            {
                Partial = body,
                Rules = recovered.Rules,
                Calls = lowered.Calls,
                HasAmbiguousFoldedCall = lowered.HasAmbiguousFoldedCall,
            };
    }

    /// <summary>写出的方法体还原成源码编译器的形态；内联证明用的方法体不经过这一步。</summary>
    public MethodRecoveryResult SourceForm(MethodRecoveryResult result)
    {
        var formed = ControlForm(result);
        if (formed.Body is not { } body) return formed;
        if (result.Body is { } original && !ReferenceEquals(body, original))
            formed = formed with { CallsBeforeSourceForm = ManagedValues.BoundCalls(original).ToArray() };
        body = ParameterCasts.Run(BoxedReceivers.Run(body), types);
        if (!ReferenceEquals(body, formed.Body)) formed = formed with { Body = body };
        var shared = SharedValues.Run(body, types, out var extracted);
        body.Trace?.Managed("shared", shared);
        return extracted == 0 ? formed
            : formed with { Body = shared, Rules = [.. formed.Rules, new RuleTrace("shared.values", formed.Entry, RewriteStatus.Applied, "extracted", null, null)] };
    }

    private MethodRecoveryResult ControlForm(MethodRecoveryResult result)
    {
        if (result.Body is not { } body) return result;
        // 转换先认一次：后面的改写会把合流处的返回分到各路上去；另有一些要等改写过才成形。
        var cast = ParameterCasts.Run(body, types);
        var merged = AsReceivers.Run(cast);
        if (!ReferenceEquals(merged, cast)) result = result with { Rules = [.. result.Rules, new RuleTrace("as.receivers", result.Entry, RewriteStatus.Applied, "merged", null, null)] };
        var form = AsyncForms.Run(merged, types, Summary, Definition, out var rejected);
        if (rejected is not null) return result with { Rules = [.. result.Rules, new RuleTrace("async.form", result.Entry, RewriteStatus.Blocked, rejected, null, null)] };
        form = IteratorForms.Run(form, types.Boolean, method => Summary(method)?.Body, out rejected);
        if (rejected is null)
        {
            body.Trace?.Managed("forms", form);
            var joined = JoinCopies.Run(form, out var rewrites);
            body.Trace?.Managed("join", joined);
            return rewrites == 0 ? result with { Body = joined }
                : result with { Body = joined, Rules = [.. result.Rules, new RuleTrace("join.copies", result.Entry, RewriteStatus.Applied, "copied", null, null)] };
        }
        return result with { Rules = [.. result.Rules, new RuleTrace("iterator.form", result.Entry, RewriteStatus.Blocked, rejected, null, null)] };
    }

    private MethodRecoveryResult? Definition(MethodDef method)
    {
        entries ??= new MethodEntries(facts, types);
        return entries.ForDefinition(method) is { } target ? new RecoveryTarget(target.Instance, target.Address).Lowered(this) : null;
    }

    /// <summary>写出定义：使用统一索引选择的原生见证；实例模板分析仍走 Summary。</summary>
    public MethodRecoveryResult RecoverDefinition(MethodDef definition)
    {
        entries ??= new MethodEntries(facts, types);
        if (entries.ForDefinition(definition) is not { } target)
            return new(MethodRef.Open(definition), 0, null, [new(0, "依赖 定义没有原生见证")]);
        return new RecoveryTarget(target.Instance, target.Address).Recover(this);
    }

    /// <summary>
    /// 另一个方法自身原生代码的恢复结果，作为内联证明的依据。入口取自方法实例索引（泛型实例可取共享实现）；
    /// 按方法、入口与原生布局绑定缓存；递归恢复中的方法返回 null，调用方的结果因此依赖进入递归的位置，只留在本线程。
    /// </summary>
    public MethodRecoveryResult? Summary(MethodRef method)
    {
        entries ??= new MethodEntries(facts, types);
        var entry = entries.Of(method);
        if (entry == 0) return null;
        var request = new MethodRequest(method, entry, RecoveryMode.Instance);
        if (summaries.TryGetValue(request, out var local))
        {
            cuts++;
            return local;
        }
        if (summaryFinished.TryGetValue(request, out var known)) return known;
        summaries[request] = null;
        var before = cuts;
        summaryDepth++;
        MethodRecoveryResult? result = null;
        try
        {
            result = Reused(method, entry);
            return result;
        }
        finally
        {
            summaryDepth--;
            if (result is null || cuts == before) summaries.Remove(request);
            else summaries[request] = result;
        }
    }

    /// <summary>
    /// 内联证明的模板：只取已完成、没有读到递归截断的摘要结果。发布前另行核对所选定义体。
    /// 用了模板 B 的 A 若也已完成，B 必在 A 之前完成，因此模板的使用关系无环（写出的程序不会因证明而多出递归）。
    /// 读到递归中的方法照常记为截断。
    /// </summary>
    public MethodRecoveryResult? Template(MethodRef method)
    {
        if (Summary(method) is null) return null;
        var request = new MethodRequest(method, entries!.Of(method), RecoveryMode.Instance);
        return summaryFinished.GetValueOrDefault(request);
    }

    /// <summary>
    /// 恢复 caller 时用的模板。候选之间互相引用的类型里，方法的摘要大多读到递归截断，没有完成的结果；这时用它自己的原生代码下降出来的方法体，
    /// 里面没有折回的调用，语义与完成的结果相同，也不依赖从哪里进入递归。
    /// 只用原生代码比 caller 短的：caller 内联了它，还有自己的代码。这样用出来的关系按长度递减，
    /// 与完成的结果合在一起仍然无环；这里已经记了截断，用过它的 caller 不会成为别人的完成结果。
    /// </summary>
    private MethodRecoveryResult? Template(MethodRef method, ulong caller)
    {
        if (Template(method) is { } finished) return finished;
        var entry = entries!.Of(method);
        if (entry == 0) return Substituted(method);
        if (Length(entry) >= Length(caller)) return null;
        var request = new MethodRequest(method, entry, RecoveryMode.Instance);
        if (!unproved.TryGetValue(request, out var body))
            unproved[request] = body = Analyze(method, entry, null, null).TryGet(out var analysis, out _) ? Lower(analysis, types, facts, _ => null, _ => null) : null;
        return body;
        ulong Length(ulong at) => facts.Code.At(at)?.Size ?? 0;
    }

    private readonly Dictionary<MethodRequest, MethodRecoveryResult?> unproved = [];

    /// <summary>
    /// 这个实例没有自己的原生代码：用到它的地方都内联了，编译器没有留下单独的一份（元素是结构体的 List&lt;S&gt;.Add）。
    /// 写出的定义取自别的实例，按这个实例的实参代入之后，正是折回的调用将要执行的代码，以它为模板。
    /// </summary>
    internal MethodRecoveryResult? Substituted(MethodRef method)
    {
        if (!method.IsClosed || method.TypeArguments.Count + method.MethodArguments.Count == 0 || (entries ??= new MethodEntries(facts, types)).ForDefinition(method.Method) is not { } witness) return null;
        if (substituted.TryGetValue(method, out var known)) return known;
        if (Template(BindShared(witness.Instance, witness.Address))?.Body is not { } definition || TypeConditions.Instance(definition, method, types) is not { } body) return null;
        return substituted[method] = new(method, witness.Address, body, []);
    }

    private readonly Dictionary<MethodRef, MethodRecoveryResult> substituted = [];

    internal static Func<Variable> FreshTemporaries(MachineFunction function)
    {
        var next = SizedTemporaries(function);
        return () => next(64);
    }

    internal static Func<int, Variable> SizedTemporaries(MachineFunction function)
    {
        var next = function.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
            { Define d => new[] { d.Target }, Phi p => [p.Target], Call c => c.Defines.OfType<Variable>(), _ => [] })
            .Concat(function.Dead.Select(d => d.Define.Target)).Where(v => v.Storage.Bank == Bank.Temp)
            .Select(v => v.Storage.Index).DefaultIfEmpty(-1).Max() + 1;
        return width => new Variable(new Storage(Bank.Temp, next++, width), 1);
    }

    /// <summary>委托根的类型：委托常与结构体的其他字段一起放在宽寄存器里，取低位的根按值的位片定型。</summary>
    private static Func<Expr, TypeRef?> RootType(TypeOracle oracle, ValueModel values) => e => e switch
    {
        Use { Width: var width, Variable: var variable } when width < variable.Width => oracle.TypeOf(values.Syms.Slice(values.Of(variable), 0, width)),
        Use use => oracle.TypeOf(values.Of(use.Variable)),
        _ => null,
    };

    /// <summary>运行到符号值为止的各层。</summary>
    public RecoveryResult<MethodAnalysis> Analyze(MethodRef method, ulong entry) => Analyze(method, entry, null);

    /// <summary>重新提升的轮数上限：每轮至少多解析一张跳转表，表的目标里可能还有下一张表。</summary>
    private const int MaxTableRounds = 8;

    /// <param name="tableCounts">前几遍在 SSA 上证明了上界、而提升时没能解析的跳转表：跳转地址到表项个数。</param>
    private RecoveryResult<MethodAnalysis> Analyze(MethodRef method, ulong entry, IReadOnlyDictionary<ulong, int>? tableCounts,
        List<PassStep>? passes = null, int tableRound = 0, List<Cpp2CS.Diagnostics.WaistViolation>? waist = null)
    {
        if (abi.Machine(method, out var problem) is not { } signature)
            return RecoveryDiagnostics.Fail(entry, $"签名 {problem}", rule: "Prepare");
        if (facts.Code.At(entry) is { } range && facts.Exceptions.UnsupportedReason(range) is { } unsupported)
            return RecoveryDiagnostics.Fail(entry, unsupported, rule: "Exceptions");
        var returnPieces = signature.Return is { Transfer: Transfer.Value } ret
            ? ret.Pieces.Select(p => new ReturnPiece(p.Offset, new Read(p.Register, p.Width))).ToArray() : null;
        var lifted = lifter.Lift(entry, null, returnPieces, simplify: true, promoteFrameSlots: false, tableCounts);
        if (!lifted.Succeeded)
            return RecoveryDiagnostics.Fail(entry, $"提升 {lifted.Errors[0]}", rule: "Prepare");
        var function = lifted.Function;
        // 补全跳转表之后重新分析，以最后一遍为准。
        waist?.Clear();
        waist?.AddRange(Machine.Ssa.WaistCheck.Run(function));
        var diagnostics = facts.Options.Diagnostics;
        var trace = diagnostics.EdgeTrace.Contains(entry) ? new EdgeTrace(diagnostics, entry) : null;
        trace?.Machine("lift", function);
        // 失败前的改写和跳转表补全引起的重新分析都属于这个目标。
        var idioms = rewriter.Run(function, method, passes);
        bool Rule(string name, Func<bool> apply) => rewriter.Rule(name, function, idioms.Passes, apply);
        trace?.Machine("idioms", function);
        if (idioms.Errors.Count > 0)
            return RecoveryDiagnostics.Fail(entry, $"L2 {idioms.Errors[0]}", rule: "Prepare");
        GenericContext.Instantiate(function, method);
        CleanupCalls.Run(function, address => facts.Helpers.At(address)?.Kind == HelperKind.Unknown
            ? native.CleanupThunk(address, method.Method.Owner) : null, abi.Convention);
        ExceptionNormalization.Run(function, facts.Exceptions, facts.ExceptionWrapperWithoutDestructor);
        var environment = new MethodEnvironment(method, signature, shapes);
        trace?.Machine("normalize", function);
        var successors = new NativeSuccessors(function);
        var splits = PathSplitting.Run(function, f => ValueModel.Build(f, environment),
            v => new TypeOracle(types, facts, method, environment.Shape, v), lifter.Calls, successors.Labels, f => rewriter.RecognizeSplitTypeChecks(f, idioms.Passes), trace);
        trace?.Machine("split", function);
        if (successors.CheckSplit(function) is { } mismatch)
            return RecoveryDiagnostics.Fail(mismatch.Address, mismatch.Reason, rule: "ControlFlow");
        Rule("checked.synthetic", () => CheckedClassValues.RefineSyntheticCasts(function));
        StackMethodInfo.Attach(function, environment.Shape, abi, (target, offset) => rewriter.NativeCallees.ConsumesMethodInfo(target, offset, rewriter.CallEffects));
        // 分派在内存提升之前解析，使经指针的调用效果有签名可依。
        var preliminary = ValueModel.Build(function, environment);
        var untyped = new TypeOracle(types, facts, method, environment.Shape, preliminary);
        DispatchResolution.Run(function, preliminary, untyped);
        if (FieldReads.Run(function, preliminary, untyped, SizedTemporaries(function)) && Cpp2CS.Machine.Ssa.Lowering.Cleanup(function) is [var readError, ..])
            return RecoveryDiagnostics.Fail(entry, $"L2 {readError}", rule: "FieldReads");
        // 每轮从稳定输入构建分析图，只累积已证明的调用目标，不回滚生产语句和 SSA。
        var prepared = function;
        var targets = new Dictionary<CallSite, DispatchResolution.Target>();
        var foldedCalls = new Dictionary<CallSite, CallBinding>();
        var constructorSignatures = new Dictionary<CallSite, MachineSignature>();
        var tieBreakDone = false;
        MemoryLayout layout;
        while (true)
        {
            function = prepared.Copy(call => targets.TryGetValue(call.Site, out var target) ? target.Apply(call) : call);
            environment = new MethodEnvironment(method, signature, shapes);
            CallShape PromotionShape(Call call) => environment.PromotionShape(call, constructorSignatures);
            if (!MemoryPromotion.Run(function, signature, constructorSignatures.Count == 0 ? environment.Shape : PromotionShape,
                abi, lifter.Calls, lifter.Machine.Convention.StackPointer, idioms.MethodInfoHomes).TryGet(out layout, out var memoryFailure))
                return memoryFailure;
            // 保存槽到这里才换成存进去的对象时，它同样受先前类型检查的支配。
            if ((rewriter.ResolvePromotedMetadata(function, idioms.Passes, method) | rewriter.RecognizePromotedCopies(function, idioms.Passes) | Rule("checked.synthetic", () => CheckedClassValues.RefineSyntheticCasts(function))) && Cpp2CS.Machine.Ssa.Lowering.Cleanup(function) is [var promotedError, ..])
                return RecoveryDiagnostics.Fail(entry, $"L2 {promotedError}", rule: "PromotedMetadata");
            environment.Layout = layout;
            var promoted = ValueModel.Build(function, environment);
            var promotedOracle = new TypeOracle(types, facts, method, environment.Shape, promoted, layout);
            var discovered = DispatchResolution.Find(function, promoted, promotedOracle).ToDictionary();
            Rule("delegates@discover", () =>
            {
                var found = DelegateCallNormalizer.Discover(facts, function, RootType(promotedOracle, promoted)).ToArray();
                foreach (var (site, invoke) in found) discovered.TryAdd(site, new(invoke, Exact: false));
                return found.Length > 0;
            });
            var pendingFolded = function.Blocks.SelectMany(b => b.Statements).OfType<Call>()
                .Where(c => c is { Op: null, Resolved: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const } && environment.Shape(c).IsFolded)
                .ToArray();
            if (pendingFolded.Length > 0)
            {
                var snapshot = new MethodAnalysis(method, entry, signature, function, idioms, layout, promoted) { Environment = environment };
                new TypeUseAnalysis(snapshot, promotedOracle).Run();
                foreach (var call in pendingFolded)
                {
                    var binding = promotedOracle.Binding(call);
                    foldedCalls[call.Site] = binding;
                    if (binding.Method is { } unique)
                        discovered.TryAdd(call.Site, new(unique, Exact: false));
                }
            }
            if (discovered.Count == 0)
            {
                // 混合签名会保守地把栈实参区视为可读。核对后若只剩同一机器签名，按该签名重新提升一次。
                var refined = false;
                foreach (var call in pendingFolded)
                    if (environment.Shape(call).Signature is null && !constructorSignatures.ContainsKey(call.Site)
                        && environment.ConstructorSignature(foldedCalls[call.Site]) is { } common)
                    {
                        constructorSignatures.Add(call.Site, common);
                        refined = true;
                    }
                if (refined) continue;
                if (!tieBreakDone && pendingFolded.Length > 0)
                {
                    tieBreakDone = true;
                    foreach (var (call, resolved) in promotedOracle.ResolveFoldedTieBreaks(pendingFolded))
                    {
                        foldedCalls[call.Site] = resolved;
                        if (resolved.Method is { } chosen)
                            discovered.TryAdd(call.Site, new(chosen, Exact: false));
                    }
                    if (discovered.Count > 0)
                    {
                        foreach (var (site, target) in discovered) targets.Add(site, target);
                        continue;
                    }
                }
                break;
            }
            foreach (var (site, target) in discovered) targets.Add(site, target);
        }
        trace?.Machine("promote", function);
        // 活动异常栈的长度字段提升之后才是 SSA 值：栈顶可以按路径求出。读取换掉、下标地址的定义清理掉之后，下一轮才能确认 push 没人读。
        for (var round = 0; round < 3 && Rule("exception.stack@promoted", () => ExceptionStackValues.TopValues(function, new CallMemoryEffects(environment.Shape, abi, settled: true), FreshTemporaries(function), layout) | ExceptionStackValues.Run(function, layout)); round++)
        {
            var errors = Cpp2CS.Machine.Ssa.Lowering.Cleanup(function);
            if (errors.Count > 0) return RecoveryDiagnostics.Fail(entry, $"L2 {errors[0]}", rule: "ExceptionStack");
        }
        // 栈深是常量的路径上，push 与 top() 的下标在提升之后才折叠，读写落在提升时没有单元的固定帧槽上。
        if (Rule("exception.stack@promoted", () => ExceptionStackValues.FixedSlots(function, layout, new CallMemoryEffects(environment.Shape, abi, settled: true), abi.Convention.PrivateHomeRange(abi.DataLayout),
            offset => MethodEnvironment.ResolveFrame(signature, abi, offset))))
        {
            var errors = Cpp2CS.Machine.Ssa.Lowering.Cleanup(function);
            if (errors.Count > 0) return RecoveryDiagnostics.Fail(entry, $"L2 {errors[0]}", rule: "ExceptionStack");
        }
        // 帧提升消去异常值的栈副本后，落地跳板可能才成为纯传值链。
        if (Rule("stack.guard", () => StackGuardNormalizer.Run(function, facts.RuntimeLayout, facts.Machine.StackGuard)))
        {
            var errors = Cpp2CS.Machine.Ssa.Lowering.Cleanup(function);
            if (errors.Count > 0) return RecoveryDiagnostics.Fail(entry, $"L2 {errors[0]}", rule: "StackGuard");
        }
        trace?.Machine("stack", function);
        ExceptionNormalization.Run(function, facts.Exceptions, facts.ExceptionWrapperWithoutDestructor);
        trace?.Machine("handlers", function);
        environment.Layout = layout;
        var values = ValueModel.Build(function, environment);
        var oracle = new TypeOracle(types, facts, method, environment.Shape, values, layout);
        if (Rule("delegates@promoted", () => DelegateCallNormalizer.Run(facts, function, idioms, RootType(oracle, values))))
            values = ValueModel.Build(function, environment);
        // 提升时看不出上界的跳转表被当成了尾调用；SSA 上证明了上界时带着表项数重新提升，表的目标成为本函数的块。
        // 新块里可能还有这样的表，直到没有新表为止。
        if (tableRound < MaxTableRounds && JumpTableCounts(function, values) is var counts && counts.Keys.Any(k => tableCounts?.ContainsKey(k) != true))
        {
            foreach (var (address, count) in tableCounts ?? new Dictionary<ulong, int>()) counts.TryAdd(address, count);
            return Analyze(method, entry, counts, passes, tableRound + 1, waist);
        }
        return new MethodAnalysis(method, entry, signature, function, idioms, layout, values)
        {
            Environment = environment,
            Splits = splits,
            Trace = trace,
            FoldedCalls = foldedCalls,
        };
    }

    /// <summary>
    /// 尾间接调用的目标是只读查表折成的选择链 Select(i == 0, t0, Select(i == 1, t1, … t(n-1)))（ReadOnlyDataNormalizer 只在证明了 i &lt; n 时这样写），
    /// 返回调用地址到 n。表尾几项目标相同时选择链会化简，n 少算这几项，由提升时按表补上。i 自己也是查表得来的时候，跳转按里面那张表的下标，n 是里面那张的项数。
    /// </summary>
    private static Dictionary<ulong, int> JumpTableCounts(MachineFunction function, ValueModel values)
    {
        var counts = new Dictionary<ulong, int>();
        foreach (var call in function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Where(c => c.Kind == CallKind.TailIndirect))
            if (values.Operands(call) is [var target, ..] && Chain(target) is { } count) counts[call.Address] = count;
        return counts;

        // 目标里只能有一条选择链，否则说不清是哪张表的项数。
        static int? Chain(Sym target)
        {
            var pending = new Stack<Sym>([target]);
            OpSym? found = null;
            while (pending.TryPop(out var next))
                switch (SymTable.Resolve(next))
                {
                    case OpSym { Op.Kind: OperatorKind.Select } select:
                        if (found is not null && !ReferenceEquals(found, select)) return null;
                        found = select;
                        break;
                    case OpSym op: foreach (var argument in op.Args) pending.Push(argument); break;
                    case ConcatSym concat: foreach (var part in concat.Parts) pending.Push(part); break;
                    case SliceSym slice: pending.Push(slice.Base); break;
                }
            return found is null ? null : Length(found);
        }

        static int? Length(Sym chain)
        {
            Sym? index = null;
            var k = 0;
            while (SymTable.Resolve(chain) is OpSym { Op.Kind: OperatorKind.Select, Args: [var condition, var cell, var rest] })
            {
                if (SymTable.Resolve(condition) is not OpSym { Op.Kind: OperatorKind.Compare, Args: [var compared, var bound] } test || test.Op.Cond != Cond.Eq
                    || SymTable.Resolve(bound) is not ConstSym { Value: var value } || value != (ulong)k || SymTable.Resolve(cell) is not ConstSym) return null;
                var selector = SymTable.Resolve(compared);
                if (index is null) index = selector;
                else if (!index.Equals(selector)) return null;
                k++;
                chain = rest;
            }
            if (k == 0 || SymTable.Resolve(chain) is not ConstSym) return null;
            var inner = index!;
            while (inner is SliceSym or ConcatSym { Parts.Length: > 0 } or OpSym { Op.Kind: OperatorKind.Convert })
                inner = SymTable.Resolve(inner switch { SliceSym slice => slice.Base, ConcatSym concat => concat.Parts[0], _ => ((OpSym)inner).Args[0] });
            return inner is OpSym { Op.Kind: OperatorKind.Select } ? Length(inner) : k + 1;
        }
    }
}

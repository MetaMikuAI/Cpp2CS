using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Spine;

/// <summary>内核主流程（提升 + 求精循环）的运行结果，供 P2.4 的效果/下降阶段与 P2.3 验收统计使用。</summary>
public sealed class SpineRunResult
{
    public required MethodRef Method { get; init; }
    public required ulong Entry { get; init; }
    public required int Rounds { get; init; }
    public required bool ExceededMaxRounds { get; init; }
    public required IReadOnlyList<RuleDecision> Decisions { get; init; }
    public required IReadOnlyList<HoleRecord> Holes { get; init; }
    public RecoveryFailure? Failure { get; init; }
    public MachineFunction? GraphG { get; init; }
    public MachineFunction? AnalyzedGraph { get; init; }
    public MethodAnalysis? Analysis { get; init; }
    public TypeOracle? Types { get; init; }
    internal AnalysisSnapshot? Snapshot { get; init; }
    /// <summary>图纸 5.4：经代码折叠多候选按（程序集名，token）升序选中的调用点（键为调用指令地址，值为全部通过现场核对的候选）。</summary>
    public IReadOnlyDictionary<ulong, IReadOnlyList<MethodRef>> AmbiguousFoldedCalls { get; init; } = new Dictionary<ulong, IReadOnlyList<MethodRef>>();

    public bool Succeeded => Failure is null && Snapshot is not null;
}

/// <summary>
/// 内核主干引擎：负责托管签名分类、原生控制流提升（保留帧内存供分析副本提升）以及求精循环调度。
/// 实例化后不跨线程共享；并行恢复时每个线程独立创建一个实例。
/// </summary>
public sealed class KernelEngine
{
    private readonly ProgramFacts facts;
    private readonly ManagedTypes types;
    private readonly IManagedAbi abi;
    private readonly FunctionLifter lifter;
    private readonly CalleeInputOracle calleeInputs;
    private readonly CallShapes shapes;
    private readonly RefinementLoop loop;
    private MethodEntries? entries;

    public KernelEngine(
        IInstructionLifter machine,
        ProgramFacts facts,
        ManagedTypes types,
        IManagedAbi abi,
        IEnumerable<IRecognizer>? catalogRecognizers = null,
        IReadOnlySet<string>? platformTags = null)
    {
        this.facts = facts;
        this.types = types;
        this.abi = abi;

        lifter = new FunctionLifter(machine, facts) { InlinesClosures = true, NormalizesExceptions = true };
        var inputLifter = new FunctionLifter(machine, facts);
        calleeInputs = new CalleeInputOracle(facts, abi, inputLifter);
        shapes = new CallShapes(facts, abi, calleeInputs.UnusedInput, m => (entries ??= new MethodEntries(facts, types)).Of(m));

        var directCallOracle = new DirectCallOracleSlot();
        var allRecognizers = new List<IRecognizer>(BuiltinRecognizers.CreateDefault(directCallOracle.Resolve, directCallOracle.FindSplitCandidates));
        allRecognizers.AddRange(Cpp2CS.Catalog.TemplateCatalog.All());
        if (catalogRecognizers is not null) allRecognizers.AddRange(catalogRecognizers);

        loop = new RefinementLoop(
            allRecognizers,
            directCallOracle,
            platformTags ?? new HashSet<string>(StringComparer.Ordinal),
            facts,
            types,
            abi,
            lifter.Calls,
            machine.Convention.StackPointer);
    }

    public ProgramFacts Facts => facts;
    public ManagedTypes Types => types;
    public IManagedAbi Abi => abi;
    public CallShapes Shapes => shapes;

    /// <summary>对单个托管方法执行：提升 → 求精循环，返回最终稳态图 G 与分析快照 A。</summary>
    public SpineRunResult Run(MethodRef method, ulong entry)
    {
        method = types.WithFullSharingContext(method, entry, facts.Registrations);
        if (abi.Machine(method, out var problem) is not { } signature)
        {
            var fail = RecoveryDiagnostics.Fail(entry, $"签名 {problem}", rule: "Prepare");
            return new SpineRunResult
            {
                Method = method,
                Entry = entry,
                Rounds = 0,
                ExceededMaxRounds = false,
                Decisions = [],
                Holes = [new HoleRecord(HoleCategory.ProofFailure, entry, fail.Reason, fail.Rule)],
                Failure = fail,
            };
        }

        var returnPieces = signature.Return is { Transfer: Transfer.Value } ret
            ? ret.Pieces.Select(p => new ReturnPiece(p.Offset, new Read(p.Register, p.Width))).ToArray()
            : null;
        var raw = lifter.ControlFlow(entry);
        var lifted = lifter.Lift(raw, null, returnPieces, simplify: true, promoteFrameSlots: false);
        if (!lifted.Succeeded)
        {
            var fail = RecoveryDiagnostics.Fail(entry, $"提升 {lifted.Errors[0]}", rule: "Lift");
            return new SpineRunResult
            {
                Method = method,
                Entry = entry,
                Rounds = 0,
                ExceededMaxRounds = false,
                Decisions = [],
                Holes = [new HoleRecord(HoleCategory.MissingFrontend, entry, fail.Reason, fail.Rule)],
                Failure = fail,
            };
        }

        var graphG = lifted.Function;

        var refinement = loop.Run(graphG, method, signature, shapes);
        return new SpineRunResult
        {
            Method = method,
            Entry = entry,
            Rounds = refinement.Rounds,
            ExceededMaxRounds = refinement.ExceededMaxRounds,
            Decisions = refinement.Decisions,
            Holes = refinement.Holes,
            Failure = refinement.Failure,
            GraphG = graphG,
            AnalyzedGraph = refinement.FinalSnapshot?.Copy,
            Analysis = refinement.FinalSnapshot?.ToMethodAnalysis(),
            Types = refinement.FinalSnapshot?.Types,
            Snapshot = refinement.FinalSnapshot,
            AmbiguousFoldedCalls = refinement.AmbiguousFoldedCalls ?? new Dictionary<ulong, IReadOnlyList<MethodRef>>(),
        };
    }
}

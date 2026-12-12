using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Shape;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Kernel.Spine;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// 供内建识别器（DirectCallRecognizer、PathSplittingRecognizer）在构造时注入的当前轮分析查询槽。
/// 每轮分析完成后由 <see cref="RefinementLoop"/> 绑定到最新快照，避免识别器将 <see cref="IVocabulary"/> 向下转型。
/// </summary>
internal sealed class DirectCallOracleSlot
{
    public AnalysisSnapshot? Current { get; set; }
    public bool AllowFoldedTieBreak { get; set; }

    public CallBinding? Resolve(CallSiteId call)
    {
        if (Current is not { } snapshot || !snapshot.Index.IsValid(call)) return null;
        var copyCall = snapshot.Index.Call(call).CopyCall;
        return AllowFoldedTieBreak
            ? snapshot.Types.ResolveWithFoldedTieBreak(copyCall)
            : snapshot.Types.Binding(copyCall);
    }

    public IReadOnlyList<BlockId> FindSplitCandidates()
    {
        if (Current is not { } snapshot) return [];
        var candidates = PathSplitting.FindCandidates(snapshot.Copy, snapshot.Values, snapshot.Types);
        if (candidates.Count == 0) return [];
        var result = new List<BlockId>(candidates.Count);
        foreach (var copyBlock in candidates)
        {
            if (!snapshot.Index.TryGetBlockId(copyBlock, out var id)) continue;
            var joinG = snapshot.Index.GraphBlock(id);
            if (joinG.Predecessors.Any(p => snapshot.DominatorsG.Dominates(joinG.Index, p.Index))) continue;
            if (joinG.Statements.Count > FactApplier.SplitMaxStatementsLimit) continue;
            if (joinG.Predecessors.Count * joinG.Statements.Count > FactApplier.SplitMaxCopiedStatementsLimit) continue;
            result.Add(id);
        }
        return result;
    }
}

/// <summary>单次方法求精循环的最终产出。</summary>
internal sealed record RefinementResult(
    AnalysisSnapshot? FinalSnapshot,
    int Rounds,
    bool ExceededMaxRounds,
    IReadOnlyList<RuleDecision> Decisions,
    IReadOnlyList<HoleRecord> Holes,
    RecoveryFailure? Failure,
    IReadOnlyDictionary<ulong, IReadOnlyList<MethodRef>>? AmbiguousFoldedCalls = null);

/// <summary>
/// 求精循环（设计图纸 6.2）：
/// 在主图 G 上循环执行（至多 12 轮）：副本分析 A → 识别器产出事实 Δ → 应用器独立核对并改写 G → 校验 SSA。
/// 结束条件：某轮无事实被采纳且无新延后推进（有延后且本轮有拒绝/冲突推进时继续下一轮）；
/// 被拒绝的事实按跨轮稳定站点与语义指纹记住，后续轮次与超轮数探测均不再算作新事实；
/// 超过 12 轮仍持续产出未拒绝的新事实时报洞并列出第 12 轮后仍在产生的事实。
/// </summary>
internal sealed class RefinementLoop
{
    public const int MaxRounds = 12;

    private readonly IReadOnlyList<IRecognizer> recognizers;
    private readonly DirectCallOracleSlot directCallOracle;
    private readonly IReadOnlySet<string> platformTags;
    private readonly FactApplier applier;
    private readonly ProgramFacts facts;
    private readonly ManagedTypes types;
    private readonly IManagedAbi abi;
    private readonly ICallModel calls;
    private readonly Storage stackPointer;

    public RefinementLoop(
        IReadOnlyList<IRecognizer> recognizers,
        DirectCallOracleSlot directCallOracle,
        IReadOnlySet<string> platformTags,
        ProgramFacts facts,
        ManagedTypes types,
        IManagedAbi abi,
        ICallModel calls,
        Storage stackPointer)
    {
        this.recognizers = recognizers;
        this.directCallOracle = directCallOracle;
        this.platformTags = platformTags;
        this.facts = facts;
        this.types = types;
        this.abi = abi;
        this.calls = calls;
        this.stackPointer = stackPointer;
        applier = new FactApplier(calls, stackPointer);
    }

    public RefinementResult Run(MachineFunction graphG, MethodRef method, MachineSignature signature, CallShapes shapes)
    {
        var activeRecognizers = recognizers
            .Where(r => r.PlatformCondition is null || platformTags.Contains(r.PlatformCondition))
            .ToArray();

        var rejectedKeys = new HashSet<FactRejectionKey>();
        var decisions = new List<RuleDecision>();
        var holes = new List<HoleRecord>();
        var ambiguousFoldedCalls = new Dictionary<ulong, IReadOnlyList<MethodRef>>();

        AnalysisSnapshot? lastSnapshot = null;
        var roundsRun = 0;

        try
        {
            for (var round = 1; round <= MaxRounds; round++)
            {
                roundsRun = round;
                if (!AnalysisRunner.Run(graphG, method, signature, shapes, types, facts, abi, calls, stackPointer)
                    .TryGet(out var snapshot, out var analysisFailure))
                {
                    holes.Add(new HoleRecord(HoleCategory.ProofFailure, analysisFailure.Address, analysisFailure.Reason, analysisFailure.Rule));
                    return new RefinementResult(null, roundsRun, ExceededMaxRounds: false, decisions, holes, analysisFailure, ambiguousFoldedCalls);
                }

                lastSnapshot = snapshot;
                directCallOracle.Current = snapshot;
                directCallOracle.AllowFoldedTieBreak = false;
                var vocabulary = new VocabularyView(snapshot);
                var emitted = CollectFacts(activeRecognizers, vocabulary);

                var rejectedBefore = rejectedKeys.Count;
                var outcome = applier.ApplyRound(round, snapshot, vocabulary, emitted, rejectedKeys, decisions, holes);
                if (outcome.SsaError is not null)
                {
                    var failure = RecoveryDiagnostics.Fail(graphG.Entry, $"求精第 {round} 轮后 SSA 不成立：{outcome.SsaError}", rule: "RefinementLoop.Ssa");
                    return new RefinementResult(null, roundsRun, ExceededMaxRounds: false, decisions, holes, failure, ambiguousFoldedCalls);
                }

                // 若本轮采纳了新事实，或者存在被延后的外层事实且本轮有内层事实因拒绝/冲突加入 rejectedKeys，则继续下一轮。
                var hasDeferredProgress = outcome.DeferredCount > 0 && rejectedKeys.Count > rejectedBefore;
                if (outcome.AppliedCount == 0 && !hasDeferredProgress)
                {
                    // 常规轮次收敛后再检查代码折叠多候选消歧（图纸 5.4）：按（程序集名，token）升序取首项并记录其余候选。
                    if (HasPendingFoldedTieBreak(snapshot))
                    {
                        directCallOracle.AllowFoldedTieBreak = true;
                        var tieEmitted = CollectFacts(activeRecognizers, vocabulary);
                        directCallOracle.AllowFoldedTieBreak = false;
                        var tieOutcome = applier.ApplyRound(round, snapshot, vocabulary, tieEmitted, rejectedKeys, decisions, holes,
                            allowFoldedTieBreak: true, ambiguousFoldedCalls: ambiguousFoldedCalls);
                        if (tieOutcome.SsaError is not null)
                        {
                            var failure = RecoveryDiagnostics.Fail(graphG.Entry, $"求精第 {round} 轮代码折叠消歧后 SSA 不成立：{tieOutcome.SsaError}", rule: "RefinementLoop.Ssa");
                            return new RefinementResult(null, roundsRun, ExceededMaxRounds: false, decisions, holes, failure, ambiguousFoldedCalls);
                        }
                        if (tieOutcome.AppliedCount > 0)
                            continue;
                    }
                    // 本轮无任何事实被采纳且无延后推进，循环收敛；lastSnapshot 正是在当前稳态 G 上算出的最终分析 A。
                    return new RefinementResult(lastSnapshot, roundsRun, ExceededMaxRounds: false, decisions, holes, Failure: null, ambiguousFoldedCalls);
                }
            }

            // 第 12 轮仍有推进：在改写后的 G 上重做最终分析并探测是否仍在持续产出未曾拒绝的新事实
            if (!AnalysisRunner.Run(graphG, method, signature, shapes, types, facts, abi, calls, stackPointer)
                .TryGet(out var finalSnapshot, out var finalFailure))
            {
                holes.Add(new HoleRecord(HoleCategory.ProofFailure, finalFailure.Address, finalFailure.Reason, finalFailure.Rule));
                return new RefinementResult(null, roundsRun, ExceededMaxRounds: false, decisions, holes, finalFailure, ambiguousFoldedCalls);
            }

            directCallOracle.Current = finalSnapshot;
            directCallOracle.AllowFoldedTieBreak = false;
            var finalVocab = new VocabularyView(finalSnapshot);
            var remaining = applier.FilterUnrejected(CollectFacts(activeRecognizers, finalVocab), finalSnapshot, rejectedKeys);
            if (remaining.Count > 0)
            {
                var remainingDesc = string.Join("；", remaining.Take(8).Select(e =>
                    $"{e.Fact.Credential.CatalogId}@{e.Fact.Target}"));
                var reason = $"求精循环超过 {MaxRounds} 轮仍未收敛，第 {MaxRounds} 轮后仍产出 {remaining.Count} 条新事实：{remainingDesc}";
                holes.Add(new HoleRecord(HoleCategory.ProofFailure, graphG.Entry, reason, Rule: "RefinementLoop.MaxRounds"));
                return new RefinementResult(
                    finalSnapshot,
                    roundsRun,
                    ExceededMaxRounds: true,
                    decisions,
                    holes,
                    RecoveryDiagnostics.Fail(graphG.Entry, reason, rule: "RefinementLoop.MaxRounds"),
                    ambiguousFoldedCalls);
            }

            return new RefinementResult(finalSnapshot, roundsRun, ExceededMaxRounds: false, decisions, holes, Failure: null, ambiguousFoldedCalls);
        }
        finally
        {
            directCallOracle.Current = null;
            directCallOracle.AllowFoldedTieBreak = false;
        }
    }

    private static bool HasPendingFoldedTieBreak(AnalysisSnapshot snapshot)
    {
        foreach (var block in snapshot.Copy.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is not Call { Op: null, Resolved: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const } call)
                    continue;
                var binding = snapshot.Types.Binding(call);
                if (binding.Method is null && binding.SurvivingCandidates is { Count: > 1 })
                    return true;
            }
        }
        return false;
    }

    private static List<EmittedFact> CollectFacts(IRecognizer[] activeRecognizers, VocabularyView vocabulary)
    {
        var emitted = new List<EmittedFact>();
        foreach (var recognizer in activeRecognizers)
        {
            var sink = new FactCollector(recognizer, emitted);
            recognizer.Recognize(vocabulary, sink);
        }
        return emitted;
    }

    private sealed class FactCollector(IRecognizer recognizer, List<EmittedFact> target) : IFactSink
    {
        public void Emit(Fact fact) => target.Add(new EmittedFact(recognizer, fact));
    }
}

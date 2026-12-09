using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Kernel.Spine;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>单次方法求精循环的最终产出。</summary>
internal sealed record RefinementResult(
    AnalysisSnapshot? FinalSnapshot,
    int Rounds,
    bool ExceededMaxRounds,
    IReadOnlyList<RuleDecision> Decisions,
    IReadOnlyList<HoleRecord> Holes,
    RecoveryFailure? Failure);

/// <summary>
/// 求精循环（设计图纸 6.2）：
/// 在主图 G 上循环执行（至多 12 轮）：副本分析 A → 识别器产出事实 Δ → 应用器独立核对并改写 G → 校验 SSA。
/// 结束条件：某轮采纳事实数为 0 时收敛结束；被拒绝的事实按跨轮稳定站点记住，后续轮次不再算作新事实；
/// 超过 12 轮仍持续产出新事实时报洞并列出第 12 轮仍在产生的事实。
/// </summary>
internal sealed class RefinementLoop
{
    public const int MaxRounds = 12;

    private readonly IReadOnlyList<IRecognizer> recognizers;
    private readonly IReadOnlySet<string> platformTags;
    private readonly FactApplier applier;
    private readonly ProgramFacts facts;
    private readonly ManagedTypes types;
    private readonly IManagedAbi abi;
    private readonly ICallModel calls;
    private readonly Storage stackPointer;

    public RefinementLoop(
        IReadOnlyList<IRecognizer> recognizers,
        IReadOnlySet<string> platformTags,
        ProgramFacts facts,
        ManagedTypes types,
        IManagedAbi abi,
        ICallModel calls,
        Storage stackPointer)
    {
        this.recognizers = recognizers;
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

        AnalysisSnapshot? lastSnapshot = null;
        var roundsRun = 0;

        for (var round = 1; round <= MaxRounds; round++)
        {
            roundsRun = round;
            if (!AnalysisRunner.Run(graphG, method, signature, shapes, types, facts, abi, calls, stackPointer)
                .TryGet(out var snapshot, out var analysisFailure))
            {
                holes.Add(new HoleRecord(HoleCategory.ProofFailure, analysisFailure.Address, analysisFailure.Reason, analysisFailure.Rule));
                return new RefinementResult(null, roundsRun, ExceededMaxRounds: false, decisions, holes, analysisFailure);
            }

            lastSnapshot = snapshot;
            var vocabulary = new VocabularyView(snapshot);
            var emitted = CollectFacts(activeRecognizers, vocabulary);

            var outcome = applier.ApplyRound(round, snapshot, vocabulary, emitted, rejectedKeys, decisions, holes);
            if (outcome.SsaError is not null)
            {
                var failure = RecoveryDiagnostics.Fail(graphG.Entry, $"求精第 {round} 轮后 SSA 不成立：{outcome.SsaError}", rule: "RefinementLoop.Ssa");
                return new RefinementResult(null, roundsRun, ExceededMaxRounds: false, decisions, holes, failure);
            }

            if (outcome.AppliedCount == 0)
            {
                // 本轮无任何事实被采纳，循环收敛；lastSnapshot 正是在当前稳态 G 上算出的最终分析 A。
                return new RefinementResult(lastSnapshot, roundsRun, ExceededMaxRounds: false, decisions, holes, Failure: null);
            }
        }

        // 第 12 轮仍有事实被采纳：在改写后的 G 上重做最终分析并探测是否仍在持续产出新事实
        if (!AnalysisRunner.Run(graphG, method, signature, shapes, types, facts, abi, calls, stackPointer)
            .TryGet(out var finalSnapshot, out var finalFailure))
        {
            holes.Add(new HoleRecord(HoleCategory.ProofFailure, finalFailure.Address, finalFailure.Reason, finalFailure.Rule));
            return new RefinementResult(null, roundsRun, ExceededMaxRounds: false, decisions, holes, finalFailure);
        }

        var finalVocab = new VocabularyView(finalSnapshot);
        var remaining = CollectFacts(activeRecognizers, finalVocab);
        if (remaining.Count > 0)
        {
            var remainingDesc = string.Join("；", remaining.Take(8).Select(e =>
                $"{e.Fact.Credential.CatalogId}@{e.Fact.Target}"));
            var reason = $"求精循环超过 {MaxRounds} 轮仍未收敛，第 {MaxRounds} 轮后仍产出 {remaining.Count} 条事实：{remainingDesc}";
            holes.Add(new HoleRecord(HoleCategory.ProofFailure, graphG.Entry, reason, Rule: "RefinementLoop.MaxRounds"));
            return new RefinementResult(
                finalSnapshot,
                roundsRun,
                ExceededMaxRounds: true,
                decisions,
                holes,
                RecoveryDiagnostics.Fail(graphG.Entry, reason, rule: "RefinementLoop.MaxRounds"));
        }

        return new RefinementResult(finalSnapshot, roundsRun, ExceededMaxRounds: false, decisions, holes, Failure: null);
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

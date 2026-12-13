using System.Diagnostics;
using Cpp2CS.Facts;
using Cpp2CS.Kernel.Inlining;

namespace Cpp2CS.Pipeline;

/// <summary>
/// K13 访问器折回流水线阶段（两步、与恢复次序和并行度无关）：
/// 1. 收集所有无洞恢复体里的待证字段访问；
/// 2. 对每个待证字段，按确定次序（FieldDef.Index → MethodDef.Token）核查其声明类型上签名匹配的候选方法
///    （语料/子集模式下按依赖按需恢复），只把无洞、可写出且通过 K11 核对的单访问方法收入摘要；
/// 3. 用冻结的摘要表改写全部待证访问，证明失败者原位留洞。
/// </summary>
public sealed class AccessorFoldContext
{
    private readonly ProgramFacts facts;
    private readonly ManagedTypes types;
    private readonly Skeleton skeleton;
    private readonly IMethodRecovery recovery;
    private readonly bool keepGoing;
    private readonly bool verifyGenericCandidates;
    private readonly MethodDef? memoryBarrier;
    private readonly BodyEmitter checkEmitter;
    private readonly Dictionary<MethodDef, MethodRecoveryResult> candidateResults;
    private readonly Dictionary<(FieldDef Field, bool Write), MethodDef[]> summaries = [];
    private Dictionary<MethodDef, NativeMethodEntry[]>? genericEntriesByDef;

    private AccessorFoldContext(
        ProgramFacts facts,
        ManagedTypes types,
        Skeleton skeleton,
        IMethodRecovery recovery,
        bool keepGoing,
        bool verifyGenericCandidates,
        Dictionary<MethodDef, MethodRecoveryResult> candidateResults)
    {
        this.facts = facts;
        this.types = types;
        this.skeleton = skeleton;
        this.recovery = recovery;
        this.keepGoing = keepGoing;
        this.verifyGenericCandidates = verifyGenericCandidates;
        memoryBarrier = types.CorlibMethod("System.Threading.Thread", "MemoryBarrier")?.Method;
        checkEmitter = new BodyEmitter(skeleton, types, diagnostics: null);
        this.candidateResults = candidateResults;
    }

    public IReadOnlyDictionary<MethodDef, MethodRecoveryResult> CandidateResults => candidateResults;
    public IReadOnlyDictionary<(FieldDef Field, bool Write), MethodDef[]> Summaries => summaries;

    public static AccessorFoldContext Run(
        ProgramFacts facts,
        ManagedTypes types,
        Skeleton skeleton,
        MethodRecoveryResult[] targetResults,
        IMethodRecovery recovery,
        bool keepGoing,
        bool verifyGenericCandidates = true,
        Action<string>? log = null)
    {
        var watch = Stopwatch.StartNew();
        var byDef = new Dictionary<MethodDef, MethodRecoveryResult>();
        foreach (var r in targetResults.OrderBy(r => r.Method.Method.Index).ThenBy(r => r.Entry))
            byDef.TryAdd(r.Method.Method, r);

        var ctx = new AccessorFoldContext(facts, types, skeleton, recovery, keepGoing, verifyGenericCandidates, byDef);

        var pendingFields = new SortedSet<(int FieldIndex, bool Write, FieldDef Field)>(
            Comparer<(int FieldIndex, bool Write, FieldDef Field)>.Create((a, b) =>
            {
                var c = a.FieldIndex.CompareTo(b.FieldIndex);
                return c != 0 ? c : a.Write.CompareTo(b.Write);
            }));

        foreach (var r in targetResults)
        {
            if (r.Body is null) continue;
            foreach (var (field, write) in AccessorFolding.CollectPendingFields(r.Body))
                pendingFields.Add((field.Index, write, field));
        }

        if (pendingFields.Count == 0)
            return ctx;

        foreach (var (_, write, field) in pendingFields)
            ctx.EnsureFieldSummary(field, write);

        var foldedMethods = 0;
        var foldedSites = 0;
        var holedMethods = 0;
        for (var i = 0; i < targetResults.Length; i++)
        {
            var r = targetResults[i];
            if (r.Body is null || !AccessorFolding.HasPendingAccess(r.Body)) continue;
            var updated = ctx.FoldResult(r);
            targetResults[i] = updated;
            if (updated.Body is not null)
            {
                var sites = AccessorFolding.CountFoldedAccessors(updated.Body);
                if (sites > 0)
                {
                    foldedMethods++;
                    foldedSites += sites;
                }
            }
            else
            {
                holedMethods++;
            }
        }

        log?.Invoke($"k13: {watch.Elapsed.TotalSeconds:F2}s (待证字段 {pendingFields.Count}，折回 {foldedMethods} 方法 / {foldedSites} 处，证明失败留洞 {holedMethods} 方法)");
        return ctx;
    }

    public MethodRecoveryResult FoldResult(MethodRecoveryResult result)
    {
        if (result.Body is null || !AccessorFolding.HasPendingAccess(result.Body))
            return result;
        foreach (var (field, write) in AccessorFolding.CollectPendingFields(result.Body)
            .OrderBy(x => x.Field.Index).ThenBy(x => x.Write))
            EnsureFieldSummary(field, write);
        return AccessorFolding.Fold(result, types, summaries, candidateResults, memoryBarrier);
    }

    private void EnsureFieldSummary(FieldDef field, bool write)
    {
        var key = (field, write);
        if (summaries.ContainsKey(key)) return;

        var matched = new List<MethodDef>();
        // K13 第 7 条：按 token 升序排布，保证多个候选满足时取 token 最小的且结果与次序无关。
        foreach (var mDef in field.Owner.Methods
            .Where(m => AccessorFolding.MatchesSignature(types, field, m, write))
            .OrderBy(m => m.Token))
        {
            var res = GetOrRecoverDefinition(mDef);
            if (!AccessorFolding.TrySummarize(types, res, out var summary)
                || summary is null || summary.Field != field || summary.Write != write)
                continue;
            if (checkEmitter.CheckEach([res.Body!], EmissionPolicy.Recovered).Count > 0)
                continue;
            if (verifyGenericCandidates && !PassesGenericCheck(res))
                continue;
            matched.Add(mDef);
        }

        summaries[key] = matched.ToArray();
    }

    private MethodRecoveryResult GetOrRecoverDefinition(MethodDef definition)
    {
        if (candidateResults.TryGetValue(definition, out var existing))
            return existing;
        MethodRecoveryResult recovered;
        if (!keepGoing) recovered = recovery.RecoverDefinition(definition);
        else
        {
            try { recovered = recovery.RecoverDefinition(definition); }
            catch (Exception ex)
            {
                recovered = new MethodRecoveryResult(MethodRef.Open(definition), 0, null,
                    [new RecoveryHole(0, $"内部异常 {ex.GetType().Name}: {ex.Message}") { Code = "recovery.Crash" }]);
            }
        }
        candidateResults[definition] = recovered;
        return recovered;
    }

    private bool PassesGenericCheck(MethodRecoveryResult candidate)
    {
        var def = candidate.Method.Method;
        if (def.GenericParameters.Count == 0 && def.Owner.GenericParameters.Count == 0)
            return true;

        genericEntriesByDef ??= facts.Registrations.Entries
            .Where(e => e is { Kind: EntryKind.GenericMethod, Body: { } } && e.Address != 0)
            .GroupBy(e => e.Body!.Method)
            .ToDictionary(
                g => g.Key,
                g => g.GroupBy(e => e.Address)
                    .OrderBy(a => a.Key)
                    .Select(a => MethodEntries.SelectDefinition(a.Select(e => new NativeMethodEntry(e.Body!, e.Address))))
                    .ToArray());

        if (!genericEntriesByDef.TryGetValue(def, out var entries))
            return true;
        var others = entries.Where(e => e.Address != candidate.Entry).ToArray();
        if (others.Length == 0)
            return true;

        var witnessFp = checkEmitter.Fingerprint(candidate.Body!, EmissionPolicy.Recovered);
        var witnessEntry = entries.FirstOrDefault(e => e.Address == candidate.Entry);
        var hasReferenceSharedWitness = MethodEntries.IsReferenceSharedWitness(witnessEntry?.Instance ?? candidate.Method);
        var uncheckedCount = 0;

        foreach (var other in others)
        {
            MethodRecoveryResult otherResult;
            var target = new RecoveryTarget(other.Instance, other.Address);
            if (!keepGoing) otherResult = target.Recover(recovery);
            else
            {
                try { otherResult = target.Recover(recovery); }
                catch { uncheckedCount++; continue; }
            }
            if (otherResult.Body is not { } otherBody
                || checkEmitter.CheckEach([otherBody], EmissionPolicy.Recovered).Count > 0)
            {
                uncheckedCount++;
                continue;
            }
            if (MethodEntries.IsReferenceSharedWitness(other.Instance))
                hasReferenceSharedWitness = true;
            var otherFp = checkEmitter.Fingerprint(otherBody, EmissionPolicy.Recovered);
            if (!otherFp.AsSpan().SequenceEqual(witnessFp))
                return false;
        }

        if (uncheckedCount > 0 && !hasReferenceSharedWitness)
            return false;
        return true;
    }
}

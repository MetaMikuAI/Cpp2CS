using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Kernel.Spine;

using Storage = Cpp2CS.Ir.Storage;

internal readonly record struct EmittedFact(IRecognizer Recognizer, Fact Fact);

internal sealed record ApplyRoundResult(
    int AppliedCount,
    int DeferredCount,
    int RejectedCount,
    int ConflictCount,
    string? SsaError);

/// <summary>
/// 应用器（设计图纸 6.3）：整个内核中唯一修改机器图 G 的代码。
/// 对调用事实、区域事实、拆分事实各有一套与具体模板无关的固定核对与改写逻辑。
/// 不相信任何识别器：所有调用身份、签名、不返回属性、区域结构、函数出口禁止、效果清单与异常类型白名单、
/// 支配与出口值不变量全部先在只读快照上独立核对；非法事实直接拒绝，不参与同站点冲突仲裁也不会让进程崩溃；
/// 改写后统一清理不可达块并校验 SSA。
/// </summary>
internal sealed class FactApplier(ICallModel calls, Storage stackPointer)
{
    internal const ulong SyntheticBlockBase = 0xffff_fff0_0000_0000;
    internal const int SplitMaxStatementsLimit = 96;
    internal const int SplitMaxCopiedStatementsLimit = 16 * SplitMaxStatementsLimit;
    private const int SplitMaxStatements = SplitMaxStatementsLimit;
    private const int SplitMaxCopiedStatements = SplitMaxCopiedStatementsLimit;

    private sealed class CandidateItem(
        IRecognizer recognizer,
        Fact fact,
        StableSiteKey targetKey,
        ulong address,
        string fingerprint)
    {
        public IRecognizer Recognizer { get; } = recognizer;
        public Fact Fact { get; } = fact;
        public StableSiteKey TargetKey { get; } = targetKey;
        public ulong Address { get; } = address;
        public string Fingerprint { get; } = fingerprint;
        public FactRejectionKey RejectionKey => new(TargetKey, Fingerprint);
        public string FactKind => Fact switch
        {
            CallFact => "Call",
            RegionFact => "Region",
            SplitFact => "Split",
            _ => Fact.GetType().Name,
        };
    }

    private abstract record ValidatedPlan(CandidateItem Item);

    private sealed record CallApplyPlan(
        CandidateItem Item,
        CallFact Fact,
        Block BlockG,
        CallSite Site,
        RuntimeOp? TargetOp,
        MethodRef? TargetResolved,
        Expr? DelegateReceiver,
        Expr TargetExpr,
        bool DoesNotReturn,
        Expr[] NewArgs,
        Storage[] NewSources,
        Storage[] NewResults,
        Variable[] NewDefines,
        Variable[] LiveDropped,
        Block? ClobberBlockG = null,
        IReadOnlyList<MethodRef>? AmbiguousFoldedCandidates = null) : ValidatedPlan(Item);

    private sealed record ResolvedRegionFootprint(
        CandidateItem Item,
        RegionFact Fact,
        Block EntryBlockG,
        int EntryStmtIndexG,
        HashSet<Block> InteriorBlocksG,
        HashSet<Block> SharedTerminalBlocksG,
        HashSet<Block> OwnedBlocksG);

    private sealed record RegionApplyPlan(
        CandidateItem Item,
        ResolvedRegionFootprint Footprint,
        List<(Block From, int Slot, Block To)> ActualNormalExitEdges,
        Block? SingleExitTarget,
        Block? BranchTrueTarget,
        Block? BranchFalseTarget,
        Branch? PreservedBranch,
        Block? RetainedExceptionTarget,
        List<Expr> ReplacementArgExprs,
        ulong? NativeExceptionSite,
        HashSet<Variable> RegionDefs,
        Dictionary<Variable, ExitValueSource> MappingsByEscape,
        Dictionary<(Block ExitBlock, Variable PhiTarget), ExitValueSource> MappingsByExitPhi,
        Dictionary<(Block ExitBlock, Variable PhiTarget), Variable> DefaultExitPhiVars,
        List<Block> ExitBlocks) : ValidatedPlan(Item);

    private sealed record SplitApplyPlan(
        CandidateItem Item,
        SplitFact Fact,
        Block JoinBlockG,
        List<List<int>> Groups) : ValidatedPlan(Item);

    /// <summary>过滤掉目标站点无效或已被先前轮次拒绝的事实，供求精循环在超轮数探测时复用。</summary>
    public List<EmittedFact> FilterUnrejected(
        IReadOnlyList<EmittedFact> emitted,
        AnalysisSnapshot snapshot,
        HashSet<FactRejectionKey> rejectedKeys)
    {
        var index = snapshot.Index;
        var remaining = new List<EmittedFact>();
        foreach (var entry in emitted)
        {
            if (!index.TryStableKey(entry.Fact.Target, out var stableKey, out _))
                continue;
            var fingerprint = BuildSemanticFingerprint(entry.Fact, index);
            if (rejectedKeys.Contains(new FactRejectionKey(stableKey, fingerprint)))
                continue;
            remaining.Add(entry);
        }
        return remaining;
    }

    public ApplyRoundResult ApplyRound(
        int round,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        IReadOnlyList<EmittedFact> emitted,
        HashSet<FactRejectionKey> rejectedKeys,
        List<RuleDecision> decisions,
        List<HoleRecord> holes,
        bool allowFoldedTieBreak = false,
        Dictionary<ulong, IReadOnlyList<MethodRef>>? ambiguousFoldedCalls = null)
    {
        if (emitted.Count == 0) return new(0, 0, 0, 0, null);

        var index = snapshot.Index;
        var graphG = snapshot.GraphG;

        var appliedCount = 0;
        var deferredCount = 0;
        var rejectedCount = 0;
        var conflictCount = 0;

        void Record(CandidateItem item, RuleDecisionStatus status, string? reason)
        {
            var involved = item.Fact.Credential.InvolvedSites
                .Select(s => index.TryStableKey(s, out var k, out _) ? k.ToString() : s.ToString())
                .ToArray();
            decisions.Add(new RuleDecision(
                round,
                item.Fact.Credential.CatalogId,
                item.Recognizer.Family,
                item.FactKind,
                item.Address,
                item.TargetKey.ToString(),
                status,
                reason,
                involved,
                item.Fact.Credential.CheckedConditions));
        }

        // 1. 解析每条事实的跨轮稳定站点与语义指纹，并过滤先前轮次已拒绝的同一事实（图纸 6.2）
        var candidates = new List<CandidateItem>();
        foreach (var (recognizer, fact) in emitted)
        {
            if (!index.TryStableKey(fact.Target, out var stableKey, out var address))
            {
                decisions.Add(new RuleDecision(
                    round,
                    fact.Credential.CatalogId,
                    recognizer.Family,
                    fact.GetType().Name,
                    graphG.Entry,
                    fact.Target.ToString(),
                    RuleDecisionStatus.Rejected,
                    "事实目标站点句柄无效",
                    [],
                    fact.Credential.CheckedConditions));
                rejectedCount++;
                continue;
            }

            var fingerprint = BuildSemanticFingerprint(fact, index);
            var item = new CandidateItem(recognizer, fact, stableKey, address, fingerprint);
            if (rejectedKeys.Contains(item.RejectionKey))
                continue; // 已被先前轮次拒绝的事实不再算作新事实
            candidates.Add(item);
        }

        if (candidates.Count == 0) return new(0, 0, rejectedCount, 0, null);

        // 2. 先在只读快照上逐条独立核对候选事实（图纸 6.3）：
        //    非法事实直接拒绝并记入 rejectedKeys，不进入冲突仲裁，避免错误事实污染合法事实或产生伪冲突洞。
        var validated = new List<ValidatedPlan>();
        var blockedCalls = new List<(CandidateItem Item, HashSet<Variable> LiveResults, string Reason)>();
        foreach (var item in candidates)
        {
            switch (item.Fact)
            {
                case CallFact cf:
                    var callStatus = ValidateCallFact(item, cf, snapshot, allowFoldedTieBreak, out var callPlan, out var callReason, out var liveResults);
                    if (callStatus == RuleDecisionStatus.Applied && callPlan is not null)
                    {
                        validated.Add(callPlan);
                    }
                    else if (liveResults is not null && callReason is not null)
                    {
                        blockedCalls.Add((item, liveResults, callReason));
                    }
                    else if (callStatus == RuleDecisionStatus.NoOp)
                    {
                        Record(item, RuleDecisionStatus.NoOp, callReason);
                    }
                    else
                    {
                        Record(item, RuleDecisionStatus.Rejected, callReason ?? "调用事实核对未通过");
                        rejectedKeys.Add(item.RejectionKey);
                        rejectedCount++;
                    }
                    break;

                case RegionFact rf:
                    if (ValidateRegionFact(item, rf, snapshot, vocabulary, out var regionPlan, out var regionReason)
                        && regionPlan is not null)
                    {
                        validated.Add(regionPlan);
                    }
                    else
                    {
                        Record(item, RuleDecisionStatus.Rejected, regionReason ?? "区域事实核对未通过");
                        rejectedKeys.Add(item.RejectionKey);
                        rejectedCount++;
                    }
                    break;

                case SplitFact sf:
                    if (ValidateSplitFact(item, sf, snapshot, out var splitPlan, out var splitReason)
                        && splitPlan is not null)
                    {
                        validated.Add(splitPlan);
                    }
                    else
                    {
                        Record(item, RuleDecisionStatus.Rejected, splitReason ?? "拆分事实核对未通过");
                        rejectedKeys.Add(item.RejectionKey);
                        rejectedCount++;
                    }
                    break;

                default:
                    Record(item, RuleDecisionStatus.Rejected, $"不支持的事实类型 {item.Fact.GetType().Name}");
                    rejectedKeys.Add(item.RejectionKey);
                    rejectedCount++;
                    break;
            }
        }

        if (validated.Count == 0 && blockedCalls.Count == 0) return new(0, 0, rejectedCount, 0, null);

        // 3. 按稳定站点分组：对已通过独立核对的事实做去重与同站点冲突仲裁（图纸 6.3）
        var active = new List<ValidatedPlan>();
        foreach (var group in validated.GroupBy(v => v.Item.TargetKey))
        {
            var unique = new List<ValidatedPlan>();
            foreach (var plan in group)
            {
                if (unique.Any(u => u.Item.Fact.SemanticEquals(plan.Item.Fact)))
                {
                    Record(plan.Item, RuleDecisionStatus.Deduplicated, "与同站点等价事实合并");
                    continue;
                }
                unique.Add(plan);
            }

            if (unique.Count > 1)
            {
                var summary = string.Join(" / ", unique.Select(u => $"{u.Item.Fact.Credential.CatalogId}:{u.Item.FactKind}"));
                var reason = $"同站点产出互不相容的事实：{summary}";
                foreach (var plan in unique)
                {
                    Record(plan.Item, RuleDecisionStatus.Conflict, reason);
                    rejectedKeys.Add(plan.Item.RejectionKey);
                    conflictCount++;
                }
                holes.Add(new HoleRecord(HoleCategory.ProofFailure, unique[0].Item.Address, reason, Rule: "FactApplier.Conflict"));
                continue;
            }

            active.Add(unique[0]);
        }

        // 4. 分类已通过核对的调用事实、区域事实与拆分事实，处理区域嵌套与重叠冲突（图纸 6.2）
        var callPlans = active.OfType<CallApplyPlan>().ToList();
        var regionPlans = active.OfType<RegionApplyPlan>().ToList();
        var splitPlans = active.OfType<SplitApplyPlan>().ToList();

        var deferredRegions = new HashSet<RegionApplyPlan>(ReferenceEqualityComparer.Instance);
        var conflictedRegions = new HashSet<RegionApplyPlan>(ReferenceEqualityComparer.Instance);

        for (var i = 0; i < regionPlans.Count; i++)
        {
            for (var j = i + 1; j < regionPlans.Count; j++)
            {
                var a = regionPlans[i];
                var b = regionPlans[j];
                if (!a.Footprint.OwnedBlocksG.Overlaps(b.Footprint.OwnedBlocksG)) continue;

                if (IsStrictlyNestedInside(a.Footprint, b.Footprint))
                {
                    deferredRegions.Add(b);
                }
                else if (IsStrictlyNestedInside(b.Footprint, a.Footprint))
                {
                    deferredRegions.Add(a);
                }
                else
                {
                    conflictedRegions.Add(a);
                    conflictedRegions.Add(b);
                }
            }
        }

        foreach (var r in conflictedRegions)
        {
            const string reason = "同一轮内两个区域事实部分重叠，互相冲突";
            Record(r.Item, RuleDecisionStatus.Conflict, reason);
            rejectedKeys.Add(r.Item.RejectionKey);
            holes.Add(new HoleRecord(HoleCategory.ProofFailure, r.Item.Address, reason, Rule: "FactApplier.RegionOverlap"));
            conflictCount++;
        }

        // 若有调用事实落入某个区域事实内部或区域入口块（含入口之前：收窄结果插入定义可能改变入口语句下标），
        // 将外层区域延后一轮以便基于改写后的图重新识别
        foreach (var r in regionPlans)
        {
            if (conflictedRegions.Contains(r) || deferredRegions.Contains(r)) continue;
            var fp = r.Footprint;
            var hasCallInRegionOrEntryBlock = callPlans.Any(c =>
            {
                var rec = index.Call(c.Fact.Call);
                return fp.InteriorBlocksG.Contains(rec.GraphBlock)
                    || fp.SharedTerminalBlocksG.Contains(rec.GraphBlock)
                    || ReferenceEquals(rec.GraphBlock, fp.EntryBlockG);
            });
            if (hasCallInRegionOrEntryBlock) deferredRegions.Add(r);
        }

        foreach (var r in deferredRegions)
        {
            if (conflictedRegions.Contains(r)) continue;
            Record(r.Item, RuleDecisionStatus.Deferred, "存在更内层事实，延后至下一轮在改写后的图上重新识别");
            deferredCount++;
        }

        var selectedRegions = regionPlans
            .Where(r => !conflictedRegions.Contains(r) && !deferredRegions.Contains(r))
            .ToList();

        // 5. 提交已核对的调用事实
        var touchedByCalls = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        foreach (var plan in callPlans)
        {
            if (CommitCallFact(plan, out var reason))
            {
                Record(plan.Item, RuleDecisionStatus.Applied, reason);
                appliedCount++;
                touchedByCalls.Add(index.Call(plan.Fact.Call).GraphBlock);
                if (plan.AmbiguousFoldedCandidates is { Count: > 1 } folded && ambiguousFoldedCalls is not null)
                    ambiguousFoldedCalls[plan.Item.Address] = folded;
            }
            else
            {
                Record(plan.Item, RuleDecisionStatus.Rejected, reason);
                rejectedKeys.Add(plan.Item.RejectionKey);
                rejectedCount++;
            }
        }

        // 6. 同轮只提交互不干扰的最内层区域。没有 φ 的公共异常出口只增删各自的前驱边，
        //    可在同轮重接，但不能同时作为区域内块、共享终结块或正常出口。
        var touchedRegionBlocks = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var touchedSharedTerminals = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var sharedHandlers = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var reservedForRegions = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        foreach (var deferredPlan in deferredRegions)
        {
            if (!conflictedRegions.Contains(deferredPlan))
                RecordTouchedBlocks(deferredPlan, reservedForRegions, includeSharedTerminals: true);
        }
        var rewroteEscapingVars = false;
        foreach (var plan in selectedRegions)
        {
            if (rewroteEscapingVars || RegionOverlapsTouched(plan, touchedRegionBlocks, touchedSharedTerminals, sharedHandlers))
            {
                Record(plan.Item, RuleDecisionStatus.Deferred, "与本轮已应用区域共享边界块或逃逸改写，延后至下一轮");
                deferredCount++;
                RecordTouchedBlocks(plan, reservedForRegions, includeSharedTerminals: true);
                continue;
            }

            if (CommitRegionFact(plan, snapshot, out var hadEscapingRewrite, out var deferRegion, out var reason))
            {
                Record(plan.Item, RuleDecisionStatus.Applied, reason);
                appliedCount++;
                rewroteEscapingVars |= hadEscapingRewrite;
                if (plan.RetainedExceptionTarget is { } handler && handler.Statements.FirstOrDefault() is not Phi
                    && !plan.Footprint.OwnedBlocksG.Contains(handler) && !plan.Footprint.SharedTerminalBlocksG.Contains(handler)
                    && !plan.ExitBlocks.Contains(handler))
                    sharedHandlers.Add(handler);
                RecordTouchedBlocks(plan, touchedRegionBlocks, includeSharedTerminals: plan.RetainedExceptionTarget is not null);
                touchedSharedTerminals.UnionWith(plan.Footprint.SharedTerminalBlocksG);
                RecordTouchedBlocks(plan, reservedForRegions, includeSharedTerminals: true);
            }
            else if (deferRegion)
            {
                Record(plan.Item, RuleDecisionStatus.Deferred, reason ?? "提交区域改写前入口语句已变动，延后至下一轮");
                deferredCount++;
                RecordTouchedBlocks(plan, reservedForRegions, includeSharedTerminals: true);
            }
            else
            {
                Record(plan.Item, RuleDecisionStatus.Rejected, reason);
                rejectedKeys.Add(plan.Item.RejectionKey);
                rejectedCount++;
            }
        }

        // 7. 提交与本轮区域改写（含因等待内层调用/区域而延后的合法区域）、调用收窄及已提交拆分不交的拆分事实
        //    （收缩类区域与调用收窄优先于控制流展开拆分；互不相交的合流块可在同一轮并行拆分，相邻合流块延后至下一轮）
        var touchedBySplits = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        foreach (var plan in splitPlans)
        {
            var touchesRegion = reservedForRegions.Contains(plan.JoinBlockG)
                || plan.JoinBlockG.Predecessors.Any(reservedForRegions.Contains)
                || plan.JoinBlockG.Successors.Any(reservedForRegions.Contains);
            var touchesSplit = touchedBySplits.Contains(plan.JoinBlockG)
                || plan.JoinBlockG.Predecessors.Any(touchedBySplits.Contains)
                || plan.JoinBlockG.Successors.Any(touchedBySplits.Contains);
            var touchesCall = touchedByCalls.Count > 0 && SplitTouchesCallBlocks(plan.JoinBlockG, touchedByCalls);
            if (touchesSplit || touchesRegion || touchesCall)
            {
                Record(plan.Item, RuleDecisionStatus.Deferred, "与本轮控制流改写或调用收窄相邻，延后至下一轮");
                deferredCount++;
                continue;
            }

            var splitNeighborhood = new List<Block>(1 + plan.JoinBlockG.Predecessors.Count + plan.JoinBlockG.Successors.Count)
            {
                plan.JoinBlockG,
            };
            splitNeighborhood.AddRange(plan.JoinBlockG.Predecessors);
            splitNeighborhood.AddRange(plan.JoinBlockG.Successors);

            if (CommitSplitFact(plan, snapshot, out var reason))
            {
                Record(plan.Item, RuleDecisionStatus.Applied, reason);
                appliedCount++;
                touchedBySplits.UnionWith(splitNeighborhood);
            }
            else
            {
                Record(plan.Item, RuleDecisionStatus.Rejected, reason);
                rejectedKeys.Add(plan.Item.RejectionKey);
                rejectedCount++;
            }
        }

        // 8. 改写后统一内联无用的调用破坏传递定义、清理不可达块并校验 SSA（图纸 6.2 & 6.3）
        string? ssaError = null;
        if (appliedCount > 0)
        {
            InlineClobberedDefines(graphG);
            var errors = Cpp2CS.Machine.Ssa.Lowering.Cleanup(graphG);
            if (errors.Count > 0)
            {
                ssaError = errors[0];
                holes.Add(new HoleRecord(HoleCategory.ProofFailure, graphG.Entry, $"改写后 SSA 校验失败：{ssaError}", Rule: "FactApplier.Ssa"));
            }
        }

        // 下游调用在同轮收窄后，原先观察结果的 φ 可能已被清理。仅在这些使用全部消失时
        // 留给下一轮重新识别并完整核对；本轮不提交受阻的调用，也不复用旧快照的计划。
        foreach (var (item, liveResults, reason) in blockedCalls)
        {
            if (appliedCount > 0 && ssaError is null && FindLiveVariables(graphG, liveResults).Count == 0)
            {
                Record(item, RuleDecisionStatus.Deferred, "调用结果的活使用已消失，延后至下一轮重新核对");
                deferredCount++;
            }
            else
            {
                Record(item, RuleDecisionStatus.Rejected, reason);
                rejectedKeys.Add(item.RejectionKey);
                rejectedCount++;
            }
        }

        return new ApplyRoundResult(appliedCount, deferredCount, rejectedCount, conflictCount, ssaError);
    }

    /// <summary>
    /// 消除由调用收窄或拆分留下的纯 clobber 传递定义（Define(v, Unknown{Source=clobbered})）：
    /// 将所有 φ 来源与表达式中的 Use(v) 直接改写为 clobbered 负版本快照并删去该定义，避免在相邻调用之间留下无用定义。
    /// </summary>
    private static void InlineClobberedDefines(MachineFunction graphG)
    {
        var clobbers = new Dictionary<Variable, Variable>();
        foreach (var block in graphG.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is Define { Value: Unknown { Source: Use { Variable: { Version: < 0 } clobbered } } } def
                    && def.Target.Width <= clobbered.Width)
                {
                    clobbers[def.Target] = clobbered;
                }
            }
        }
        if (clobbers.Count == 0) return;

        foreach (var block in graphG.Blocks)
        {
            for (var i = block.Statements.Count - 1; i >= 0; i--)
            {
                if (block.Statements[i] is Define def && clobbers.ContainsKey(def.Target))
                    block.Statements.RemoveAt(i);
            }

            for (var i = 0; i < block.Statements.Count; i++)
            {
                var stmt = block.Statements[i];
                if (stmt is Phi phi)
                {
                    var changed = false;
                    var srcs = phi.Sources.ToArray();
                    for (var k = 0; k < srcs.Length; k++)
                    {
                        if (srcs[k] is { } src && clobbers.TryGetValue(src, out var clobbered))
                        {
                            srcs[k] = clobbered;
                            changed = true;
                        }
                    }
                    if (changed) block.Statements[i] = phi with { Sources = srcs };
                }
                else
                {
                    block.Statements[i] = ExprMap.MapOperands(stmt, e => ExprMap.Map(e, node =>
                        node is Use u && clobbers.TryGetValue(u.Variable, out var clobbered) && u.Width <= clobbered.Width
                            ? clobbered.Read(u.Width) : null));
                }
            }
        }
    }

    private static bool SplitTouchesCallBlocks(Block joinG, HashSet<Block> callBlocks)
    {
        if (callBlocks.Contains(joinG)) return true;
        foreach (var p in joinG.Predecessors)
            if (callBlocks.Contains(p)) return true;
        var current = joinG;
        for (var step = 0; step < 8; step++)
        {
            var nexts = current.NormalSuccessors.Distinct<Block>(ReferenceEqualityComparer.Instance).ToArray();
            if (nexts.Length != 1)
            {
                foreach (var n in nexts)
                    if (callBlocks.Contains(n)) return true;
                break;
            }
            var next = nexts[0];
            if (ReferenceEquals(next, joinG)) break;
            if (callBlocks.Contains(next)) return true;
            if (next.Predecessors.Count != 1) break;
            current = next;
        }
        return false;
    }

    private static bool RegionOverlapsTouched(
        RegionApplyPlan plan,
        HashSet<Block> touched,
        HashSet<Block> touchedSharedTerminals,
        HashSet<Block> sharedHandlers)
    {
        if (touched.Count == 0 && touchedSharedTerminals.Count == 0) return false;
        var fp = plan.Footprint;
        if (fp.OwnedBlocksG.Overlaps(touched) || fp.OwnedBlocksG.Overlaps(touchedSharedTerminals)) return true;
        if (fp.SharedTerminalBlocksG.Overlaps(touched)) return true;
        if (plan.ExitBlocks.Any(b => touched.Contains(b) || touchedSharedTerminals.Contains(b))) return true;
        if (plan.RetainedExceptionTarget is { } ex)
        {
            if (touchedSharedTerminals.Contains(ex) || (touched.Contains(ex) && !sharedHandlers.Contains(ex))) return true;
            if (fp.SharedTerminalBlocksG.Overlaps(touchedSharedTerminals)) return true;
        }
        return false;
    }

    private static void RecordTouchedBlocks(RegionApplyPlan plan, HashSet<Block> touched, bool includeSharedTerminals)
    {
        touched.UnionWith(plan.Footprint.OwnedBlocksG);
        if (includeSharedTerminals) touched.UnionWith(plan.Footprint.SharedTerminalBlocksG);
        touched.UnionWith(plan.ExitBlocks);
        if (plan.RetainedExceptionTarget is { } ex) touched.Add(ex);
    }

    // =========================================================================
    // 1. 调用事实核对与改写
    // =========================================================================

    private RuleDecisionStatus ValidateCallFact(
        CandidateItem item,
        CallFact fact,
        AnalysisSnapshot snapshot,
        bool allowFoldedTieBreak,
        out CallApplyPlan? plan,
        out string? reason,
        out HashSet<Variable>? liveResults)
    {
        plan = null;
        liveResults = null;
        var index = snapshot.Index;
        var graphG = snapshot.GraphG;
        if (!index.IsValid(fact.Call))
        {
            reason = "调用点句柄无效";
            return RuleDecisionStatus.Rejected;
        }
        var callRec = index.Call(fact.Call);
        var blockG = callRec.GraphBlock;

        var stmtIndex = FindCallIndex(blockG, callRec.GraphCall.Site);
        if (stmtIndex < 0)
        {
            reason = "调用点在主图 G 中已不存在";
            return RuleDecisionStatus.Rejected;
        }
        var callG = (Call)blockG.Statements[stmtIndex];

        // 1. 解析签名规格（通过 W4/W5）并独立核对身份（图纸 6.3）
        List<(Storage Reg, int MinWidth)> expectedReads = [];
        List<Storage> expectedResults = [];
        bool requiresStackPointer = false;
        RuntimeOp? targetOp = callG.Op;
        MethodRef? targetResolved = callG.Resolved;
        Expr? delegateReceiverExpr = callG.DelegateReceiver;
        Expr targetExpr = callG.Target;
        IReadOnlyList<MethodRef>? ambiguousFoldedCandidates = null;

        if (fact.Signature is ManagedSignatureSpec managedSpec)
        {
            if (fact.Identity is not ManagedCallIdentity mid)
            {
                reason = "托管签名规格必须配对 ManagedCallIdentity";
                return RuleDecisionStatus.Rejected;
            }
            if (!NativeBindings.MethodInstances.Equals(mid.Method, managedSpec.Method))
            {
                reason = $"调用身份 {mid.Method} 与签名方法 {managedSpec.Method} 不一致";
                return RuleDecisionStatus.Rejected;
            }

            if (!VerifyManagedIdentity(callG, callRec.CopyCall, blockG, stmtIndex, mid, snapshot, allowFoldedTieBreak, out targetOp, out targetResolved, out delegateReceiverExpr, out targetExpr, out ambiguousFoldedCandidates, out reason))
                return RuleDecisionStatus.Rejected;

            // 核对 DoesNotReturn：只有内核自己独立知道目标不返回时才允许为 true
            if (!VerifyDoesNotReturn(callG, targetOp, fact.DoesNotReturn, snapshot, out reason))
                return RuleDecisionStatus.Rejected;

            var machineSig = managedSpec.Form switch
            {
                ManagedSignatureForm.Standard => snapshot.Abi.Machine(managedSpec.Method, out _),
                ManagedSignatureForm.Constrained when managedSpec.Constraint is not null =>
                    snapshot.Abi.ConstrainedMachine(managedSpec.Constraint, managedSpec.Method),
                ManagedSignatureForm.Invoker => snapshot.Abi.Invoker(managedSpec.Method),
                ManagedSignatureForm.ConstrainedInvoker when managedSpec.Constraint is not null =>
                    snapshot.Abi.ConstrainedInvoker(managedSpec.Constraint, managedSpec.Method),
                _ => null,
            };
            if (machineSig is null)
            {
                reason = $"无法按托管 ABI 分类方法 {managedSpec.Method}（{managedSpec.Form}）";
                return RuleDecisionStatus.Rejected;
            }

            requiresStackPointer = machineSig.StackInputs().Any();
            var seenReads = new HashSet<Storage>();
            foreach (var (argValue, piece) in machineSig.InputPieces())
            {
                // 委托调用的接收者经 DelegateReceiver 承载，隐式 method_code / method 字段读取随归一化丢弃
                if (mid.Dispatch == ManagedDispatchKind.Delegate && argValue is { Index: < 0 })
                    continue;
                if (piece.Register.Bank is not (Bank.Gpr or Bank.Vec)) continue;
                if (seenReads.Add(piece.Register)) expectedReads.Add((piece.Register, piece.Width));
            }
            if (!callG.IsTail && !fact.DoesNotReturn)
            {
                if (machineSig.Return is { Transfer: Transfer.Value } ret)
                {
                    var seenRes = new HashSet<Storage>();
                    foreach (var piece in ret.Pieces)
                    {
                        if (piece.Register.Bank is Bank.Gpr or Bank.Vec && seenRes.Add(piece.Register))
                            expectedResults.Add(piece.Register);
                    }
                }
                else if (snapshot.Abi.Convention.ResultBufferReturnedInIntegerResult
                    && managedSpec.Form is ManagedSignatureForm.Standard or ManagedSignatureForm.Constrained
                    && machineSig.Return is { Transfer: Transfer.ResultBuffer, Size: > 0 }
                    && snapshot.Abi.Convention.IntegerResults.Length > 0)
                {
                    expectedResults.Add(snapshot.Abi.Convention.IntegerResults[0]);
                }
            }
        }
        else if (fact.Signature is CPrototypeSignatureSpec cSpec)
        {
            if (!VerifyNonManagedIdentity(callG, callRec.CopyCall, fact.Identity, cSpec, snapshot, out targetOp, out var verifiedCSpec, out reason))
                return RuleDecisionStatus.Rejected;

            // 核对 DoesNotReturn：只有内核自己独立知道目标不返回时才允许为 true
            if (!VerifyDoesNotReturn(callG, targetOp, fact.DoesNotReturn, snapshot, out reason))
                return RuleDecisionStatus.Rejected;

            var effectiveSpec = verifiedCSpec!;
            var cArgs = new CArgKind[effectiveSpec.Parameters.Count];
            for (var i = 0; i < effectiveSpec.Parameters.Count; i++)
                cArgs[i] = effectiveSpec.Parameters[i] == CValueKind.IntegerOrPointer ? CArgKind.Integer : CArgKind.Float;
            var cRet = effectiveSpec.Return switch
            {
                null => CArgKind.Void,
                CValueKind.IntegerOrPointer => CArgKind.Integer,
                _ => CArgKind.Float,
            };
            var cSig = snapshot.Abi.Convention.CCallSignature(cArgs, cRet, "call-fact");
            var activeIndices = effectiveSpec.ActiveParameterIndices ?? Enumerable.Range(0, effectiveSpec.Parameters.Count).ToArray();
            var seenReads = new HashSet<Storage>();
            foreach (var idx in activeIndices)
            {
                if ((uint)idx >= (uint)cSig.Reads.Length)
                {
                    reason = $"C 原型有效实参下标 {idx} 越界";
                    return RuleDecisionStatus.Rejected;
                }
                var reg = cSig.Reads[idx];
                var minWidth = effectiveSpec.Parameters[idx] switch
                {
                    CValueKind.Float32 => 32,
                    CValueKind.Float64 => 64,
                    _ => 32,
                };
                if (seenReads.Add(reg)) expectedReads.Add((reg, minWidth));
            }
            if (!callG.IsTail && !fact.DoesNotReturn)
                expectedResults.AddRange(cSig.Results);
        }
        else
        {
            reason = $"不支持的调用签名规格 {fact.Signature.GetType().Name}";
            return RuleDecisionStatus.Rejected;
        }

        // 2. 冲突与幂等检查：不能把已有绑定覆盖为不兼容的身份
        if (callG.Resolved is not null && targetResolved is not null
            && !NativeBindings.MethodInstances.Equals(callG.Resolved, targetResolved))
        {
            reason = $"调用点已有目标 {callG.Resolved}，与新目标 {targetResolved} 冲突";
            return RuleDecisionStatus.Rejected;
        }
        var monotonicOpRefinement = callG.Op is { Operand: null } existingOp
            && targetOp is { Operand: not null }
            && existingOp.Kind == targetOp.Kind;
        if (callG.Op is not null && targetOp is not null && !Equals(callG.Op, targetOp) && !monotonicOpRefinement)
        {
            reason = $"调用点已有操作 {callG.Op}，与新操作 {targetOp} 冲突";
            return RuleDecisionStatus.Rejected;
        }

        // 3. 存储相容性核对（图纸 6.3：机器签名必须与调用点实际读写的存储相容）
        if (requiresStackPointer && callG.StackPointer is null)
        {
            reason = "签名需要栈传参，但调用点缺少栈指针记录";
            return RuleDecisionStatus.Rejected;
        }

        var prefixCount = callG.Arguments.Length - callG.Sources.Length;
        if (prefixCount < 0)
        {
            reason = "调用点 Sources 长度超过 Arguments";
            return RuleDecisionStatus.Rejected;
        }

        var newArgs = new List<Expr>();
        var newSources = new List<Storage>();
        for (var i = 0; i < prefixCount; i++) newArgs.Add(callG.Arguments[i]);
        foreach (var (reg, minWidth) in expectedReads)
        {
            var captured = callG.CapturedIndex(reg, minWidth);
            if (captured < 0)
            {
                reason = $"调用点未捕获签名所需的输入存储 {reg}（至少 {minWidth} 位）";
                return RuleDecisionStatus.Rejected;
            }
            newArgs.Add(callG.Arguments[captured]);
            newSources.Add(reg);
        }

        var newResults = new List<Storage>();
        var newDefines = new List<Variable>();
        var keptResultIndices = new HashSet<int>();
        foreach (var reg in expectedResults)
        {
            var rIdx = Array.IndexOf(callG.Results, reg);
            if (rIdx < 0)
            {
                reason = $"调用点未定义签名所需的结果存储 {reg}";
                return RuleDecisionStatus.Rejected;
            }
            keptResultIndices.Add(rIdx);
            newResults.Add(callG.Results[rIdx]);
            if (rIdx < callG.Defines.Length) newDefines.Add(callG.Defines[rIdx]);
        }

        var droppedDefines = new List<Variable>();
        for (var i = 0; i < callG.Defines.Length; i++)
        {
            if (!keptResultIndices.Contains(i) && callG.Defines[i] is { } dropped)
                droppedDefines.Add(dropped);
        }

        // 若被裁掉的结果在后续语句中仍有活使用，需确认能够安全插入 clobber 定义，否则视为与调用现场不兼容
        var liveDropped = FindLiveVariables(graphG, droppedDefines);
        Block? clobberBlockG = null;
        if (liveDropped.Count > 0 && stmtIndex == blockG.Statements.Count - 1 && (blockG.Handler is not null || callG.EndsNormalFlow))
        {
            if (blockG.Handler is not null && !callG.EndsNormalFlow && blockG.NormalSuccessorCount == 1
                && blockG.NormalSuccessors.First() is { Predecessors.Count: 1 } normSucc
                && AllUsesDominatedBy(graphG, liveDropped, blockG, normSucc))
            {
                clobberBlockG = normSucc;
            }
            else
            {
                liveResults = liveDropped;
                reason = $"被收窄掉的调用结果 {string.Join(", ", liveDropped)} 在调用点出口仍被观察";
                return RuleDecisionStatus.Rejected;
            }
        }

        // 幂等检查：若改写后与当前 callG 完全一致则视作 NoOp（避免死循环）
        var identityUnchanged = Equals(callG.Op, targetOp)
            && (callG.Resolved is null ? targetResolved is null : targetResolved is not null && NativeBindings.MethodInstances.Equals(callG.Resolved, targetResolved))
            && callG.DoesNotReturn == fact.DoesNotReturn
            && Equals(callG.DelegateReceiver, delegateReceiverExpr)
            && Equals(callG.Target, targetExpr);
        var signatureUnchanged = callG.Sources.Length == newSources.Count
            && callG.Sources.AsSpan().SequenceEqual(newSources.ToArray())
            && callG.Arguments.Length == newArgs.Count
            && callG.Results.Length == newResults.Count
            && callG.Results.AsSpan().SequenceEqual(newResults.ToArray());
        if (identityUnchanged && signatureUnchanged)
        {
            reason = "调用事实已满足";
            return RuleDecisionStatus.NoOp;
        }

        plan = new CallApplyPlan(
            item,
            fact,
            blockG,
            callG.Site,
            targetOp,
            targetResolved,
            delegateReceiverExpr,
            targetExpr,
            fact.DoesNotReturn,
            newArgs.ToArray(),
            newSources.ToArray(),
            newResults.ToArray(),
            newDefines.ToArray(),
            liveDropped.ToArray(),
            clobberBlockG,
            ambiguousFoldedCandidates);
        reason = null;
        return RuleDecisionStatus.Applied;
    }

    private static bool CommitCallFact(CallApplyPlan plan, out string? reason)
    {
        var blockG = plan.BlockG;
        var stmtIndex = FindCallIndex(blockG, plan.Site);
        if (stmtIndex < 0)
        {
            reason = "调用点在提交改写前已不存在";
            return false;
        }
        var callG = (Call)blockG.Statements[stmtIndex];

        var updatedCall = callG with
        {
            Op = plan.TargetOp,
            Resolved = plan.TargetResolved,
            DoesNotReturn = plan.DoesNotReturn,
            DelegateReceiver = plan.DelegateReceiver,
            Target = plan.TargetExpr,
            Arguments = plan.NewArgs,
            Sources = plan.NewSources,
            Results = plan.NewResults,
            Defines = plan.NewDefines,
        };
        blockG.Statements[stmtIndex] = updatedCall;

        if (plan.LiveDropped.Length > 0)
        {
            if (plan.ClobberBlockG is { } targetBlock)
            {
                var insertAt = 0;
                while (insertAt < targetBlock.Statements.Count && targetBlock.Statements[insertAt] is Phi)
                    insertAt++;
                foreach (var v in plan.LiveDropped)
                    targetBlock.Statements.Insert(insertAt++, new Define(callG.Address, v, callG.Site.Clobbered(v.Storage).Read(v.Width)));
            }
            else
            {
                var insertAt = stmtIndex + 1;
                foreach (var v in plan.LiveDropped)
                    blockG.Statements.Insert(insertAt++, new Define(callG.Address, v, callG.Site.Clobbered(v.Storage).Read(v.Width)));
            }
        }

        if (plan.DoesNotReturn && !callG.DoesNotReturn)
        {
            if (stmtIndex + 1 < blockG.Statements.Count)
                blockG.Statements.RemoveRange(stmtIndex + 1, blockG.Statements.Count - (stmtIndex + 1));
            for (var s = blockG.NormalSuccessorCount - 1; s >= 0; s--)
                MachineFunction.RemoveEdgeAt(blockG, s);
        }

        reason = null;
        return true;
    }

    private static bool VerifyDoesNotReturn(
        Call callG,
        RuntimeOp? targetOp,
        bool claimedDoesNotReturn,
        AnalysisSnapshot snapshot,
        out string? reason)
    {
        var kernelKnowsNoReturn = KernelKnowsDoesNotReturn(callG, targetOp, snapshot);
        if (claimedDoesNotReturn && !kernelKnowsNoReturn)
        {
            reason = "内核无法独立证实该调用点不返回，拒绝采纳 DoesNotReturn=true 声明";
            return false;
        }
        if (!claimedDoesNotReturn && callG.DoesNotReturn)
        {
            reason = "调用点已被内核证实不返回，不能改标为可返回";
            return false;
        }
        reason = null;
        return true;
    }

    private static bool KernelKnowsDoesNotReturn(Call callG, RuntimeOp? targetOp, AnalysisSnapshot snapshot)
    {
        if (callG.DoesNotReturn) return true;
        if (targetOp is { } op && HelperPrototypes.IsNoReturnOp(op.Kind)) return true;
        if (callG is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
            && snapshot.Facts.Helpers.At(target.Value) is { Kind: not HelperKind.Unknown } helper
            && (HelperPrototypes.IsNoReturn(helper.Kind)
                || (helper.Kind == HelperKind.Import && helper.Detail is { } imp && snapshot.Facts.Base.PlatformImports.IsNoReturnImport(imp))))
            return true;
        return false;
    }

    private static bool VerifyManagedIdentity(
        Call callG,
        Call copyCall,
        Block blockG,
        int stmtIndexG,
        ManagedCallIdentity identity,
        AnalysisSnapshot snapshot,
        bool allowFoldedTieBreak,
        out RuntimeOp? op,
        out MethodRef? resolved,
        out Expr? delegateReceiver,
        out Expr targetExpr,
        out IReadOnlyList<MethodRef>? ambiguousFoldedCandidates,
        out string? reason)
    {
        op = callG.Op;
        resolved = identity.Method;
        delegateReceiver = callG.DelegateReceiver;
        targetExpr = callG.Target;
        ambiguousFoldedCandidates = null;

        switch (identity.Dispatch)
        {
            case ManagedDispatchKind.Direct:
                if (callG.Op is not null)
                {
                    reason = $"调用点已绑定运行时操作 {callG.Op}，不能改标为直接托管调用";
                    return false;
                }
                if (callG is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
                {
                    reason = "直接托管调用事实只能应用于直接调用点";
                    return false;
                }
                var shape = snapshot.Shapes.Of(callG with { Resolved = null });
                if (shape.TargetProblem is { } problem && !shape.HasMixedAbi)
                {
                    reason = $"直接调用入口核对失败：{problem}";
                    return false;
                }
                if (!shape.ProvesInstance(identity.Method))
                {
                    reason = $"目标入口 0x{target.Value:x} 无法证明托管方法实例 {identity.Method}";
                    return false;
                }
                if (shape.Candidates.Count > 1 && callG.Resolved is null)
                {
                    var kernelBinding = allowFoldedTieBreak
                        ? snapshot.Types.ResolveWithFoldedTieBreak(copyCall)
                        : snapshot.Types.Binding(copyCall);
                    if (kernelBinding.Method is null || !NativeBindings.MethodInstances.Equals(kernelBinding.Method, identity.Method))
                    {
                        reason = $"直接调用多候选核对未选中 {identity.Method}（内核判定：{kernelBinding.Reason}）";
                        return false;
                    }
                    if (kernelBinding.FoldedAmbiguous && kernelBinding.SurvivingCandidates is { Count: > 1 } surviving)
                        ambiguousFoldedCandidates = surviving;
                }
                op = null;
                reason = null;
                return true;

            case ManagedDispatchKind.Virtual:
            {
                if (callG.Op is not null)
                {
                    reason = $"调用点已绑定运行时操作 {callG.Op}，不能改标为虚调用";
                    return false;
                }
                if (callG.Kind is not (CallKind.Indirect or CallKind.TailIndirect))
                {
                    reason = "虚调用事实只能应用于间接调用点";
                    return false;
                }
                if (identity.VtableSlot is not (int slot and >= 0 and < ushort.MaxValue))
                {
                    reason = $"虚调用缺少有效的虚表槽号（收到 {identity.VtableSlot?.ToString() ?? "null"}）";
                    return false;
                }
                if (snapshot.Abi.Machine(identity.Method, out _) is not { This: { } selfPiece, MethodInfo: { } infoPiece })
                {
                    reason = $"无法按虚调用签名分类方法 {identity.Method}";
                    return false;
                }
                var ops = snapshot.Values.Operands(copyCall);
                if (ops.Count == 0)
                {
                    reason = "间接调用缺少目标操作数";
                    return false;
                }
                var copyArgs = snapshot.Values.Arguments(copyCall);
                var receiver = SymTable.Resolve(snapshot.Values.ArgumentContent(copyCall, selfPiece, copyArgs));
                if (receiver is UnknownSym or UndefSym)
                {
                    reason = "虚调用缺少有效的接收者实参";
                    return false;
                }
                var layout = snapshot.Facts.ImageContract.RuntimeLayout;
                var ptrBits = snapshot.Facts.ImageContract.PointerBits;
                if (SymTable.Resolve(ops[0]) is not ReadSym { Order: MemoryOrder.None } ptrRead
                    || ptrRead.Width != ptrBits
                    || snapshot.Types.Decompose(ptrRead.Address) is not (var ptrRoot, var ptrOffset, null, _)
                    || layout.VtableEntryAt(ptrOffset) is not (var actualSlot, VtableField.MethodPointer))
                {
                    reason = "虚调用目标不是从类虚表槽读取的方法指针";
                    return false;
                }
                if (actualSlot != slot)
                {
                    reason = $"虚调用声明的虚表槽号 {slot} 与调用目标读取的槽号 {actualSlot} 不符";
                    return false;
                }
                if (!IsKlassReadOf(ptrRoot, receiver, ptrBits, snapshot.Types))
                {
                    reason = "虚调用目标的虚表类指针并非来自该调用的接收者对象头";
                    return false;
                }
                var hidden = ReadCallPieceInput(snapshot, copyCall, infoPiece, MachineSignature.MethodInfoIndex);
                if (hidden is null
                    || SymTable.Resolve(hidden) is not ReadSym { Order: MemoryOrder.None } miRead
                    || miRead.Width != ptrBits
                    || snapshot.Types.Decompose(miRead.Address) is not (var miRoot, var miOffset, null, _)
                    || layout.VtableEntryAt(miOffset) is not (var miSlot, VtableField.MethodInfo)
                    || miSlot != slot
                    || (!ReferenceEquals(SymTable.Resolve(miRoot), SymTable.Resolve(ptrRoot))
                        && !IsKlassReadOf(miRoot, receiver, ptrBits, snapshot.Types)))
                {
                    reason = $"虚调用隐藏 MethodInfo 实参与同接收者槽 {slot} 的虚表项不符";
                    return false;
                }
                var expectedMethod = snapshot.Types.VirtualMethod(ops[0], receiver, VtableField.MethodPointer);
                if (expectedMethod is null || !NativeBindings.MethodInstances.Equals(expectedMethod, identity.Method))
                {
                    reason = $"虚调用声明的方法 {identity.Method} 与接收者槽 {slot} 解析出的 {expectedMethod?.ToString() ?? "未知"} 不符";
                    return false;
                }
                op = new RuntimeOp(OpKind.CallVirtual, slot);
                reason = null;
                return true;
            }

            case ManagedDispatchKind.Interface:
            {
                if (callG.Op is not null)
                {
                    reason = $"调用点已绑定运行时操作 {callG.Op}，不能改标为接口调用";
                    return false;
                }
                if (callG.Kind is not (CallKind.Indirect or CallKind.TailIndirect))
                {
                    reason = "接口调用事实只能应用于间接调用点";
                    return false;
                }
                if (identity.InterfaceType is not DefinitionRef { Definition.IsInterface: true } ifaceType
                    || identity.VtableSlot is not (int slot and >= 0 and < ushort.MaxValue))
                {
                    reason = "接口调用缺少有效的接口类型或槽号";
                    return false;
                }
                if (snapshot.Abi.Machine(identity.Method, out _) is not { This: { } selfPiece, MethodInfo: { } infoPiece })
                {
                    reason = $"无法按接口调用签名分类方法 {identity.Method}";
                    return false;
                }
                var ops = snapshot.Values.Operands(copyCall);
                if (ops.Count == 0)
                {
                    reason = "接口调用缺少目标操作数";
                    return false;
                }
                var copyArgs = snapshot.Values.Arguments(copyCall);
                var receiver = SymTable.Resolve(snapshot.Values.ArgumentContent(copyCall, selfPiece, copyArgs));
                if (receiver is UnknownSym or UndefSym)
                {
                    reason = "接口调用缺少有效的接收者实参";
                    return false;
                }
                if (DispatchLookupSource.FromField(ops[0], VtableField.MethodPointer, snapshot.Types) is not { Index: 0, Site: var lookup } row
                    || lookup.Op?.Kind != OpKind.InterfaceInvokeData)
                {
                    reason = "接口调用目标并非来自 InterfaceInvokeData.methodPtr";
                    return false;
                }
                if (snapshot.Types.InterfaceSlot(lookup, receiver) is not (var actualContract, var actualSlot))
                {
                    reason = "InterfaceInvokeData 的接收者或接口槽与当前接口调用不匹配";
                    return false;
                }
                if (!TypeRefs.Representations.Equals(actualContract, ifaceType) || actualSlot != slot)
                {
                    reason = $"接口调用声明 ({ifaceType}, {slot}) 与查找操作 ({actualContract}, {actualSlot}) 不符";
                    return false;
                }
                var hidden = ReadCallPieceInput(snapshot, copyCall, infoPiece, MachineSignature.MethodInfoIndex);
                if (!ReferenceEquals(DispatchLookupSource.FromField(hidden, VtableField.MethodInfo, snapshot.Types), row))
                {
                    reason = "接口调用隐藏 MethodInfo 并非来自同一次 InterfaceInvokeData.method";
                    return false;
                }
                var expectedMethod = DispatchResolution.Slot(ifaceType, slot, interfaceOnly: true);
                if (expectedMethod is null || !NativeBindings.MethodInstances.Equals(expectedMethod, identity.Method))
                {
                    reason = $"接口调用声明的方法 {identity.Method} 与接口槽 ({ifaceType}, {slot}) 解析出的 {expectedMethod?.ToString() ?? "未知"} 不符";
                    return false;
                }
                op = new RuntimeOp(OpKind.CallInterface, ValueTuple.Create<object?, int>(ifaceType, slot));
                reason = null;
                return true;
            }

            case ManagedDispatchKind.Delegate:
            {
                if (callG.Op is not null)
                {
                    reason = $"调用点已绑定运行时操作 {callG.Op}，不能改标为委托调用";
                    return false;
                }
                if (callG.Kind is not (CallKind.Indirect or CallKind.TailIndirect))
                {
                    reason = "委托调用事实只能应用于间接调用点";
                    return false;
                }
                if (identity.DelegateReceiver is not { } delValId || !snapshot.Index.IsValid(delValId))
                {
                    reason = "委托调用缺少有效的 DelegateReceiver 句柄";
                    return false;
                }
                var ops = snapshot.Values.Operands(copyCall);
                if (ops.Count == 0)
                {
                    reason = "委托调用缺少目标操作数";
                    return false;
                }
                var layout = snapshot.Facts.ImageContract.RuntimeLayout;
                var ptrBits = snapshot.Facts.ImageContract.PointerBits;
                if (!TryReadDelegateField(ops[0], layout.DelegateInvokeImpl, ptrBits, snapshot.Types, out var actualDelegate))
                {
                    reason = "委托调用目标并非读取自 Il2CppDelegate.invoke_impl";
                    return false;
                }
                var claimedDelegate = SymTable.Resolve(snapshot.Index.Value(delValId));
                if (!ReferenceEquals(actualDelegate, claimedDelegate))
                {
                    reason = "委托调用声明的 DelegateReceiver 与 invoke_impl 所属委托对象不符";
                    return false;
                }
                if (snapshot.Types.TypeOf(actualDelegate) is not DefinitionRef delDef
                    || DelegateFacts.Invoke(delDef) is not { } expectedInvoke
                    || !NativeBindings.MethodInstances.Equals(expectedInvoke, identity.Method))
                {
                    reason = $"委托调用声明的方法 {identity.Method} 与委托类型 {snapshot.Types.TypeOf(actualDelegate)?.ToString() ?? "未知"} 的 Invoke 方法不符";
                    return false;
                }
                if (snapshot.Abi.Machine(identity.Method, out _) is not { This: { } selfPiece, MethodInfo: { } infoPiece })
                {
                    reason = $"无法按委托 Invoke 签名分类方法 {identity.Method}";
                    return false;
                }
                var copyArgs = snapshot.Values.Arguments(copyCall);
                var ctxSym = snapshot.Values.ArgumentContent(copyCall, selfPiece, copyArgs);
                var hiddenSym = ReadCallPieceInput(snapshot, copyCall, infoPiece, MachineSignature.MethodInfoIndex);
                if (!TryReadDelegateField(ctxSym, layout.DelegateMethodCode, ptrBits, snapshot.Types, out var ctxDel)
                    || !ReferenceEquals(ctxDel, actualDelegate))
                {
                    reason = "委托调用的上下文实参并非读取自同一委托的 method_code";
                    return false;
                }
                if (hiddenSym is null
                    || !TryReadDelegateField(hiddenSym, layout.DelegateMethod, ptrBits, snapshot.Types, out var miDel)
                    || !ReferenceEquals(miDel, actualDelegate))
                {
                    reason = "委托调用的隐藏 MethodInfo 并非读取自同一委托的 method 字段";
                    return false;
                }
                if (!TryMaterializeExprInGraph(delValId, blockG, stmtIndexG, snapshot, out var delExpr, out var matErr))
                {
                    reason = $"委托接收者在调用点不可用：{matErr}";
                    return false;
                }
                op = new RuntimeOp(OpKind.CallDelegate, identity.Method);
                delegateReceiver = delExpr;
                targetExpr = new Symbol(SymbolKind.Method, identity.Method);
                reason = null;
                return true;
            }

            case ManagedDispatchKind.MethodPointer:
            {
                if (callG.Op is not null)
                {
                    reason = $"调用点已绑定运行时操作 {callG.Op}，不能改标为方法指针调用";
                    return false;
                }
                if (callG.Kind is not (CallKind.Indirect or CallKind.TailIndirect))
                {
                    reason = "方法指针调用事实只能应用于间接调用点";
                    return false;
                }
                var ops = snapshot.Values.Operands(copyCall);
                if (ops.Count == 0)
                {
                    reason = "方法指针调用缺少目标操作数";
                    return false;
                }
                var layout = snapshot.Facts.ImageContract.RuntimeLayout;
                var ptrBits = snapshot.Facts.ImageContract.PointerBits;
                MethodRef? actualMethod = SymTable.Resolve(ops[0]) switch
                {
                    EntitySym { Symbol: { Kind: SymbolKind.MethodPointer, Value: MethodRef m } } => m,
                    ReadSym { Order: MemoryOrder.None } r when r.Width == ptrBits
                        && snapshot.Types.Decompose(r.Address) is (EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef m } }, var off, null, _)
                        && off == layout.MethodPointer => m,
                    _ => null,
                };
                if (actualMethod is null || !NativeBindings.MethodInstances.Equals(actualMethod, identity.Method))
                {
                    reason = $"方法指针目标解析为 {actualMethod?.ToString() ?? "未知"}，与声明的方法 {identity.Method} 不符";
                    return false;
                }
                if (snapshot.Abi.Machine(identity.Method, out _) is { MethodInfo: { } infoPiece }
                    && ReadCallPieceInput(snapshot, copyCall, infoPiece, MachineSignature.MethodInfoIndex) is { } hiddenVal
                    && SymTable.Resolve(hiddenVal) is EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef hiddenMethod } }
                    && !NativeBindings.MethodInstances.Equals(hiddenMethod, identity.Method))
                {
                    reason = $"方法指针调用隐藏 MethodInfo {hiddenMethod} 与目标方法 {identity.Method} 不符";
                    return false;
                }
                op = new RuntimeOp(OpKind.CallMethodPointer, identity.Method);
                reason = null;
                return true;
            }

            case ManagedDispatchKind.GenericVirtual:
            {
                // F11 泛型虚方法调用（模板目录 §2.11；il2cpp-codegen-il2cpp.h:398-423；ECMA-335 III.4.2）
                if (callG.Op is not null)
                {
                    reason = $"调用点已绑定运行时操作 {callG.Op}，不能改标为泛型虚调用";
                    return false;
                }
                if (callG.Kind is not (CallKind.Indirect or CallKind.TailIndirect))
                {
                    reason = "泛型虚调用事实只能应用于间接调用点";
                    return false;
                }
                if (identity.Method.Method is not { IsStatic: false, IsVirtual: true }
                    || identity.Method.MethodArguments.Count == 0)
                {
                    reason = $"方法 {identity.Method} 不是带方法泛型实参的虚方法";
                    return false;
                }
                if (snapshot.Abi.Machine(identity.Method, out _) is not { This: { } selfPiece, MethodInfo: { } infoPiece })
                {
                    reason = $"无法按泛型虚调用签名分类方法 {identity.Method}";
                    return false;
                }
                var ops = snapshot.Values.Operands(copyCall);
                if (ops.Count == 0)
                {
                    reason = "泛型虚调用缺少目标操作数";
                    return false;
                }
                var copyArgs = snapshot.Values.Arguments(copyCall);
                var receiver = SymTable.Resolve(snapshot.Values.ArgumentContent(copyCall, selfPiece, copyArgs));
                if (receiver is UnknownSym or UndefSym)
                {
                    reason = "泛型虚调用缺少有效的接收者实参";
                    return false;
                }
                if (DispatchLookupSource.FromField(ops[0], VtableField.MethodPointer, snapshot.Types) is not { Index: 0, Site: var lookup } row
                    || lookup.Op is not { Kind: OpKind.ResolveGenericVirtual, Operand: MethodRef requested }
                    || !NativeBindings.MethodInstances.Equals(requested, identity.Method))
                {
                    reason = "泛型虚调用目标并非来自匹配同方法的 ResolveGenericVirtual.virtualMethodPointer";
                    return false;
                }
                var hidden = ReadCallPieceInput(snapshot, copyCall, infoPiece, MachineSignature.MethodInfoIndex);
                if (hidden is null || !ReferenceEquals(SymTable.Resolve(hidden), row))
                {
                    reason = "泛型虚调用隐藏 MethodInfo 并非来自同一次 ResolveGenericVirtual 返回值";
                    return false;
                }
                var layout = snapshot.Facts.ImageContract.RuntimeLayout;
                var ptrBits = snapshot.Facts.ImageContract.PointerBits;
                var lookupOps = snapshot.Values.Operands(lookup);
                if (lookupOps.Count < 3
                    || SymTable.Resolve(lookupOps[1]) is not ReadSym { Order: MemoryOrder.None } declRead
                    || declRead.Width != ptrBits)
                {
                    reason = "ResolveGenericVirtual 缺少有效的声明槽 MethodInfo 读取";
                    return false;
                }
                if (requested.Method.Owner.IsInterface)
                {
                    if (DispatchLookupSource.FromField(declRead, VtableField.MethodInfo, snapshot.Types) is not { Index: 0, Site: var ifaceLookup }
                        || snapshot.Types.InterfaceSlot(ifaceLookup, receiver) is not (var actualContract, var actualSlot)
                        || !TypeRefs.Representations.Equals(actualContract, requested.DeclaringType)
                        || actualSlot != requested.Method.Slot)
                    {
                        reason = "泛型接口虚调用的接收者或接口槽与 ResolveGenericVirtual 不符";
                        return false;
                    }
                }
                else
                {
                    if (snapshot.Types.Decompose(declRead.Address) is not (var declRoot, var slotOffset, null, _)
                        || layout.VtableEntryAt(slotOffset) is not (var slot, VtableField.MethodInfo)
                        || slot != requested.Method.Slot
                        || !IsKlassReadOf(declRoot, receiver, ptrBits, snapshot.Types)
                        || snapshot.Types.TypeOf(receiver) is not { } ownerType
                        || !snapshot.Types.Types.IsAssignable(ownerType, requested.DeclaringType))
                    {
                        reason = "泛型类虚调用的接收者、虚表槽或声明类型与 ResolveGenericVirtual 不符";
                        return false;
                    }
                }
                op = new RuntimeOp(OpKind.CallGenericVirtual, identity.Method);
                reason = null;
                return true;
            }

            case ManagedDispatchKind.ConstrainedDirect:
            {
                // F11 受约束直接调用（模板目录 §2.12；il2cpp-codegen-il2cpp.h；ECMA-335 III.2.1）
                if (callG.Op is not null)
                {
                    reason = $"调用点已绑定运行时操作 {callG.Op}，不能改标为受约束调用";
                    return false;
                }
                if (callG is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const constrainedTarget })
                {
                    reason = "受约束直接调用事实只能应用于直接调用点";
                    return false;
                }
                if (identity.Constraint is not { } constraint
                    || identity.Method.Method is not { IsStatic: false, IsVirtual: true })
                {
                    reason = "受约束调用缺少有效的约束类型或虚方法声明";
                    return false;
                }
                if (snapshot.Abi.ConstrainedMachine(constraint, identity.Method) is not { This: not null, MethodInfo: { } infoPiece })
                {
                    reason = $"无法按受约束调用 ABI 分类 ({constraint}, {identity.Method})";
                    return false;
                }
                var hidden = ReadCallPieceInput(snapshot, copyCall, infoPiece, MachineSignature.MethodInfoIndex);
                Symbol? hiddenSym = hidden is null ? null : SymTable.Resolve(hidden) switch
                {
                    EntitySym e => e.Symbol,
                    ReadSym r => snapshot.Types.MetadataOperand(r),
                    _ => null,
                };
                if (hiddenSym is not { Kind: SymbolKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> rawPair })
                {
                    reason = "受约束调用的隐藏 MethodInfo 并非 Constrained 元数据项";
                    return false;
                }
                var instantiated = GenericContext.Instantiate(rawPair, snapshot.Method);
                if (instantiated is not ValueTuple<TypeRef, MethodRef> actualPair
                    || !TypeRefs.Representations.Equals(actualPair.Item1, constraint)
                    || !NativeBindings.MethodInstances.Equals(actualPair.Item2, identity.Method))
                {
                    reason = $"受约束调用声明 ({constraint}, {identity.Method}) 与隐藏 MethodInfo 不符";
                    return false;
                }
                var constrainedShape = snapshot.Shapes.Of(callG with { Resolved = null });
                MethodRef? expectedImpl = constraint is DefinitionRef concreteConstraint
                    ? snapshot.Types.ConstrainedTarget(concreteConstraint, identity.Method)
                    : identity.Method;
                if (expectedImpl is null || !constrainedShape.ProvesInstance(expectedImpl))
                {
                    reason = $"目标入口 0x{constrainedTarget.Value:x} 无法证明受约束调用实现 {expectedImpl?.ToString() ?? "未知"}";
                    return false;
                }
                op = new RuntimeOp(OpKind.CallConstrained, ValueTuple.Create(constraint, identity.Method));
                reason = null;
                return true;
            }

            // 三种 invoker 形态在对应共享泛型模板族接入核对前一律拒绝（图纸 6.3）
            case ManagedDispatchKind.Invoker:
            case ManagedDispatchKind.VirtualInvoker:
            case ManagedDispatchKind.ConstrainedInvoker:
                reason = $"托管分派形式 {identity.Dispatch} 的目标位置与元数据槽号核对尚未接入应用器，拒绝采纳";
                return false;

            default:
                reason = $"不支持的托管分派形式 {identity.Dispatch}";
                return false;
        }
    }

    private static bool IsKlassReadOf(Sym klassSym, Sym expectedOwner, int ptrBits, TypeOracle oracle) =>
        SymTable.Resolve(klassSym) is ReadSym { Order: MemoryOrder.None } klassRead
        && klassRead.Width == ptrBits
        && oracle.Decompose(klassRead.Address) is (var owner, 0, null, _)
        && ReferenceEquals(SymTable.Resolve(owner), SymTable.Resolve(expectedOwner));

    private static bool TryReadDelegateField(Sym value, int expectedOffset, int ptrBits, TypeOracle oracle, out Sym delegateRoot)
    {
        delegateRoot = null!;
        if (SymTable.Resolve(value) is not ReadSym { Order: MemoryOrder.None } read
            || read.Width != ptrBits
            || oracle.Decompose(read.Address) is not (var root, var offset, null, _)
            || offset != expectedOffset)
            return false;
        delegateRoot = SymTable.Resolve(root);
        return delegateRoot is not (UnknownSym or UndefSym);
    }

    private static bool VerifyNonManagedIdentity(
        Call callG,
        Call copyCall,
        CallIdentity identity,
        CPrototypeSignatureSpec claimedSpec,
        AnalysisSnapshot snapshot,
        out RuntimeOp? op,
        out CPrototypeSignatureSpec? expectedSpec,
        out string? reason)
    {
        op = null;
        expectedSpec = null;

        if (callG.Resolved is not null)
        {
            reason = $"调用点已绑定托管方法 {callG.Resolved}，不能改标为非托管/运行时操作调用";
            return false;
        }
        if (callG is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
        {
            reason = "运行时操作与外部符号调用事实只能应用于直接调用点";
            return false;
        }
        if (snapshot.Facts.Helpers.At(target.Value) is not { Kind: not HelperKind.Unknown } helper)
        {
            reason = $"目标 0x{target.Value:x} 不是已识别的运行时 helper 或外部符号";
            return false;
        }

        switch (identity)
        {
            case ExternalCallIdentity ext:
            {
                var expectedHelperKind = ext.Kind == ExternalCallKind.Import ? HelperKind.Import : HelperKind.Export;
                if (helper.Kind != expectedHelperKind || !string.Equals(helper.Detail, ext.SymbolName, StringComparison.Ordinal))
                {
                    reason = $"目标 0x{target.Value:x}（{helper.Kind}:{helper.Detail}）与声明的外部符号 {ext.Kind}:{ext.SymbolName} 不符";
                    return false;
                }
                if (!TryExpectedExternalSpec(helper, snapshot.Facts.Base.PlatformImports, out expectedSpec, out var expectedOp))
                {
                    reason = $"外部符号 {ext.Kind}:{ext.SymbolName} 未在内核 C 原型表中登记，拒绝采纳";
                    return false;
                }
                if (!Equals(claimedSpec, expectedSpec))
                {
                    reason = $"外部符号 {ext.Kind}:{ext.SymbolName} 声明的 C 原型与内核原型表不符";
                    return false;
                }
                if (ext.Operation is not null && !Equals(ext.Operation, expectedOp))
                {
                    reason = $"外部符号 {ext.Kind}:{ext.SymbolName} 声明的操作 {ext.Operation} 与内核表 {expectedOp} 不符";
                    return false;
                }
                op = expectedOp;
                reason = null;
                return true;
            }

            case RuntimeOpCallIdentity runtime:
            {
                if (runtime.ExplicitArguments is { Count: > 0 })
                {
                    reason = "RuntimeOpCallIdentity.ExplicitArguments 在有对应实参来源核对前一律拒绝";
                    return false;
                }
                if (!TryExpectedRuntimeHelperSpec(helper, snapshot.Facts.Base.PlatformImports, out var expectedOpKind, out expectedSpec))
                {
                    reason = $"helper {helper.Kind} 未在内核运行时操作原型表中登记，拒绝采纳";
                    return false;
                }
                if (runtime.Operation.Kind != expectedOpKind)
                {
                    reason = $"目标 helper {helper.Kind} 对应操作 {expectedOpKind}，与声明的 {runtime.Operation.Kind} 不符";
                    return false;
                }
                if (!Equals(claimedSpec, expectedSpec))
                {
                    reason = $"helper {helper.Kind} 声明的 C 原型与内核原型表不符";
                    return false;
                }
                if (!OperationShapes.TryGet(expectedOpKind, out var shape))
                {
                    reason = $"运行时操作 {expectedOpKind} 未在内核操作形状表中登记，拒绝采纳";
                    return false;
                }
                var callArgCount = expectedSpec!.ActiveParameterIndices?.Count ?? expectedSpec.Parameters.Count;
                var callResCount = expectedSpec.Return is not null ? 1 : 0;
                if (callArgCount < shape.MinCallArgs || callArgCount > shape.MaxCallArgs
                    || callResCount < shape.MinResults || callResCount > shape.MaxResults)
                {
                    reason = $"运行时操作 {expectedOpKind} 原型形状（实参 {callArgCount}、结果 {callResCount}）与内核形状表不符";
                    return false;
                }
                if (!VerifyCallOperationOperand(copyCall, helper, expectedSpec, runtime.Operation, shape, snapshot, out reason))
                    return false;
                // K3 就地元数据初始化：仅接受带返回值的 inline 变体，且实参 0 必须是已登记的可表示元数据槽常量地址
                if (expectedOpKind == OpKind.InitializeRuntimeMetadata)
                {
                    if (!helper.ReturnsInitializedMetadata)
                    {
                        reason = "无返回值的元数据初始化 helper 只能随守卫区域整段消去，不能单独绑定为就地初始化调用";
                        return false;
                    }
                    if (!HasValidMetadataSlotArgument(copyCall, expectedSpec, snapshot))
                    {
                        reason = "就地元数据初始化调用的实参 0 不是已登记的可表示元数据槽常量地址";
                        return false;
                    }
                }
                // K3 纯 GC 写屏障通知：只允许不自带存储值的通知入口，且尾调用只允许出现在 void 方法中
                if (expectedOpKind == OpKind.WriteBarrier)
                {
                    if (helper.Barrier is not { StoredValue: null })
                    {
                        reason = "写屏障 helper 自带存储值或缺少纯通知契约，不能直接绑定为无 IL 效果的 WriteBarrier 通知";
                        return false;
                    }
                    if (callG.IsTail && !ManagedTypes.IsVoid(snapshot.Method.Method.ReturnType))
                    {
                        reason = "非 void 方法中的写屏障尾调用缺少返回值语义，不能绑定为 WriteBarrier 通知";
                        return false;
                    }
                }
                // 数组分配：若已携带类操作数须为与 helper 维数匹配的数组类型；3 参 NewArrayFull 要求下界指针为常量 0
                if (expectedOpKind == OpKind.NewArray)
                {
                    if (runtime.Operation.Operand is TypeRef arrType)
                    {
                        if (arrType is not ArrayRef arrRef)
                        {
                            reason = $"NewArray 的类操作数必须是数组类型（收到 {arrType}）";
                            return false;
                        }
                        if ((helper.Kind == HelperKind.NewArrayFull) != !arrRef.IsVector)
                        {
                            reason = $"helper {helper.Kind} 与声明的数组类型 {arrRef} 维数不匹配";
                            return false;
                        }
                    }
                    if (helper.Kind == HelperKind.NewArrayFull && expectedSpec.Parameters.Count == 3
                        && !HasZeroConstantArgument(copyCall, expectedSpec, 2, snapshot))
                    {
                        reason = "三参 NewArrayFull 的第 3 实参（下界数组指针）必须为常量 0";
                        return false;
                    }
                }
                op = runtime.Operation;
                reason = null;
                return true;
            }

            default:
                reason = $"C 原型签名不支持调用身份 {identity.GetType().Name}";
                return false;
        }
    }

    private static bool TryExpectedExternalSpec(
        RuntimeHelper helper,
        IPlatformImports platformImports,
        out CPrototypeSignatureSpec? spec,
        out RuntimeOp? op)
    {
        spec = null;
        op = null;
        if (helper.Kind == HelperKind.Import && helper.Detail is { Length: > 0 } sym)
        {
            if (ImportCallRecognizer.FromPlatformImport(platformImports.ImportPrototype(sym)) is { } stdSpec)
            {
                spec = stdSpec;
                op = new RuntimeOp(OpKind.Import, sym);
                return true;
            }
            if (platformImports.ImportHelperPrototype(sym) is { } importProto)
            {
                spec = CPrototypeSignatureSpec.FromHelperPrototype(importProto);
                op = importProto.Operation is { } pk
                    ? new RuntimeOp(pk, null)
                    : new RuntimeOp(OpKind.Import, sym);
                return true;
            }
            return false;
        }
        if (helper.Kind == HelperKind.Export && helper.Detail is { Length: > 0 } expSym
            && RuntimeHelperAbi.Find(helper, platformImports) is { } expProto)
        {
            spec = CPrototypeSignatureSpec.FromHelperPrototype(expProto);
            op = expProto.Operation is { } pk
                ? new RuntimeOp(pk, expSym)
                : new RuntimeOp(OpKind.Export, expSym);
            return true;
        }
        return false;
    }

    private static bool TryExpectedRuntimeHelperSpec(
        RuntimeHelper helper,
        IPlatformImports platformImports,
        out OpKind expectedOpKind,
        out CPrototypeSignatureSpec? spec)
    {
        if (RuntimeHelperAbi.Find(helper, platformImports) is { Operation: { } protoOp } proto)
        {
            expectedOpKind = protoOp;
            spec = helper.Kind == HelperKind.NewArrayFull && proto.ParameterCount == 3
                ? new CPrototypeSignatureSpec(
                    [CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer],
                    CValueKind.IntegerOrPointer,
                    [0, 1])
                : CPrototypeSignatureSpec.FromHelperPrototype(proto);
            return true;
        }

        switch (helper.Kind)
        {
            case HelperKind.Raise:
                expectedOpKind = OpKind.Throw;
                spec = new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer], null);
                return true;
            case HelperKind.Unbox:
                expectedOpKind = OpKind.Unbox;
                spec = new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer], CValueKind.IntegerOrPointer);
                return true;
            case HelperKind.NewArray:
                expectedOpKind = OpKind.NewArray;
                spec = new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer], CValueKind.IntegerOrPointer);
                return true;
            case HelperKind.ArrayElementAddress:
                expectedOpKind = OpKind.ArrayElementAddress;
                spec = new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer], CValueKind.IntegerOrPointer);
                return true;
            case HelperKind.GenericVirtualResolver:
                expectedOpKind = OpKind.ResolveGenericVirtual;
                spec = new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer], CValueKind.IntegerOrPointer);
                return true;
            case HelperKind.WriteBarrier when helper.Barrier is { } barrier:
                expectedOpKind = OpKind.WriteBarrier;
                var positions = barrier.ArgumentPositions;
                var paramCount = positions.Length == 0 ? 0 : positions[^1] + 1;
                spec = new CPrototypeSignatureSpec(
                    Enumerable.Repeat(CValueKind.IntegerOrPointer, paramCount).ToArray(),
                    null,
                    positions);
                return true;
            default:
                expectedOpKind = default;
                spec = null;
                return false;
        }
    }

    private static bool VerifyCallOperationOperand(
        Call copyCall,
        RuntimeHelper helper,
        CPrototypeSignatureSpec expectedSpec,
        RuntimeOp operation,
        OperationShape shape,
        AnalysisSnapshot snapshot,
        out string? reason)
    {
        switch (shape.OperandRule)
        {
            case OpOperandRule.None:
                if (operation.Operand is not null)
                {
                    reason = $"运行时操作 {operation.Kind} 不接受操作数（收到 {operation.Operand}）";
                    return false;
                }
                reason = null;
                return true;

            case OpOperandRule.ExceptionFromHelper:
                if (!MatchesHelperExceptionOperand(operation.Operand, helper.Detail, snapshot))
                {
                    reason = $"异常 helper（{helper.Detail ?? "未知"}）与声明的操作数 {operation.Operand ?? "null"} 不符";
                    return false;
                }
                reason = null;
                return true;

            case OpOperandRule.ClassFromCallArg:
                if (operation.Operand is null)
                {
                    reason = null;
                    return true;
                }
                if (operation.Operand is not TypeRef claimedType)
                {
                    reason = $"运行时操作 {operation.Kind} 的操作数须为空或元数据类型（收到 {operation.Operand.GetType().Name}）";
                    return false;
                }
                var kernelClass = ResolveCallClassArgument(copyCall, expectedSpec, shape.ClassArgIndex, snapshot);
                if (kernelClass is null || !TypeRefs.Representations.Equals(claimedType, kernelClass))
                {
                    reason = $"调用事实为 {operation.Kind} 声明的类操作数 {claimedType} 与内核从实参 #{shape.ClassArgIndex} 解析的类实体 {kernelClass?.ToString() ?? "未知"} 不符";
                    return false;
                }
                reason = null;
                return true;

            case OpOperandRule.GenericVirtualMethod:
            {
                if (operation.Operand is not MethodRef requested
                    || requested.Method is not { IsStatic: false, IsVirtual: true }
                    || requested.MethodArguments.Count == 0)
                {
                    reason = $"ResolveGenericVirtual 要求带方法泛型实参的虚方法操作数（收到 {operation.Operand ?? "null"}）";
                    return false;
                }
                var arg1 = ResolveCallArgumentSym(copyCall, expectedSpec, 1, snapshot);
                Symbol? miSym = arg1 is null ? null : SymTable.Resolve(arg1) switch
                {
                    EntitySym e => e.Symbol,
                    ReadSym r => snapshot.Types.MetadataOperand(r),
                    _ => null,
                };
                var instantiatedMi = miSym is { Kind: SymbolKind.Method } ? GenericContext.Instantiate(miSym.Value, snapshot.Method) as MethodRef : null;
                if (instantiatedMi is null || !NativeBindings.MethodInstances.Equals(instantiatedMi, requested))
                {
                    reason = $"ResolveGenericVirtual 声明的方法 {requested} 与实参 #1 解析的 {instantiatedMi?.ToString() ?? "未知"} 不符";
                    return false;
                }
                var arg0 = ResolveCallArgumentSym(copyCall, expectedSpec, 0, snapshot);
                var ptrBits = snapshot.Facts.ImageContract.PointerBits;
                var layout = snapshot.Facts.ImageContract.RuntimeLayout;
                if (arg0 is null || SymTable.Resolve(arg0) is not ReadSym { Order: MemoryOrder.None } declRead || declRead.Width != ptrBits)
                {
                    reason = "ResolveGenericVirtual 的实参 #0 不是有效的声明槽 MethodInfo 读取";
                    return false;
                }
                if (requested.Method.Owner.IsInterface)
                {
                    if (DispatchLookupSource.FromField(declRead, VtableField.MethodInfo, snapshot.Types) is not { Index: 0, Site.Op: { Kind: OpKind.InterfaceInvokeData, Operand: ValueTuple<object?, int> (DefinitionRef itf, int slot) } }
                        || !TypeRefs.Representations.Equals(itf, requested.DeclaringType)
                        || slot != requested.Method.Slot)
                    {
                        reason = $"ResolveGenericVirtual 接口声明槽读取与 ({requested.DeclaringType}, {requested.Method.Slot}) 不符";
                        return false;
                    }
                }
                else
                {
                    if (snapshot.Types.Decompose(declRead.Address) is not (var declRoot, var slotOffset, null, _)
                        || layout.VtableEntryAt(slotOffset) is not (var slot, VtableField.MethodInfo)
                        || slot != requested.Method.Slot
                        || SymTable.Resolve(declRoot) is not ReadSym { Order: MemoryOrder.None } klassRead
                        || klassRead.Width != ptrBits
                        || snapshot.Types.Decompose(klassRead.Address) is not (_, 0, null, _))
                    {
                        reason = $"ResolveGenericVirtual 类虚表声明槽读取与槽号 {requested.Method.Slot} 不符";
                        return false;
                    }
                }
                reason = null;
                return true;
            }

            default:
                reason = $"调用事实不支持操作数规则 {shape.OperandRule}（{operation.Kind}）";
                return false;
        }
    }

    private static Sym? ResolveCallArgumentSym(
        Call copyCall,
        CPrototypeSignatureSpec spec,
        int argIndex,
        AnalysisSnapshot snapshot)
    {
        if (argIndex < 0 || argIndex >= spec.Parameters.Count) return null;
        var cArgs = new CArgKind[spec.Parameters.Count];
        for (var i = 0; i < spec.Parameters.Count; i++)
            cArgs[i] = spec.Parameters[i] == CValueKind.IntegerOrPointer ? CArgKind.Integer : CArgKind.Float;
        var cRet = spec.Return switch
        {
            null => CArgKind.Void,
            CValueKind.IntegerOrPointer => CArgKind.Integer,
            _ => CArgKind.Float,
        };
        var cSig = snapshot.Abi.Convention.CCallSignature(cArgs, cRet, "helper-arg");
        if (argIndex >= cSig.Reads.Length) return null;
        var captured = copyCall.ArgumentIndex(cSig.Reads[argIndex]);
        if (captured < 0) return null;
        var args = snapshot.Values.Arguments(copyCall);
        return captured < args.Count ? SymTable.Resolve(args[captured]) : null;
    }

    private static bool HasValidMetadataSlotArgument(Call copyCall, CPrototypeSignatureSpec spec, AnalysisSnapshot snapshot)
    {
        if (spec.Parameters.Count < 1) return false;
        var cArgs = new CArgKind[spec.Parameters.Count];
        for (var i = 0; i < spec.Parameters.Count; i++)
            cArgs[i] = spec.Parameters[i] == CValueKind.IntegerOrPointer ? CArgKind.Integer : CArgKind.Float;
        var cRet = spec.Return switch
        {
            null => CArgKind.Void,
            CValueKind.IntegerOrPointer => CArgKind.Integer,
            _ => CArgKind.Float,
        };
        var cSig = snapshot.Abi.Convention.CCallSignature(cArgs, cRet, "init-metadata-slot");
        if (cSig.Reads.Length < 1) return false;
        var captured = copyCall.ArgumentIndex(cSig.Reads[0]);
        if (captured < 0) return false;
        var args = snapshot.Values.Arguments(copyCall);
        if (captured >= args.Count) return false;
        return SymTable.Resolve(args[captured]) is ConstSym slot
            && snapshot.Facts.Usages.At(slot.Value) is { } usage
            && usage.CanRepresentValue(snapshot.Facts.Model);
    }

    private static bool HasZeroConstantArgument(Call copyCall, CPrototypeSignatureSpec spec, int argIndex, AnalysisSnapshot snapshot)
    {
        if (argIndex < 0 || argIndex >= spec.Parameters.Count) return false;
        var cArgs = new CArgKind[spec.Parameters.Count];
        for (var i = 0; i < spec.Parameters.Count; i++)
            cArgs[i] = spec.Parameters[i] == CValueKind.IntegerOrPointer ? CArgKind.Integer : CArgKind.Float;
        var cRet = spec.Return switch
        {
            null => CArgKind.Void,
            CValueKind.IntegerOrPointer => CArgKind.Integer,
            _ => CArgKind.Float,
        };
        var cSig = snapshot.Abi.Convention.CCallSignature(cArgs, cRet, "zero-arg");
        if (argIndex >= cSig.Reads.Length) return false;
        var captured = copyCall.ArgumentIndex(cSig.Reads[argIndex]);
        if (captured < 0) return false;
        var args = snapshot.Values.Arguments(copyCall);
        return captured < args.Count && SymTable.Resolve(args[captured]) is ConstSym { Value: 0 };
    }

    private static TypeRef? ResolveCallClassArgument(
        Call copyCall,
        CPrototypeSignatureSpec spec,
        int classArgIndex,
        AnalysisSnapshot snapshot)
    {
        if (classArgIndex < 0 || classArgIndex >= spec.Parameters.Count) return null;
        var cArgs = new CArgKind[spec.Parameters.Count];
        for (var i = 0; i < spec.Parameters.Count; i++)
            cArgs[i] = spec.Parameters[i] == CValueKind.IntegerOrPointer ? CArgKind.Integer : CArgKind.Float;
        var cRet = spec.Return switch
        {
            null => CArgKind.Void,
            CValueKind.IntegerOrPointer => CArgKind.Integer,
            _ => CArgKind.Float,
        };
        var cSig = snapshot.Abi.Convention.CCallSignature(cArgs, cRet, "call-shape");
        if (classArgIndex >= cSig.Reads.Length) return null;

        var reg = cSig.Reads[classArgIndex];
        var captured = copyCall.ArgumentIndex(reg);
        if (captured < 0) return null;
        var args = snapshot.Values.Arguments(copyCall);
        if (captured >= args.Count) return null;
        return ResolveSymClassEntity(args[captured], snapshot);
    }

    private static TypeRef? ResolveSymClassEntity(Sym sym, AnalysisSnapshot snapshot)
    {
        var resolved = snapshot.Types.MetadataOperand(sym);
        if (resolved is { Kind: SymbolKind.Class }
            && GenericContext.Instantiate(resolved.Value, snapshot.Method) is TypeRef classType)
            return classType;
        return null;
    }

    private static bool MatchesHelperExceptionOperand(object? operand, string? helperDetail, AnalysisSnapshot snapshot)
    {
        if (string.IsNullOrEmpty(helperDetail)) return false;
        var expectedType = snapshot.Types.ExceptionType(helperDetail);
        return operand switch
        {
            TypeRef tr when expectedType is not null => TypeRefs.Representations.Equals(tr, expectedType),
            string name => string.Equals(name, helperDetail, StringComparison.Ordinal),
            _ => false,
        };
    }

    // =========================================================================
    // 2. 区域事实核对与改写（设计图纸 6.3）
    // =========================================================================

    private static bool TryResolveRegionFootprint(
        CandidateItem item,
        RegionFact fact,
        AnalysisSnapshot snapshot,
        out ResolvedRegionFootprint? footprint,
        out string? reason)
    {
        footprint = null;
        var index = snapshot.Index;

        Block entryBlockG;
        int entryStmtIndexG;
        switch (fact.Entry.Kind)
        {
            case SiteKind.Branch when fact.Entry.AsBranch is { } bid && index.IsValid(bid):
                var br = index.Branch(bid);
                entryBlockG = br.GraphBlock;
                entryStmtIndexG = entryBlockG.Statements.Count - 1;
                if (entryStmtIndexG < 0 || entryBlockG.Statements[entryStmtIndexG] is not Branch)
                {
                    reason = "区域入口分支语句在主图 G 中不存在";
                    return false;
                }
                break;

            case SiteKind.Call when fact.Entry.AsCall is { } cid && index.IsValid(cid):
                var c = index.Call(cid);
                entryBlockG = c.GraphBlock;
                entryStmtIndexG = FindCallIndex(entryBlockG, c.GraphCall.Site);
                if (entryStmtIndexG < 0)
                {
                    reason = "区域入口调用语句在主图 G 中不存在";
                    return false;
                }
                break;

            case SiteKind.Access when fact.Entry.AsAccess is { } aid && index.IsValid(aid):
                var a = index.Access(aid);
                entryBlockG = a.GraphBlock;
                entryStmtIndexG = FindStatementIndex(entryBlockG, a.Address, a.Kind == AccessKind.Write, a.Ordinal);
                if (entryStmtIndexG < 0)
                {
                    reason = "区域入口访存语句在主图 G 中不存在";
                    return false;
                }
                break;

            default:
                reason = $"区域入口站点 {fact.Entry} 不受支持或无效";
                return false;
        }

        var interior = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        foreach (var id in fact.InteriorBlocks)
        {
            if (!index.IsValid(id)) { reason = $"内部块句柄 {id} 无效"; return false; }
            var b = index.GraphBlock(id);
            if (ReferenceEquals(b, entryBlockG) || ReferenceEquals(b, snapshot.GraphG.EntryBlock))
            {
                reason = $"内部块 {b} 不得包含入口块或函数入口";
                return false;
            }
            if (!interior.Add(b)) { reason = $"内部块列表存在重复块 {b}"; return false; }
        }

        var shared = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        foreach (var id in fact.SharedTerminalBlocks)
        {
            if (!index.IsValid(id)) { reason = $"共享终结块句柄 {id} 无效"; return false; }
            var b = index.GraphBlock(id);
            if (ReferenceEquals(b, entryBlockG) || interior.Contains(b))
            {
                reason = $"共享终结块 {b} 与入口或内部块重叠";
                return false;
            }
            shared.Add(b);
        }

        var owned = new HashSet<Block>(interior, ReferenceEqualityComparer.Instance) { entryBlockG };
        footprint = new ResolvedRegionFootprint(item, fact, entryBlockG, entryStmtIndexG, interior, shared, owned);
        reason = null;
        return true;
    }

    private static bool IsStrictlyNestedInside(ResolvedRegionFootprint inner, ResolvedRegionFootprint outer)
    {
        if (!inner.OwnedBlocksG.IsSubsetOf(outer.OwnedBlocksG)) return false;
        if (outer.InteriorBlocksG.Contains(inner.EntryBlockG)) return true;
        return ReferenceEquals(inner.EntryBlockG, outer.EntryBlockG) && inner.EntryStmtIndexG > outer.EntryStmtIndexG;
    }

    private static TypeRef? ResolveExpectedExceptionType(RegionReplacement replacement, AnalysisSnapshot snapshot)
    {
        if (replacement is not OperationRegion opReg) return null;
        return opReg.Operation.Kind switch
        {
            OpKind.NullCheck => snapshot.Types.ExceptionType("System.NullReferenceException"),
            OpKind.BoundsCheck => snapshot.Types.ExceptionType("System.IndexOutOfRangeException"),
            OpKind.IsInstArrayElement => snapshot.Types.ExceptionType("System.ArrayTypeMismatchException"),
            OpKind.CheckType => opReg.Operation.Operand is ValueTuple<TypeRef, TypeRef> (_, var checkEx) ? checkEx : null,
            OpKind.ThrowIf => opReg.Operation.Operand switch
            {
                TypeRef tr => tr,
                string name when !string.IsNullOrEmpty(name) => snapshot.Types.ExceptionType(name),
                _ => null,
            },
            _ => null,
        };
    }

    private static bool ContainsFunctionExitStatement(Block block, int startIndex, out string? exitDesc)
    {
        for (var i = Math.Max(0, startIndex); i < block.Statements.Count; i++)
        {
            switch (block.Statements[i])
            {
                case Return:
                    exitDesc = $"区域块 {block} 包含函数返回语句 Return，不允许并入区域";
                    return true;
                case Call { IsTail: true }:
                    exitDesc = $"区域块 {block} 包含尾调用，不允许并入区域";
                    return true;
                case IndirectJump { Targets.Length: 0 }:
                    exitDesc = $"区域块 {block} 包含目标未知的间接跳转，不允许并入区域";
                    return true;
            }
        }
        exitDesc = null;
        return false;
    }

    private bool ValidateRegionFact(
        CandidateItem item,
        RegionFact fact,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out RegionApplyPlan? plan,
        out string? reason)
    {
        plan = null;
        if (!TryResolveRegionFootprint(item, fact, snapshot, out var region, out reason) || region is null)
            return false;

        var index = snapshot.Index;
        var graphG = snapshot.GraphG;
        var entryBlockG = region.EntryBlockG;
        var entryStmtIndexG = region.EntryStmtIndexG;
        var interior = region.InteriorBlocksG;
        var shared = region.SharedTerminalBlocksG;
        var owned = region.OwnedBlocksG;

        // (A) 检查替换形态是否在内核白名单表中（图纸 6.3）
        var expectedExceptionType = ResolveExpectedExceptionType(fact.Replacement, snapshot);
        if (!AllowedRegionEffects.SupportsReplacement(fact.Replacement, expectedExceptionType, out reason))
            return false;

        // (B) 核对单入口结构：所有内部块由入口支配且没有外部前驱（使用分析快照上的 DominatorsG，不会因不可达块崩溃）
        var domG = snapshot.DominatorsG;
        if ((uint)entryBlockG.Index >= (uint)graphG.Blocks.Count)
        {
            reason = "区域入口块索引越界";
            return false;
        }
        foreach (var b in interior)
        {
            if ((uint)b.Index >= (uint)graphG.Blocks.Count || !domG.Dominates(entryBlockG.Index, b.Index))
            {
                reason = $"内部块 {b} 不被区域入口 {entryBlockG} 支配";
                return false;
            }
            if (b.Predecessors.Any(p => !owned.Contains(p)))
            {
                reason = $"内部块 {b} 存在区域外前驱，违反单入口不变量";
                return false;
            }
        }

        // (B2) 区域里不许出现离开函数的语句（Return、尾调用、无目标间接跳转）（图纸 6.3）
        if (ContainsFunctionExitStatement(entryBlockG, entryStmtIndexG, out reason))
            return false;
        foreach (var b in interior)
        {
            if (ContainsFunctionExitStatement(b, 0, out reason))
                return false;
        }

        // 核对共享终结块：不得存在通向外部正常流的路径，也不得包含离开函数的语句
        foreach (var s in shared)
        {
            if (s.NormalSuccessors.Any(n => !shared.Contains(n)))
            {
                reason = $"共享终结块 {s} 存在正常出口，违反无正常出口不变量";
                return false;
            }
            if (ContainsFunctionExitStatement(s, 0, out reason))
                return false;
        }

        // (B3) 核对内核区域句柄：分支入口的区域事实须携带内核 Region 查询颁发的句柄，且块集合与内核计算结果完全一致
        if (fact.Entry.Kind == SiteKind.Branch)
        {
            if (!fact.Region.IsValid || !index.IsValid(fact.Region))
            {
                reason = $"分支区域事实缺少有效的内核 Region 句柄（收到 {fact.Region}）";
                return false;
            }
            var regionRec = index.Region(fact.Region);
            if (!regionRec.IsWholeBranchRegion || regionRec.Info.Entry != fact.Entry)
            {
                reason = $"区域句柄 {fact.Region} 与入口站点 {fact.Entry} 不匹配";
                return false;
            }
            if (!regionRec.InteriorBlocksG.SetEquals(interior) || !regionRec.SharedTerminalBlocksG.SetEquals(shared))
            {
                reason = $"区域事实声明的块集合与内核区域 {fact.Region} 不一致";
                return false;
            }
        }
        else if (fact.Region.IsValid)
        {
            if (!index.IsValid(fact.Region))
            {
                reason = $"区域句柄 {fact.Region} 无效";
                return false;
            }
            var regionRec = index.Region(fact.Region);
            if (!regionRec.InteriorBlocksG.SetEquals(interior) || !regionRec.SharedTerminalBlocksG.SetEquals(shared))
            {
                reason = $"区域事实声明的块集合与内核区域 {fact.Region} 不一致";
                return false;
            }
        }

        // (C) 核对正常出口与异常出口
        var actualNormalExitEdges = new List<(Block From, int Slot, Block To)>();
        var actualExceptionTargets = new HashSet<Block>(ReferenceEqualityComparer.Instance);

        void InspectExits(Block block, bool isSharedTerminal)
        {
            for (var s = 0; s < block.Successors.Count; s++)
            {
                var to = block.Successors[s];
                var isEx = block.Handler is not null && s == block.Successors.Count - 1;
                if (isEx)
                {
                    if (!interior.Contains(to)) actualExceptionTargets.Add(to);
                }
                else if (!isSharedTerminal && !interior.Contains(to) && !shared.Contains(to))
                {
                    actualNormalExitEdges.Add((block, s, to));
                }
            }
        }

        InspectExits(entryBlockG, isSharedTerminal: false);
        foreach (var b in interior) InspectExits(b, isSharedTerminal: false);
        foreach (var s in shared) InspectExits(s, isSharedTerminal: true);

        // 核对 CoveredExitEdges 与实际正常出口边一一对应
        var declaredExitEdges = new HashSet<(Block From, int Slot, Block To)>();
        foreach (var eid in fact.CoveredExitEdges)
        {
            if (!index.IsValid(eid)) { reason = $"出口边句柄 {eid} 无效"; return false; }
            var er = index.Edge(eid);
            if (er.IsExceptional) { reason = $"CoveredExitEdges 不得包含异常边 {eid}"; return false; }
            if (!declaredExitEdges.Add((er.FromG, er.SuccessorSlot, er.ToG)))
            {
                reason = $"CoveredExitEdges 存在重复边 {eid}";
                return false;
            }
        }
        if (declaredExitEdges.Count != actualNormalExitEdges.Count || !actualNormalExitEdges.All(declaredExitEdges.Contains))
        {
            reason = $"声明的出口边（{declaredExitEdges.Count} 条）与主图 G 实际正常出口边（{actualNormalExitEdges.Count} 条）不一致";
            return false;
        }

        // 整段消去（EliminateRegion）必须恰有一个正常出口（SingleExit）（图纸 6.3）
        if (fact.Replacement is EliminateRegion && fact.Exits is not SingleExit)
        {
            reason = $"K3 整段消去（EliminateRegion）必须恰有一个正常出口（SingleExit），不能使用 {fact.Exits.GetType().Name}";
            return false;
        }

        // 核对 Exits 计划
        Block? singleExitTarget = null;
        Block? branchTrueTarget = null;
        Block? branchFalseTarget = null;
        Branch? preservedBranch = null;
        switch (fact.Exits)
        {
            case NoNormalExit:
                if (actualNormalExitEdges.Count != 0)
                {
                    reason = "声明无正常出口，但主图 G 存在正常出口边";
                    return false;
                }
                break;

            case SingleExit se:
                if (!index.IsValid(se.Target)) { reason = "SingleExit 目标块句柄无效"; return false; }
                singleExitTarget = index.GraphBlock(se.Target);
                if (actualNormalExitEdges.Count == 0 || actualNormalExitEdges.Any(e => !ReferenceEquals(e.To, singleExitTarget)))
                {
                    reason = $"SingleExit 目标 {singleExitTarget} 与实际正常出口不符";
                    return false;
                }
                break;

            case RepeatedBranchExit repeated:
                if (fact.Replacement is not OperationRegion { Operation.Kind: OpKind.RunClassConstructor,
                        ResultCount: 0, Arguments.Count: 0, ExceptionSource: null }
                    || fact.ExitValues.Count != 0 || fact.RetainedExceptionExit is not null
                    || fact.Entry.AsBranch is not { } entryBranch
                    || vocabulary.PairedBranchRegion(entryBranch) is not { } paired || paired.Id != fact.Region
                    || !paired.Arms.Any(a => a.EntryEdge == repeated.Arm))
                {
                    reason = "复制分支出口必须是无替代值、无异常出口的双臂类初始化区域";
                    return false;
                }
                var arm = index.Edge(repeated.Arm).ToG;
                branchTrueTarget = arm.Successors[0];
                branchFalseTarget = arm.Successors[1];
                preservedBranch = (Branch)arm.Statements[^1];
                break;

            case BranchExit be:
                if (fact.Replacement is not OperationRegion { ResultCount: >= 1 })
                {
                    reason = "BranchExit 要求替换形态为至少产出 1 个结果的 OperationRegion";
                    return false;
                }
                if (!index.IsValid(be.TrueTarget) || !index.IsValid(be.FalseTarget))
                {
                    reason = "BranchExit 目标块句柄无效";
                    return false;
                }
                branchTrueTarget = index.GraphBlock(be.TrueTarget);
                branchFalseTarget = index.GraphBlock(be.FalseTarget);
                if (actualNormalExitEdges.Any(e => !ReferenceEquals(e.To, branchTrueTarget) && !ReferenceEquals(e.To, branchFalseTarget)))
                {
                    reason = "BranchExit 目标集合未覆盖全部实际正常出口";
                    return false;
                }
                break;

            default:
                reason = "未知的 RegionExitPlan";
                return false;
        }

        // 核对异常出口：RetainedExceptionExit 必须是区域实际存在的唯一异常出口，不允许凭空捏造异常边
        Block? retainedExTarget = null;
        if (fact.RetainedExceptionExit is { } exId)
        {
            if (!index.IsValid(exId)) { reason = "异常出口块句柄无效"; return false; }
            retainedExTarget = index.GraphBlock(exId);
            if (fact.Replacement is EliminateRegion)
            {
                reason = "K3 整段消去不允许保留异常出口";
                return false;
            }
            if (!actualExceptionTargets.Contains(retainedExTarget))
            {
                reason = $"声明的保留异常出口 {retainedExTarget} 不是该区域实际存在的异常出口";
                return false;
            }
            if (actualExceptionTargets.Any(t => !ReferenceEquals(t, retainedExTarget)))
            {
                reason = $"区域存在除 {retainedExTarget} 外的其他异常出口";
                return false;
            }
            if (!ReferenceEquals(entryBlockG.Handler, retainedExTarget))
            {
                for (var i = 0; i < entryStmtIndexG; i++)
                {
                    if (entryBlockG.Statements[i] is Call)
                    {
                        reason = $"入口块 {entryBlockG} 在区域入口前已含调用且原无对应异常边，不能借用区域异常出口 {retainedExTarget}";
                        return false;
                    }
                }
            }
        }
        else if (actualExceptionTargets.Count > 0)
        {
            reason = $"区域存在未声明的异常出口（{string.Join(", ", actualExceptionTargets)}）";
            return false;
        }

        // (D) 独立计算区域内全部可观察效果，并逐项核对声明清单与内核白名单表（含精确异常类型）（图纸 6.3）
        var observedEffects = CollectObservedEffects(region, snapshot, vocabulary, out var unescapedWrittenCells);
        if (observedEffects.Count != fact.DeclaredEffects.Count)
        {
            reason = $"区域实际效果数（{observedEffects.Count}）与声明效果清单数（{fact.DeclaredEffects.Count}）不一致";
            return false;
        }

        var matchedDeclared = new HashSet<int>();
        foreach (var actual in observedEffects)
        {
            var matchIdx = -1;
            for (var i = 0; i < fact.DeclaredEffects.Count; i++)
            {
                if (matchedDeclared.Contains(i)) continue;
                var decl = fact.DeclaredEffects[i];
                if (decl.Kind != actual.Kind) continue;
                if (index.TryStableKey(decl.Site, out var declKey, out _) && declKey.Equals(actual.StableKey))
                {
                    matchIdx = i;
                    break;
                }
            }
            if (matchIdx < 0)
            {
                reason = $"区域实际效果 {actual.Kind}@{actual.StableKey} 未出现在声明效果清单中";
                return false;
            }
            matchedDeclared.Add(matchIdx);
            var declared = fact.DeclaredEffects[matchIdx];
            if (fact.Entry.Kind == SiteKind.Branch)
            {
                if (!declared.Effect.IsValid || !index.IsValid(declared.Effect))
                {
                    reason = $"分支区域效果声明缺少有效的内核 Effect 句柄（{declared.Kind}@{declared.Site}）";
                    return false;
                }
                var effRec = index.Effect(declared.Effect);
                if (effRec.ParentBranchRegion != fact.Region || effRec.Info.Kind != declared.Kind || !effRec.StableKey.Equals(actual.StableKey))
                {
                    reason = $"效果句柄 {declared.Effect} 与区域 {fact.Region} 的实际效果 {actual.Kind}@{actual.StableKey} 不匹配";
                    return false;
                }
            }
            else if (declared.Effect.IsValid)
            {
                if (!index.IsValid(declared.Effect) || !index.Effect(declared.Effect).StableKey.Equals(actual.StableKey))
                {
                    reason = $"效果句柄 {declared.Effect} 与实际效果 {actual.Kind}@{actual.StableKey} 不匹配";
                    return false;
                }
            }
            if (!AllowedRegionEffects.IsAllowed(fact.Replacement, actual, declared.Disposition, expectedExceptionType, out reason))
                return false;
        }

        // (E) 对照内核操作形状表核对替换操作的实参个数、结果个数、操作数来源，并确认所有实参在区域入口前可用（图纸 6.3）
        var replacementArgExprs = new List<Expr>();
        ulong? nativeExceptionSite = null;
        if (fact.Replacement is OperationRegion opReg)
        {
            if (!OperationShapes.TryGet(opReg.Operation.Kind, out var shape))
            {
                reason = $"运行时操作 {opReg.Operation.Kind} 未在内核操作形状表中登记，拒绝采纳";
                return false;
            }
            if (opReg.Arguments.Count < shape.EffectiveMinRegionArgs || opReg.Arguments.Count > shape.EffectiveMaxRegionArgs)
            {
                reason = $"区域替换操作 {opReg.Operation.Kind} 要求 {shape.EffectiveMinRegionArgs}..{shape.EffectiveMaxRegionArgs} 个实参，实际收到 {opReg.Arguments.Count} 个";
                return false;
            }
            if (opReg.ResultCount < shape.MinResults || opReg.ResultCount > shape.MaxResults)
            {
                reason = $"区域替换操作 {opReg.Operation.Kind} 要求 {shape.MinResults}..{shape.MaxResults} 个结果，实际声明 {opReg.ResultCount} 个";
                return false;
            }
            if (!VerifyRegionOperationOperand(opReg, shape, observedEffects, vocabulary, out reason))
                return false;
            if (opReg.Operation.Kind == OpKind.RunClassConstructor
                && !VerifyRunClassConstructorGuard(fact, opReg, snapshot, vocabulary, out reason))
                return false;
            if (opReg.Operation.Kind is OpKind.NullCheck or OpKind.BoundsCheck or OpKind.ThrowIf
                && !VerifyCheckRegionCondition(fact, opReg, snapshot, vocabulary, out reason))
                return false;
            if (opReg.Operation.Kind == OpKind.IsInstArrayElement
                && !VerifyArrayElementTypeCheckRegion(fact, opReg, vocabulary, out reason))
                return false;

            foreach (var argId in opReg.Arguments)
            {
                if (!TryMaterializeExprInGraph(argId, entryBlockG, entryStmtIndexG, snapshot, out var expr, out var err))
                {
                    reason = $"替换操作的操作数不可用：{err}";
                    return false;
                }
                replacementArgExprs.Add(expr!);
            }
            if (opReg.ExceptionSource is { } exCallId)
            {
                if (!index.IsValid(exCallId)) { reason = "异常来源调用句柄无效"; return false; }
                var exCall = index.Call(exCallId);
                if (!owned.Contains(exCall.GraphBlock) && !shared.Contains(exCall.GraphBlock))
                {
                    reason = "异常来源调用不在区域或共享终结块内";
                    return false;
                }
                nativeExceptionSite = exCall.GraphCall.NativeExceptionSite ?? exCall.GraphCall.Address;
            }
        }

        // (F) 核对不逃逸帧单元写入：若该单元在副本上逃逸出区域且值改变，拒绝静默丢弃（图纸 6.3）
        foreach (var cell in unescapedWrittenCells)
        {
            if (HasEscapingLocalCellModification(cell, region, snapshot))
            {
                reason = $"区域内对不逃逸帧单元 {cell} 的写入结果逃逸到区域外且无法回写至主图 G";
                return false;
            }
        }

        // (G) 核对区域内全部逃逸定义及出口 φ 的值对应关系（图纸 6.3）
        var regionDefs = CollectRegionDefinitions(entryBlockG, entryStmtIndexG, interior);
        if (fact.Exits is RepeatedBranchExit duplicate
            && !snapshot.RepeatedBranches.Verify(snapshot, duplicate, interior, regionDefs, out reason))
            return false;
        var escapingVars = FindEscapingDefinitions(graphG, owned, regionDefs, actualNormalExitEdges);
        var exitBlocks = actualNormalExitEdges.Select(e => e.To).Distinct().ToList();

        var mappingsByEscape = new Dictionary<Variable, ExitValueSource>();
        var mappingsByExitPhi = new Dictionary<(Block ExitBlock, Variable PhiTarget), ExitValueSource>();

        foreach (var mapping in fact.ExitValues)
        {
            if (!index.IsValid(mapping.OutgoingValue))
            {
                reason = $"ExitValueMapping 出口值句柄 {mapping.OutgoingValue} 无效";
                return false;
            }
            if (!VerifyExitValueSource(mapping.Source, fact.Replacement, entryBlockG, entryStmtIndexG, snapshot, out reason))
                return false;

            if (mapping.ExitBlock is { } exitBlkId)
            {
                if (!index.IsValid(exitBlkId)) { reason = "ExitValueMapping 出口块句柄无效"; return false; }
                var exitG = index.GraphBlock(exitBlkId);
                if (!exitBlocks.Contains(exitG)) { reason = $"ExitValueMapping 指向非出口块 {exitG}"; return false; }
                var phiVars = FindPhiTargetsForValue(exitG, mapping.OutgoingValue, snapshot);
                if (phiVars.Count == 0) { reason = $"出口块 {exitG} 上未找到对应 {mapping.OutgoingValue} 的 φ"; return false; }

                // 独立核对：PreRegionValueSource / ConstantExitSource 在所有折叠到该出口的入边上语义一致；ReplacementResultSource 须在合法结果范围内
                foreach (var phiVar in phiVars)
                {
                    if (!VerifyCollapsedPhiEdges(exitG, phiVar, mapping.Source, fact.Replacement, actualNormalExitEdges, snapshot, out reason))
                        return false;
                    mappingsByExitPhi[(exitG, phiVar)] = mapping.Source;
                }
            }
            else
            {
                if (index.TryGraphVariable(mapping.OutgoingValue) is not { } escVar || !regionDefs.Contains(escVar))
                {
                    reason = $"逃逸值映射 {mapping.OutgoingValue} 未对应区域内定义变量";
                    return false;
                }
                if (mapping.Source is PreRegionValueSource pre && !vocabulary.SameValue(mapping.OutgoingValue, pre.Value))
                {
                    reason = $"逃逸值 {escVar} 与声明的区域前既有值不等价";
                    return false;
                }
                if (mapping.Source is ConstantExitSource cst)
                {
                    if (vocabulary.Constant(mapping.OutgoingValue) is not { } actualConst || !actualConst.Equals(cst.Value))
                    {
                        reason = $"逃逸值 {escVar} 与声明的常量来源不符";
                        return false;
                    }
                }
                mappingsByEscape[escVar] = mapping.Source;
            }
        }

        // 所有逃逸出区域的内部定义必须有显式值对应
        foreach (var esc in escapingVars)
        {
            if (!mappingsByEscape.ContainsKey(esc))
            {
                reason = $"区域内定义 {esc} 逃逸到区域外但缺少 ExitValues 对应声明";
                return false;
            }
        }

        // 收集区域内部调用破坏的调用者保存存储：冷侧调用破坏的寄存器在汇合 φ 中不代表冷侧新计算出的托管值
        var regionClobberedStorages = new HashSet<Storage>();
        for (var i = entryStmtIndexG; i < entryBlockG.Statements.Count; i++)
            if (entryBlockG.Statements[i] is Call c)
                foreach (var st in calls.Clobbers(c)) regionClobberedStorages.Add(st);
        foreach (var b in interior)
            foreach (var stmt in b.Statements)
                if (stmt is Call c)
                    foreach (var st in calls.Clobbers(c)) regionClobberedStorages.Add(st);

        // 只读预检全部正常出口块 φ 行
        var defaultExitPhiVars = new Dictionary<(Block ExitBlock, Variable PhiTarget), Variable>();
        foreach (var exitG in exitBlocks)
        {
            var collapsedEdges = actualNormalExitEdges
                .Where(e => ReferenceEquals(e.To, exitG))
                .Select(e => (Edge: e, PredIndex: TryPredecessorIndex(e.From, e.Slot)))
                .ToArray();
            if (collapsedEdges.Length == 0 || collapsedEdges.Any(x => x.PredIndex < 0))
            {
                reason = $"出口块 {exitG} 的前驱边索引无效";
                return false;
            }

            foreach (var stmt in exitG.Statements)
            {
                if (stmt is not Phi phi) break;
                if (mappingsByExitPhi.ContainsKey((exitG, phi.Target))) continue;

                // 未显式声明时，仅当所有非区域内调用破坏的折叠入边都携带同一个区域前已定义变量时才允许直接保留
                if (collapsedEdges.Any(x => (uint)x.PredIndex >= (uint)phi.Sources.Length))
                {
                    reason = $"出口块 {exitG} 的 φ {phi.Target} 源数组长度与前驱数不匹配";
                    return false;
                }

                Variable? preVar = null;
                var uniformPreRegion = true;
                var sawClobbered = false;
                var sawInternalDef = false;
                foreach (var (edge, pi) in collapsedEdges)
                {
                    var src = phi.Sources[pi];
                    if (src is null)
                    {
                        uniformPreRegion = false;
                        break;
                    }
                    // 仅当来源是区域内部块出口边上由区域内合法调用破坏的寄存器（Version < 0）时，忽略该冷侧破坏项
                    if (interior.Contains(edge.From) && src.Version < 0 && regionClobberedStorages.Contains(src.Storage))
                    {
                        sawClobbered = true;
                        continue;
                    }
                    if (regionDefs.Contains(src))
                    {
                        sawInternalDef = true;
                        continue;
                    }
                    if (preVar is null)
                    {
                        preVar = src;
                    }
                    else if (!Equals(preVar, src))
                    {
                        uniformPreRegion = false;
                        break;
                    }
                }
                if (!uniformPreRegion)
                {
                    reason = $"出口块 {exitG} 的 φ {phi.Target} 依赖区域内部值或各折叠入边不一致，但缺少 ExitValues 声明";
                    return false;
                }
                if (sawInternalDef)
                {
                    if (sawClobbered && preVar is null)
                    {
                        defaultExitPhiVars[(exitG, phi.Target)] = new Variable(phi.Target.Storage, -1);
                        continue;
                    }
                    reason = $"出口块 {exitG} 的 φ {phi.Target} 依赖区域内部值或各折叠入边不一致，但缺少 ExitValues 声明";
                    return false;
                }
                if (preVar is null)
                {
                    if (sawClobbered)
                    {
                        defaultExitPhiVars[(exitG, phi.Target)] = new Variable(phi.Target.Storage, -1);
                        continue;
                    }
                    reason = $"出口块 {exitG} 的 φ {phi.Target} 缺少有效前驱来源";
                    return false;
                }
                defaultExitPhiVars[(exitG, phi.Target)] = preVar;
            }
        }

        // 只读预检接口分派区域（InterfaceInvokeData）：使用 InterfaceOffsetSearch 独立核对快慢路径一致
        if (fact.Replacement is OperationRegion { Operation.Kind: OpKind.InterfaceInvokeData } ifaceOpReg
            && !VerifyInterfaceDispatchRegion(region, ifaceOpReg, singleExitTarget, actualNormalExitEdges, mappingsByExitPhi, snapshot, vocabulary, out reason))
            return false;

        // 只读预检 F4 内联类继承检查区域（TypeCheck / 内联 IsInst）与连续继承守卫（CheckType）
        if (fact.Replacement is OperationRegion { Operation.Kind: OpKind.TypeCheck or OpKind.IsInst } tcOpReg
            && !TypeHierarchyVerification.VerifyInlineTypeCheckRegion(
                fact, tcOpReg, entryBlockG, interior, shared, singleExitTarget, branchTrueTarget, branchFalseTarget,
                retainedExTarget, observedEffects, mappingsByEscape, mappingsByExitPhi, snapshot, vocabulary, out reason))
            return false;
        if (fact.Replacement is OperationRegion { Operation.Kind: OpKind.CheckType } ctOpReg
            && !TypeHierarchyVerification.VerifyCheckTypeRegion(
                fact, ctOpReg, entryBlockG, entryStmtIndexG, interior, shared, singleExitTarget,
                observedEffects, mappingsByEscape, mappingsByExitPhi, snapshot, vocabulary, out reason))
            return false;

        // 只读预检保留的异常出口块 φ 行（如有）
        if (retainedExTarget is not null)
        {
            var exPredIndices = new List<int>();
            foreach (var b in owned.Concat(shared))
            {
                if (ReferenceEquals(b.Handler, retainedExTarget) && b.Successors.Count > 0)
                {
                    var pi = TryPredecessorIndex(b, b.Successors.Count - 1);
                    if (pi >= 0) exPredIndices.Add(pi);
                }
            }
            if (exPredIndices.Count == 0)
            {
                reason = $"保留异常出口 {retainedExTarget} 缺少来自区域的异常前驱边";
                return false;
            }
            foreach (var stmt in retainedExTarget.Statements)
            {
                if (stmt is not Phi phi) break;
                if (exPredIndices.Any(pi => (uint)pi >= (uint)phi.Sources.Length))
                {
                    reason = $"异常出口 {retainedExTarget} 的 φ {phi.Target} 源数组长度异常";
                    return false;
                }
                var first = phi.Sources[exPredIndices[0]];
                if (first is null || regionDefs.Contains(first) || !exPredIndices.All(pi => Equals(phi.Sources[pi], first)))
                {
                    reason = $"异常出口 {retainedExTarget} 的 φ {phi.Target} 依赖区域内定义，暂不支持跨区域异常重接";
                    return false;
                }
            }
        }

        plan = new RegionApplyPlan(
            item,
            region,
            actualNormalExitEdges,
            singleExitTarget,
            branchTrueTarget,
            branchFalseTarget,
            preservedBranch,
            retainedExTarget,
            replacementArgExprs,
            nativeExceptionSite,
            regionDefs,
            mappingsByEscape,
            mappingsByExitPhi,
            defaultExitPhiVars,
            exitBlocks);
        reason = null;
        return true;
    }

    private static bool CommitRegionFact(
        RegionApplyPlan plan,
        AnalysisSnapshot snapshot,
        out bool hadEscapingRewrite,
        out bool deferred,
        out string? reason)
    {
        hadEscapingRewrite = false;
        deferred = false;
        var region = plan.Footprint;
        var fact = region.Fact;
        var graphG = snapshot.GraphG;
        var entryBlockG = region.EntryBlockG;
        var interior = region.InteriorBlocksG;
        var shared = region.SharedTerminalBlocksG;
        var owned = region.OwnedBlocksG;

        // 按提交时主图 G 重新定位入口语句，避免同轮先提交的事实移动语句下标；定位不到则延后一轮（图纸 6.3）
        if (!TryRelocateEntryStatementIndex(fact.Entry, entryBlockG, snapshot.Index, out var entryStmtIndexG))
        {
            deferred = true;
            reason = "提交区域改写前入口语句位置已变动，延后至下一轮重新识别";
            return false;
        }

        // 构造替换操作结果变量与出口 φ 行
        var exitPhiRows = new Dictionary<Block, Dictionary<Variable, Variable>>(ReferenceEqualityComparer.Instance);
        var helperDefines = new List<Stmt>();
        var resultVars = new Variable[fact.Replacement is OperationRegion opR ? opR.ResultCount : 0];
        var resultStorages = new Storage[resultVars.Length];
        for (var r = 0; r < resultVars.Length; r++)
        {
            resultVars[r] = graphG.FreshTemporary(snapshot.Facts.ImageContract.PointerBits);
            resultStorages[r] = resultVars[r].Storage;
        }

        var entryAddr = entryBlockG.Statements[entryStmtIndexG].Address;

        Variable? MaterializeSourceVariable(ExitValueSource source, int width, out string? matErr)
        {
            switch (source)
            {
                case ReplacementResultSource rr:
                    if ((uint)rr.ResultIndex >= (uint)resultVars.Length)
                    {
                        matErr = $"ReplacementResultSource({rr.ResultIndex}) 越界";
                        return null;
                    }
                    matErr = null;
                    var rv = resultVars[rr.ResultIndex];
                    if (rv.Width == width) return rv;
                    var rTmp = graphG.FreshTemporary(width);
                    helperDefines.Add(new Define(entryAddr, rTmp, FitWidth(new Use(rv, rv.Width), width)));
                    return rTmp;
                case PreRegionValueSource pre:
                    if (!TryMaterializeExprInGraph(pre.Value, entryBlockG, entryStmtIndexG, snapshot, out var expr, out matErr))
                        return null;
                    if (expr is Use u && u.Width == width && u.Variable.Width == width) return u.Variable;
                    var tmp = graphG.FreshTemporary(width);
                    helperDefines.Add(new Define(entryAddr, tmp, FitWidth(expr!, width)));
                    return tmp;
                case ConstantExitSource cst:
                    var cTmp = graphG.FreshTemporary(width);
                    helperDefines.Add(new Define(entryAddr, cTmp, Expr.C(cst.Value.RawBits, width)));
                    matErr = null;
                    return cTmp;
                default:
                    matErr = "未知的 ExitValueSource";
                    return null;
            }
        }

        foreach (var exitG in plan.ExitBlocks)
        {
            var row = new Dictionary<Variable, Variable>();
            var collapsedPredIndices = plan.ActualNormalExitEdges
                .Where(e => ReferenceEquals(e.To, exitG))
                .Select(e => TryPredecessorIndex(e.From, e.Slot))
                .ToArray();
            if (collapsedPredIndices.Length == 0 || collapsedPredIndices.Any(pi => pi < 0))
            {
                reason = $"提交区域改写前出口块 {exitG} 的前驱边失效";
                return false;
            }

            foreach (var stmt in exitG.Statements)
            {
                if (stmt is not Phi phi) break;
                if (plan.MappingsByExitPhi.TryGetValue((exitG, phi.Target), out var mappedSource))
                {
                    var v = MaterializeSourceVariable(mappedSource, phi.Target.Width, out reason);
                    if (v is null) return false;
                    row[phi.Target] = v;
                    continue;
                }
                if (plan.DefaultExitPhiVars.TryGetValue((exitG, phi.Target), out var preVar))
                {
                    row[phi.Target] = preVar;
                    continue;
                }
                if ((uint)collapsedPredIndices[0] >= (uint)phi.Sources.Length || phi.Sources[collapsedPredIndices[0]] is not { } first)
                {
                    reason = $"出口块 {exitG} 的 φ {phi.Target} 入边缺失";
                    return false;
                }
                row[phi.Target] = first;
            }
            exitPhiRows[exitG] = row;
        }

        Dictionary<Variable, Variable>? exPhiRow = null;
        if (plan.RetainedExceptionTarget is { } retainedExTarget)
        {
            var exPredIndices = new List<int>();
            foreach (var b in owned.Concat(shared))
            {
                if (ReferenceEquals(b.Handler, retainedExTarget) && b.Successors.Count > 0)
                {
                    var pi = TryPredecessorIndex(b, b.Successors.Count - 1);
                    if (pi >= 0) exPredIndices.Add(pi);
                }
            }
            if (exPredIndices.Count == 0)
            {
                reason = $"异常出口 {retainedExTarget} 缺少异常前驱边";
                return false;
            }
            exPhiRow = [];
            foreach (var stmt in retainedExTarget.Statements)
            {
                if (stmt is not Phi phi) break;
                if ((uint)exPredIndices[0] >= (uint)phi.Sources.Length || phi.Sources[exPredIndices[0]] is not { } first)
                {
                    reason = $"异常出口 {retainedExTarget} 的 φ {phi.Target} 入边缺失";
                    return false;
                }
                exPhiRow[phi.Target] = first;
            }
        }

        var escapingExprMap = new Dictionary<Variable, Expr>();
        foreach (var (escVar, src) in plan.MappingsByEscape)
        {
            var v = MaterializeSourceVariable(src, escVar.Width, out reason);
            if (v is null) return false;
            escapingExprMap[escVar] = new Use(v, escVar.Width);
        }

        // (H) 全部核对通过，开始原子改写主图 G
        var inserted = new List<Stmt>();
        if (fact.Replacement is OperationRegion opReplace)
        {
            var opCall = new Call(entryAddr, CallKind.Direct, Expr.C(0, snapshot.Facts.ImageContract.PointerBits))
            {
                Op = opReplace.Operation,
                Arguments = plan.ReplacementArgExprs.ToArray(),
                Sources = [],
                Results = resultStorages,
                Defines = resultVars,
                DoesNotReturn = fact.Exits is NoNormalExit,
                NativeExceptionSite = plan.NativeExceptionSite,
            };
            inserted.Add(opCall);
        }
        inserted.AddRange(helperDefines);

        // 移除 entryBlockG 从 entryStmtIndexG 起的尾部语句与原有正常/异常出边
        entryBlockG.Statements.RemoveRange(entryStmtIndexG, entryBlockG.Statements.Count - entryStmtIndexG);
        for (var s = entryBlockG.Successors.Count - 1; s >= 0; s--)
            MachineFunction.RemoveEdgeAt(entryBlockG, s);

        // 清理内部块到外部出口块的旧边，确保出口 φ 行同步移除旧入边槽
        foreach (var b in interior)
        {
            for (var s = b.Successors.Count - 1; s >= 0; s--)
                MachineFunction.RemoveEdgeAt(b, s);
        }

        entryBlockG.Statements.AddRange(inserted);

        switch (fact.Exits)
        {
            case NoNormalExit:
                break;

            case SingleExit:
                entryBlockG.Statements.Add(new Jump(entryAddr, plan.SingleExitTarget!.Start));
                MachineFunction.AddEdge(entryBlockG, plan.SingleExitTarget, p => exitPhiRows[plan.SingleExitTarget][p.Target]);
                break;

            case BranchExit or RepeatedBranchExit:
                entryBlockG.Statements.Add(plan.PreservedBranch ?? new Branch(entryAddr,
                    new Compare(Cond.Ne, new Use(resultVars[0], resultVars[0].Width), Expr.C(0, resultVars[0].Width)),
                    plan.BranchTrueTarget!.Start, plan.BranchFalseTarget!.Start));
                MachineFunction.AddEdge(entryBlockG, plan.BranchTrueTarget!, p => exitPhiRows[plan.BranchTrueTarget!][p.Target]);
                MachineFunction.AddEdge(entryBlockG, plan.BranchFalseTarget!, p => exitPhiRows[plan.BranchFalseTarget!][p.Target]);
                break;
        }

        if (plan.RetainedExceptionTarget is not null)
            MachineFunction.AddEdge(entryBlockG, plan.RetainedExceptionTarget, p => exPhiRow![p.Target], exceptional: true);

        // 改写区域外对逃逸变量的直接使用
        if (escapingExprMap.Count > 0)
        {
            hadEscapingRewrite = true;
            foreach (var blk in graphG.Blocks)
            {
                if (interior.Contains(blk)) continue;
                for (var i = 0; i < blk.Statements.Count; i++)
                {
                    var st = blk.Statements[i];
                    if (st is Phi phi)
                    {
                        var changed = false;
                        var srcs = phi.Sources.ToArray();
                        for (var k = 0; k < srcs.Length; k++)
                        {
                            if (srcs[k] is { } v && escapingExprMap.TryGetValue(v, out var repl) && repl is Use u)
                            {
                                srcs[k] = u.Variable;
                                changed = true;
                            }
                        }
                        if (changed) blk.Statements[i] = phi with { Sources = srcs };
                    }
                    else
                    {
                        blk.Statements[i] = ExprMap.MapOperands(st, e => ExprMap.Map(e, node =>
                            node is Use u && escapingExprMap.TryGetValue(u.Variable, out var repl) ? FitWidth(repl, u.Width) : null));
                    }
                }
            }
        }

        reason = null;
        return true;
    }

    private static List<ObservedRegionEffect> CollectObservedEffects(
        ResolvedRegionFootprint region,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out List<Cell> unescapedWrittenCells)
    {
        var effects = new List<ObservedRegionEffect>();
        var writtenCells = new List<Cell>();
        var facts = snapshot.Facts;

        void ScanBlock(Block blockG, int startIndex)
        {
            var writeOrdinals = new Dictionary<ulong, int>();
            var readOrdinals = new Dictionary<ulong, int>();

            for (var i = 0; i < blockG.Statements.Count; i++)
            {
                var stmt = blockG.Statements[i];
                var inRegion = i >= startIndex;

                if (stmt is Store st)
                {
                    var isUnescaped = snapshot.UnescapedFrameStores.TryGetValue((blockG, i), out var promotedCell);
                    if (isUnescaped)
                    {
                        if (inRegion && promotedCell is not null) writtenCells.Add(promotedCell);
                        continue; // 不逃逸帧单元写入不算区域效果（图纸 6.3）
                    }

                    var ord = writeOrdinals.GetValueOrDefault(st.Address);
                    writeOrdinals[st.Address] = ord + 1;
                    if (!inRegion) continue;

                    var stableKey = StableSiteKey.ForAccess(blockG, st.Address, ord, AccessKind.Write);
                    var (locClass, isZeroGuard, runtimeField) = ClassifyWriteLocation(blockG, st.Address, ord, snapshot, vocabulary);
                    effects.Add(new ObservedRegionEffect(
                        EffectKind.MemoryWrite,
                        stableKey,
                        blockG,
                        st.Address,
                        WriteClass: locClass,
                        IsZeroInitializedGuardByte: isZeroGuard,
                        RuntimeField: runtimeField));
                }
                else if (stmt is OrderedAccess oa)
                {
                    var isWrite = oa.Stored is not null;
                    var dict = isWrite ? writeOrdinals : readOrdinals;
                    var ord = dict.GetValueOrDefault(oa.Address);
                    dict[oa.Address] = ord + 1;
                    if (!inRegion) continue;

                    var stableKey = StableSiteKey.ForAccess(blockG, oa.Address, ord, isWrite ? AccessKind.Write : AccessKind.Read);
                    var (locClass, isZeroGuard, runtimeField, accessClass) = ClassifyAccessLocation(blockG, oa.Address, ord, isWrite ? AccessKind.Write : AccessKind.Read, snapshot, vocabulary);
                    effects.Add(new ObservedRegionEffect(
                        EffectKind.OrderedAccess,
                        stableKey,
                        blockG,
                        oa.Address,
                        WriteClass: locClass,
                        IsZeroInitializedGuardByte: isZeroGuard,
                        RuntimeField: runtimeField,
                        OrderedKind: isWrite ? OrderedAccessKind.Store : OrderedAccessKind.Load,
                        CorroboratedClass: accessClass));
                }
                else if (stmt is Call call)
                {
                    if (!inRegion) continue;
                    RuntimeHelper? helper = null;
                    HelperKind? helperKind = null;
                    var isManaged = call.Resolved is not null;
                    if (call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
                    {
                        if (facts.Helpers.At(target.Value) is { Kind: not HelperKind.Unknown } h)
                        {
                            helper = h;
                            helperKind = h.Kind;
                        }
                        if (facts.Registrations.BodyMethodsAt(target.Value).Length > 0)
                            isManaged = true;
                    }
                    var thrownExceptionType = ResolveObservedExceptionType(call, helper, snapshot);
                    var callClass = ResolveObservedCallClass(call, helper, snapshot, vocabulary);
                    effects.Add(new ObservedRegionEffect(
                        EffectKind.Call,
                        StableSiteKey.ForCall(call.Site, call.Address),
                        blockG,
                        call.Address,
                        HelperKind: helperKind,
                        ExistingOpKind: call.Op?.Kind,
                        ThrownExceptionType: thrownExceptionType,
                        IsManagedCall: isManaged,
                        CorroboratedClass: callClass));
                }
                else if (stmt is Fence fence)
                {
                    if (!inRegion) continue;
                    effects.Add(new ObservedRegionEffect(
                        EffectKind.OrderedAccess,
                        StableSiteKey.ForBlock(blockG),
                        blockG,
                        fence.Address,
                        OrderedKind: OrderedAccessKind.Fence));
                }
                else if (stmt is Opaque or Trap or IndirectJump { Targets.Length: 0 } or CatchEntry or Rethrow or ContinueUnwind)
                {
                    if (!inRegion) continue;
                    effects.Add(new ObservedRegionEffect(
                        EffectKind.Unmodeled,
                        StableSiteKey.ForBlock(blockG),
                        blockG,
                        stmt.Address));
                }
            }
        }

        ScanBlock(region.EntryBlockG, region.EntryStmtIndexG);
        foreach (var b in region.InteriorBlocksG) ScanBlock(b, 0);
        foreach (var s in region.SharedTerminalBlocksG) ScanBlock(s, 0);
        unescapedWrittenCells = writtenCells;
        return effects;
    }

    private static TypeRef? ResolveObservedExceptionType(Call call, RuntimeHelper? helper, AnalysisSnapshot snapshot)
    {
        if (call.Op is { } op)
        {
            return op.Kind switch
            {
                OpKind.NullCheck => snapshot.Types.ExceptionType("System.NullReferenceException"),
                OpKind.BoundsCheck => snapshot.Types.ExceptionType("System.IndexOutOfRangeException"),
                OpKind.CheckType => op.Operand is ValueTuple<TypeRef, TypeRef> (_, var checkEx) ? checkEx : null,
                OpKind.ThrowNew or OpKind.NewException or OpKind.ThrowIf => op.Operand switch
                {
                    TypeRef tr => tr,
                    string name when !string.IsNullOrEmpty(name) => snapshot.Types.ExceptionType(name),
                    _ => null,
                },
                _ => null,
            };
        }

        if (helper is not null)
        {
            return helper.Kind switch
            {
                HelperKind.NullCheck => snapshot.Types.ExceptionType("System.NullReferenceException"),
                HelperKind.Throw or HelperKind.GetException when !string.IsNullOrEmpty(helper.Detail) =>
                    snapshot.Types.ExceptionType(helper.Detail),
                _ => null,
            };
        }

        return null;
    }

    private static bool VerifyRegionOperationOperand(
        OperationRegion opReg,
        OperationShape shape,
        IReadOnlyList<ObservedRegionEffect> observedEffects,
        VocabularyView vocabulary,
        out string? reason)
    {
        switch (shape.OperandRule)
        {
            case OpOperandRule.None:
                if (opReg.Operation.Operand is not null)
                {
                    reason = $"区域替换操作 {opReg.Operation.Kind} 不接受操作数（收到 {opReg.Operation.Operand}）";
                    return false;
                }
                reason = null;
                return true;

            case OpOperandRule.ExceptionType:
                if (opReg.Operation.Operand is not (TypeRef or string { Length: > 0 }))
                {
                    reason = $"区域替换操作 {opReg.Operation.Kind} 缺少有效的异常类型操作数";
                    return false;
                }
                reason = null;
                return true;

            case OpOperandRule.ClassFromCallArg:
                if (opReg.Operation.Kind == OpKind.IsInst)
                {
                    if (opReg.Operation.Operand is not DefinitionRef instClass || !TypeHierarchyVerification.IsValidHierarchyClass(instClass))
                    {
                        reason = "内联 IsInst 区域的操作数须为非接口、非 Nullable、无型变类";
                        return false;
                    }
                    if (opReg.Arguments.Count != 2
                        || vocabulary.Entity(opReg.Arguments[1]) is not { Kind: MetadataEntityKind.Class, Type: { } instArgClass, IsSlotAddress: false }
                        || !TypeRefs.Representations.Equals(instArgClass, instClass))
                    {
                        reason = $"内联 IsInst 区域声明的类操作数 {instClass} 与实参 #1 不一致";
                        return false;
                    }
                    reason = null;
                    return true;
                }
                var corroborated = observedEffects
                    .Where(e => e.CorroboratedClass is not null)
                    .Select(e => e.CorroboratedClass!)
                    .ToList();
                TypeRef? claimedClass = null;
                if (opReg.Operation.Operand is not null)
                {
                    if (opReg.Operation.Operand is not TypeRef tr)
                    {
                        reason = $"区域替换操作 {opReg.Operation.Kind} 的操作数须为元数据类型";
                        return false;
                    }
                    claimedClass = tr;
                    if (!corroborated.Any(c => TypeRefs.Representations.Equals(c, claimedClass)))
                    {
                        reason = $"区域替换操作 {opReg.Operation.Kind} 声明的类操作数 {claimedClass} 无法由被带走效果中的元数据实体印证";
                        return false;
                    }
                }
                if (opReg.Arguments.Count > 0)
                {
                    var argIdx = Math.Clamp(shape.ClassArgIndex, 0, opReg.Arguments.Count - 1);
                    var argClass = vocabulary.Entity(opReg.Arguments[argIdx]) is { Kind: MetadataEntityKind.Class, Type: { } t } ? t : null;
                    if (argClass is null || !corroborated.Any(c => TypeRefs.Representations.Equals(c, argClass)))
                    {
                        reason = $"区域替换操作 {opReg.Operation.Kind} 的类实参 {argClass?.ToString() ?? "未知"} 无法由被带走效果中的元数据实体印证";
                        return false;
                    }
                    if (claimedClass is not null && !TypeRefs.Representations.Equals(argClass, claimedClass))
                    {
                        reason = $"区域替换操作 {opReg.Operation.Kind} 的类操作数 {claimedClass} 与类实参 {argClass} 不一致";
                        return false;
                    }
                }
                else if (claimedClass is null)
                {
                    reason = $"区域替换操作 {opReg.Operation.Kind} 既无类操作数也无类实参";
                    return false;
                }
                reason = null;
                return true;

            case OpOperandRule.InterfaceSlot:
                if (opReg.Operation.Operand is not ValueTuple<object?, int> { Item1: DefinitionRef { Definition.IsInterface: true } iface, Item2: int slot and >= 0 and < ushort.MaxValue })
                {
                    reason = $"区域替换操作 {opReg.Operation.Kind} 要求 (接口类型, 槽号) 操作数";
                    return false;
                }
                if (opReg.Arguments.Count != 3
                    || vocabulary.Entity(opReg.Arguments[1]) is not { Kind: MetadataEntityKind.Class, Type: { } argIface, IsSlotAddress: false }
                    || !TypeRefs.Representations.Equals(argIface, iface)
                    || vocabulary.Constant(opReg.Arguments[2]) is not { } argSlotConst
                    || argSlotConst.RawBits != (ulong)slot)
                {
                    reason = $"区域替换操作 {opReg.Operation.Kind} 的操作数 ({iface}, {slot}) 与实参 #1/#2 不符";
                    return false;
                }
                reason = null;
                return true;

            case OpOperandRule.HierarchyClass:
                if (opReg.Operation.Operand is not DefinitionRef hierarchyClass || !TypeHierarchyVerification.IsValidHierarchyClass(hierarchyClass))
                {
                    reason = $"区域替换操作 {opReg.Operation.Kind} 要求非接口、非 Nullable、无型变的类操作数";
                    return false;
                }
                reason = null;
                return true;

            case OpOperandRule.HierarchyClassThrow:
                if (opReg.Operation.Operand is not ValueTuple<TypeRef, TypeRef> (var hTarget, var hEx)
                    || !TypeHierarchyVerification.IsValidHierarchyClass(hTarget)
                    || hEx is null)
                {
                    reason = $"区域替换操作 {opReg.Operation.Kind} 要求 (非接口非 Nullable 无型变类, 异常类型) 操作数";
                    return false;
                }
                reason = null;
                return true;

            default:
                reason = $"区域替换操作 {opReg.Operation.Kind} 不支持操作数规则 {shape.OperandRule}";
                return false;
        }
    }

    private static bool VerifyInterfaceDispatchRegion(
        ResolvedRegionFootprint region,
        OperationRegion opReg,
        Block? mergeG,
        List<(Block From, int Slot, Block To)> actualNormalExitEdges,
        Dictionary<(Block ExitBlock, Variable PhiTarget), ExitValueSource> mappingsByExitPhi,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out string? reason)
    {
        if (mergeG is null || actualNormalExitEdges.Count != 2 || region.SharedTerminalBlocksG.Count != 0)
        {
            reason = "InterfaceInvokeData 区域必须为双出口边、单出口且无共享终结块的区域";
            return false;
        }
        if (opReg.Operation.Operand is not ValueTuple<object?, int> { Item1: DefinitionRef { Definition.IsInterface: true }, Item2: int claimedSlot })
        {
            reason = "InterfaceInvokeData 缺少有效的 (接口类型, 槽号) 操作数";
            return false;
        }

        // 在区域内部找到唯一的 InterfaceLookup 慢路径调用
        Block? slowG = null;
        Call? lookupCallG = null;
        foreach (var blk in region.InteriorBlocksG)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is not Call c) continue;
                if (lookupCallG is not null)
                {
                    reason = "InterfaceInvokeData 区域只允许包含 1 条 InterfaceLookup 慢路径调用";
                    return false;
                }
                if (c is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
                    || snapshot.Facts.Helpers.At(target.Value) is not { Kind: HelperKind.InterfaceLookup })
                {
                    reason = "InterfaceInvokeData 区域内的调用必须是 HelperKind.InterfaceLookup";
                    return false;
                }
                slowG = blk;
                lookupCallG = c;
            }
        }
        if (slowG is null || lookupCallG is null)
        {
            reason = "InterfaceInvokeData 区域内未找到 HelperKind.InterfaceLookup 慢路径调用";
            return false;
        }

        if (snapshot.Index.FindCallBySite(lookupCallG.Site) is not { } lookupRec
            || vocabulary.Argument(lookupRec.Id, 0) is not { } lkArg0 || !vocabulary.SameValue(lkArg0, opReg.Arguments[0])
            || vocabulary.Argument(lookupRec.Id, 1) is not { } lkArg1 || !vocabulary.SameValue(lkArg1, opReg.Arguments[1])
            || vocabulary.Argument(lookupRec.Id, 2) is not { } lkArg2 || !vocabulary.SameValue(lkArg2, opReg.Arguments[2]))
        {
            reason = "InterfaceInvokeData 替换实参与慢路径 InterfaceLookup 的 3 个实参不符";
            return false;
        }

        if (InterfaceLookupOperands.Bind(lookupCallG, snapshot.Abi.Convention, conservative: true) is not { } inputs)
        {
            reason = "无法按 C 原型绑定慢路径 InterfaceLookup 的实参与返回寄存器";
            return false;
        }

        var slowExitG = slowG;
        while (slowExitG.NormalSuccessors.ToArray() is [var only]
            && !ReferenceEquals(only, mergeG)
            && !ReferenceEquals(only, slowG)
            && region.InteriorBlocksG.Contains(only)
            && only.Predecessors.Count == 1
            && only.Statements.All(s => s is Jump or Nop))
        {
            slowExitG = only;
        }

        var slowEdge = actualNormalExitEdges.FirstOrDefault(e => ReferenceEquals(e.From, slowExitG));
        var fastEdge = actualNormalExitEdges.FirstOrDefault(e => !ReferenceEquals(e.From, slowExitG));
        if (slowEdge.From is null || fastEdge.From is null)
        {
            reason = "InterfaceInvokeData 区域的出口边无法区分慢路径出口与快路径命中块";
            return false;
        }

        var slowPredIdx = TryPredecessorIndex(slowEdge.From, slowEdge.Slot);
        var fastPredIdx = TryPredecessorIndex(fastEdge.From, fastEdge.Slot);
        if (slowPredIdx < 0 || fastPredIdx < 0)
        {
            reason = "InterfaceInvokeData 出口前驱索引无效";
            return false;
        }

        var resultPhis = mappingsByExitPhi
            .Where(kv => ReferenceEquals(kv.Key.ExitBlock, mergeG) && kv.Value is ReplacementResultSource { ResultIndex: 0 })
            .Select(kv => kv.Key.PhiTarget)
            .ToArray();
        if (resultPhis.Length != 1)
        {
            reason = "InterfaceInvokeData 要求出口块恰有 1 个 φ 映射到 ReplacementResultSource(0)";
            return false;
        }

        var dataPhi = mergeG.Statements.OfType<Phi>().FirstOrDefault(p => Equals(p.Target, resultPhis[0]));
        if (dataPhi is null
            || (uint)slowPredIdx >= (uint)dataPhi.Sources.Length
            || (uint)fastPredIdx >= (uint)dataPhi.Sources.Length
            || dataPhi.Sources[slowPredIdx] is not { } slowVar
            || dataPhi.Sources[fastPredIdx] is not { } fastVar)
        {
            reason = "无法定位 InterfaceInvokeData 出口 φ 的快慢路径来源变量";
            return false;
        }
        if (!Equals(slowVar, inputs.Data))
        {
            reason = "InterfaceInvokeData 出口 φ 沿慢路径边的值与 InterfaceLookup 返回值不符";
            return false;
        }

        var definitions = new Dictionary<Variable, Expr>();
        foreach (var blk in snapshot.GraphG.Blocks)
        {
            foreach (var stmt in blk.Statements)
            {
                if (stmt is Define def) definitions.TryAdd(def.Target, def.Value);
            }
        }

        var layout = snapshot.Facts.ImageContract.RuntimeLayout;
        if (InterfaceOffsetSearch.Match(layout, fastEdge.From, slowG, new Use(fastVar, 64), inputs, definitions) is not { } match)
        {
            reason = "快路径未通过 InterfaceOffsetSearch 独立核对（接口偏移表遍历、接口类比较或 vtable[offset + slot] 计算不符）";
            return false;
        }
        if (match.Slot.Value != (ulong)claimedSlot)
        {
            reason = $"InterfaceInvokeData 声明槽号 {claimedSlot} 与核对槽号 {match.Slot.Value} 不符";
            return false;
        }

        reason = null;
        return true;
    }

    private static bool VerifyRunClassConstructorGuard(
        RegionFact fact,
        OperationRegion opReg,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out string? reason)
    {
        if (fact.Entry.AsBranch is not { } branchId)
        {
            reason = "类初始化守卫区域事实的入口必须是条件分支";
            return false;
        }
        var repeated = fact.Exits as RepeatedBranchExit;
        var regionInfo = repeated is null ? vocabulary.Region(branchId) : vocabulary.PairedBranchRegion(branchId);
        if (regionInfo is null || regionInfo.Id != fact.Region || regionInfo.Arms.Count != 2
            || regionInfo.Exits.Count != (repeated is null ? 1 : 2))
        {
            reason = "类初始化守卫区域与声明的出口计划不符";
            return false;
        }
        var arm0 = regionInfo.Arms[0];
        var arm1 = regionInfo.Arms[1];
        if (arm0.OnlyThrows || arm1.OnlyThrows)
        {
            reason = "类初始化守卫区域不允许包含仅抛出臂";
            return false;
        }

        var expectedClass = opReg.Operation.Operand as TypeRef;
        if (expectedClass is null && opReg.Arguments.Count > 0)
            expectedClass = vocabulary.Entity(opReg.Arguments[0])?.Type;
        if (expectedClass is null)
        {
            reason = "类初始化守卫替换操作缺少目标类实体";
            return false;
        }

        // 异常出口的目标集合不能证明抛出来源。只允许独占冷块上的一次同类初始化，
        // 入口前的调用、异常 φ 与正常出口的值对应另由通用区域检查核对。
        if (fact.RetainedExceptionExit is { } handler)
        {
            var index = snapshot.Index;
            if (fact.Exits is not SingleExit || regionInfo.SharedTerminalBlocks.Count != 0
                || regionInfo.InteriorBlocks is not [var cold] || regionInfo.ExceptionEdges is not [var edge]
                || index.Edge(edge).FromG != index.GraphBlock(cold) || index.Edge(edge).ToG != index.GraphBlock(handler)
                || vocabulary.Effects(regionInfo.Id) is not [{ Call: { } source }] || opReg.ExceptionSource != source
                || vocabulary.Helper(source)?.Kind != HelperKind.ClassInit
                || index.Call(source).GraphBlock != index.GraphBlock(cold)
                || index.Call(source).GraphCall is not { Kind: CallKind.Direct, DoesNotReturn: false,
                    Op: { Kind: OpKind.RunClassConstructor, Operand: TypeRef owner } }
                || !TypeRefs.Representations.Equals(owner, expectedClass)
                || index.GraphBlock(cold).Statements.Any(s => s is not (Call or Jump or Nop or Phi)))
            {
                reason = "类初始化异常边必须来自独占冷块中唯一已绑定的同类初始化调用";
                return false;
            }
        }
        else if (opReg.ExceptionSource is not null)
        {
            reason = "无异常出口的类初始化守卫不得声明异常来源";
            return false;
        }

        var branch = vocabulary.Branch(branchId);
        var matchedGuard = false;
        TypeRef? seenGuardClass = null;
        foreach (var (candidateCold, candidateFast) in new[] { (arm0, arm1), (arm1, arm0) })
        {
            if (fact.RetainedExceptionExit is not null && !candidateFast.GoesDirectlyToExit) continue;
            if (repeated is not null && (candidateFast.EntryEdge != repeated.Arm
                || vocabulary.Effects(candidateCold.ArmRegion) is not [{ Call: { } init }]
                || vocabulary.Call(init).ResolvedOp is not { Kind: OpKind.RunClassConstructor, Operand: TypeRef owner }
                || !TypeRefs.Representations.Equals(owner, expectedClass)))
                continue;
            if (vocabulary.Effects(candidateFast.ArmRegion).Count != 0)
                continue;
            var coldPred = branch.ConditionForEdge(candidateCold.EntryEdge);
            if (coldPred is not ({ Kind: ConditionKind.EqualZero } or { Kind: ConditionKind.BitZero, BitIndex: 0 }))
                continue;
            if (vocabulary.LoadAccess(coldPred.Left) is not { } flagAccess
                || vocabulary.Location(flagAccess) is not RuntimeFieldLocation
                {
                    Struct: RuntimeStructKind.Class,
                    Field: RuntimeFieldKind.ClassCctorFinishedOrNoCctor,
                    Base: var klassVal,
                })
                continue;

            var guardClass = vocabulary.Entity(klassVal) is { Kind: MetadataEntityKind.Class, Type: { } t } ? t : null;
            seenGuardClass ??= guardClass;
            if (guardClass is not null && TypeRefs.Representations.Equals(guardClass, expectedClass))
            {
                matchedGuard = true;
                break;
            }
        }

        if (!matchedGuard)
        {
            reason = seenGuardClass is not null
                ? $"类初始化守卫入口分支检查的类（{seenGuardClass}）与替换操作声明的类（{expectedClass}）不一致"
                : "类初始化守卫区域的入口分支未按 Il2CppClass.cctor_finished_or_no_cctor == 0 守卫无副作用快臂与冷臂";
            return false;
        }

        reason = null;
        return true;
    }

    private static bool VerifyCheckRegionCondition(
        RegionFact fact,
        OperationRegion opReg,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out string? reason)
    {
        if (fact.Entry.AsBranch is not { } branchId)
        {
            reason = $"检查类区域操作 {opReg.Operation.Kind} 的入口必须是条件分支";
            return false;
        }
        var regionInfo = vocabulary.Region(branchId);
        if (regionInfo is null || regionInfo.Exits.Count != 1 || regionInfo.Arms.Count != 2)
        {
            reason = $"检查类区域操作 {opReg.Operation.Kind} 要求单出口双臂守卫分支";
            return false;
        }

        var arm0 = regionInfo.Arms[0];
        var arm1 = regionInfo.Arms[1];
        RegionArm? throwArm = null;
        if (arm0.OnlyThrows && !arm1.OnlyThrows && arm1.GoesDirectlyToExit) throwArm = arm0;
        else if (arm1.OnlyThrows && !arm0.OnlyThrows && arm0.GoesDirectlyToExit) throwArm = arm1;
        if (throwArm is null)
        {
            reason = $"检查类区域操作 {opReg.Operation.Kind} 要求恰有一臂只通向抛出且另一臂直达出口";
            return false;
        }

        var branch = vocabulary.Branch(branchId);
        var brRec = snapshot.Index.Branch(branchId);
        var brOps = snapshot.Values.Operands(brRec.CopyBranch);
        if (brOps.Count == 0)
        {
            reason = "入口分支缺少条件操作数";
            return false;
        }

        var rawCondSym = SymTable.Resolve(brOps[0]);
        var throwCondSym = throwArm.EntryEdge == branch.TrueEdge
            ? rawCondSym
            : throwArm.EntryEdge == branch.FalseEdge
                ? SymTable.Resolve(snapshot.Values.Syms.Not(rawCondSym))
                : null;
        if (throwCondSym is null)
        {
            reason = "无法确定入口分支走向抛出侧的条件极性";
            return false;
        }

        var throwPred = branch.ConditionForEdge(throwArm.EntryEdge);
        var index = snapshot.Index;

        switch (opReg.Operation.Kind)
        {
            case OpKind.NullCheck:
                if (throwPred is not { Kind: ConditionKind.EqualZero })
                {
                    reason = $"NullCheck 要求入口分支沿抛出侧为判零条件（实际为 {throwPred?.Kind.ToString() ?? "未知"}）";
                    return false;
                }
                if (opReg.Arguments.Count != 1 || !vocabulary.SameValue(opReg.Arguments[0], throwPred.Left))
                {
                    reason = "NullCheck 的操作数与入口分支被判零的值不等价";
                    return false;
                }
                reason = null;
                return true;

            case OpKind.BoundsCheck:
                if (opReg.Arguments.Count != 2)
                {
                    reason = "BoundsCheck 要求恰好 2 个操作数（下标, 长度）";
                    return false;
                }
                var idxArg = opReg.Arguments[0];
                var lenArg = opReg.Arguments[1];
                if (!index.IsValid(idxArg) || !index.IsValid(lenArg))
                {
                    reason = "BoundsCheck 操作数句柄无效";
                    return false;
                }
                var predMatch =
                    (throwPred is { Kind: ConditionKind.UnsignedGreaterOrEqual, Right: { } r1 }
                        && vocabulary.SameValue(idxArg, throwPred.Left) && vocabulary.SameValue(lenArg, r1))
                    || (throwPred is { Kind: ConditionKind.UnsignedLessOrEqual, Right: { } r2 }
                        && vocabulary.SameValue(idxArg, r2) && vocabulary.SameValue(lenArg, throwPred.Left));
                var symMatch = !predMatch
                    && Models.Runtime.RuntimeOps.BoundsCondition(throwCondSym, outside: true) is var (expIdx, expLen)
                    && Equals(SymTable.Resolve(index.Value(idxArg)), SymTable.Resolve(expIdx))
                    && Equals(SymTable.Resolve(index.Value(lenArg)), SymTable.Resolve(expLen));
                if (!predMatch && !symMatch)
                {
                    reason = "BoundsCheck 的 (下标, 长度) 操作数与入口分支沿抛出侧的越界条件不符";
                    return false;
                }
                reason = null;
                return true;

            case OpKind.ThrowIf:
                if (opReg.Arguments.Count != 1 || !index.IsValid(opReg.Arguments[0]))
                {
                    reason = "ThrowIf 缺少有效的条件操作数";
                    return false;
                }
                var claimedCond = SymTable.Resolve(index.Value(opReg.Arguments[0]));
                if (!Equals(claimedCond, throwCondSym))
                {
                    reason = "ThrowIf 的条件操作数与入口分支沿抛出侧的条件（含极性）不一致";
                    return false;
                }
                reason = null;
                return true;

            default:
                reason = $"不支持对 {opReg.Operation.Kind} 执行检查条件核对";
                return false;
        }
    }

    private static bool VerifyArrayElementTypeCheckRegion(
        RegionFact fact,
        OperationRegion opReg,
        VocabularyView vocabulary,
        out string? reason)
    {
        if (fact.Entry.AsBranch is not { } branchId)
        {
            reason = "引用数组元素类型检查区域的入口必须是条件分支";
            return false;
        }
        if (opReg.Arguments.Count != 2 || opReg.ResultCount != 0 || opReg.Operation.Operand is not null)
        {
            reason = "IsInstArrayElement 要求恰好 2 个实参（值, 数组）、0 个结果且无操作数";
            return false;
        }

        var regionInfo = vocabulary.Region(branchId);
        if (regionInfo is null || regionInfo.Arms.Count != 2 || regionInfo.Exits.Count != 1)
        {
            reason = "IsInstArrayElement 要求双臂单出口守卫区域";
            return false;
        }

        var arm0 = regionInfo.Arms[0];
        var arm1 = regionInfo.Arms[1];
        RegionArm? fastArm = null;
        RegionArm? checkArm = null;
        if (arm0.GoesDirectlyToExit && !arm0.OnlyThrows && !arm1.GoesDirectlyToExit && !arm1.OnlyThrows)
        {
            fastArm = arm0;
            checkArm = arm1;
        }
        else if (arm1.GoesDirectlyToExit && !arm1.OnlyThrows && !arm0.GoesDirectlyToExit && !arm0.OnlyThrows)
        {
            fastArm = arm1;
            checkArm = arm0;
        }
        if (fastArm is null || checkArm is null)
        {
            reason = "IsInstArrayElement 要求一臂为空值直达旁路且另一臂为类型检查路径";
            return false;
        }
        if (vocabulary.Effects(fastArm.ArmRegion).Count != 0)
        {
            reason = "IsInstArrayElement 的空值旁路臂不允许包含副作用";
            return false;
        }

        var claimedValue = opReg.Arguments[0];
        var claimedArray = opReg.Arguments[1];

        var outerPred = vocabulary.Branch(branchId).ConditionForEdge(fastArm.EntryEdge);
        if (outerPred is not { Kind: ConditionKind.EqualZero }
            || !vocabulary.SameValue(outerPred.Left, claimedValue))
        {
            reason = "IsInstArrayElement 的值实参与入口分支空值旁路判零对象不符";
            return false;
        }

        var checkBlock = vocabulary.TargetBlock(checkArm.EntryEdge);
        if (vocabulary.BranchIn(checkBlock) is not { } innerBranchId)
        {
            reason = "IsInstArrayElement 的检查臂入口块缺少条件分支";
            return false;
        }

        var guard = vocabulary.Guard(innerBranchId);
        if (guard is not { ThrowKind: GuardThrowKind.ArrayTypeMismatch })
        {
            reason = "IsInstArrayElement 的内部守卫未精确抛出 System.ArrayTypeMismatchException";
            return false;
        }

        var exitBlock = regionInfo.Exits[0];
        var survivingTarget = vocabulary.TargetBlock(guard.SurvivingEdge);
        if (survivingTarget != exitBlock)
        {
            if (!regionInfo.InteriorBlocks.Contains(survivingTarget))
            {
                reason = "IsInstArrayElement 内部检查存活边未通向区域出口";
                return false;
            }
            var outEdges = vocabulary.OutgoingEdges(survivingTarget);
            if (outEdges.Count != 1 || vocabulary.IsExceptionalEdge(outEdges[0]) || vocabulary.TargetBlock(outEdges[0]) != exitBlock)
            {
                reason = "IsInstArrayElement 内部检查存活边经由的块未直达区域出口";
                return false;
            }
        }

        var innerPred = vocabulary.Branch(innerBranchId).ConditionForEdge(guard.ThrowEdge);
        if (innerPred is not { Kind: ConditionKind.EqualZero }
            || vocabulary.CallResult(innerPred.Left) is not { ResultIndex: 0, Call: var isInstCall })
        {
            reason = "IsInstArrayElement 的内部抛出分支未检验 IsInst 调用返回零";
            return false;
        }

        var isInstHelper = vocabulary.Helper(isInstCall);
        var isInstInfo = vocabulary.Call(isInstCall);
        if (isInstHelper is not { Kind: HelperKind.IsInst }
            && isInstInfo.ResolvedOp is not { Kind: OpKind.IsInst })
        {
            reason = "IsInstArrayElement 内部调用不是 HelperKind.IsInst 或 OpKind.IsInst";
            return false;
        }

        if (vocabulary.Argument(isInstCall, 0) is not { } isInstArg0
            || !vocabulary.SameValue(isInstArg0, claimedValue))
        {
            reason = "IsInstArrayElement 的值实参与内部 IsInst 第 0 实参不符";
            return false;
        }

        if (vocabulary.Argument(isInstCall, 1) is not { } elemClassVal
            || vocabulary.LoadAccess(elemClassVal) is not { } elemAccess
            || vocabulary.Location(elemAccess) is not RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.Class,
                Field: RuntimeFieldKind.ClassElementClass,
                Base: var klassVal,
            }
            || vocabulary.LoadAccess(klassVal) is not { } klassAccess
            || vocabulary.Location(klassAccess) is not RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.Object or RuntimeStructKind.Array,
                Field: RuntimeFieldKind.ObjectKlass,
                Base: var actualArray,
            }
            || !vocabulary.SameValue(actualArray, claimedArray))
        {
            reason = "IsInstArrayElement 的数组实参与内部 IsInst 第 1 实参（array->klass->element_class）不符";
            return false;
        }

        var throwEffects = vocabulary.Effects(guard.ThrowRegion);
        var regionEffects = vocabulary.Effects(regionInfo.Id);
        if (throwEffects.Count is not (1 or 2) || regionEffects.Count != 1 + throwEffects.Count)
        {
            reason = "IsInstArrayElement 区域包含 IsInst 与 ArrayTypeMismatchException 抛出之外的效果";
            return false;
        }
        var throwSites = new HashSet<SiteRef>(throwEffects.Select(e => e.Site));
        var sawIsInst = false;
        foreach (var eff in regionEffects)
        {
            if (eff.Kind != EffectKind.Call || eff.Call is not { } cid)
            {
                reason = "IsInstArrayElement 区域不允许包含非调用效果";
                return false;
            }
            if (cid == isInstCall) sawIsInst = true;
            else if (!throwSites.Contains(eff.Site))
            {
                reason = "IsInstArrayElement 区域包含不属于类型检查与异常抛出的调用";
                return false;
            }
        }
        if (!sawIsInst)
        {
            reason = "IsInstArrayElement 区域内未观察到对应的 IsInst 调用";
            return false;
        }

        reason = null;
        return true;
    }

    private static bool TryRelocateEntryStatementIndex(
        SiteRef entry,
        Block entryBlockG,
        AnalysisIndex index,
        out int entryStmtIndexG)
    {
        entryStmtIndexG = -1;
        switch (entry.Kind)
        {
            case SiteKind.Branch when entry.AsBranch is { } bid && index.IsValid(bid):
                var last = entryBlockG.Statements.Count - 1;
                if (last >= 0 && entryBlockG.Statements[last] is Branch)
                {
                    entryStmtIndexG = last;
                    return true;
                }
                return false;

            case SiteKind.Call when entry.AsCall is { } cid && index.IsValid(cid):
                var c = index.Call(cid);
                entryStmtIndexG = FindCallIndex(entryBlockG, c.GraphCall.Site);
                return entryStmtIndexG >= 0;

            case SiteKind.Access when entry.AsAccess is { } aid && index.IsValid(aid):
                var a = index.Access(aid);
                entryStmtIndexG = FindStatementIndex(entryBlockG, a.Address, a.Kind == AccessKind.Write, a.Ordinal);
                return entryStmtIndexG >= 0;

            default:
                return false;
        }
    }

    private static TypeRef? ResolveObservedCallClass(
        Call call,
        RuntimeHelper? helper,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary)
    {
        if (call.Op is { Kind: OpKind.InitClass or OpKind.RunClassConstructor } existingOp)
        {
            if (existingOp.Operand is TypeRef opClass) return opClass;
        }
        if (helper?.Kind is not (HelperKind.ClassInit or HelperKind.InitializedTypeInfo)
            && call.Op?.Kind is not (OpKind.InitClass or OpKind.RunClassConstructor))
            return null;

        var rec = snapshot.Index.Calls.FirstOrDefault(c => ReferenceEquals(c.GraphCall.Site, call.Site));
        if (rec is not null
            && vocabulary.Argument(rec.Id, 0) is { } arg0
            && vocabulary.Entity(arg0) is { Kind: MetadataEntityKind.Class, Type: { } argClass })
            return argClass;
        return null;
    }

    private static (WriteLocationClass Class, bool IsZeroGuard, RuntimeFieldKind? RuntimeField) ClassifyWriteLocation(
        Block blockG, ulong address, int ordinal, AnalysisSnapshot snapshot, VocabularyView vocabulary)
    {
        var (cls, isZeroGuard, runtimeField, _) = ClassifyAccessLocation(blockG, address, ordinal, AccessKind.Write, snapshot, vocabulary);
        return (cls, isZeroGuard, runtimeField);
    }

    private static (WriteLocationClass Class, bool IsZeroGuard, RuntimeFieldKind? RuntimeField, TypeRef? CorroboratedClass) ClassifyAccessLocation(
        Block blockG, ulong address, int ordinal, AccessKind kind, AnalysisSnapshot snapshot, VocabularyView vocabulary)
    {
        var key = StableSiteKey.ForAccess(blockG, address, ordinal, kind);
        var match = snapshot.Index.Accesses.FirstOrDefault(a => a.StableKey.Equals(key));
        if (match is null) return (WriteLocationClass.Unknown, false, null, null);

        var location = vocabulary.LocateAddress(match.AddressSym, match.ByteWidth * 8, match.CopyStatement);
        return location switch
        {
            GuardFlagLocation gf => (WriteLocationClass.GuardFlag, gf.IsZeroInitializedWritableByte, null, null),
            MetadataSlotLocation => (WriteLocationClass.MetadataSlot, false, null, null),
            RuntimeFieldLocation rf => (
                WriteLocationClass.RuntimeField,
                false,
                rf.Field,
                vocabulary.Entity(rf.Base) is { Kind: MetadataEntityKind.Class, Type: { } baseClass } ? baseClass : null),
            FrameCellLocation => (WriteLocationClass.FrameCellEscaped, false, null, null),
            ManagedFieldLocation => (WriteLocationClass.ManagedField, false, null, null),
            ArrayElementLocation or ArrayLengthLocation => (WriteLocationClass.ArrayElement, false, null, null),
            StaticFieldLocation => (WriteLocationClass.StaticField, false, null, null),
            _ => (WriteLocationClass.Unknown, false, null, null),
        };
    }

    private static bool HasEscapingLocalCellModification(Cell cell, ResolvedRegionFootprint region, AnalysisSnapshot snapshot)
    {
        var index = snapshot.Index;
        var ownedCopy = region.OwnedBlocksG
            .Select(b => index.TryGetGraphBlockId(b, out var id) ? index.CopyBlock(id) : null)
            .OfType<Block>()
            .ToHashSet();

        var localDefsInRegion = new HashSet<Variable>();
        foreach (var cb in ownedCopy)
        {
            foreach (var st in cb.Statements)
            {
                foreach (var def in st.Definitions())
                    if (def.Storage == cell.Storage) localDefsInRegion.Add(def);
            }
        }
        if (localDefsInRegion.Count == 0) return false;

        foreach (var cb in snapshot.Copy.Blocks)
        {
            if (ownedCopy.Contains(cb)) continue;
            foreach (var st in cb.Statements)
            {
                foreach (var input in st.Inputs())
                    if (localDefsInRegion.Contains(input)) return true;
            }
        }
        return false;
    }

    // =========================================================================
    // 3. 拆分事实核对与改写（设计图纸 6.3）
    // =========================================================================

    private static bool ValidateSplitFact(
        CandidateItem item,
        SplitFact fact,
        AnalysisSnapshot snapshot,
        out SplitApplyPlan? plan,
        out string? reason)
    {
        plan = null;
        var graphG = snapshot.GraphG;
        var index = snapshot.Index;

        if (!index.IsValid(fact.JoinBlock)) { reason = "拆分目标块句柄无效"; return false; }
        var joinG = index.GraphBlock(fact.JoinBlock);

        // 1. 核对前置不变量
        if (ReferenceEquals(joinG, graphG.EntryBlock)) { reason = "不能拆分函数入口块"; return false; }
        if (joinG.Handler is not null || joinG.IsLandingPad) { reason = "不能拆分带异常边或落地块"; return false; }
        if (joinG.Predecessors.Count < 2) { reason = "拆分目标不是合流块（入度 < 2）"; return false; }
        if (joinG.Predecessors.Distinct(ReferenceEqualityComparer.Instance).Count() != joinG.Predecessors.Count)
        {
            reason = "拆分目标存在来自同一前驱的重边";
            return false;
        }
        if (joinG.Successors.Contains(joinG)) { reason = "不能拆分自环合流块"; return false; }
        if (joinG.Predecessors.Any(p => snapshot.DominatorsG.Dominates(joinG.Index, p.Index)))
        {
            reason = "不能拆分循环头合流块（存在回边前驱）";
            return false;
        }
        if (joinG.Statements.Count > SplitMaxStatements) { reason = "合流块语句数超出复制预算"; return false; }
        if (joinG.Statements.Any(s => s is OrderedAccess or CatchEntry or Rethrow or ContinueUnwind || (graphG.Range.HasExceptionRegions && graphG.Range.ExceptionTargetAt(s.Address) != default)))
        {
            reason = "合流块含受异常保护或有序访存语句";
            return false;
        }
        if (!joinG.Predecessors.All(p => CanSplitCopyFrom(p, joinG)))
        {
            reason = "存在不可安全重定向终结语句的前驱块";
            return false;
        }

        // 2. 核对 EdgeGroups 严格划分
        var groups = new List<List<int>>();
        if (fact.EdgeGroups.Count == 0)
        {
            for (var j = 0; j < joinG.Predecessors.Count; j++) groups.Add([j]);
        }
        else
        {
            if (fact.EdgeGroups.Count < 2) { reason = "EdgeGroups 至少需分为 2 组"; return false; }
            var covered = new HashSet<int>();
            foreach (var g in fact.EdgeGroups)
            {
                if (g.Count == 0) { reason = "EdgeGroups 含空组"; return false; }
                var predIndices = new List<int>();
                foreach (var eid in g)
                {
                    if (!index.IsValid(eid)) { reason = $"EdgeGroups 含无效边 {eid}"; return false; }
                    var er = index.Edge(eid);
                    if (er.IsExceptional || !ReferenceEquals(er.ToG, joinG))
                    {
                        reason = $"边 {eid} 不是合流块 {joinG} 的正常入边";
                        return false;
                    }
                    var pi = TryPredecessorIndex(er.FromG, er.SuccessorSlot);
                    if (pi < 0 || !covered.Add(pi)) { reason = $"入边 {eid} 无效或在 EdgeGroups 中重复出现"; return false; }
                    predIndices.Add(pi);
                }
                groups.Add(predIndices);
            }
            if (covered.Count != joinG.Predecessors.Count)
            {
                reason = "EdgeGroups 未完整覆盖合流块的全部入边";
                return false;
            }
        }

        if (groups.Count * joinG.Statements.Count > SplitMaxCopiedStatements)
        {
            reason = "拆分后的复制语句总量超出预算";
            return false;
        }

        // 3. 如有 SplitThrough，当前仅支持整块拆分
        if (fact.SplitThrough is not null)
        {
            reason = "部分前缀 SplitThrough 拆分暂未启用，请使用整块拆分";
            return false;
        }

        plan = new SplitApplyPlan(item, fact, joinG, groups);
        reason = null;
        return true;
    }

    private bool CommitSplitFact(SplitApplyPlan plan, AnalysisSnapshot snapshot, out string? reason)
    {
        var graphG = snapshot.GraphG;
        var joinG = plan.JoinBlockG;
        var groups = plan.Groups;

        if (joinG.Predecessors.Count < 2)
        {
            reason = "提交拆分前合流块入度已改变";
            return false;
        }
        if (joinG.Statements.Count > SplitMaxStatements || groups.Count * joinG.Statements.Count > SplitMaxCopiedStatements)
        {
            reason = "提交拆分前合流块语句数已超出复制预算";
            return false;
        }

        // 4. 使用 Machine 层的 PathCopy + SsaRepair 原语复制合流块（图纸 6.3）
        var predecessors = joinG.Predecessors.ToArray();
        var phis = joinG.Statements.OfType<Phi>().ToArray();
        var body = joinG.Statements.Where(s => s is not Phi).ToArray();
        var successors = joinG.Successors.ToArray();
        var exitSources = successors.Select((target, slot) => (target, MachineFunction.PredecessorIndex(joinG, slot))).ToArray();
        var labels = graphG.Blocks.Select(b => b.Start).ToHashSet();
        var label = SyntheticBlockBase;

        var repaired = new HashSet<Variable>(phis.Select(p => p.Target));
        repaired.UnionWith(body.SelectMany(s => s.Definitions()));

        var versions = graphG.Blocks.SelectMany(b => b.Statements).SelectMany(s => s.Definitions())
            .Concat(graphG.Dead.Select(d => d.Define.Target))
            .GroupBy(v => v.Storage)
            .ToDictionary(g => g.Key, g => g.Max(v => v.Version) + 1);

        Variable NextVersion(Variable v)
        {
            var next = versions.GetValueOrDefault(v.Storage, 1);
            versions[v.Storage] = next + 1;
            return v with { Version = next };
        }

        foreach (var group in groups)
        {
            while (!labels.Add(label)) label++;
            var copyBlock = graphG.CreateBlock(label, joinG.End);

            foreach (var j in group)
            {
                var parent = predecessors[j];
                var incomingSlot = MachineFunction.SuccessorIndex(joinG, j);
                parent.Successors[incomingSlot] = copyBlock;
                copyBlock.Predecessors.Add(parent);
                switch (parent.Statements.LastOrDefault())
                {
                    case Branch branch:
                        parent.Statements[^1] = incomingSlot == 0 ? branch with { Target = label } : branch with { Fallthrough = label };
                        break;
                    case Jump jump:
                        parent.Statements[^1] = jump with { Target = label };
                        break;
                    default:
                        parent.Statements.Add(new Jump(parent.End, label));
                        break;
                }
            }

            var path = new PathCopy(NextVersion);
            if (group.Count == 1)
            {
                var j = group[0];
                foreach (var phi in phis)
                {
                    var srcExpr = (uint)j < (uint)phi.Sources.Length && phi.Sources[j] is { } src
                        ? src.Read(phi.Target.Width)
                        : new Unknown("φ 来源缺失", phi.Target.Width);
                    copyBlock.Statements.Add(new Define(phi.Address, phi.Target, srcExpr));
                }
            }
            else
            {
                foreach (var phi in phis)
                {
                    var freshTarget = NextVersion(phi.Target);
                    var groupedSources = group.Select(j => phi.Sources[j]).ToArray();
                    copyBlock.Statements.Add(new Phi(phi.Address, freshTarget, groupedSources));
                    copyBlock.Statements.Add(new Define(phi.Address, phi.Target, new Use(freshTarget, phi.Target.Width)));
                }
            }

            foreach (var stmt in body)
            {
                if (stmt is not Call call)
                {
                    copyBlock.Statements.Add(ExprMap.MapOperands(stmt, path.Rewrite) with { });
                    continue;
                }
                var copyCall = (Call)path.Copy(call);
                var fresh = copyCall.Defines;
                copyBlock.Statements.Add(copyCall);
                for (var r = 0; r < fresh.Length; r++)
                {
                    if (call.Defines[r] is { } orig)
                        copyBlock.Statements.Add(new Define(call.Address, orig, new Use(fresh[r], orig.Width)));
                }
            }

            MoveTerminatorLast(copyBlock);
            foreach (var (succ, predIdx) in exitSources)
                MachineFunction.AddEdge(copyBlock, succ, phi => PathCopy.Project(phi.Sources[predIdx], path.Map));
        }

        foreach (var succ in successors) MachineFunction.RemoveEdge(joinG, succ);
        graphG.Renumber();
        SsaRepair.Run(graphG, repaired, calls, stackPointer);

        reason = null;
        return true;
    }

    // =========================================================================
    // 4. 辅助工具
    // =========================================================================

    private static int TryPredecessorIndex(Block from, int successorSlot)
    {
        if ((uint)successorSlot >= (uint)from.Successors.Count) return -1;
        var to = from.Successors[successorSlot];
        var occurrence = 0;
        for (var i = 0; i < successorSlot; i++)
            if (ReferenceEquals(from.Successors[i], to)) occurrence++;
        for (var p = 0; p < to.Predecessors.Count; p++)
        {
            if (ReferenceEquals(to.Predecessors[p], from) && occurrence-- == 0)
                return p;
        }
        return -1;
    }

    private static bool CanSplitCopyFrom(Block from, Block merge)
    {
        if (from.IsLandingPad || ReferenceEquals(from.Handler, merge)) return false;
        return from.Statements.LastOrDefault() switch
        {
            Jump jump => jump.Target == merge.Start,
            Branch branch => branch.Target != branch.Fallthrough && (branch.Target == merge.Start || branch.Fallthrough == merge.Start),
            IndirectJump or Return or Trap or Call { EndsNormalFlow: true } => false,
            _ => from.NormalSuccessors.SequenceEqual([merge]),
        };
    }

    private static void MoveTerminatorLast(Block block)
    {
        var idx = block.Statements.ToList().FindLastIndex(s => s is Jump or Branch or IndirectJump or Return or Trap or Call { Kind: CallKind.Tail or CallKind.TailIndirect });
        if (idx < 0 || idx == block.Statements.Count - 1) return;
        var term = block.Statements[idx];
        block.Statements.RemoveAt(idx);
        block.Statements.Add(term);
    }

    private static int FindCallIndex(Block blockG, CallSite site)
    {
        for (var i = 0; i < blockG.Statements.Count; i++)
            if (blockG.Statements[i] is Call c && ReferenceEquals(c.Site, site)) return i;
        return -1;
    }

    private static int FindStatementIndex(Block blockG, ulong address, bool isWrite, int ordinal)
    {
        var count = 0;
        for (var i = 0; i < blockG.Statements.Count; i++)
        {
            var st = blockG.Statements[i];
            if (st.Address != address) continue;
            var matches = isWrite
                ? st is Store or OrderedAccess { Stored: not null }
                : st is OrderedAccess { Stored: null } || ExprMap.Operands(st).SelectMany(ExprMap.Walk).Any(e => e is Load);
            if (matches && count++ == ordinal) return i;
        }
        return -1;
    }

    private static HashSet<Variable> FindLiveVariables(MachineFunction graphG, IReadOnlyCollection<Variable> candidates)
    {
        var live = new HashSet<Variable>();
        if (candidates.Count == 0) return live;
        var set = candidates.ToHashSet();
        foreach (var blk in graphG.Blocks)
            foreach (var st in blk.Statements)
                foreach (var input in st.Inputs())
                    if (set.Contains(input)) live.Add(input);
        return live;
    }

    private static bool AllUsesDominatedBy(MachineFunction graphG, HashSet<Variable> vars, Block callBlockG, Block normSucc)
    {
        var dom = Dominators.Compute(graphG);
        foreach (var blk in graphG.Blocks)
        {
            foreach (var st in blk.Statements)
            {
                if (st is Phi phi)
                {
                    for (var i = 0; i < phi.Sources.Length; i++)
                    {
                        if (!vars.Contains(phi.Sources[i])) continue;
                        if (ReferenceEquals(blk, normSucc)) return false;
                        if (i >= blk.Predecessors.Count || !dom.Dominates(normSucc.Index, blk.Predecessors[i].Index))
                            return false;
                    }
                    continue;
                }
                foreach (var input in st.Inputs())
                {
                    if (!vars.Contains(input)) continue;
                    if (ReferenceEquals(blk, callBlockG) || !dom.Dominates(normSucc.Index, blk.Index))
                        return false;
                }
            }
        }
        return true;
    }

    internal static Sym? ReadCallPieceInput(AnalysisSnapshot snapshot, Call copyCall, AbiPiece piece, int valueIndex)
    {
        if (snapshot.Values.BoundInput(copyCall, piece, valueIndex)?.Value is { } bound)
            return bound;
        if (piece.Register.Bank != Bank.Stack || copyCall.StackPointer is not { } sp)
            return null;
        if (TryFrameOffset(sp, snapshot.Values) is not { } spOffset)
            return null;
        var stackBias = copyCall.IsTail ? snapshot.Abi.Convention.IncomingStackArgumentOffset(snapshot.Abi.DataLayout) : 0;
        var targetOffset = unchecked(spOffset + stackBias + piece.Register.Index);
        var targetBytes = piece.Width / 8;
        if (targetBytes <= 0 || piece.Width % 8 != 0)
            return null;
        var block = snapshot.Values.BlockOf(copyCall);
        var callIdx = block.Statements.IndexOf(copyCall);
        if (callIdx <= 0) return null;
        for (var i = callIdx - 1; i >= 0; i--)
        {
            var st = block.Statements[i];
            if (st is Call or OrderedAccess) return null;
            if (st is Define def && snapshot.Layout.Of(def.Target.Storage) is { Space.Kind: LocalKind.Frame } cell)
            {
                if (cell.Start == targetOffset && cell.Size == targetBytes)
                    return SymTable.Resolve(snapshot.Values.Of(def.Target));
                if (cell.Start < targetOffset + targetBytes && targetOffset < cell.End)
                    return null;
                continue;
            }
            if (st is not Store store) continue;
            var sops = snapshot.Values.Operands(store);
            if (sops.Count >= 2 && SymTable.Resolve(sops[0]) is LocalSym { Space.Kind: LocalKind.Frame, Offset: var off })
            {
                var bytes = store.Value.Width / 8;
                if (off == targetOffset && store.Value.Width == piece.Width)
                    return SymTable.Resolve(sops[1]);
                if (off < targetOffset + targetBytes && targetOffset < off + bytes)
                    return null;
            }
            else
            {
                return null;
            }
        }
        return null;
    }

    private static long? TryFrameOffset(Expr expr, ValueModel values) => expr switch
    {
        FrameAddress f => f.Offset,
        Binary { Op: BinOp.Add, Left: var l, Right: Const r } when TryFrameOffset(l, values) is { } lo => unchecked(lo + r.Signed),
        Binary { Op: BinOp.Sub, Left: var l, Right: Const r } when TryFrameOffset(l, values) is { } lo => unchecked(lo - r.Signed),
        Use u when SymTable.Resolve(values.Of(u.Variable)) is LocalSym { Space.Kind: LocalKind.Frame, Offset: var off } => off,
        _ => (long?)null,
    };

    private static HashSet<Variable> CollectRegionDefinitions(Block entryBlockG, int entryStmtIndexG, HashSet<Block> interior)
    {
        var defs = new HashSet<Variable>();
        for (var i = entryStmtIndexG; i < entryBlockG.Statements.Count; i++)
            foreach (var d in entryBlockG.Statements[i].Definitions()) defs.Add(d);
        foreach (var b in interior)
            foreach (var st in b.Statements)
                foreach (var d in st.Definitions()) defs.Add(d);
        return defs;
    }

    private static HashSet<Variable> FindEscapingDefinitions(
        MachineFunction graphG,
        HashSet<Block> owned,
        HashSet<Variable> regionDefs,
        List<(Block From, int Slot, Block To)> exitEdges)
    {
        var escaping = new HashSet<Variable>();
        if (regionDefs.Count == 0) return escaping;
        var exitEdgePreds = exitEdges
            .GroupBy(e => e.To)
            .ToDictionary(
                g => g.Key,
                g => g.Select(e => TryPredecessorIndex(e.From, e.Slot)).Where(pi => pi >= 0).ToHashSet());

        foreach (var blk in graphG.Blocks)
        {
            if (owned.Contains(blk)) continue;
            foreach (var st in blk.Statements)
            {
                if (st is Phi phi)
                {
                    exitEdgePreds.TryGetValue(blk, out var coveredPreds);
                    for (var k = 0; k < phi.Sources.Length; k++)
                    {
                        if (coveredPreds is not null && coveredPreds.Contains(k)) continue; // 出口 φ 折叠边由出口 φ 映射单独核对
                        if (phi.Sources[k] is { } v && regionDefs.Contains(v)) escaping.Add(v);
                    }
                }
                else
                {
                    foreach (var input in st.Inputs())
                        if (regionDefs.Contains(input)) escaping.Add(input);
                }
            }
        }
        return escaping;
    }

    private static bool TryMaterializeExprInGraph(
        ValueId valueId,
        Block targetBlockG,
        int targetStmtIndexG,
        AnalysisSnapshot snapshot,
        out Expr? expr,
        out string? reason) =>
        GraphMaterializer.TryMaterialize(valueId, targetBlockG, targetStmtIndexG, snapshot, out expr, out reason);

    private static bool VerifyExitValueSource(
        ExitValueSource source,
        RegionReplacement replacement,
        Block entryBlockG,
        int entryStmtIndexG,
        AnalysisSnapshot snapshot,
        out string? reason)
    {
        switch (source)
        {
            case ReplacementResultSource rr:
                if (replacement is not OperationRegion op || rr.ResultIndex < 0 || rr.ResultIndex >= op.ResultCount)
                {
                    reason = $"ReplacementResultSource({rr.ResultIndex}) 超出替换操作的结果数";
                    return false;
                }
                reason = null;
                return true;

            case PreRegionValueSource pre:
                return TryMaterializeExprInGraph(pre.Value, entryBlockG, entryStmtIndexG, snapshot, out _, out reason);

            case ConstantExitSource:
                reason = null;
                return true;

            default:
                reason = "未知的 ExitValueSource";
                return false;
        }
    }

    private static List<Variable> FindPhiTargetsForValue(Block exitBlockG, ValueId outgoingValue, AnalysisSnapshot snapshot)
    {
        var result = new List<Variable>();
        if (!snapshot.Index.IsValid(outgoingValue)) return result;
        var targetSym = SymTable.Resolve(snapshot.Index.Value(outgoingValue));
        foreach (var st in exitBlockG.Statements)
        {
            if (st is not Phi phi) break;
            if (Equals(SymTable.Resolve(snapshot.Values.Of(phi.Target)), targetSym))
                result.Add(phi.Target);
        }
        return result;
    }

    private static bool VerifyCollapsedPhiEdges(
        Block exitG,
        Variable phiTarget,
        ExitValueSource source,
        RegionReplacement replacement,
        List<(Block From, int Slot, Block To)> exitEdges,
        AnalysisSnapshot snapshot,
        out string? reason)
    {
        if (source is ReplacementResultSource rr)
        {
            if (replacement is not OperationRegion op || rr.ResultIndex < 0 || rr.ResultIndex >= op.ResultCount)
            {
                reason = $"出口 φ {phiTarget} 的 ReplacementResultSource({rr.ResultIndex}) 超出替换操作的结果数";
                return false;
            }
            reason = null;
            return true;
        }
        var evalBlock = snapshot.Index.TryGetGraphBlockId(exitG, out var exitId)
            ? snapshot.Index.CopyBlock(exitId)
            : exitG;
        var phi = evalBlock.Statements.OfType<Phi>().FirstOrDefault(p => Equals(p.Target, phiTarget))
            ?? exitG.Statements.OfType<Phi>().FirstOrDefault(p => Equals(p.Target, phiTarget));
        if (phi is null) { reason = $"未找到 φ {phiTarget}"; return false; }

        Sym? expectedSym = source switch
        {
            PreRegionValueSource pre when snapshot.Index.IsValid(pre.Value) => SymTable.Resolve(snapshot.Index.Value(pre.Value)),
            ConstantExitSource cst => snapshot.Values.Syms.Const(cst.Value.RawBits, cst.Value.BitWidth),
            _ => null,
        };
        if (expectedSym is null) { reason = "无法验证出口 φ 来源"; return false; }

        foreach (var edge in exitEdges.Where(e => ReferenceEquals(e.To, exitG)))
        {
            var pi = TryPredecessorIndex(edge.From, edge.Slot);
            if ((uint)pi >= (uint)phi.Sources.Length) { reason = $"出口 φ {phiTarget} 前驱下标越界"; return false; }
            var incoming = phi.Sources[pi];
            if (incoming is null) { reason = $"出口 φ {phiTarget} 存在缺失入边"; return false; }
            var actual = SymTable.Resolve(snapshot.Values.Of(incoming));
            if (!Equals(actual, expectedSym)
                && !Models.Typing.VectorLength.SameImmutableLength(snapshot.Types, actual, expectedSym))
            {
                reason = $"出口 φ {phiTarget} 沿边 {edge.From}→{exitG} 的值与声明来源不等价";
                return false;
            }
        }

        reason = null;
        return true;
    }

    private static Expr FitWidth(Expr expr, int width)
    {
        if (expr.Width == width) return expr;
        if (expr is Const c) return Expr.C(c.Value, width);
        return expr.Width > width
            ? new Ir.Convert(ConvKind.Truncate, expr, width)
            : new Ir.Convert(ConvKind.ZeroExtend, expr, width);
    }

    // =========================================================================
    // 5. 跨轮稳定的事实语义指纹（不含任何本轮临时句柄编号）
    // =========================================================================

    private static string BuildSemanticFingerprint(Fact fact, AnalysisIndex index) => fact switch
    {
        CallFact cf => $"Call|{StableCallIdentity(cf.Identity, index)}|{StableCallSignature(cf.Signature)}|dnr={cf.DoesNotReturn}",
        RegionFact rf => BuildRegionFingerprint(rf, index),
        SplitFact sf => BuildSplitFingerprint(sf, index),
        _ => fact.GetType().Name,
    };

    private static string BuildRegionFingerprint(RegionFact rf, AnalysisIndex index)
    {
        var repl = rf.Replacement switch
        {
            EliminateRegion => "Elim",
            OperationRegion op =>
                $"Op({op.Operation.Kind}:{op.Operation.Operand}|args={string.Join(",", op.Arguments.Select(a => StableValue(a, index)))}|res={op.ResultCount}|ex={StableCall(op.ExceptionSource, index)})",
            _ => rf.Replacement.GetType().Name,
        };
        var exits = rf.Exits switch
        {
            NoNormalExit => "None",
            SingleExit se => $"Single({StableBlock(se.Target, index)})",
            BranchExit be => $"Branch({StableBlock(be.TrueTarget, index)},{StableBlock(be.FalseTarget, index)})",
            RepeatedBranchExit re => $"Repeated({StableEdge(re.Arm, index)})",
            _ => rf.Exits.GetType().Name,
        };
        var interior = string.Join(",", rf.InteriorBlocks.Select(b => StableBlock(b, index)).OrderBy(s => s, StringComparer.Ordinal));
        var shared = string.Join(",", rf.SharedTerminalBlocks.Select(b => StableBlock(b, index)).OrderBy(s => s, StringComparer.Ordinal));
        var covered = string.Join(",", rf.CoveredExitEdges.Select(e => StableEdge(e, index)).OrderBy(s => s, StringComparer.Ordinal));
        var effects = string.Join(",", rf.DeclaredEffects
            .Select(d => $"{d.Kind}@{StableSite(d.Site, index)}:{d.Disposition}")
            .OrderBy(s => s, StringComparer.Ordinal));
        var exitVals = string.Join(",", rf.ExitValues
            .Select(m => $"{StableValue(m.OutgoingValue, index)}@{StableOptionalBlock(m.ExitBlock, index)}={StableExitSource(m.Source, index)}")
            .OrderBy(s => s, StringComparer.Ordinal));
        return $"Region|{repl}|{exits}|ex={StableOptionalBlock(rf.RetainedExceptionExit, index)}|int={interior}|sh={shared}|cov={covered}|eff={effects}|vals={exitVals}";
    }

    private static string BuildSplitFingerprint(SplitFact sf, AnalysisIndex index)
    {
        var groups = string.Join(";", sf.EdgeGroups
            .Select(g => string.Join(",", g.Select(e => StableEdge(e, index)).OrderBy(s => s, StringComparer.Ordinal)))
            .OrderBy(s => s, StringComparer.Ordinal));
        var through = sf.SplitThrough is { } st ? StableSite(st, index) : "none";
        return $"Split|join={StableBlock(sf.JoinBlock, index)}|groups=[{groups}]|through={through}";
    }

    private static string StableCallIdentity(CallIdentity identity, AnalysisIndex index) => identity switch
    {
        ManagedCallIdentity m =>
            $"Managed({m.Dispatch}|{m.Method}|c={m.Constraint}|slot={m.VtableSlot}|itf={m.InterfaceType}|recv={StableOptionalValue(m.DelegateReceiver, index)})",
        RuntimeOpCallIdentity r =>
            $"RuntimeOp({r.Operation.Kind}:{r.Operation.Operand}|explicit={string.Join(",", (r.ExplicitArguments ?? []).Select(a => StableValue(a, index)))})",
        ExternalCallIdentity e =>
            $"External({e.Kind}:{e.SymbolName}|op={e.Operation?.Kind}:{e.Operation?.Operand})",
        _ => identity.GetType().Name,
    };

    private static string StableCallSignature(CallSignatureSpec signature) => signature switch
    {
        ManagedSignatureSpec m => $"ManagedSig({m.Form}|{m.Method}|c={m.Constraint})",
        CPrototypeSignatureSpec c =>
            $"CSig({string.Join(",", c.Parameters)}->{c.Return?.ToString() ?? "void"}|act={string.Join(",", c.ActiveParameterIndices ?? [])})",
        _ => signature.GetType().Name,
    };

    private static string StableExitSource(ExitValueSource source, AnalysisIndex index) => source switch
    {
        ReplacementResultSource rr => $"Res({rr.ResultIndex})",
        PreRegionValueSource pre => $"Pre({StableValue(pre.Value, index)})",
        ConstantExitSource cst => $"Const({cst.Value.Kind}:0x{cst.Value.RawBits:x}:{cst.Value.BitWidth})",
        _ => source.GetType().Name,
    };

    private static string StableBlock(BlockId id, AnalysisIndex index) =>
        index.IsValid(id) ? $"B@{index.GraphBlock(id).Start:x}" : "B@invalid";

    private static string StableOptionalBlock(BlockId? id, AnalysisIndex index) =>
        id is { } b ? StableBlock(b, index) : "none";

    private static string StableEdge(EdgeId id, AnalysisIndex index)
    {
        if (!index.IsValid(id)) return "E@invalid";
        var er = index.Edge(id);
        return $"{er.FromG.Start:x}->{er.ToG.Start:x}#{er.SuccessorSlot}{(er.IsExceptional ? "!" : "")}";
    }

    private static string StableCall(CallSiteId? id, AnalysisIndex index)
    {
        if (id is not { } cid) return "none";
        return index.IsValid(cid) ? $"call@0x{index.Call(cid).GraphCall.Address:x}" : "call@invalid";
    }

    private static string StableSite(SiteRef site, AnalysisIndex index) =>
        index.TryStableKey(site, out var key, out _) ? key.ToString() : $"invalid:{site.Kind}";

    private static string StableOptionalValue(ValueId? id, AnalysisIndex index) =>
        id is { } v ? StableValue(v, index) : "none";

    private static string StableValue(ValueId id, AnalysisIndex index)
    {
        if (!index.IsValid(id)) return "val@invalid";
        return StableSym(SymTable.Resolve(index.Value(id)), depth: 0);
    }

    private static string StableSym(Sym sym, int depth)
    {
        if (depth > 4) return "...";
        return sym switch
        {
            ConstSym c => $"c:0x{c.Value:x}:{c.Width}",
            ArgSym a => $"arg:{a.Index}:{a.Width}",
            EntitySym e => $"ent:{e.Symbol.Kind}:{e.Symbol.Value}",
            LocalSym l => $"loc:{l.Space}:{l.Offset}",
            ResultSym r => $"res@0x{r.Site.Address:x}#{r.Index}",
            OutSym o => $"out@0x{o.Site.Address:x}#{o.Argument}",
            ReadSym rd => $"rd@0x{rd.Site.Address:x}({StableSym(SymTable.Resolve(rd.Address), depth + 1)}):{rd.Width}",
            PhiSym ph => $"phi@{ph.Block.Start:x}:{ph.Width}",
            SliceSym sl => $"sl({StableSym(SymTable.Resolve(sl.Base), depth + 1)},{sl.Low},{sl.Width})",
            ConcatSym cc => $"cat({string.Join(",", cc.Parts.Select(p => StableSym(SymTable.Resolve(p), depth + 1)))})",
            OpSym op => $"op({op.Op}:{string.Join(",", op.Args.Select(a => StableSym(SymTable.Resolve(a), depth + 1)))})",
            _ => $"unk:{sym.Width}",
        };
    }
}

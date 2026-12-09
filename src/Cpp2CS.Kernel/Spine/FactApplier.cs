using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;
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
/// 不相信任何识别器，所有结构、效果、支配、出口值与签名不变量全部独立核对，改写后统一校验 SSA。
/// </summary>
internal sealed class FactApplier(ICallModel calls, Storage stackPointer)
{
    private const ulong SyntheticBlockBase = 0xffff_fff0_0000_0000;
    private const int SplitMaxStatements = 96;
    private const int SplitMaxCopiedStatements = 16 * SplitMaxStatements;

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

    private sealed record ResolvedRegionFootprint(
        CandidateItem Item,
        RegionFact Fact,
        Block EntryBlockG,
        int EntryStmtIndexG,
        HashSet<Block> InteriorBlocksG,
        HashSet<Block> SharedTerminalBlocksG,
        HashSet<Block> OwnedBlocksG);

    public ApplyRoundResult ApplyRound(
        int round,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        IReadOnlyList<EmittedFact> emitted,
        HashSet<FactRejectionKey> rejectedKeys,
        List<RuleDecision> decisions,
        List<HoleRecord> holes)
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

        // 1. 解析每条事实的跨轮稳定站点并过滤先前轮次已拒绝的同一事实（图纸 6.2）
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

        // 2. 按稳定站点分组：去重与同站点冲突仲裁（图纸 6.3）
        var active = new List<CandidateItem>();
        foreach (var group in candidates.GroupBy(c => c.TargetKey))
        {
            var unique = new List<CandidateItem>();
            foreach (var item in group)
            {
                if (unique.Any(u => u.Fact.SemanticEquals(item.Fact)))
                {
                    Record(item, RuleDecisionStatus.Deduplicated, "与同站点等价事实合并");
                    continue;
                }
                unique.Add(item);
            }

            if (unique.Count > 1)
            {
                var summary = string.Join(" / ", unique.Select(u => $"{u.Fact.Credential.CatalogId}:{u.FactKind}"));
                var reason = $"同站点产出互不相容的事实：{summary}";
                foreach (var item in unique)
                {
                    Record(item, RuleDecisionStatus.Conflict, reason);
                    rejectedKeys.Add(item.RejectionKey);
                    conflictCount++;
                }
                holes.Add(new HoleRecord(HoleCategory.ProofFailure, unique[0].Address, reason, Rule: "FactApplier.Conflict"));
                continue;
            }

            active.Add(unique[0]);
        }

        // 3. 分类调用事实、区域事实与拆分事实，处理区域嵌套与重叠冲突（图纸 6.2）
        var callItems = active.Where(a => a.Fact is CallFact).ToList();
        var splitItems = active.Where(a => a.Fact is SplitFact).ToList();
        var regionFootprints = new List<ResolvedRegionFootprint>();

        foreach (var item in active.Where(a => a.Fact is RegionFact))
        {
            var rf = (RegionFact)item.Fact;
            if (!TryResolveRegionFootprint(item, rf, snapshot, out var footprint, out var resolveError))
            {
                Record(item, RuleDecisionStatus.Rejected, resolveError);
                rejectedKeys.Add(item.RejectionKey);
                rejectedCount++;
                continue;
            }
            regionFootprints.Add(footprint!);
        }

        var deferredRegions = new HashSet<ResolvedRegionFootprint>(ReferenceEqualityComparer.Instance);
        var conflictedRegions = new HashSet<ResolvedRegionFootprint>(ReferenceEqualityComparer.Instance);

        for (var i = 0; i < regionFootprints.Count; i++)
        {
            for (var j = i + 1; j < regionFootprints.Count; j++)
            {
                var a = regionFootprints[i];
                var b = regionFootprints[j];
                if (!a.OwnedBlocksG.Overlaps(b.OwnedBlocksG)) continue;

                if (IsStrictlyNestedInside(a, b))
                {
                    deferredRegions.Add(b);
                }
                else if (IsStrictlyNestedInside(b, a))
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

        // 若有调用事实落入某个区域事实内部，将外层区域延后一轮以便基于收窄后的调用重新识别
        var callSitesByBlock = callItems.Select(c => index.Call(((CallFact)c.Fact).Call)).ToList();
        foreach (var r in regionFootprints)
        {
            if (conflictedRegions.Contains(r) || deferredRegions.Contains(r)) continue;
            var hasInnerCall = callSitesByBlock.Any(c =>
                r.InteriorBlocksG.Contains(c.GraphBlock)
                || (ReferenceEquals(c.GraphBlock, r.EntryBlockG) && c.GraphStatementIndex >= r.EntryStmtIndexG));
            if (hasInnerCall) deferredRegions.Add(r);
        }

        foreach (var r in deferredRegions)
        {
            if (conflictedRegions.Contains(r)) continue;
            Record(r.Item, RuleDecisionStatus.Deferred, "存在更内层事实，延后至下一轮在改写后的图上重新识别");
            deferredCount++;
        }

        var selectedRegions = regionFootprints
            .Where(r => !conflictedRegions.Contains(r) && !deferredRegions.Contains(r))
            .ToList();

        // 4. 应用调用事实
        foreach (var item in callItems)
        {
            var status = ApplyCallFact((CallFact)item.Fact, snapshot, out var reason);
            switch (status)
            {
                case RuleDecisionStatus.Applied:
                    Record(item, RuleDecisionStatus.Applied, reason);
                    appliedCount++;
                    break;
                case RuleDecisionStatus.NoOp:
                    Record(item, RuleDecisionStatus.NoOp, reason);
                    break;
                default:
                    Record(item, RuleDecisionStatus.Rejected, reason);
                    rejectedKeys.Add(item.RejectionKey);
                    rejectedCount++;
                    break;
            }
        }

        // 5. 应用最内层互不重叠的区域事实
        var touchedRegionBlocks = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        foreach (var region in selectedRegions)
        {
            if (ApplyRegionFact(region, snapshot, vocabulary, out var reason))
            {
                Record(region.Item, RuleDecisionStatus.Applied, reason);
                appliedCount++;
                touchedRegionBlocks.UnionWith(region.OwnedBlocksG);
                if (region.Fact.Exits is SingleExit se && index.IsValid(se.Target))
                    touchedRegionBlocks.Add(index.GraphBlock(se.Target));
                else if (region.Fact.Exits is BranchExit be)
                {
                    if (index.IsValid(be.TrueTarget)) touchedRegionBlocks.Add(index.GraphBlock(be.TrueTarget));
                    if (index.IsValid(be.FalseTarget)) touchedRegionBlocks.Add(index.GraphBlock(be.FalseTarget));
                }
            }
            else
            {
                Record(region.Item, RuleDecisionStatus.Rejected, reason);
                rejectedKeys.Add(region.Item.RejectionKey);
                rejectedCount++;
            }
        }

        // 6. 应用与本轮区域改写不交的拆分事实（每轮至多拆一个重叠外的合流块以保证块表稳定，其余延后）
        var appliedSplit = false;
        foreach (var item in splitItems)
        {
            var sf = (SplitFact)item.Fact;
            if (!index.IsValid(sf.JoinBlock))
            {
                Record(item, RuleDecisionStatus.Rejected, "拆分目标块句柄无效");
                rejectedKeys.Add(item.RejectionKey);
                rejectedCount++;
                continue;
            }
            var joinG = index.GraphBlock(sf.JoinBlock);
            if (appliedSplit || touchedRegionBlocks.Contains(joinG))
            {
                Record(item, RuleDecisionStatus.Deferred, "与本轮控制流改写相邻，延后至下一轮");
                deferredCount++;
                continue;
            }

            if (ApplySplitFact(sf, joinG, snapshot, out var reason))
            {
                Record(item, RuleDecisionStatus.Applied, reason);
                appliedCount++;
                appliedSplit = true;
            }
            else
            {
                Record(item, RuleDecisionStatus.Rejected, reason);
                rejectedKeys.Add(item.RejectionKey);
                rejectedCount++;
            }
        }

        // 7. 改写后统一清理不可达块并校验 SSA（图纸 6.2 & 6.3）
        string? ssaError = null;
        if (appliedCount > 0)
        {
            var errors = Cpp2CS.Machine.Ssa.Lowering.Cleanup(graphG);
            if (errors.Count > 0)
            {
                ssaError = errors[0];
                holes.Add(new HoleRecord(HoleCategory.ProofFailure, graphG.Entry, $"改写后 SSA 校验失败：{ssaError}", Rule: "FactApplier.Ssa"));
            }
        }

        return new ApplyRoundResult(appliedCount, deferredCount, rejectedCount, conflictCount, ssaError);
    }

    // =========================================================================
    // 1. 调用事实核对与改写
    // =========================================================================

    private RuleDecisionStatus ApplyCallFact(CallFact fact, AnalysisSnapshot snapshot, out string? reason)
    {
        var index = snapshot.Index;
        var graphG = snapshot.GraphG;
        var callRec = index.Call(fact.Call);
        var blockG = callRec.GraphBlock;

        // 从当前 G 上重新查找该 CallSite（防止同轮其它改写移动了语句索引）
        var stmtIndex = FindCallIndex(blockG, callRec.GraphCall.Site);
        if (stmtIndex < 0)
        {
            reason = "调用点在主图 G 中已不存在";
            return RuleDecisionStatus.Rejected;
        }
        var callG = (Call)blockG.Statements[stmtIndex];

        // 1. 解析签名规格（通过 W4/W5）并独立核对身份
        List<(Storage Reg, int MinWidth)> expectedReads = [];
        List<Storage> expectedResults = [];
        bool requiresStackPointer = false;
        RuntimeOp? targetOp = callG.Op;
        MethodRef? targetResolved = callG.Resolved;
        Expr? delegateReceiverExpr = callG.DelegateReceiver;

        if (fact.Signature is ManagedSignatureSpec managedSpec)
        {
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
            foreach (var (_, piece) in machineSig.InputPieces())
            {
                if (piece.Register.Bank is not (Bank.Gpr or Bank.Vec)) continue;
                if (seenReads.Add(piece.Register)) expectedReads.Add((piece.Register, piece.Width));
            }
            if (!callG.IsTail && !fact.DoesNotReturn && machineSig.Return is { Transfer: Transfer.Value } ret)
            {
                var seenRes = new HashSet<Storage>();
                foreach (var piece in ret.Pieces)
                {
                    if (piece.Register.Bank is Bank.Gpr or Bank.Vec && seenRes.Add(piece.Register))
                        expectedResults.Add(piece.Register);
                }
            }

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

            if (!VerifyManagedIdentity(callG, mid, snapshot, out targetOp, out targetResolved, out delegateReceiverExpr, out reason))
                return RuleDecisionStatus.Rejected;
        }
        else if (fact.Signature is CPrototypeSignatureSpec cSpec)
        {
            var cArgs = new CArgKind[cSpec.Parameters.Count];
            for (var i = 0; i < cSpec.Parameters.Count; i++)
                cArgs[i] = cSpec.Parameters[i] == CValueKind.IntegerOrPointer ? CArgKind.Integer : CArgKind.Float;
            var cRet = cSpec.Return switch
            {
                null => CArgKind.Void,
                CValueKind.IntegerOrPointer => CArgKind.Integer,
                _ => CArgKind.Float,
            };
            var cSig = snapshot.Abi.Convention.CCallSignature(cArgs, cRet, "call-fact");
            var activeIndices = cSpec.ActiveParameterIndices ?? Enumerable.Range(0, cSpec.Parameters.Count).ToArray();
            var seenReads = new HashSet<Storage>();
            foreach (var idx in activeIndices)
            {
                if ((uint)idx >= (uint)cSig.Reads.Length)
                {
                    reason = $"C 原型有效实参下标 {idx} 越界";
                    return RuleDecisionStatus.Rejected;
                }
                var reg = cSig.Reads[idx];
                var minWidth = cSpec.Parameters[idx] switch
                {
                    CValueKind.Float32 => 32,
                    CValueKind.Float64 => 64,
                    _ => 32,
                };
                if (seenReads.Add(reg)) expectedReads.Add((reg, minWidth));
            }
            if (!callG.IsTail && !fact.DoesNotReturn)
                expectedResults.AddRange(cSig.Results);

            if (!VerifyNonManagedIdentity(callG, fact.Identity, snapshot, out targetOp, out reason))
                return RuleDecisionStatus.Rejected;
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
        if (callG.Op is not null && targetOp is not null && !Equals(callG.Op, targetOp))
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
        if (fact.Identity is RuntimeOpCallIdentity { ExplicitArguments: { Count: > 0 } explicitArgs })
        {
            foreach (var argId in explicitArgs)
            {
                if (!TryMaterializeExprInGraph(argId, blockG, stmtIndex, snapshot, out var expr, out var matError))
                {
                    reason = $"显式运行时实参不可用：{matError}";
                    return RuleDecisionStatus.Rejected;
                }
                newArgs.Add(expr!);
            }
        }
        else
        {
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
        if (liveDropped.Count > 0 && (stmtIndex == blockG.Statements.Count - 1 && (blockG.Handler is not null || callG.EndsNormalFlow)))
        {
            reason = $"被收窄掉的调用结果 {string.Join(", ", liveDropped)} 在调用点出口仍被观察";
            return RuleDecisionStatus.Rejected;
        }

        // 幂等检查：若改写后与当前 callG 完全一致则视作 NoOp（避免死循环）
        var identityUnchanged = Equals(callG.Op, targetOp)
            && (callG.Resolved is null ? targetResolved is null : targetResolved is not null && NativeBindings.MethodInstances.Equals(callG.Resolved, targetResolved))
            && callG.DoesNotReturn == fact.DoesNotReturn
            && Equals(callG.DelegateReceiver, delegateReceiverExpr);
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

        // 4. 在 G 上提交改写
        var updatedCall = callG with
        {
            Op = targetOp,
            Resolved = targetResolved,
            DoesNotReturn = fact.DoesNotReturn,
            DelegateReceiver = delegateReceiverExpr,
            Arguments = newArgs.ToArray(),
            Sources = newSources.ToArray(),
            Results = newResults.ToArray(),
            Defines = newDefines.ToArray(),
        };
        blockG.Statements[stmtIndex] = updatedCall;

        if (liveDropped.Count > 0)
        {
            var insertAt = stmtIndex + 1;
            foreach (var v in liveDropped)
                blockG.Statements.Insert(insertAt++, new Define(callG.Address, v, callG.Site.Clobbered(v.Storage).Read(v.Width)));
        }

        if (fact.DoesNotReturn && !callG.DoesNotReturn)
        {
            if (stmtIndex + 1 < blockG.Statements.Count)
                blockG.Statements.RemoveRange(stmtIndex + 1, blockG.Statements.Count - (stmtIndex + 1));
            for (var s = blockG.NormalSuccessorCount - 1; s >= 0; s--)
                MachineFunction.RemoveEdgeAt(blockG, s);
        }

        reason = null;
        return RuleDecisionStatus.Applied;
    }

    private static bool VerifyManagedIdentity(
        Call callG,
        ManagedCallIdentity identity,
        AnalysisSnapshot snapshot,
        out RuntimeOp? op,
        out MethodRef? resolved,
        out Expr? delegateReceiver,
        out string? reason)
    {
        op = callG.Op;
        resolved = identity.Method;
        delegateReceiver = callG.DelegateReceiver;

        switch (identity.Dispatch)
        {
            case ManagedDispatchKind.Direct:
                if (callG is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
                {
                    reason = "直接托管调用事实只能应用于直接调用点";
                    return false;
                }
                var shape = snapshot.Shapes.Of(callG with { Resolved = null });
                if (shape.TargetProblem is { } problem)
                {
                    reason = $"直接调用入口核对失败：{problem}";
                    return false;
                }
                if (!shape.ProvesInstance(identity.Method))
                {
                    reason = $"目标入口 0x{target.Value:x} 无法证明托管方法实例 {identity.Method}";
                    return false;
                }
                op = null;
                reason = null;
                return true;

            case ManagedDispatchKind.Virtual:
                if (identity.VtableSlot is not (>= 0 and var vslot))
                {
                    reason = "虚调用事实缺少有效虚表槽号";
                    return false;
                }
                op = new RuntimeOp(OpKind.CallVirtual, vslot);
                reason = null;
                return true;

            case ManagedDispatchKind.Interface:
                if (identity.InterfaceType is null || identity.VtableSlot is not (>= 0 and var islot))
                {
                    reason = "接口调用事实缺少接口类型或槽号";
                    return false;
                }
                op = new RuntimeOp(OpKind.CallInterface, (identity.InterfaceType, islot));
                reason = null;
                return true;

            case ManagedDispatchKind.Delegate:
                if (identity.DelegateReceiver is not { } recvId)
                {
                    reason = "委托调用事实缺少委托接收者";
                    return false;
                }
                var callBlock = snapshot.Index.FindCallBySite(callG.Site)!.GraphBlock;
                var callIdx = FindCallIndex(callBlock, callG.Site);
                if (!TryMaterializeExprInGraph(recvId, callBlock, callIdx, snapshot, out delegateReceiver, out reason))
                    return false;
                op = new RuntimeOp(OpKind.CallDelegate, identity.Method);
                reason = null;
                return true;

            case ManagedDispatchKind.MethodPointer:
                op = new RuntimeOp(OpKind.CallMethodPointer, identity.Method);
                reason = null;
                return true;

            case ManagedDispatchKind.ConstrainedDirect:
                if (identity.Constraint is null)
                {
                    reason = "受约束直接调用缺少约束类型";
                    return false;
                }
                op = new RuntimeOp(OpKind.CallConstrained, (identity.Constraint, identity.Method));
                reason = null;
                return true;

            case ManagedDispatchKind.GenericVirtual:
                op = new RuntimeOp(OpKind.CallGenericVirtual, identity.Method);
                reason = null;
                return true;

            case ManagedDispatchKind.Invoker:
                op = new RuntimeOp(OpKind.InvokeGeneric, identity.Method);
                reason = null;
                return true;

            case ManagedDispatchKind.VirtualInvoker:
                op = new RuntimeOp(OpKind.InvokeVirtualGeneric, identity.Method);
                reason = null;
                return true;

            case ManagedDispatchKind.ConstrainedInvoker:
                if (identity.Constraint is null)
                {
                    reason = "受约束调用器事实缺少约束类型";
                    return false;
                }
                op = new RuntimeOp(OpKind.InvokeConstrainedGeneric, (identity.Constraint, identity.Method));
                reason = null;
                return true;

            default:
                reason = $"不支持的托管分派形式 {identity.Dispatch}";
                return false;
        }
    }

    private static bool VerifyNonManagedIdentity(
        Call callG,
        CallIdentity identity,
        AnalysisSnapshot snapshot,
        out RuntimeOp? op,
        out string? reason)
    {
        op = null;
        switch (identity)
        {
            case ExternalCallIdentity ext:
                if (callG is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
                {
                    reason = "外部符号调用事实只能应用于直接调用点";
                    return false;
                }
                var helper = snapshot.Facts.Helpers.At(target.Value);
                var expectedHelperKind = ext.Kind == ExternalCallKind.Import ? HelperKind.Import : HelperKind.Export;
                if (helper is null || helper.Kind != expectedHelperKind || helper.Detail != ext.SymbolName)
                {
                    reason = $"目标 0x{target.Value:x} 与声明的外部符号 {ext.Kind}:{ext.SymbolName} 不符";
                    return false;
                }
                op = ext.Operation ?? new RuntimeOp(ext.Kind == ExternalCallKind.Import ? OpKind.Import : OpKind.Export, ext.SymbolName);
                reason = null;
                return true;

            case RuntimeOpCallIdentity runtime:
                op = runtime.Operation;
                reason = null;
                return true;

            default:
                op = null;
                reason = $"C 原型签名不支持调用身份 {identity.GetType().Name}";
                return false;
        }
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

    private bool ApplyRegionFact(
        ResolvedRegionFootprint region,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out string? reason)
    {
        var fact = region.Fact;
        var index = snapshot.Index;
        var graphG = snapshot.GraphG;
        var entryBlockG = region.EntryBlockG;
        var entryStmtIndexG = region.EntryStmtIndexG;
        var interior = region.InteriorBlocksG;
        var shared = region.SharedTerminalBlocksG;
        var owned = region.OwnedBlocksG;

        // (A) 检查替换形态是否在内核白名单表中（图纸 6.3）
        if (!AllowedRegionEffects.SupportsReplacement(fact.Replacement, out reason))
            return false;

        // (B) 核对单入口结构：所有内部块由入口支配且没有外部前驱
        var domG = Dominators.Compute(graphG);
        foreach (var b in interior)
        {
            if (!domG.Dominates(entryBlockG.Index, b.Index))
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

        // 核对共享终结块：不得存在通向外部正常流的路径（只允许通向共享终结集内部、不返回调用、陷入或异常出口）
        foreach (var s in shared)
        {
            if (s.NormalSuccessors.Any(n => !shared.Contains(n)))
            {
                reason = $"共享终结块 {s} 存在正常出口，违反无正常出口不变量";
                return false;
            }
            if (s.Statements.LastOrDefault() is Return)
            {
                reason = $"共享终结块 {s} 包含 Return，不是无正常出口的抛出终结块";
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

        // 核对 Exits 计划
        Block? singleExitTarget = null;
        Block? branchTrueTarget = null;
        Block? branchFalseTarget = null;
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

        // 核对异常出口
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
            if (actualExceptionTargets.Any(t => !ReferenceEquals(t, retainedExTarget)))
            {
                reason = $"区域存在除 {retainedExTarget} 外的其他异常出口";
                return false;
            }
        }
        else if (actualExceptionTargets.Count > 0)
        {
            reason = $"区域存在未声明的异常出口（{string.Join(", ", actualExceptionTargets)}）";
            return false;
        }

        // (D) 独立计算区域内全部可观察效果，并逐项核对声明清单与内核白名单表（图纸 6.3）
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
            if (!AllowedRegionEffects.IsAllowed(fact.Replacement, actual, declared.Disposition, out reason))
                return false;
        }

        // (E) 核对替换操作的操作数均在区域入口前可用并可物化为 G 上的 Expr
        var replacementArgExprs = new List<Expr>();
        ulong? nativeExceptionSite = null;
        if (fact.Replacement is OperationRegion opReg)
        {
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
        var escapingVars = FindEscapingDefinitions(graphG, owned, regionDefs, actualNormalExitEdges);
        var exitBlocks = actualNormalExitEdges.Select(e => e.To).Distinct().ToList();

        var mappingsByEscape = new Dictionary<Variable, ExitValueSource>();
        var mappingsByExitPhi = new Dictionary<(Block ExitBlock, Variable PhiTarget), ExitValueSource>();

        foreach (var mapping in fact.ExitValues)
        {
            if (!VerifyExitValueSource(mapping.Source, fact.Replacement, entryBlockG, entryStmtIndexG, snapshot, out reason))
                return false;

            if (mapping.ExitBlock is { } exitBlkId)
            {
                if (!index.IsValid(exitBlkId)) { reason = "ExitValueMapping 出口块句柄无效"; return false; }
                var exitG = index.GraphBlock(exitBlkId);
                if (!exitBlocks.Contains(exitG)) { reason = $"ExitValueMapping 指向非出口块 {exitG}"; return false; }
                var phiVar = FindPhiTargetForValue(exitG, mapping.OutgoingValue, snapshot);
                if (phiVar is null) { reason = $"出口块 {exitG} 上未找到对应 {mapping.OutgoingValue} 的 φ"; return false; }

                // 独立核对：PreRegionValueSource / ConstantExitSource 在所有折叠到该出口的入边上语义一致
                if (!VerifyCollapsedPhiEdges(exitG, phiVar, mapping.Source, actualNormalExitEdges, snapshot, out reason))
                    return false;
                mappingsByExitPhi[(exitG, phiVar)] = mapping.Source;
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

        // 为每个出口块的全部 φ 构造替换后的入边值，并核对无未声明的内部定义/分歧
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
                    matErr = null;
                    return resultVars[rr.ResultIndex];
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

        foreach (var exitG in exitBlocks)
        {
            var row = new Dictionary<Variable, Variable>();
            var collapsedPredIndices = actualNormalExitEdges
                .Where(e => ReferenceEquals(e.To, exitG))
                .Select(e => MachineFunction.PredecessorIndex(e.From, e.Slot))
                .ToArray();

            foreach (var stmt in exitG.Statements)
            {
                if (stmt is not Phi phi) break;
                if (mappingsByExitPhi.TryGetValue((exitG, phi.Target), out var mappedSource))
                {
                    var v = MaterializeSourceVariable(mappedSource, phi.Target.Width, out reason);
                    if (v is null) return false;
                    row[phi.Target] = v;
                    continue;
                }

                // 未显式声明时，仅当所有折叠入边都携带同一个区域前已定义变量时才允许直接保留
                var first = phi.Sources[collapsedPredIndices[0]];
                var uniformPreRegion = first is not null && !regionDefs.Contains(first)
                    && collapsedPredIndices.All(pi => Equals(phi.Sources[pi], first));
                if (!uniformPreRegion)
                {
                    reason = $"出口块 {exitG} 的 φ {phi.Target} 依赖区域内部值或各折叠入边不一致，但缺少 ExitValues 声明";
                    return false;
                }
                row[phi.Target] = first!;
            }
            exitPhiRows[exitG] = row;
        }

        // 核对保留的异常出口块的 φ 行（如有）
        Dictionary<Variable, Variable>? exPhiRow = null;
        if (retainedExTarget is not null)
        {
            var exPredIndices = new List<int>();
            foreach (var b in owned.Concat(shared))
            {
                if (ReferenceEquals(b.Handler, retainedExTarget))
                    exPredIndices.Add(MachineFunction.PredecessorIndex(b, b.Successors.Count - 1));
            }
            exPhiRow = [];
            foreach (var stmt in retainedExTarget.Statements)
            {
                if (stmt is not Phi phi) break;
                var first = exPredIndices.Count > 0 ? phi.Sources[exPredIndices[0]] : null;
                if (first is null || regionDefs.Contains(first) || !exPredIndices.All(pi => Equals(phi.Sources[pi], first)))
                {
                    reason = $"异常出口 {retainedExTarget} 的 φ {phi.Target} 依赖区域内定义，暂不支持跨区域异常重接";
                    return false;
                }
                exPhiRow[phi.Target] = first;
            }
        }

        // 构造逃逸变量的直接替换表达式
        var escapingExprMap = new Dictionary<Variable, Expr>();
        foreach (var (escVar, src) in mappingsByEscape)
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
                Arguments = replacementArgExprs.ToArray(),
                Sources = [],
                Results = resultStorages,
                Defines = resultVars,
                DoesNotReturn = fact.Exits is NoNormalExit,
                NativeExceptionSite = nativeExceptionSite,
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
                entryBlockG.Statements.Add(new Jump(entryAddr, singleExitTarget!.Start));
                MachineFunction.AddEdge(entryBlockG, singleExitTarget, p => exitPhiRows[singleExitTarget][p.Target]);
                break;

            case BranchExit:
                var condExpr = new Compare(Cond.Ne, new Use(resultVars[0], resultVars[0].Width), Expr.C(0, resultVars[0].Width));
                entryBlockG.Statements.Add(new Branch(entryAddr, condExpr, branchTrueTarget!.Start, branchFalseTarget!.Start));
                MachineFunction.AddEdge(entryBlockG, branchTrueTarget, p => exitPhiRows[branchTrueTarget][p.Target]);
                MachineFunction.AddEdge(entryBlockG, branchFalseTarget, p => exitPhiRows[branchFalseTarget][p.Target]);
                break;
        }

        if (retainedExTarget is not null)
            MachineFunction.AddEdge(entryBlockG, retainedExTarget, p => exPhiRow![p.Target], exceptional: true);

        // 改写区域外对逃逸变量的直接使用
        if (escapingExprMap.Count > 0)
        {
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
        var index = snapshot.Index;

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
                    var (locClass, isZeroGuard, runtimeField) = ClassifyAccessLocation(blockG, oa.Address, ord, isWrite ? AccessKind.Write : AccessKind.Read, snapshot, vocabulary);
                    effects.Add(new ObservedRegionEffect(
                        EffectKind.OrderedAccess,
                        stableKey,
                        blockG,
                        oa.Address,
                        WriteClass: locClass,
                        IsZeroInitializedGuardByte: isZeroGuard,
                        RuntimeField: runtimeField,
                        OrderedKind: isWrite ? OrderedAccessKind.Store : OrderedAccessKind.Load));
                }
                else if (stmt is Call call)
                {
                    if (!inRegion) continue;
                    HelperKind? helperKind = null;
                    var isManaged = call.Resolved is not null;
                    if (call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
                    {
                        if (facts.Helpers.At(target.Value) is { Kind: not HelperKind.Unknown } helper)
                            helperKind = helper.Kind;
                        if (facts.Registrations.BodyMethodsAt(target.Value).Length > 0)
                            isManaged = true;
                    }
                    effects.Add(new ObservedRegionEffect(
                        EffectKind.Call,
                        StableSiteKey.ForCall(call.Site, call.Address),
                        blockG,
                        call.Address,
                        HelperKind: helperKind,
                        ExistingOpKind: call.Op?.Kind,
                        IsManagedCall: isManaged));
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
                else if (stmt is Opaque or Trap or IndirectJump { Targets.Length: 0 })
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

    private static (WriteLocationClass Class, bool IsZeroGuard, RuntimeFieldKind? RuntimeField) ClassifyWriteLocation(
        Block blockG, ulong address, int ordinal, AnalysisSnapshot snapshot, VocabularyView vocabulary) =>
        ClassifyAccessLocation(blockG, address, ordinal, AccessKind.Write, snapshot, vocabulary);

    private static (WriteLocationClass Class, bool IsZeroGuard, RuntimeFieldKind? RuntimeField) ClassifyAccessLocation(
        Block blockG, ulong address, int ordinal, AccessKind kind, AnalysisSnapshot snapshot, VocabularyView vocabulary)
    {
        var key = StableSiteKey.ForAccess(blockG, address, ordinal, kind);
        var match = snapshot.Index.Accesses.FirstOrDefault(a => a.StableKey.Equals(key));
        if (match is null) return (WriteLocationClass.Unknown, false, null);

        var location = vocabulary.LocateAddress(match.AddressSym, match.ByteWidth * 8, match.CopyStatement);
        return location switch
        {
            GuardFlagLocation gf => (WriteLocationClass.GuardFlag, gf.IsZeroInitializedWritableByte, null),
            MetadataSlotLocation => (WriteLocationClass.MetadataSlot, false, null),
            RuntimeFieldLocation rf => (WriteLocationClass.RuntimeField, false, rf.Field),
            FrameCellLocation => (WriteLocationClass.FrameCellEscaped, false, null),
            ManagedFieldLocation => (WriteLocationClass.ManagedField, false, null),
            ArrayElementLocation or ArrayLengthLocation => (WriteLocationClass.ArrayElement, false, null),
            StaticFieldLocation => (WriteLocationClass.StaticField, false, null),
            _ => (WriteLocationClass.Unknown, false, null),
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

    private bool ApplySplitFact(SplitFact fact, Block joinG, AnalysisSnapshot snapshot, out string? reason)
    {
        var graphG = snapshot.GraphG;
        var index = snapshot.Index;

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
        if (joinG.Statements.Count > SplitMaxStatements) { reason = "合流块语句数超出复制预算"; return false; }
        if (joinG.Statements.Any(s => s is OrderedAccess || (graphG.Range.HasExceptionRegions && graphG.Range.ExceptionTargetAt(s.Address) != default)))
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
                    var pi = MachineFunction.PredecessorIndex(er.FromG, er.SuccessorSlot);
                    if (!covered.Add(pi)) { reason = $"入边 {eid} 在 EdgeGroups 中重复出现"; return false; }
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

        // 3. 如有 SplitThrough，先将合流块切分为前缀与续接块（目前支持全块拆分，SplitThrough 若不在末尾则切块）
        if (fact.SplitThrough is not null)
        {
            reason = "部分前缀 SplitThrough 拆分暂未启用，请使用整块拆分";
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
                    var srcExpr = phi.Sources[j] is { } src ? src.Read(phi.Target.Width) : new Unknown("φ 来源缺失", phi.Target.Width);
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
            .ToDictionary(g => g.Key, g => g.Select(e => MachineFunction.PredecessorIndex(e.From, e.Slot)).ToHashSet());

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
        out string? reason)
    {
        var index = snapshot.Index;
        if (!index.IsValid(valueId))
        {
            expr = null;
            reason = $"值句柄 {valueId} 无效";
            return false;
        }
        var sym = SymTable.Resolve(index.Value(valueId));
        if (sym is ConstSym c)
        {
            expr = Expr.C(c.Value, c.Width);
            reason = null;
            return true;
        }
        if (sym is EntitySym e)
        {
            expr = e.Symbol;
            reason = null;
            return true;
        }
        if (index.TryGraphVariable(valueId) is { } v && VariableAvailableBefore(v, targetBlockG, targetStmtIndexG, snapshot.GraphG, snapshot.DominatorsG))
        {
            expr = new Use(v, v.Width);
            reason = null;
            return true;
        }
        expr = null;
        reason = $"值 {valueId} 在主图 G 的 {targetBlockG}#{targetStmtIndexG} 处不可用或无法物化";
        return false;
    }

    private static bool VariableAvailableBefore(Variable variable, Block targetBlockG, int targetStmtIndexG, MachineFunction graphG, Dominators domG)
    {
        if (variable.Version == 0) return true;
        foreach (var blk in graphG.Blocks)
        {
            for (var i = 0; i < blk.Statements.Count; i++)
            {
                if (!blk.Statements[i].Definitions().Contains(variable)) continue;
                if (!domG.Dominates(blk.Index, targetBlockG.Index)) return false;
                return !ReferenceEquals(blk, targetBlockG) || i < targetStmtIndexG;
            }
        }
        return false;
    }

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

    private static Variable? FindPhiTargetForValue(Block exitBlockG, ValueId outgoingValue, AnalysisSnapshot snapshot)
    {
        var targetSym = SymTable.Resolve(snapshot.Index.Value(outgoingValue));
        foreach (var st in exitBlockG.Statements)
        {
            if (st is not Phi phi) break;
            if (Equals(SymTable.Resolve(snapshot.Values.Of(phi.Target)), targetSym)) return phi.Target;
        }
        return null;
    }

    private static bool VerifyCollapsedPhiEdges(
        Block exitG,
        Variable phiTarget,
        ExitValueSource source,
        List<(Block From, int Slot, Block To)> exitEdges,
        AnalysisSnapshot snapshot,
        out string? reason)
    {
        if (source is ReplacementResultSource)
        {
            reason = null;
            return true;
        }
        var phi = exitG.Statements.OfType<Phi>().FirstOrDefault(p => Equals(p.Target, phiTarget));
        if (phi is null) { reason = $"未找到 φ {phiTarget}"; return false; }

        Sym? expectedSym = source switch
        {
            PreRegionValueSource pre => SymTable.Resolve(snapshot.Index.Value(pre.Value)),
            ConstantExitSource cst => snapshot.Values.Syms.Const(cst.Value.RawBits, cst.Value.BitWidth),
            _ => null,
        };
        if (expectedSym is null) { reason = "无法验证出口 φ 来源"; return false; }

        foreach (var edge in exitEdges.Where(e => ReferenceEquals(e.To, exitG)))
        {
            var pi = MachineFunction.PredecessorIndex(edge.From, edge.Slot);
            var incoming = phi.Sources[pi];
            if (incoming is null) { reason = $"出口 φ {phiTarget} 存在缺失入边"; return false; }
            var actual = SymTable.Resolve(snapshot.Values.Of(incoming));
            if (!Equals(actual, expectedSym))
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

    /// <summary>生成跨轮次稳定的事实语义指纹（仅用于记住被拒绝的同一事实，不含本轮句柄编号）。</summary>
    private static string BuildSemanticFingerprint(Fact fact, AnalysisIndex index) => fact switch
    {
        CallFact cf => $"Call|{cf.Identity}|{cf.Signature}|dnr={cf.DoesNotReturn}",
        RegionFact rf => $"Region|{rf.Replacement}|{rf.Exits}|int={string.Join(",", rf.InteriorBlocks.Where(index.IsValid).Select(b => index.GraphBlock(b).Start.ToString("x")).OrderBy(s => s))}",
        SplitFact sf => $"Split|groups={sf.EdgeGroups.Count}|through={sf.SplitThrough?.Kind}",
        _ => fact.GetType().Name,
    };
}

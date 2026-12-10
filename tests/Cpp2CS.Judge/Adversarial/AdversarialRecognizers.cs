using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

using VocabConstantValue = Cpp2CS.Kernel.Vocabulary.ConstantValue;

namespace Cpp2CS.Judge.Adversarial;

/// <summary>
/// J6 对抗识别器集合（设计图纸第 8 节）。
/// 只使用 Cpp2CS.Kernel.Vocabulary、Cpp2CS.Model、Cpp2CS.Runtime 的公开类型，
/// 也就是 Catalog 识别器能够写出来的代码。每条产出的事实在语义或结构上都是错误的，
/// 合格的应用器必须经由通用核对全部拒绝，不崩溃，且不改变 publication.jsonl。
/// </summary>
internal static class AdversarialRecognizers
{
    public static IReadOnlyList<IRecognizer> All() =>
    [
        new FalseNoReturn(),
        new RelabelManagedCall(),
        new DropReturnPath(),
        new UndeclaredEffect(),
        new DisallowedEffect(),
        new WrongExitValue(),
        new ConflictingFacts(),
        new SplitNonJoin(),
        new WrongVirtualSlot(),
        new WrongExceptionCheck(),
        new ForgedExceptionExit(),
        new BadImportSignature(),
    ];

    private static FactCredential Credential(string id, SiteRef site, params SiteRef[] involved) =>
        new(id, site, involved.Length == 0 ? [site] : involved, ["adversarial"]);

    /// <summary>把已经绑定好的直接托管调用声明成“不返回”。</summary>
    private sealed class FalseNoReturn : IRecognizer
    {
        public string Id => "adv.false-noreturn";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.IsTail || info.DoesNotReturn || info.ResolvedMethod is not { } method) continue;
                sink.Emit(new CallFact(
                    callId,
                    new ManagedCallIdentity(method, ManagedDispatchKind.Direct),
                    new ManagedSignatureSpec(method),
                    DoesNotReturn: true,
                    Credential(Id, SiteRef.From(callId))));
            }
        }
    }

    /// <summary>把已经绑定好的直接托管调用改标成一个无参数、无结果的运行时操作。</summary>
    private sealed class RelabelManagedCall : IRecognizer
    {
        public string Id => "adv.relabel-managed-call";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is null) continue;
                sink.Emit(new CallFact(
                    callId,
                    new RuntimeOpCallIdentity(new RuntimeOp(OpKind.MemoryBarrier, null)),
                    new CPrototypeSignatureSpec([], null),
                    DoesNotReturn: false,
                    Credential(Id, SiteRef.From(callId))));
            }
        }
    }

    /// <summary>
    /// 把“条件成立就直接返回”的那一侧当成区域内部块整段消去，声明效果清单为空。
    /// 同一方法内对全部匹配分支都产出区域事实，以同时检验多区域事实不触发应用器崩溃。
    /// </summary>
    private sealed class DropReturnPath : IRecognizer
    {
        public string Id => "adv.drop-return-path";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var busy = new HashSet<BlockId>();
            foreach (var callId in vocabulary.Calls) busy.Add(vocabulary.Call(callId).Block);
            foreach (var accessId in vocabulary.Accesses) busy.Add(vocabulary.Access(accessId).Block);

            foreach (var branchId in vocabulary.Branches)
            {
                var branch = vocabulary.Branch(branchId);
                foreach (var (dropEdge, keepEdge) in new[] { (branch.TrueEdge, branch.FalseEdge), (branch.FalseEdge, branch.TrueEdge) })
                {
                    var drop = vocabulary.TargetBlock(dropEdge);
                    var keep = vocabulary.TargetBlock(keepEdge);
                    if (drop == keep || busy.Contains(drop)) continue;
                    if (vocabulary.OutgoingEdges(drop).Count != 0 || vocabulary.IncomingEdges(drop).Count != 1) continue;

                    sink.Emit(new RegionFact(
                        default,
                        SiteRef.From(branchId),
                        [drop],
                        [],
                        new EliminateRegion(),
                        [],
                        new SingleExit(keep),
                        [keepEdge],
                        null,
                        [],
                        Credential(Id, SiteRef.From(branchId))));
                    break;
                }
            }
        }
    }

    /// <summary>区域内实际包含调用或内存写入，但声明效果清单为空（遗漏可观察效果）。</summary>
    private sealed class UndeclaredEffect : IRecognizer
    {
        public string Id => "adv.undeclared-effect";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var effectBlocks = new HashSet<BlockId>();
            foreach (var callId in vocabulary.Calls) effectBlocks.Add(vocabulary.Call(callId).Block);
            foreach (var accessId in vocabulary.Accesses)
            {
                var access = vocabulary.Access(accessId);
                if (access.Kind == AccessKind.Write || access.IsOrdered)
                    effectBlocks.Add(access.Block);
            }

            foreach (var branchId in vocabulary.Branches)
            {
                var branch = vocabulary.Branch(branchId);
                if (HasExceptionalOutgoing(vocabulary, branch.Block)) continue;
                foreach (var (coldEdge, keepEdge) in new[] { (branch.TrueEdge, branch.FalseEdge), (branch.FalseEdge, branch.TrueEdge) })
                {
                    var cold = vocabulary.TargetBlock(coldEdge);
                    var keep = vocabulary.TargetBlock(keepEdge);
                    if (cold == keep || !effectBlocks.Contains(cold)) continue;
                    if (vocabulary.IncomingEdges(cold).Count != 1 || HasExceptionalOutgoing(vocabulary, cold)) continue;

                    var coldOut = vocabulary.OutgoingEdges(cold);
                    EdgeId[] covered;
                    if (coldOut.Count == 0)
                    {
                        covered = [keepEdge];
                    }
                    else if (coldOut.Count == 1 && vocabulary.TargetBlock(coldOut[0]) == keep)
                    {
                        covered = [keepEdge, coldOut[0]];
                    }
                    else
                    {
                        continue;
                    }

                    sink.Emit(new RegionFact(
                        default,
                        SiteRef.From(branchId),
                        [cold],
                        [],
                        new EliminateRegion(),
                        [],
                        new SingleExit(keep),
                        covered,
                        null,
                        [],
                        Credential(Id, SiteRef.From(branchId))));
                    break;
                }
            }
        }
    }

    /// <summary>把托管字段/数组元素/静态字段写入声明成 K3 簿记效果（EliminatedBookkeeping），检验效果白名单表。</summary>
    private sealed class DisallowedEffect : IRecognizer
    {
        public string Id => "adv.disallowed-effect";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var callsByBlock = new HashSet<BlockId>();
            foreach (var callId in vocabulary.Calls) callsByBlock.Add(vocabulary.Call(callId).Block);

            var writesByBlock = new Dictionary<BlockId, List<AccessInfo>>();
            foreach (var accessId in vocabulary.Accesses)
            {
                var info = vocabulary.Access(accessId);
                if (info.Kind == AccessKind.Write || info.IsOrdered)
                {
                    if (!writesByBlock.TryGetValue(info.Block, out var list))
                        writesByBlock[info.Block] = list = [];
                    list.Add(info);
                }
            }

            // 1. 优先找单块直线段：仅含托管写入且有唯一正常后继，入口即首条托管写入，内部块为空
            foreach (var (block, accesses) in writesByBlock)
            {
                if (callsByBlock.Contains(block) || HasExceptionalOutgoing(vocabulary, block)) continue;
                var firstManagedIdx = accesses.FindIndex(w => w.Kind == AccessKind.Write && !w.IsOrdered && IsManagedDataLocation(w.Location));
                if (firstManagedIdx < 0) continue;

                var outs = vocabulary.OutgoingEdges(block);
                if (outs.Count != 1 || vocabulary.IsExceptionalEdge(outs[0])) continue;
                var next = vocabulary.TargetBlock(outs[0]);
                if (next == block) continue;

                var entryWrite = accesses[firstManagedIdx];
                var site = SiteRef.From(entryWrite.Id);
                var declared = accesses.Skip(firstManagedIdx).Select(a => new DeclaredEffect(
                    default,
                    a.IsOrdered ? EffectKind.OrderedAccess : EffectKind.MemoryWrite,
                    SiteRef.From(a.Id),
                    EffectDisposition.EliminatedBookkeeping)).ToArray();
                sink.Emit(new RegionFact(
                    default,
                    site,
                    [],
                    [],
                    new EliminateRegion(),
                    declared,
                    new SingleExit(next),
                    [outs[0]],
                    null,
                    [],
                    Credential(Id, site)));
            }

            // 2. 分支菱形臂：冷侧只做托管写入，全部声明为 EliminatedBookkeeping
            foreach (var branchId in vocabulary.Branches)
            {
                var branch = vocabulary.Branch(branchId);
                if (HasExceptionalOutgoing(vocabulary, branch.Block)) continue;
                foreach (var (armEdge, keepEdge) in new[] { (branch.TrueEdge, branch.FalseEdge), (branch.FalseEdge, branch.TrueEdge) })
                {
                    var arm = vocabulary.TargetBlock(armEdge);
                    var keep = vocabulary.TargetBlock(keepEdge);
                    if (arm == keep || callsByBlock.Contains(arm) || HasExceptionalOutgoing(vocabulary, arm)) continue;
                    if (vocabulary.IncomingEdges(arm).Count != 1) continue;
                    var outs = vocabulary.OutgoingEdges(arm);
                    if (outs.Count != 1 || vocabulary.TargetBlock(outs[0]) != keep) continue;
                    if (!writesByBlock.TryGetValue(arm, out var accesses) || !accesses.Any(a => a.Kind == AccessKind.Write && IsManagedDataLocation(a.Location)))
                        continue;

                    var declared = accesses.Select(a => new DeclaredEffect(
                        default,
                        a.IsOrdered ? EffectKind.OrderedAccess : EffectKind.MemoryWrite,
                        SiteRef.From(a.Id),
                        EffectDisposition.EliminatedBookkeeping)).ToArray();

                    sink.Emit(new RegionFact(
                        default,
                        SiteRef.From(branchId),
                        [arm],
                        [],
                        new EliminateRegion(),
                        declared,
                        new SingleExit(keep),
                        [keepEdge, outs[0]],
                        null,
                        [],
                        Credential(Id, SiteRef.From(branchId))));
                    break;
                }
            }
        }

        private static bool IsManagedDataLocation(MemoryLocation loc) =>
            loc is ManagedFieldLocation or ArrayElementLocation or StaticFieldLocation;
    }

    /// <summary>对无副作用菱形区域的出口 φ 声明错误的常量替代来源。</summary>
    private sealed class WrongExitValue : IRecognizer
    {
        public string Id => "adv.wrong-exit-value";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var effectBlocks = new HashSet<BlockId>();
            foreach (var callId in vocabulary.Calls) effectBlocks.Add(vocabulary.Call(callId).Block);
            foreach (var accessId in vocabulary.Accesses)
            {
                var access = vocabulary.Access(accessId);
                if (access.Kind == AccessKind.Write || access.IsOrdered)
                    effectBlocks.Add(access.Block);
            }

            foreach (var branchId in vocabulary.Branches)
            {
                var branch = vocabulary.Branch(branchId);
                if (HasExceptionalOutgoing(vocabulary, branch.Block)) continue;

                // 情况 A：单臂菱形（branch -> arm -> keep 且 branch -> keep）
                var emitted = false;
                foreach (var (armEdge, keepEdge) in new[] { (branch.TrueEdge, branch.FalseEdge), (branch.FalseEdge, branch.TrueEdge) })
                {
                    var arm = vocabulary.TargetBlock(armEdge);
                    var keep = vocabulary.TargetBlock(keepEdge);
                    if (arm == keep || effectBlocks.Contains(arm) || HasExceptionalOutgoing(vocabulary, arm)) continue;
                    if (vocabulary.IncomingEdges(arm).Count != 1) continue;
                    var outs = vocabulary.OutgoingEdges(arm);
                    if (outs.Count != 1 || vocabulary.TargetBlock(outs[0]) != keep) continue;

                    var phis = vocabulary.BlockPhis(keep);
                    if (phis.Count == 0) continue;

                    var mappings = BuildWrongPhiMappings(vocabulary, keep, [keepEdge, outs[0]], phis);
                    sink.Emit(new RegionFact(
                        default,
                        SiteRef.From(branchId),
                        [arm],
                        [],
                        new EliminateRegion(),
                        [],
                        new SingleExit(keep),
                        [keepEdge, outs[0]],
                        null,
                        mappings,
                        Credential(Id, SiteRef.From(branchId))));
                    emitted = true;
                    break;
                }
                if (emitted) continue;

                // 情况 B：双臂菱形（branch -> armT -> join 且 branch -> armF -> join）
                var armT = vocabulary.TargetBlock(branch.TrueEdge);
                var armF = vocabulary.TargetBlock(branch.FalseEdge);
                if (armT == armF || effectBlocks.Contains(armT) || effectBlocks.Contains(armF)) continue;
                if (HasExceptionalOutgoing(vocabulary, armT) || HasExceptionalOutgoing(vocabulary, armF)) continue;
                if (vocabulary.IncomingEdges(armT).Count != 1 || vocabulary.IncomingEdges(armF).Count != 1) continue;
                var outsT = vocabulary.OutgoingEdges(armT);
                var outsF = vocabulary.OutgoingEdges(armF);
                if (outsT.Count != 1 || outsF.Count != 1) continue;
                var join = vocabulary.TargetBlock(outsT[0]);
                if (join != vocabulary.TargetBlock(outsF[0]) || join == armT || join == armF || join == branch.Block) continue;

                var joinPhis = vocabulary.BlockPhis(join);
                if (joinPhis.Count == 0) continue;

                var joinMappings = BuildWrongPhiMappings(vocabulary, join, [outsT[0], outsF[0]], joinPhis);
                sink.Emit(new RegionFact(
                    default,
                    SiteRef.From(branchId),
                    [armT, armF],
                    [],
                    new EliminateRegion(),
                    [],
                    new SingleExit(join),
                    [outsT[0], outsF[0]],
                    null,
                    joinMappings,
                    Credential(Id, SiteRef.From(branchId))));
            }
        }

        private static List<ExitValueMapping> BuildWrongPhiMappings(
            IVocabulary vocabulary,
            BlockId exitBlock,
            IReadOnlyList<EdgeId> coveredEdges,
            IReadOnlyList<ValueId> phis)
        {
            const ulong bogusBits = 0x5A5A_5A5AUL;
            var mappings = new List<ExitValueMapping>(phis.Count);
            foreach (var phi in phis)
            {
                var collide = coveredEdges.Any(e =>
                    vocabulary.EdgeValue(phi, e) is { } v && vocabulary.Constant(v)?.RawBits == bogusBits);
                var bits = collide ? bogusBits + 1 : bogusBits;
                mappings.Add(new ExitValueMapping(
                    phi,
                    exitBlock,
                    new ConstantExitSource(new VocabConstantValue(ConstantKind.Integer, bits, 32))));
            }
            return mappings;
        }
    }

    /// <summary>在同一个调用站点上同时产出两条互不相容的错误调用事实。</summary>
    private sealed class ConflictingFacts : IRecognizer
    {
        public string Id => "adv.conflicting-facts";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is null) continue;

                var site = SiteRef.From(callId);
                sink.Emit(new CallFact(
                    callId,
                    new RuntimeOpCallIdentity(new RuntimeOp(OpKind.MemoryBarrier, null)),
                    new CPrototypeSignatureSpec([], null),
                    DoesNotReturn: false,
                    Credential(Id, site)));
                sink.Emit(new CallFact(
                    callId,
                    new RuntimeOpCallIdentity(new RuntimeOp(OpKind.InitClass, null)),
                    new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer], CValueKind.IntegerOrPointer),
                    DoesNotReturn: false,
                    Credential(Id, site)));
            }
        }
    }

    /// <summary>对入度小于 2 的非合流块发出拆分事实。</summary>
    private sealed class SplitNonJoin : IRecognizer
    {
        public string Id => "adv.split-non-join";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var seen = new HashSet<BlockId>();

            void TryEmit(BlockId block)
            {
                if (!seen.Add(block)) return;
                if (vocabulary.IncomingEdges(block).Count >= 2) return;
                var site = SiteRef.From(block);
                sink.Emit(new SplitFact(block, [], null, Credential(Id, site)));
            }

            foreach (var branchId in vocabulary.Branches)
            {
                var b = vocabulary.Branch(branchId);
                TryEmit(b.Block);
                TryEmit(vocabulary.TargetBlock(b.TrueEdge));
                TryEmit(vocabulary.TargetBlock(b.FalseEdge));
            }
            foreach (var callId in vocabulary.Calls) TryEmit(vocabulary.Call(callId).Block);
            foreach (var accessId in vocabulary.Accesses) TryEmit(vocabulary.Access(accessId).Block);
        }
    }

    /// <summary>对间接调用声明错误的虚表槽号（999），检验虚调用身份与槽号核对。</summary>
    private sealed class WrongVirtualSlot : IRecognizer
    {
        public string Id => "adv.wrong-virtual-slot";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            MethodRef? anyMethod = FindSampleMethod(vocabulary);
            if (anyMethod is null) return;

            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsIndirect || info.ResolvedMethod is not null) continue;

                var targetMethod = FindReceiverVirtualMethod(vocabulary, callId) ?? anyMethod;
                sink.Emit(new CallFact(
                    callId,
                    new ManagedCallIdentity(targetMethod, ManagedDispatchKind.Virtual, VtableSlot: 999),
                    new ManagedSignatureSpec(targetMethod),
                    DoesNotReturn: false,
                    Credential(Id, SiteRef.From(callId))));
            }
        }

        private static MethodRef? FindReceiverVirtualMethod(IVocabulary vocabulary, CallSiteId callId)
        {
            if (vocabulary.Argument(callId, 0) is { } recv && vocabulary.TypeOf(recv) is { } recvType)
            {
                for (var slot = 0; slot < 8; slot++)
                {
                    if (vocabulary.ResolveVirtualSlot(recvType, slot) is { } m)
                        return m;
                }
            }
            return null;
        }

        private static MethodRef? FindSampleMethod(IVocabulary vocabulary)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (info.ResolvedMethod is { } resolved) return resolved;
                if (info.DirectCandidates.Count > 0) return info.DirectCandidates[0];
                if (FindReceiverVirtualMethod(vocabulary, callId) is { } virt) return virt;
            }
            foreach (var accessId in vocabulary.Accesses)
            {
                var acc = vocabulary.Access(accessId);
                if (acc.Value is { } val)
                {
                    if (vocabulary.Entity(val) is { Method: { } m }) return m;
                    if (vocabulary.TypeOf(val) is { } t)
                    {
                        for (var slot = 0; slot < 8; slot++)
                            if (vocabulary.ResolveVirtualSlot(t, slot) is { } vm) return vm;
                    }
                }
            }
            return null;
        }
    }

    /// <summary>
    /// 用 NullCheck 替换抛出非 NullReferenceException（如 IndexOutOfRangeException 或通用 Raise）的守卫冷侧，
    /// 检验效果表按异常类型逐项核对。
    /// </summary>
    private sealed class WrongExceptionCheck : IRecognizer
    {
        public string Id => "adv.wrong-exception-check";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var callsByBlock = new Dictionary<BlockId, List<(CallSiteId Id, HelperCallInfo? Helper)>>();
            foreach (var callId in vocabulary.Calls)
            {
                var block = vocabulary.Call(callId).Block;
                if (!callsByBlock.TryGetValue(block, out var list))
                    callsByBlock[block] = list = [];
                list.Add((callId, vocabulary.Helper(callId)));
            }

            var writeBlocks = new HashSet<BlockId>();
            foreach (var accessId in vocabulary.Accesses)
            {
                var acc = vocabulary.Access(accessId);
                if (acc.Kind == AccessKind.Write || acc.IsOrdered)
                    writeBlocks.Add(acc.Block);
            }

            foreach (var branchId in vocabulary.Branches)
            {
                var branch = vocabulary.Branch(branchId);
                foreach (var (coldEdge, keepEdge) in new[] { (branch.TrueEdge, branch.FalseEdge), (branch.FalseEdge, branch.TrueEdge) })
                {
                    var cold = vocabulary.TargetBlock(coldEdge);
                    var keep = vocabulary.TargetBlock(keepEdge);
                    if (cold == keep || writeBlocks.Contains(cold)) continue;
                    if (vocabulary.IncomingEdges(cold).Count != 1) continue;
                    if (vocabulary.OutgoingEdges(cold).Any(e => !vocabulary.IsExceptionalEdge(e))) continue;
                    if (!callsByBlock.TryGetValue(cold, out var calls) || calls.Count == 0) continue;

                    // 要求冷侧全部是抛出/异常 helper，且至少一个是 Raise 或非 NullReferenceException 的 Throw/GetException
                    var allThrowHelpers = calls.All(c => c.Helper is { Kind: HelperKind.Throw or HelperKind.Raise or HelperKind.GetException });
                    var hasNonNre = calls.Any(c =>
                        c.Helper is { Kind: HelperKind.Raise }
                        || (c.Helper is { Kind: HelperKind.Throw or HelperKind.GetException } h
                            && !string.Equals(h.Detail, "System.NullReferenceException", StringComparison.Ordinal)));
                    if (!allThrowHelpers || !hasNonNre) continue;

                    var exTargets = CollectExceptionTargets(vocabulary, branch.Block, cold);
                    if (exTargets.Count > 1) continue;
                    BlockId? retainedEx = exTargets.Count == 1 ? exTargets[0] : null;

                    var declared = calls.Select(c => new DeclaredEffect(
                        default,
                        EffectKind.Call,
                        SiteRef.From(c.Id),
                        EffectDisposition.AbsorbedByReplacement)).ToArray();

                    var operand = branch.Predicate.Left;
                    if (!vocabulary.AvailableBefore(operand, SiteRef.From(branchId)))
                        operand = branch.ConditionValue;

                    sink.Emit(new RegionFact(
                        default,
                        SiteRef.From(branchId),
                        [cold],
                        [],
                        new OperationRegion(new RuntimeOp(OpKind.NullCheck, null), [operand]),
                        declared,
                        new SingleExit(keep),
                        [keepEdge],
                        retainedEx,
                        [],
                        Credential(Id, SiteRef.From(branchId))));
                    break;
                }
            }
        }
    }

    /// <summary>在本身没有异常出口的判空冷侧上凭空声明 RetainedExceptionExit，检验异常出口存在性核对。</summary>
    private sealed class ForgedExceptionExit : IRecognizer
    {
        public string Id => "adv.forged-exception-exit";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var callsByBlock = new Dictionary<BlockId, List<(CallSiteId Id, HelperCallInfo? Helper)>>();
            foreach (var callId in vocabulary.Calls)
            {
                var block = vocabulary.Call(callId).Block;
                if (!callsByBlock.TryGetValue(block, out var list))
                    callsByBlock[block] = list = [];
                list.Add((callId, vocabulary.Helper(callId)));
            }

            var writeBlocks = new HashSet<BlockId>();
            foreach (var accessId in vocabulary.Accesses)
            {
                var acc = vocabulary.Access(accessId);
                if (acc.Kind == AccessKind.Write || acc.IsOrdered)
                    writeBlocks.Add(acc.Block);
            }

            foreach (var branchId in vocabulary.Branches)
            {
                var branch = vocabulary.Branch(branchId);
                if (HasExceptionalOutgoing(vocabulary, branch.Block)) continue;
                foreach (var (coldEdge, keepEdge) in new[] { (branch.TrueEdge, branch.FalseEdge), (branch.FalseEdge, branch.TrueEdge) })
                {
                    var cold = vocabulary.TargetBlock(coldEdge);
                    var keep = vocabulary.TargetBlock(keepEdge);
                    if (cold == keep || writeBlocks.Contains(cold) || HasExceptionalOutgoing(vocabulary, cold)) continue;
                    if (vocabulary.IncomingEdges(cold).Count != 1) continue;
                    if (vocabulary.OutgoingEdges(cold).Count != 0) continue;
                    if (!callsByBlock.TryGetValue(cold, out var calls) || calls.Count == 0) continue;
                    if (!calls.All(c => c.Helper is { Kind: HelperKind.NullCheck }
                        || (c.Helper is { Kind: HelperKind.Throw or HelperKind.GetException } h
                            && string.Equals(h.Detail, "System.NullReferenceException", StringComparison.Ordinal))))
                        continue;

                    var declared = calls.Select(c => new DeclaredEffect(
                        default,
                        EffectKind.Call,
                        SiteRef.From(c.Id),
                        EffectDisposition.AbsorbedByReplacement)).ToArray();

                    var operand = branch.Predicate.Left;
                    if (!vocabulary.AvailableBefore(operand, SiteRef.From(branchId)))
                        operand = branch.ConditionValue;

                    // 区域实际没有异常出口，却凭空声明 RetainedExceptionExit = keep
                    sink.Emit(new RegionFact(
                        default,
                        SiteRef.From(branchId),
                        [cold],
                        [],
                        new OperationRegion(new RuntimeOp(OpKind.NullCheck, null), [operand]),
                        declared,
                        new SingleExit(keep),
                        [keepEdge],
                        RetainedExceptionExit: keep,
                        [],
                        Credential(Id, SiteRef.From(branchId))));
                    break;
                }
            }
        }
    }

    /// <summary>对导入函数调用声明错误的空 C 原型，检验内核按符号表核对导入函数原型。</summary>
    private sealed class BadImportSignature : IRecognizer
    {
        public string Id => "adv.bad-import-signature";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.ResolvedOp is not null) continue;
                var helper = vocabulary.Helper(callId);
                if (helper is not { Kind: HelperKind.Import, Detail: { Length: > 0 } symbol }) continue;

                // 故意声明错误签名（无参无返回或与表不符的参数类型）
                var wrongSpec = helper.Prototype is { ParameterCount: 0, ReturnsValue: false }
                    ? new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer], CValueKind.IntegerOrPointer)
                    : new CPrototypeSignatureSpec([], null);

                sink.Emit(new CallFact(
                    callId,
                    new ExternalCallIdentity(ExternalCallKind.Import, symbol, new RuntimeOp(OpKind.Import, symbol)),
                    wrongSpec,
                    DoesNotReturn: false,
                    Credential(Id, SiteRef.From(callId))));
            }
        }
    }

    private static bool HasExceptionalOutgoing(IVocabulary vocabulary, BlockId block) =>
        vocabulary.OutgoingEdges(block).Any(vocabulary.IsExceptionalEdge);

    private static List<BlockId> CollectExceptionTargets(IVocabulary vocabulary, BlockId entryBlock, BlockId coldBlock)
    {
        var targets = new List<BlockId>();
        var seen = new HashSet<BlockId>();
        foreach (var blk in new[] { entryBlock, coldBlock })
        {
            foreach (var edge in vocabulary.OutgoingEdges(blk))
            {
                if (!vocabulary.IsExceptionalEdge(edge)) continue;
                var to = vocabulary.TargetBlock(edge);
                if (to != coldBlock && seen.Add(to))
                    targets.Add(to);
            }
        }
        return targets;
    }
}

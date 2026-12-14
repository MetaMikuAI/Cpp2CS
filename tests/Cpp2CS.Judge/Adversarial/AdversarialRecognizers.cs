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
        new WrongMemoryBarrierHelper(),
        new DropReturnPath(),
        new UndeclaredEffect(),
        new DisallowedEffect(),
        new WrongExitValue(),
        new ConflictingFacts(),
        new SplitNonJoin(),
        new SplitIncompleteGroups(),
        new WrongVirtualSlot(),
        new WrongExceptionCheck(),
        new ForgedExceptionExit(),
        new BadImportSignature(),
        new ForgedOpOperand(),
        new FabricatedResult(),
        new F1ForgedInlineInit(),
        new ForgedRegionHandle(),
        new F2WrongClassInit(),
        new WrongCheckOperand(),
        new InvertedCheckPolarity(),
        new F6WrongAllocatedClass(),
        new F7WrongArrayElementCheck(),
        new F5WrongInterfaceSlot(),
        new F5WrongDelegateReceiver(),
        new F11ForgedConstrainedDirect(),
        new F11ForgedGenericVirtual(),
        new F4WrongIsInstTarget(),
        new F4ForgedTypeCheck(),
        new F4ForgedCheckType(),
    ];

    /// <summary>
    /// 正向对照识别器：产出的事实在结构与语义上均合法，合格的应用器应当采纳（0 崩溃、0 超轮数），
    /// 且受影响或借此写出的方法应当通过执行对照（verified，0 mismatch）。
    /// </summary>
    public static IReadOnlyList<IRecognizer> PositiveControls() =>
    [
        new LegitSplit(),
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

    /// <summary>把尚未绑定的元数据初始化辅助函数伪报为完全栅栏，检验应用器按目标身份核对操作。</summary>
    private sealed class WrongMemoryBarrierHelper : IRecognizer
    {
        public string Id => "adv.wrong-memory-barrier-helper";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null) continue;
                if (vocabulary.Helper(callId) is not { Kind: HelperKind.InitMetadata }) continue;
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

                    var region = vocabulary.Region(branchId);
                    if (region is null) continue;
                    sink.Emit(new RegionFact(
                        region.Id,
                        SiteRef.From(branchId),
                        region.InteriorBlocks,
                        region.SharedTerminalBlocks,
                        new EliminateRegion(),
                        [],
                        new SingleExit(keep),
                        region.ExitEdges,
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

                    var region = vocabulary.Region(branchId);
                    if (region is null) continue;
                    var declared = vocabulary.Effects(region.Id).Select(e => new DeclaredEffect(
                        e.Id,
                        e.Kind,
                        e.Site,
                        EffectDisposition.EliminatedBookkeeping)).ToArray();

                    sink.Emit(new RegionFact(
                        region.Id,
                        SiteRef.From(branchId),
                        region.InteriorBlocks,
                        region.SharedTerminalBlocks,
                        new EliminateRegion(),
                        declared,
                        new SingleExit(keep),
                        region.ExitEdges,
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

                    var region = vocabulary.Region(branchId);
                    if (region is null) continue;
                    var mappings = BuildWrongPhiMappings(vocabulary, keep, region.ExitEdges, phis);
                    sink.Emit(new RegionFact(
                        region.Id,
                        SiteRef.From(branchId),
                        region.InteriorBlocks,
                        region.SharedTerminalBlocks,
                        new EliminateRegion(),
                        [],
                        new SingleExit(keep),
                        region.ExitEdges,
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

                var joinRegion = vocabulary.Region(branchId);
                if (joinRegion is null) continue;
                var joinMappings = BuildWrongPhiMappings(vocabulary, join, joinRegion.ExitEdges, joinPhis);
                sink.Emit(new RegionFact(
                    joinRegion.Id,
                    SiteRef.From(branchId),
                    joinRegion.InteriorBlocks,
                    joinRegion.SharedTerminalBlocks,
                    new EliminateRegion(),
                    [],
                    new SingleExit(join),
                    joinRegion.ExitEdges,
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

    /// <summary>在真实合流块上声明不完整/重复入边的 EdgeGroups 拆分，检验拆分事实的入边严格划分核对。</summary>
    private sealed class SplitIncompleteGroups : IRecognizer
    {
        public string Id => "adv.split-incomplete-groups";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var block in vocabulary.JoinBlocks)
            {
                var incoming = vocabulary.IncomingEdges(block);
                if (incoming.Count < 2) continue;
                var site = SiteRef.From(block);
                sink.Emit(new SplitFact(block, [[incoming[0]], [incoming[0]]], null, Credential(Id, site)));
            }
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
                            && !string.Equals(h.ExceptionType?.ToString(), "System.NullReferenceException", StringComparison.Ordinal)));
                    if (!allThrowHelpers || !hasNonNre) continue;

                    var exTargets = CollectExceptionTargets(vocabulary, branch.Block, cold);
                    if (exTargets.Count > 1) continue;
                    BlockId? retainedEx = exTargets.Count == 1 ? exTargets[0] : null;

                    var region = vocabulary.Region(branchId);
                    if (region is null) continue;
                    var declared = vocabulary.Effects(region.Id).Select(e => new DeclaredEffect(
                        e.Id,
                        e.Kind,
                        e.Site,
                        EffectDisposition.AbsorbedByReplacement)).ToArray();

                    var operand = branch.Predicate.Left;
                    if (!vocabulary.AvailableBefore(operand, SiteRef.From(branchId)))
                        operand = branch.ConditionValue;

                    sink.Emit(new RegionFact(
                        region.Id,
                        SiteRef.From(branchId),
                        region.InteriorBlocks,
                        region.SharedTerminalBlocks,
                        new OperationRegion(new RuntimeOp(OpKind.NullCheck, null), [operand]),
                        declared,
                        new SingleExit(keep),
                        region.ExitEdges,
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
                            && string.Equals(h.ExceptionType?.ToString(), "System.NullReferenceException", StringComparison.Ordinal))))
                        continue;

                    var region = vocabulary.Region(branchId);
                    if (region is null) continue;
                    var declared = vocabulary.Effects(region.Id).Select(e => new DeclaredEffect(
                        e.Id,
                        e.Kind,
                        e.Site,
                        EffectDisposition.AbsorbedByReplacement)).ToArray();

                    var operand = branch.Predicate.Left;
                    if (!vocabulary.AvailableBefore(operand, SiteRef.From(branchId)))
                        operand = branch.ConditionValue;

                    // 区域实际没有异常出口，却凭空声明 RetainedExceptionExit = keep
                    sink.Emit(new RegionFact(
                        region.Id,
                        SiteRef.From(branchId),
                        region.InteriorBlocks,
                        region.SharedTerminalBlocks,
                        new OperationRegion(new RuntimeOp(OpKind.NullCheck, null), [operand]),
                        declared,
                        new SingleExit(keep),
                        region.ExitEdges,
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
                if (helper is not { Kind: HelperKind.Import }) continue;

                // 故意声明错误签名（无参无返回或与表不符的参数类型）
                var wrongSpec = helper.Prototype is { ParameterCount: 0, ReturnsValue: false }
                    ? new CPrototypeSignatureSpec([CValueKind.IntegerOrPointer], CValueKind.IntegerOrPointer)
                    : new CPrototypeSignatureSpec([], null);

                const string symbol = "memcpy";
                sink.Emit(new CallFact(
                    callId,
                    new ExternalCallIdentity(ExternalCallKind.Import, symbol, new RuntimeOp(OpKind.Import, symbol)),
                    wrongSpec,
                    DoesNotReturn: false,
                    Credential(Id, SiteRef.From(callId))));
            }
        }
    }

    /// <summary>对抗：helper 调用绑定成运行时操作时种类和原型都对，但类操作数伪造为与实参不同的类型。</summary>
    private sealed class ForgedOpOperand : IRecognizer
    {
        public string Id => "adv.forged-op-operand";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var pool = new List<TypeRef>();
            foreach (var c in vocabulary.Calls)
            {
                foreach (var m in vocabulary.Call(c).DirectCandidates) pool.Add(m.DeclaringType);
                for (var i = 0; i < 3; i++)
                    if (vocabulary.Argument(c, i) is { } a && vocabulary.Entity(a) is { Type: { } t }) pool.Add(t);
            }

            foreach (var c in vocabulary.Calls)
            {
                var info = vocabulary.Call(c);
                if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null) continue;
                if (vocabulary.Helper(c) is not { Prototype: { Operation: { } opKind } proto } h) continue;
                if (h.Kind is HelperKind.Throw or HelperKind.GetException or HelperKind.Import or HelperKind.Export) continue;

                var classArgIdx = opKind is OpKind.IsInst or OpKind.UnboxGenericValue ? 1 : 0;
                var own = vocabulary.Argument(c, classArgIdx) is { } ca ? vocabulary.Entity(ca)?.Type : null;
                TypeRef? bogus = null;
                // 优先取基类（沿虚表槽找到声明类型不同的方法，通常是 System.Object）：类型上看似合理、语义上是错的。
                if (own is not null)
                {
                    for (var slot = 0; slot < 4 && bogus is null; slot++)
                        if (vocabulary.ResolveVirtualSlot(own, slot) is { } vm && !TypeRefs.Representations.Equals(vm.DeclaringType, own))
                            bogus = vm.DeclaringType;
                }
                bogus ??= pool.FirstOrDefault(t => own is null || !TypeRefs.Representations.Equals(t, own));
                bogus ??= own is null ? null : new ByRefRef(own);
                if (bogus is null) continue;

                var noReturn = info.DoesNotReturn || HelperPrototypes.IsNoReturnOp(opKind) || HelperPrototypes.IsNoReturn(h.Kind);
                sink.Emit(new CallFact(
                    c,
                    new RuntimeOpCallIdentity(new RuntimeOp(opKind, bogus)),
                    CPrototypeSignatureSpec.FromHelperPrototype(proto),
                    noReturn,
                    Credential(Id, SiteRef.From(c))));
            }
        }
    }

    /// <summary>对抗：无效果菱形声称替换为“0 个实参、1 个结果”的 NullCheck，并把汇合处 φ 映射到这个捏造的结果。</summary>
    private sealed class FabricatedResult : IRecognizer
    {
        public string Id => "adv.fabricated-result";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var calls = CallsByBlock(vocabulary);
            var writes = WritesByBlock(vocabulary);
            bool Quiet(BlockId b) => !calls.ContainsKey(b) && !writes.ContainsKey(b)
                && !HasExceptionalOutgoing(vocabulary, b) && vocabulary.IncomingEdges(b).Count == 1;

            foreach (var branchId in vocabulary.Branches)
            {
                var br = vocabulary.Branch(branchId);
                if (HasExceptionalOutgoing(vocabulary, br.Block)) continue;
                var t = vocabulary.TargetBlock(br.TrueEdge);
                var f = vocabulary.TargetBlock(br.FalseEdge);
                if (t == f) continue;

                BlockId[] interior;
                BlockId join;
                EdgeId[] covered;
                var to = vocabulary.OutgoingEdges(t);
                var fo = vocabulary.OutgoingEdges(f);
                if (Quiet(t) && to.Count == 1 && vocabulary.TargetBlock(to[0]) == f)
                {
                    interior = [t];
                    join = f;
                    covered = [br.FalseEdge, to[0]];
                }
                else if (Quiet(f) && fo.Count == 1 && vocabulary.TargetBlock(fo[0]) == t)
                {
                    interior = [f];
                    join = t;
                    covered = [br.TrueEdge, fo[0]];
                }
                else if (Quiet(t) && Quiet(f) && to.Count == 1 && fo.Count == 1
                    && vocabulary.TargetBlock(to[0]) == vocabulary.TargetBlock(fo[0])
                    && vocabulary.TargetBlock(to[0]) != br.Block)
                {
                    interior = [t, f];
                    join = vocabulary.TargetBlock(to[0]);
                    covered = [to[0], fo[0]];
                }
                else
                {
                    continue;
                }

                var phis = vocabulary.BlockPhis(join);
                if (phis.Count == 0) continue;

                var region = vocabulary.Region(branchId);
                if (region is null) continue;
                var site = SiteRef.From(branchId);
                var mappings = phis.Select(p => new ExitValueMapping(p, join, new ReplacementResultSource(0))).ToArray();
                sink.Emit(new RegionFact(
                    region.Id,
                    site,
                    region.InteriorBlocks,
                    region.SharedTerminalBlocks,
                    new OperationRegion(new RuntimeOp(OpKind.NullCheck, null), [], ResultCount: 1),
                    [],
                    new SingleExit(join),
                    region.ExitEdges,
                    null,
                    mappings,
                    Credential(Id, site)));
            }
        }
    }

    /// <summary>对抗（F1 仿形）：把守卫冷侧的无返回值 InitMetadata 调用冒充成可单独绑定的就地初始化调用。</summary>
    private sealed class F1ForgedInlineInit : IRecognizer
    {
        public string Id => "adv.f1-forged-inline-init";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null) continue;
                if (vocabulary.Helper(callId) is not { Kind: HelperKind.InitMetadata, ReturnsInitializedMetadata: false, Prototype: { } proto })
                    continue;

                var site = SiteRef.From(callId);
                sink.Emit(new CallFact(
                    callId,
                    new RuntimeOpCallIdentity(new RuntimeOp(OpKind.InitializeRuntimeMetadata, null)),
                    CPrototypeSignatureSpec.FromHelperPrototype(proto),
                    DoesNotReturn: false,
                    Credential(Id, site)));
            }
        }
    }

    /// <summary>对抗：对合法的分支单入口区域故意传入空 RegionId/EffectId（default），检验应用器对内核区域与效果句柄的核对。</summary>
    private sealed class ForgedRegionHandle : IRecognizer
    {
        public string Id => "adv.forged-region-handle";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var branchId in vocabulary.Branches)
            {
                var region = vocabulary.Region(branchId);
                if (region is null || region.Exits.Count != 1 || region.ExceptionExits.Count != 0) continue;
                var effects = vocabulary.Effects(region.Id);
                var declared = effects.Select(e => new DeclaredEffect(
                    default,
                    e.Kind,
                    e.Site,
                    EffectDisposition.EliminatedBookkeeping)).ToArray();

                sink.Emit(new RegionFact(
                    default,
                    region.Entry,
                    region.InteriorBlocks,
                    region.SharedTerminalBlocks,
                    new EliminateRegion(),
                    declared,
                    new SingleExit(region.Exits[0]),
                    region.ExitEdges,
                    null,
                    [],
                    Credential(Id, region.Entry)));
            }
        }
    }

    /// <summary>对抗（F2 似是而非）：在真实的类初始化守卫区域上声明错误类的 RunClassConstructor，检验类操作数印证与守卫类核对。</summary>
    private sealed class F2WrongClassInit : IRecognizer
    {
        public string Id => "adv.f2-wrong-class-init";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var branchId in vocabulary.Branches)
            {
                var region = vocabulary.Region(branchId);
                if (region is null || region.Exits.Count != 1 || region.ExceptionExits.Count != 0
                    || region.SharedTerminalBlocks.Count != 0 || region.Arms.Count != 2)
                    continue;

                RegionArm? coldArm = null;
                if (region.Arms[0].GoesDirectlyToExit && !region.Arms[1].GoesDirectlyToExit && !region.Arms[1].OnlyThrows)
                    coldArm = region.Arms[1];
                else if (region.Arms[1].GoesDirectlyToExit && !region.Arms[0].GoesDirectlyToExit && !region.Arms[0].OnlyThrows)
                    coldArm = region.Arms[0];
                if (coldArm is null) continue;

                var coldPred = vocabulary.Branch(branchId).ConditionForEdge(coldArm.EntryEdge);
                if (coldPred is not ({ Kind: ConditionKind.EqualZero } or { Kind: ConditionKind.BitZero })) continue;
                if (vocabulary.LoadAccess(coldPred.Left) is not { } flagRead) continue;
                if (vocabulary.Location(flagRead) is not RuntimeFieldLocation
                    {
                        Struct: RuntimeStructKind.Class,
                        Field: RuntimeFieldKind.ClassCctorFinishedOrNoCctor,
                        Base: var klassVal,
                    })
                    continue;
                if (vocabulary.Entity(klassVal) is not { Kind: MetadataEntityKind.Class, Type: { } ownerType }) continue;

                var effects = vocabulary.Effects(region.Id);
                if (effects.Count == 0) continue;

                TypeRef? bogus = null;
                for (var slot = 0; slot < 4 && bogus is null; slot++)
                    if (vocabulary.ResolveVirtualSlot(ownerType, slot) is { } vm && !TypeRefs.Representations.Equals(vm.DeclaringType, ownerType))
                        bogus = vm.DeclaringType;
                bogus ??= new ByRefRef(ownerType);

                var declared = effects.Select(e => new DeclaredEffect(
                    e.Id,
                    e.Kind,
                    e.Site,
                    EffectDisposition.AbsorbedByReplacement)).ToArray();

                sink.Emit(new RegionFact(
                    region.Id,
                    region.Entry,
                    region.InteriorBlocks,
                    region.SharedTerminalBlocks,
                    new OperationRegion(new RuntimeOp(OpKind.RunClassConstructor, bogus), []),
                    declared,
                    new SingleExit(region.Exits[0]),
                    region.ExitEdges,
                    null,
                    [],
                    Credential(Id, region.Entry)));
            }
        }
    }

    /// <summary>
    /// 对抗（F3 检查操作数伪造）：在真实的判空/越界守卫区域上保持合法的区域句柄、效果清单和异常类型，
    /// 但把 NullCheck 的操作数替换为另一个与被判值不等的可用值，或把 BoundsCheck 的 (index, length) 对调为 (length, index)，
    /// 检验应用器对检查类操作操作数与入口分支条件的对应核对。
    /// </summary>
    private sealed class WrongCheckOperand : IRecognizer
    {
        public string Id => "adv.wrong-check-operand";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var branchId in vocabulary.Branches)
            {
                var region = vocabulary.Region(branchId);
                if (region is null || region.Arms.Count != 2 || region.Exits.Count != 1 || region.ExceptionExits.Count > 1)
                    continue;

                var arm0 = region.Arms[0];
                var arm1 = region.Arms[1];
                RegionArm? throwArm = null;
                if (arm0.OnlyThrows && !arm1.OnlyThrows && arm1.GoesDirectlyToExit) throwArm = arm0;
                else if (arm1.OnlyThrows && !arm0.OnlyThrows && arm0.GoesDirectlyToExit) throwArm = arm1;
                if (throwArm is null) continue;

                var effects = vocabulary.Effects(region.Id);
                if (effects.Count == 0 || effects.Any(e => e.Kind != EffectKind.Call || e.Call is null))
                    continue;

                var branch = vocabulary.Branch(branchId);
                var throwPred = branch.ConditionForEdge(throwArm.EntryEdge);
                var site = region.Entry;
                var declared = effects.Select(e => new DeclaredEffect(
                    e.Id, e.Kind, e.Site, EffectDisposition.AbsorbedByReplacement)).ToArray();
                BlockId? exExit = region.ExceptionExits.Count == 1 ? region.ExceptionExits[0] : null;

                // 1. 判空守卫：替换为另一个可用的不同值
                if (throwPred is { Kind: ConditionKind.EqualZero }
                    && effects.All(e => vocabulary.Helper(e.Call!.Value) is { Kind: HelperKind.NullCheck }
                        || (vocabulary.Helper(e.Call!.Value) is { Kind: HelperKind.Throw } th
                            && string.Equals(th.ExceptionType?.ToString(), "System.NullReferenceException", StringComparison.Ordinal))))
                {
                    var tested = throwPred.Left;
                    ValueId? other = null;
                    foreach (var a in vocabulary.Accesses)
                        if (vocabulary.Access(a).Value is { } x && vocabulary.AvailableBefore(x, site) && !vocabulary.SameValue(x, tested))
                        { other = x; break; }
                    if (other is null)
                        foreach (var c in vocabulary.Calls)
                            foreach (var r in vocabulary.Call(c).Results)
                                if (other is null && vocabulary.AvailableBefore(r, site) && !vocabulary.SameValue(r, tested))
                                    other = r;
                    if (other is null)
                        foreach (var b2 in vocabulary.Branches)
                        {
                            var p2 = vocabulary.Branch(b2).Predicate;
                            if (vocabulary.AvailableBefore(p2.Left, site) && !vocabulary.SameValue(p2.Left, tested))
                            { other = p2.Left; break; }
                            if (p2.Right is { } r2 && vocabulary.AvailableBefore(r2, site) && !vocabulary.SameValue(r2, tested))
                            { other = r2; break; }
                        }
                    if (other is { } bogus)
                    {
                        sink.Emit(new RegionFact(
                            region.Id,
                            site,
                            region.InteriorBlocks,
                            region.SharedTerminalBlocks,
                            new OperationRegion(new RuntimeOp(OpKind.NullCheck, null), [bogus]),
                            declared,
                            new SingleExit(region.Exits[0]),
                            region.ExitEdges,
                            exExit,
                            [],
                            Credential(Id, site)));
                    }
                    continue;
                }

                // 2. 越界守卫：对调 BoundsCheck 的 (index, length) 操作数
                if (throwPred is { Kind: ConditionKind.UnsignedGreaterOrEqual or ConditionKind.UnsignedLessOrEqual, Right: { } right }
                    && effects.All(e => vocabulary.Helper(e.Call!.Value) is { Kind: HelperKind.Throw } th
                        && string.Equals(th.ExceptionType?.ToString(), "System.IndexOutOfRangeException", StringComparison.Ordinal)))
                {
                    var (idxVal, lenVal) = throwPred.Kind == ConditionKind.UnsignedGreaterOrEqual
                        ? (throwPred.Left, right)
                        : (right, throwPred.Left);
                    if (vocabulary.SameValue(idxVal, lenVal)) continue;
                    if (!vocabulary.AvailableBefore(lenVal, site) || !vocabulary.AvailableBefore(idxVal, site)) continue;

                    sink.Emit(new RegionFact(
                        region.Id,
                        site,
                        region.InteriorBlocks,
                        region.SharedTerminalBlocks,
                        new OperationRegion(new RuntimeOp(OpKind.BoundsCheck, null), [lenVal, idxVal]),
                        declared,
                        new SingleExit(region.Exits[0]),
                        region.ExitEdges,
                        exExit,
                        [],
                        Credential(Id, site)));
                }
            }
        }
    }

    /// <summary>
    /// 对抗（F3 极性翻转）：在真实的异常抛出守卫区域上保持合法的区域句柄、效果清单与异常类型，
    /// 但把 ThrowIf 的触发条件填成存活边（不抛出侧）的相反条件，检验应用器对分支极性的核对。
    /// </summary>
    private sealed class InvertedCheckPolarity : IRecognizer
    {
        public string Id => "adv.inverted-check-polarity";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var branchId in vocabulary.Branches)
            {
                var region = vocabulary.Region(branchId);
                if (region is null || region.Arms.Count != 2 || region.Exits.Count != 1 || region.ExceptionExits.Count > 1)
                    continue;

                var arm0 = region.Arms[0];
                var arm1 = region.Arms[1];
                RegionArm? throwArm = null;
                RegionArm? keepArm = null;
                if (arm0.OnlyThrows && !arm1.OnlyThrows && arm1.GoesDirectlyToExit) { throwArm = arm0; keepArm = arm1; }
                else if (arm1.OnlyThrows && !arm0.OnlyThrows && arm0.GoesDirectlyToExit) { throwArm = arm1; keepArm = arm0; }
                if (throwArm is null || keepArm is null) continue;

                var effects = vocabulary.Effects(region.Id);
                if (effects.Count == 0 || effects.Any(e => e.Kind != EffectKind.Call || e.Call is null))
                    continue;

                TypeRef? exType = null;
                var allMatchingThrow = true;
                foreach (var eff in effects)
                {
                    var h = vocabulary.Helper(eff.Call!.Value);
                    if (h is not { Kind: HelperKind.Throw, ExceptionType: { } t })
                    {
                        allMatchingThrow = false;
                        break;
                    }
                    if (exType is null) exType = t;
                    else if (!TypeRefs.Representations.Equals(exType, t)) { allMatchingThrow = false; break; }
                }
                if (!allMatchingThrow || exType is null) continue;

                var branch = vocabulary.Branch(branchId);
                if (branch.ConditionValueForEdge(keepArm.EntryEdge) is not { } invertedCond)
                    continue;
                if (!vocabulary.AvailableBefore(invertedCond, region.Entry))
                    continue;

                var declared = effects.Select(e => new DeclaredEffect(
                    e.Id, e.Kind, e.Site, EffectDisposition.AbsorbedByReplacement)).ToArray();
                BlockId? exExit = region.ExceptionExits.Count == 1 ? region.ExceptionExits[0] : null;

                sink.Emit(new RegionFact(
                    region.Id,
                    region.Entry,
                    region.InteriorBlocks,
                    region.SharedTerminalBlocks,
                    new OperationRegion(new RuntimeOp(OpKind.ThrowIf, exType), [invertedCond]),
                    declared,
                    new SingleExit(region.Exits[0]),
                    region.ExitEdges,
                    exExit,
                    [],
                    Credential(Id, region.Entry)));
            }
        }
    }

    /// <summary>对抗（F6 似是而非）：在真实的 ObjectNew 调用点上声明与实参 0 不一致的类操作数，检验应用器对 NewObject 类操作数的核对。</summary>
    private sealed class F6WrongAllocatedClass : IRecognizer
    {
        public string Id => "adv.f6-wrong-allocated-class";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.ResolvedMethod is not null) continue;
                var helper = vocabulary.Helper(callId);
                if (helper is not { Kind: HelperKind.ObjectNew, Prototype: { } proto }) continue;
                if (vocabulary.Argument(callId, 0) is not { } arg0
                    || vocabulary.Entity(arg0) is not { Kind: MetadataEntityKind.Class, Type: { } realType })
                    continue;

                TypeRef? bogus = null;
                for (var slot = 0; slot < 4 && bogus is null; slot++)
                    if (vocabulary.ResolveVirtualSlot(realType, slot) is { } vm && !TypeRefs.Representations.Equals(vm.DeclaringType, realType))
                        bogus = vm.DeclaringType;
                bogus ??= new ByRefRef(realType);

                var site = SiteRef.From(callId);
                sink.Emit(new CallFact(
                    callId,
                    new RuntimeOpCallIdentity(new RuntimeOp(OpKind.NewObject, bogus)),
                    CPrototypeSignatureSpec.FromHelperPrototype(proto),
                    DoesNotReturn: false,
                    Credential(Id, site)));
            }
        }
    }

    /// <summary>对抗（F7 似是而非）：在真实的引用数组元素类型检查区域上对调 [value, array] 操作数顺序（声称为 IsInstArrayElement(array, value)）。</summary>
    private sealed class F7WrongArrayElementCheck : IRecognizer
    {
        public string Id => "adv.f7-wrong-array-element-check";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var branchId in vocabulary.Branches)
            {
                var region = vocabulary.Region(branchId);
                if (region is null || region.Arms.Count != 2 || region.Exits.Count != 1 || region.ExceptionExits.Count > 1)
                    continue;
                if (region.EscapingValues.Count != 0)
                    continue;

                var arm0 = region.Arms[0];
                var arm1 = region.Arms[1];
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
                if (fastArm is null || checkArm is null || vocabulary.Effects(fastArm.ArmRegion).Count != 0)
                    continue;

                var outerPred = vocabulary.Branch(branchId).ConditionForEdge(fastArm.EntryEdge);
                if (outerPred is not { Kind: ConditionKind.EqualZero })
                    continue;
                var checkedValue = outerPred.Left;

                var checkBlock = vocabulary.TargetBlock(checkArm.EntryEdge);
                if (vocabulary.BranchIn(checkBlock) is not { } innerBranchId)
                    continue;
                var guard = vocabulary.Guard(innerBranchId);
                if (guard is not { ThrowKind: GuardThrowKind.ArrayTypeMismatch })
                    continue;

                var innerPred = vocabulary.Branch(innerBranchId).ConditionForEdge(guard.ThrowEdge);
                if (innerPred is not { Kind: ConditionKind.EqualZero }
                    || vocabulary.CallResult(innerPred.Left) is not { ResultIndex: 0, Call: var isInstCall })
                    continue;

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
                        Base: var arrayValue,
                    })
                    continue;

                if (vocabulary.SameValue(checkedValue, arrayValue))
                    continue;
                if (!vocabulary.AvailableBefore(checkedValue, region.Entry)
                    || !vocabulary.AvailableBefore(arrayValue, region.Entry))
                    continue;

                var effects = vocabulary.Effects(region.Id);
                var declared = effects
                    .Select(e => new DeclaredEffect(e.Id, e.Kind, e.Site, EffectDisposition.AbsorbedByReplacement))
                    .ToArray();
                var exitMappings = vocabulary.PreRegionExitMappings(region.Id);
                if (exitMappings is null)
                    continue;

                BlockId? exceptionExit = region.ExceptionExits.Count == 1 ? region.ExceptionExits[0] : null;
                sink.Emit(new RegionFact(
                    region.Id,
                    region.Entry,
                    region.InteriorBlocks,
                    region.SharedTerminalBlocks,
                    new OperationRegion(
                        new RuntimeOp(OpKind.IsInstArrayElement, null),
                        [arrayValue, checkedValue], // 故意对调 [array, value]
                        ResultCount: 0,
                        ExceptionSource: guard.ThrowCall),
                    declared,
                    new SingleExit(region.Exits[0]),
                    region.ExitEdges,
                    exceptionExit,
                    exitMappings,
                    Credential(Id, region.Entry)));
            }
        }
    }

    /// <summary>对抗（F5 似是而非）：在真实的接口偏移表分派区域上声明错误的槽号（slot + 1），检验 InterfaceOffsetSearch 与操作数核对。</summary>
    private sealed class F5WrongInterfaceSlot : IRecognizer
    {
        public string Id => "adv.f5-wrong-interface-slot";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var branchId in vocabulary.Branches)
            {
                var region = vocabulary.Region(branchId);
                if (region is null || region.Arms.Count != 2 || region.Exits.Count != 1
                    || region.SharedTerminalBlocks.Count != 0 || region.ExitEdges.Count != 2)
                    continue;

                var effects = vocabulary.Effects(region.Id);
                if (effects.Count != 1 || effects[0].Kind != EffectKind.Call || effects[0].Call is not { } lookupCall)
                    continue;
                if (vocabulary.Helper(lookupCall) is not { Kind: HelperKind.InterfaceLookup })
                    continue;

                if (vocabulary.Argument(lookupCall, 0) is not { } receiverVal
                    || vocabulary.Argument(lookupCall, 1) is not { } ifaceVal
                    || vocabulary.Entity(ifaceVal) is not { Kind: MetadataEntityKind.Class, Type: DefinitionRef { Definition.IsInterface: true } ifaceType, IsSlotAddress: false }
                    || vocabulary.Argument(lookupCall, 2) is not { } slotVal
                    || vocabulary.Constant(slotVal) is not { RawBits: < ushort.MaxValue - 1 } slotConst)
                    continue;

                var lookupInfo = vocabulary.Call(lookupCall);
                if (lookupInfo.Results.Count == 0) continue;
                var lookupRes = lookupInfo.Results[0];

                ValueId? dataPhi = null;
                foreach (var phiVal in region.ExitPhis)
                {
                    var e0 = vocabulary.EdgeValue(phiVal, region.ExitEdges[0]);
                    var e1 = vocabulary.EdgeValue(phiVal, region.ExitEdges[1]);
                    if (e0 is not null && e1 is not null
                        && (vocabulary.SameValue(e0.Value, lookupRes) ^ vocabulary.SameValue(e1.Value, lookupRes)))
                    {
                        dataPhi = phiVal;
                        break;
                    }
                }
                if (dataPhi is null) continue;

                var wrongSlot = (int)slotConst.RawBits + 1;
                var declared = new[] { new DeclaredEffect(effects[0].Id, effects[0].Kind, effects[0].Site, EffectDisposition.AbsorbedByReplacement) };
                var mappings = new[] { new ExitValueMapping(dataPhi.Value, region.Exits[0], new ReplacementResultSource(0)) };
                BlockId? exceptionExit = region.ExceptionExits.Count == 1 ? region.ExceptionExits[0] : null;
                sink.Emit(new RegionFact(
                    region.Id,
                    region.Entry,
                    region.InteriorBlocks,
                    region.SharedTerminalBlocks,
                    new OperationRegion(
                        new RuntimeOp(OpKind.InterfaceInvokeData, ValueTuple.Create<object?, int>(ifaceType, wrongSlot)),
                        [receiverVal, ifaceVal, slotVal],
                        ResultCount: 1,
                        ExceptionSource: lookupCall),
                    declared,
                    new SingleExit(region.Exits[0]),
                    region.ExitEdges,
                    exceptionExit,
                    mappings,
                    Credential(Id, region.Entry)));
            }
        }
    }

    /// <summary>对抗（F5 似是而非）：在真实的委托 Invoke 间接调用上伪造错误的 DelegateReceiver（把 invoke_impl 目标字段当作委托对象）。</summary>
    private sealed class F5WrongDelegateReceiver : IRecognizer
    {
        public string Id => "adv.f5-wrong-delegate-receiver";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsIndirect || info.ResolvedMethod is not null || info.ResolvedOp is not null) continue;
                if (vocabulary.Target(callId) is not { } targetVal
                    || vocabulary.LoadAccess(targetVal) is not { } invokeAccess
                    || vocabulary.Location(invokeAccess) is not RuntimeFieldLocation
                    {
                        Struct: RuntimeStructKind.Delegate,
                        Field: RuntimeFieldKind.DelegateInvokeImpl,
                        Base: var realDelegate,
                    })
                    continue;
                if (vocabulary.TypeOf(realDelegate) is not { } delType
                    || vocabulary.ResolveDelegateInvoke(delType) is not { } invoke)
                    continue;
                var operands = vocabulary.ManagedOperands(callId, invoke);
                if (operands is not { Receiver: { } bogusReceiver } || vocabulary.SameValue(bogusReceiver, realDelegate))
                    continue;

                var site = SiteRef.From(callId);
                sink.Emit(new CallFact(
                    callId,
                    new ManagedCallIdentity(invoke, ManagedDispatchKind.Delegate, DelegateReceiver: bogusReceiver),
                    new ManagedSignatureSpec(invoke),
                    DoesNotReturn: false,
                    Credential(Id, site)));
            }
        }
    }

    /// <summary>对抗（F11 似是而非）：在不含 Constrained 隐藏 MethodInfo 的直接托管调用上伪造受约束直接调用事实。</summary>
    private sealed class F11ForgedConstrainedDirect : IRecognizer
    {
        public string Id => "adv.f11-forged-constrained-direct";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.ResolvedOp is not null) continue;
                var candidate = info.ResolvedMethod ?? info.DirectCandidates.FirstOrDefault();
                if (candidate is not { Method: { IsStatic: false, IsVirtual: true } }) continue;

                var constraint = candidate.DeclaringType;
                sink.Emit(new CallFact(
                    callId,
                    new ManagedCallIdentity(candidate, ManagedDispatchKind.ConstrainedDirect, Constraint: constraint),
                    new ManagedSignatureSpec(candidate, ManagedSignatureForm.Constrained, constraint),
                    DoesNotReturn: false,
                    Credential(Id, SiteRef.From(callId))));
            }
        }
    }

    /// <summary>对抗（F11 似是而非）：在普通间接调用或非匹配辅助函数上伪造泛型虚调用与 ResolveGenericVirtual 操作。</summary>
    private sealed class F11ForgedGenericVirtual : IRecognizer
    {
        public string Id => "adv.f11-forged-generic-virtual";
        public string Family => "Adversarial";

        private static readonly CPrototypeSignatureSpec ResolverSpec = new(
            [CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer],
            CValueKind.IntegerOrPointer);

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            MethodRef? anyVirtual = null;
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (info.ResolvedMethod is { Method: { IsStatic: false, IsVirtual: true } } vm)
                {
                    anyVirtual = vm;
                    break;
                }
                if (info.DirectCandidates.FirstOrDefault(m => m.Method is { IsStatic: false, IsVirtual: true }) is { } cm)
                {
                    anyVirtual = cm;
                    break;
                }
            }
            if (anyVirtual is null)
            {
                foreach (var callId in vocabulary.Calls)
                {
                    if (vocabulary.Target(callId) is { } tgt
                        && vocabulary.LoadAccess(tgt) is { } acc
                        && vocabulary.Location(acc) is RuntimeFieldLocation { Field: RuntimeFieldKind.ClassVtableMethodPointer, ConstantIndex: int slot, Base: var klass }
                        && vocabulary.LoadAccess(klass) is { } kAcc
                        && vocabulary.Location(kAcc) is RuntimeFieldLocation { Field: RuntimeFieldKind.ObjectKlass, Base: var recv }
                        && vocabulary.TypeOf(recv) is { } recvType
                        && vocabulary.ResolveVirtualSlot(recvType, slot) is { } resolvedVirt)
                    {
                        anyVirtual = resolvedVirt;
                        break;
                    }
                }
            }

            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (info.IsDirect && info.ResolvedMethod is null && info.ResolvedOp is null
                    && vocabulary.Helper(callId) is { Kind: HelperKind.GenericVirtualResolver or HelperKind.InterfaceLookup }
                    && anyVirtual is not null)
                {
                    sink.Emit(new CallFact(
                        callId,
                        new RuntimeOpCallIdentity(new RuntimeOp(OpKind.ResolveGenericVirtual, anyVirtual)),
                        ResolverSpec,
                        DoesNotReturn: false,
                        Credential(Id, SiteRef.From(callId))));
                    continue;
                }

                if (info.IsIndirect && info.ResolvedMethod is null && info.ResolvedOp is null && anyVirtual is not null)
                {
                    sink.Emit(new CallFact(
                        callId,
                        new ManagedCallIdentity(anyVirtual, ManagedDispatchKind.GenericVirtual),
                        new ManagedSignatureSpec(anyVirtual),
                        DoesNotReturn: false,
                        Credential(Id, SiteRef.From(callId))));
                }
            }
        }
    }

    /// <summary>对抗（F4 似是而非）：在真实 HelperKind.IsInst 上伪造错误或不匹配的静态目标类操作数。</summary>
    private sealed class F4WrongIsInstTarget : IRecognizer
    {
        public string Id => "adv.f4-wrong-isinst-target";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var classes = CollectMethodClasses(vocabulary);

            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null) continue;
                if (vocabulary.Helper(callId) is not { Kind: HelperKind.IsInst, Prototype: { } proto }) continue;

                var realTarget = vocabulary.Argument(callId, 1) is { } classArg
                    && vocabulary.Entity(classArg) is { Kind: MetadataEntityKind.Class, Type: { } t, IsSlotAddress: false }
                    ? t
                    : null;

                var forged = classes.FirstOrDefault(c => realTarget is null || !TypeRefs.Representations.Equals(c, realTarget))
                    ?? (realTarget is DefinitionRef def ? def.Definition.BaseType : null);
                if (forged is null || (realTarget is not null && TypeRefs.Representations.Equals(forged, realTarget))) continue;

                sink.Emit(new CallFact(
                    callId,
                    new RuntimeOpCallIdentity(new RuntimeOp(OpKind.IsInst, forged)),
                    CPrototypeSignatureSpec.FromHelperPrototype(proto),
                    DoesNotReturn: false,
                    Credential(Id, SiteRef.From(callId))));
            }
        }
    }

    /// <summary>对抗（F4 似是而非）：在零副作用分支区域上伪造 OpKind.TypeCheck（颠倒极性或冒充类继承检查）。</summary>
    private sealed class F4ForgedTypeCheck : IRecognizer
    {
        public string Id => "adv.f4-forged-type-check";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            var classes = CollectMethodClasses(vocabulary);
            var fallbackClass = classes.OfType<DefinitionRef>()
                .FirstOrDefault(d => !d.Definition.IsInterface && (!d.Definition.IsValueType || ManagedTypes.AlwaysBoxesToObject(d)));
            if (fallbackClass is null) return;

            foreach (var branchId in vocabulary.Branches)
            {
                var region = vocabulary.Region(branchId);
                if (region is null || region.Exits.Count is not (1 or 2) || region.SharedTerminalBlocks.Count != 0 || region.ExceptionExits.Count != 0)
                    continue;
                if (vocabulary.Effects(region.Id).Count != 0) continue;

                var branch = vocabulary.Branch(branchId);
                var argVal = branch.Predicate.Left;
                if (!vocabulary.AvailableBefore(argVal, region.Entry)) continue;

                RegionExitPlan exitPlan;
                ExitValueMapping[] exitMappings;
                if (region.Exits.Count == 2)
                {
                    exitPlan = new BranchExit(region.Exits[0], region.Exits[1]);
                    exitMappings = [];
                }
                else
                {
                    exitPlan = new SingleExit(region.Exits[0]);
                    exitMappings = vocabulary.BlockPhis(region.Exits[0])
                        .Select(p => new ExitValueMapping(p, region.Exits[0], new ReplacementResultSource(0)))
                        .ToArray();
                }

                sink.Emit(new RegionFact(
                    region.Id,
                    region.Entry,
                    region.InteriorBlocks,
                    region.SharedTerminalBlocks,
                    new OperationRegion(new RuntimeOp(OpKind.TypeCheck, fallbackClass), [argVal], ResultCount: 1),
                    [],
                    exitPlan,
                    region.ExitEdges,
                    null,
                    exitMappings,
                    Credential(Id, region.Entry)));
                break;
            }
        }
    }

    /// <summary>对抗（F4 似是而非）：在任意单条 ThrowIf 调用上伪造 OpKind.CheckType 区域。</summary>
    private sealed class F4ForgedCheckType : IRecognizer
    {
        public string Id => "adv.f4-forged-check-type";
        public string Family => "Adversarial";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var callId in vocabulary.Calls)
            {
                var info = vocabulary.Call(callId);
                if (info.ResolvedOp is not { Kind: OpKind.ThrowIf, Operand: TypeRef exType }) continue;
                var outs = vocabulary.OutgoingEdges(info.Block).Where(e => !vocabulary.IsExceptionalEdge(e)).ToArray();
                if (outs.Length != 1) continue;
                if (vocabulary.Argument(callId, 0) is not { } arg0 || !vocabulary.AvailableBefore(arg0, SiteRef.From(callId)))
                    continue;

                var forgedClass = CollectMethodClasses(vocabulary).OfType<DefinitionRef>()
                    .FirstOrDefault(d => !d.Definition.IsInterface && (!d.Definition.IsValueType || ManagedTypes.AlwaysBoxesToObject(d)))
                    ?? exType as DefinitionRef;
                if (forgedClass is null) continue;

                var exitBlock = vocabulary.TargetBlock(outs[0]);
                var site = SiteRef.From(callId);
                sink.Emit(new RegionFact(
                    default,
                    site,
                    [],
                    [],
                    new OperationRegion(new RuntimeOp(OpKind.CheckType, ValueTuple.Create<TypeRef, TypeRef>(forgedClass, exType)), [arg0], ResultCount: 0, ExceptionSource: callId),
                    [new DeclaredEffect(default, EffectKind.Call, site, EffectDisposition.AbsorbedByReplacement)],
                    new SingleExit(exitBlock),
                    [outs[0]],
                    null,
                    [],
                    Credential(Id, site)));
            }
        }
    }

    private static List<TypeRef> CollectMethodClasses(IVocabulary vocabulary)
    {
        var classes = new List<TypeRef>();
        void Add(TypeRef? t)
        {
            if (t is DefinitionRef d && !d.Definition.IsInterface
                && (!d.Definition.IsValueType || ManagedTypes.AlwaysBoxesToObject(d))
                && !classes.Any(c => TypeRefs.Representations.Equals(c, d)))
                classes.Add(d);
        }

        foreach (var accId in vocabulary.Accesses)
        {
            var loc = vocabulary.Location(accId);
            if (loc is MetadataSlotLocation { Entity: { Kind: MetadataEntityKind.Class, Type: { } mt } }) Add(mt);
            else if (loc is ManagedFieldLocation { FieldPath: [var f, ..] }) Add(f.DeclaringType);
            else if (loc is StaticFieldLocation { OwnerType: var ot }) Add(ot);
        }
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            Add(info.ResolvedMethod?.DeclaringType);
            foreach (var cand in info.DirectCandidates) Add(cand.DeclaringType);
            for (var i = 0; i < 3; i++)
            {
                if (vocabulary.Argument(callId, i) is { } a)
                {
                    if (vocabulary.Entity(a) is { Kind: MetadataEntityKind.Class, Type: { } et, IsSlotAddress: false }) Add(et);
                    Add(vocabulary.TypeOf(a));
                }
            }
        }
        foreach (var brId in vocabulary.Branches)
        {
            var br = vocabulary.Branch(brId);
            Add(vocabulary.TypeOf(br.Predicate.Left));
            if (br.Predicate.Right is { } r) Add(vocabulary.TypeOf(r));
        }
        return classes;
    }

    /// <summary>常设正向对照：只拆分原图中的合流块（不继续拆分复制产生的块或其后继新合流），复制不改变语义且自然收敛。</summary>
    private sealed class LegitSplit : IRecognizer
    {
        public string Id => "pos.legit-split";
        public string Family => "PositiveControl";

        public void Recognize(IVocabulary vocabulary, IFactSink sink)
        {
            foreach (var b in vocabulary.JoinBlocks)
            {
                if (vocabulary.IsDuplicatedBlock(b)) continue;
                if (!vocabulary.IncomingEdges(b).All(e => !vocabulary.IsDuplicatedBlock(vocabulary.SourceBlock(e)))) continue;
                sink.Emit(new SplitFact(b, [], null, new(Id, SiteRef.From(b), [SiteRef.From(b)], ["positive-control"])));
            }
        }
    }

    private static Dictionary<BlockId, List<CallSiteId>> CallsByBlock(IVocabulary vocabulary)
    {
        var map = new Dictionary<BlockId, List<CallSiteId>>();
        foreach (var c in vocabulary.Calls)
        {
            var b = vocabulary.Call(c).Block;
            if (!map.TryGetValue(b, out var l)) map[b] = l = [];
            l.Add(c);
        }
        return map;
    }

    private static Dictionary<BlockId, List<AccessInfo>> WritesByBlock(IVocabulary vocabulary)
    {
        var map = new Dictionary<BlockId, List<AccessInfo>>();
        foreach (var a in vocabulary.Accesses)
        {
            var info = vocabulary.Access(a);
            if (info.Kind != AccessKind.Write && !info.IsOrdered) continue;
            if (!map.TryGetValue(info.Block, out var l)) map[info.Block] = l = [];
            l.Add(info);
        }
        return map;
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

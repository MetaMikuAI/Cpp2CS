using Cpp2CS.Ir;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Kernel.Spine;

/// <summary>
/// 单入口控制流区域与可观察效果的通用图论提取器（设计图纸 6.5 的 Region 与 Effects 查询）。
/// 完全基于主图 G 的支配树与后继关系，不依赖任何具体模板形态；
/// 与 <see cref="FactApplier"/> 保持一致的区域结构不变量与效果归纳规则。
/// </summary>
internal static class RegionAnalyzer
{
    private const int MaxRegionBlocks = 64;

    public static RegionInfo? ComputeBranchRegion(BranchSiteId branchId, AnalysisSnapshot snapshot, bool paired = false)
    {
        var index = snapshot.Index;
        if (!index.IsValid(branchId)) return null;

        var br = index.Branch(branchId);
        var entryG = br.GraphBlock;
        var entryStmtIdx = entryG.Statements.Count - 1;
        if (entryStmtIdx < 0 || entryG.Statements[entryStmtIdx] is not Branch) return null;

        var trueRec = index.Edge(br.TrueEdge);
        var falseRec = index.Edge(br.FalseEdge);
        var trueG = trueRec.ToG;
        var falseG = falseRec.ToG;
        if (ReferenceEquals(trueG, falseG)) return null;

        var graphG = snapshot.GraphG;
        var domG = snapshot.DominatorsG;

        Block? joinG = null;
        HashSet<Block>? armTInt = null, armTShared = null;
        HashSet<Block>? armFInt = null, armFShared = null;
        bool armTDirect = false, armFDirect = false;
        bool armTThrows = false, armFThrows = false;

        // 双出口查询单独截取两臂，不把出口之后可能存在的共同汇合点当成区域边界。
        if (paired)
        {
            bool IsArm(Block arm) => arm.Predecessors.Count == 1 && arm.Predecessors[0] == entryG
                && arm.Handler is null && arm.Statements.LastOrDefault() is Branch terminal && arm.HasBranchSuccessors(terminal)
                && arm.Successors[0] != arm.Successors[1]
                && arm.Successors.All(b => b != entryG && b != trueG && b != falseG);
            if (entryG.Handler is not null || !IsArm(trueG) || !IsArm(falseG)
                || !trueG.Successors.All(falseG.Successors.Contains)) return null;
            armTInt = [trueG];
            armFInt = [falseG];
            armTShared = [];
            armFShared = [];
        }
        // 1. 先检查纯非对称菱形（一臂无内部终结块且独占汇合到另一臂，含汇合出口自身仅抛出的情况如无条件抛出方法前的元数据守卫）
        else if (TryCollectArmToTarget(trueG, entryG, falseG, graphG, domG, out var pureTInt, out var pureTShared)
            && pureTShared.Count == 0 && !pureTInt.Any(b => b.NormalSuccessorCount == 0))
        {
            joinG = falseG;
            armTInt = pureTInt;
            armTShared = pureTShared;
            armFInt = [];
            armFShared = [];
            armFDirect = true;
        }
        else if (TryCollectArmToTarget(falseG, entryG, trueG, graphG, domG, out var pureFInt, out var pureFShared)
            && pureFShared.Count == 0 && !pureFInt.Any(b => b.NormalSuccessorCount == 0))
        {
            joinG = trueG;
            armFInt = pureFInt;
            armFShared = pureFShared;
            armTInt = [];
            armTShared = [];
            armTDirect = true;
        }
        else
        {
            // 2. 再检查单侧仅抛出（无正常出口）的守卫形态
            var trueThrows = TryCollectThrowOnlyArm(trueG, entryG, falseG, graphG, domG, out var trueThrowInt, out var trueThrowShared);
            var falseThrows = TryCollectThrowOnlyArm(falseG, entryG, trueG, graphG, domG, out var falseThrowInt, out var falseThrowShared);

            if (trueThrows && !falseThrows)
            {
                joinG = falseG;
                armTInt = trueThrowInt;
                armTShared = trueThrowShared;
                armTThrows = true;
                armFInt = [];
                armFShared = [];
                armFDirect = true;
            }
            else if (falseThrows && !trueThrows)
            {
                joinG = trueG;
                armFInt = falseThrowInt;
                armFShared = falseThrowShared;
                armFThrows = true;
                armTInt = [];
                armTShared = [];
                armTDirect = true;
            }
            else if (trueThrows == falseThrows)
            {
                // 3. 含共享终结块的非对称菱形或对称双臂菱形
                if (TryCollectArmToTarget(trueG, entryG, falseG, graphG, domG, out var tInt, out var tShared))
                {
                    joinG = falseG;
                    armTInt = tInt;
                    armTShared = tShared;
                    armFInt = [];
                    armFShared = [];
                    armFDirect = true;
                }
                else if (TryCollectArmToTarget(falseG, entryG, trueG, graphG, domG, out var fInt, out var fShared))
                {
                    joinG = trueG;
                    armFInt = fInt;
                    armFShared = fShared;
                    armTInt = [];
                    armTShared = [];
                    armTDirect = true;
                }
                else if (TryCollectSymmetricDiamond(trueG, falseG, entryG, graphG, domG,
                    out var symJoin, out var stInt, out var stShared, out var sfInt, out var sfShared))
                {
                    joinG = symJoin;
                    armTInt = stInt;
                    armTShared = stShared;
                    armFInt = sfInt;
                    armFShared = sfShared;
                }
                else if (TryCollectTwoExitShortCircuit(trueG, falseG, entryG, graphG, domG, out var scArmIsTrue, out var scInt))
                {
                    joinG = null;
                    if (scArmIsTrue)
                    {
                        armTInt = scInt;
                        armTShared = [];
                        armFInt = [];
                        armFShared = [];
                        armFDirect = true;
                    }
                    else
                    {
                        armFInt = scInt;
                        armFShared = [];
                        armTInt = [];
                        armTShared = [];
                        armTDirect = true;
                    }
                }
                else
                {
                    return null;
                }
            }
            else
            {
                return null;
            }
        }

        var interiorG = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        interiorG.UnionWith(armTInt!);
        interiorG.UnionWith(armFInt!);

        var sharedG = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        sharedG.UnionWith(armTShared!);
        sharedG.UnionWith(armFShared!);

        // 双臂不得把同一块既当内部块又当共享块，且所有内部块必须满足无外部前驱的单入口不变量
        if (interiorG.Overlaps(sharedG) || interiorG.Contains(entryG) || sharedG.Contains(entryG))
            return null;
        var ownedG = new HashSet<Block>(interiorG, ReferenceEqualityComparer.Instance) { entryG };
        foreach (var b in interiorG)
        {
            if (ReferenceEquals(b, graphG.EntryBlock) || !domG.Dominates(entryG.Index, b.Index))
                return null;
            if (b.Predecessors.Any(p => !ownedG.Contains(p)))
                return null;
        }
        foreach (var s in sharedG)
        {
            if (s.NormalSuccessors.Any(n => !sharedG.Contains(n)))
                return null;
        }

        // 收集正常出口与异常出口边
        var exitEdges = new List<EdgeId>();
        var exitBlocksG = new List<Block>();
        var exitBlockSet = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var exEdges = new List<EdgeId>();
        var exBlocksG = new List<Block>();
        var exBlockSet = new HashSet<Block>(ReferenceEqualityComparer.Instance);

        void CollectExits(Block b, bool isShared)
        {
            if (!index.TryGetGraphBlockId(b, out var bid)) return;
            foreach (var eid in index.OutgoingEdges(bid))
            {
                var er = index.Edge(eid);
                if (er.IsExceptional)
                {
                    if (!interiorG.Contains(er.ToG))
                    {
                        exEdges.Add(eid);
                        if (exBlockSet.Add(er.ToG)) exBlocksG.Add(er.ToG);
                    }
                }
                else if (!isShared && !interiorG.Contains(er.ToG) && !sharedG.Contains(er.ToG))
                {
                    exitEdges.Add(eid);
                    if (exitBlockSet.Add(er.ToG)) exitBlocksG.Add(er.ToG);
                }
            }
        }

        CollectExits(entryG, isShared: false);
        foreach (var b in interiorG) CollectExits(b, isShared: false);
        foreach (var s in sharedG) CollectExits(s, isShared: true);

        if (joinG is not null && (exitBlocksG.Count != 1 || !ReferenceEquals(exitBlocksG[0], joinG)))
            return null;
        if (joinG is null && exitBlocksG.Count != 2)
            return null;

        // 收集出口 φ 与逃逸定义
        var exitPhis = new List<ValueId>();
        foreach (var exG in exitBlocksG)
        {
            foreach (var stmt in exG.Statements)
            {
                if (stmt is not Phi phi) break;
                exitPhis.Add(index.InternValue(snapshot.Values.Of(phi.Target)));
            }
        }

        var escapingValues = CollectEscapingValues(entryG, entryStmtIdx, interiorG, exitEdges, snapshot);

        var wholeId = index.AllocateRegionId();
        var armTId = index.AllocateRegionId();
        var armFId = index.AllocateRegionId();

        var entrySite = SiteRef.From(branchId);
        var entryBlockId = br.BlockId;
        var exitBlockIds = exitBlocksG.Select(b => index.TryGetGraphBlockId(b, out var id) ? id : default).ToArray();
        var exBlockIds = exBlocksG.Select(b => index.TryGetGraphBlockId(b, out var id) ? id : default).ToArray();
        var interiorIds = interiorG.OrderBy(b => b.Index).Select(b => index.TryGetGraphBlockId(b, out var id) ? id : default).ToArray();
        var sharedIds = sharedG.OrderBy(b => b.Index).Select(b => index.TryGetGraphBlockId(b, out var id) ? id : default).ToArray();

        BlockId? trueDirectExitId = armTDirect && index.TryGetGraphBlockId(trueG, out var tdId) ? tdId : null;
        BlockId? falseDirectExitId = armFDirect && index.TryGetGraphBlockId(falseG, out var fdId) ? fdId : null;
        var arms = new[]
        {
            new RegionArm(br.TrueEdge, armTId, armTDirect, trueDirectExitId, armTThrows),
            new RegionArm(br.FalseEdge, armFId, armFDirect, falseDirectExitId, armFThrows),
        };

        var wholeInfo = new RegionInfo(
            wholeId,
            entrySite,
            entryBlockId,
            interiorIds,
            sharedIds,
            arms,
            exitBlockIds,
            exitEdges,
            exBlockIds,
            exEdges,
            exitPhis,
            escapingValues);

        index.RegisterRegion(new RegionRecord(wholeId, wholeId, wholeInfo, entryG, entryStmtIdx, interiorG, sharedG, IsWholeBranchRegion: true));
        RegisterArmRegion(armTId, wholeId, br.TrueEdge, entryG, entryStmtIdx, armTInt!, armTShared!, trueDirectExitId, snapshot);
        RegisterArmRegion(armFId, wholeId, br.FalseEdge, entryG, entryStmtIdx, armFInt!, armFShared!, falseDirectExitId, snapshot);

        return wholeInfo;
    }

    public static IReadOnlyList<RegionEffect> GetOrComputeEffects(RegionId regionId, AnalysisSnapshot snapshot)
    {
        var index = snapshot.Index;
        if (!index.IsValid(regionId)) return [];
        if (index.TryGetRegionEffects(regionId, out var cached)) return cached;

        var rec = index.Region(regionId);
        var result = new List<RegionEffect>();

        void ScanBlock(Block blockG, int startIdx)
        {
            if (!index.TryGetGraphBlockId(blockG, out var blockId)) return;
            var writeOrdinals = new Dictionary<ulong, int>();
            var readOrdinals = new Dictionary<ulong, int>();

            for (var i = 0; i < blockG.Statements.Count; i++)
            {
                var stmt = blockG.Statements[i];
                var inRegion = i >= startIdx;

                if (stmt is Store st)
                {
                    if (snapshot.UnescapedFrameStores.ContainsKey((blockG, i)))
                        continue;

                    var ord = writeOrdinals.GetValueOrDefault(st.Address);
                    writeOrdinals[st.Address] = ord + 1;
                    if (!inRegion) continue;

                    var stableKey = StableSiteKey.ForAccess(blockG, st.Address, ord, AccessKind.Write);
                    var accessRec = index.FindAccessByKey(stableKey);
                    var site = accessRec is not null ? SiteRef.From(accessRec.Id) : SiteRef.From(blockId);
                    var eff = new RegionEffect(default, EffectKind.MemoryWrite, site, blockId, Access: accessRec?.Id);
                    var eid = index.AddEffect(regionId, rec.ParentBranchRegion, eff, stableKey);
                    result.Add(eff with { Id = eid });
                }
                else if (stmt is OrderedAccess oa)
                {
                    var isWrite = oa.Stored is not null;
                    var dict = isWrite ? writeOrdinals : readOrdinals;
                    var ord = dict.GetValueOrDefault(oa.Address);
                    dict[oa.Address] = ord + 1;
                    if (!inRegion) continue;

                    var accessKind = isWrite ? AccessKind.Write : AccessKind.Read;
                    var stableKey = StableSiteKey.ForAccess(blockG, oa.Address, ord, accessKind);
                    var accessRec = index.FindAccessByKey(stableKey);
                    var site = accessRec is not null ? SiteRef.From(accessRec.Id) : SiteRef.From(blockId);
                    var eff = new RegionEffect(
                        default,
                        EffectKind.OrderedAccess,
                        site,
                        blockId,
                        Access: accessRec?.Id,
                        OrderedKind: isWrite ? OrderedAccessKind.Store : OrderedAccessKind.Load);
                    var eid = index.AddEffect(regionId, rec.ParentBranchRegion, eff, stableKey);
                    result.Add(eff with { Id = eid });
                }
                else if (stmt is Call call)
                {
                    if (!inRegion) continue;
                    var stableKey = StableSiteKey.ForCall(call.Site, call.Address);
                    var callRec = index.FindCallBySite(call.Site);
                    var site = callRec is not null ? SiteRef.From(callRec.Id) : SiteRef.From(blockId);
                    var mayThrow = blockG.Handler is not null || call.DoesNotReturn;
                    var eff = new RegionEffect(
                        default,
                        EffectKind.Call,
                        site,
                        blockId,
                        Call: callRec?.Id,
                        MayThrow: mayThrow,
                        DoesNotReturn: call.DoesNotReturn);
                    var eid = index.AddEffect(regionId, rec.ParentBranchRegion, eff, stableKey);
                    result.Add(eff with { Id = eid });
                }
                else if (stmt is Fence)
                {
                    if (!inRegion) continue;
                    var stableKey = StableSiteKey.ForBlock(blockG);
                    var eff = new RegionEffect(default, EffectKind.OrderedAccess, SiteRef.From(blockId), blockId, OrderedKind: OrderedAccessKind.Fence);
                    var eid = index.AddEffect(regionId, rec.ParentBranchRegion, eff, stableKey);
                    result.Add(eff with { Id = eid });
                }
                else if (stmt is Opaque or Trap or IndirectJump { Targets.Length: 0 } or CatchEntry or Rethrow or ContinueUnwind)
                {
                    if (!inRegion) continue;
                    var stableKey = StableSiteKey.ForBlock(blockG);
                    var eff = new RegionEffect(default, EffectKind.Unmodeled, SiteRef.From(blockId), blockId);
                    var eid = index.AddEffect(regionId, rec.ParentBranchRegion, eff, stableKey);
                    result.Add(eff with { Id = eid });
                }
            }
        }

        if (rec.IsWholeBranchRegion)
            ScanBlock(rec.EntryBlockG, rec.EntryStmtIndexG);
        foreach (var b in rec.InteriorBlocksG.OrderBy(b => b.Index))
            ScanBlock(b, 0);
        foreach (var s in rec.SharedTerminalBlocksG.OrderBy(b => b.Index))
            ScanBlock(s, 0);

        index.SetRegionEffects(regionId, result);
        return result;
    }

    private static void RegisterArmRegion(
        RegionId armId,
        RegionId parentWholeId,
        EdgeId armEdge,
        Block entryG,
        int entryStmtIdx,
        HashSet<Block> armInteriorG,
        HashSet<Block> armSharedG,
        BlockId? directExitId,
        AnalysisSnapshot snapshot)
    {
        var index = snapshot.Index;
        var entryBlockId = index.TryGetGraphBlockId(entryG, out var eid) ? eid : default;
        var intIds = armInteriorG.OrderBy(b => b.Index).Select(b => index.TryGetGraphBlockId(b, out var id) ? id : default).ToArray();
        var shIds = armSharedG.OrderBy(b => b.Index).Select(b => index.TryGetGraphBlockId(b, out var id) ? id : default).ToArray();
        var exits = directExitId is { } d ? new[] { d } : Array.Empty<BlockId>();
        var info = new RegionInfo(
            armId,
            SiteRef.From(entryBlockId),
            entryBlockId,
            intIds,
            shIds,
            [],
            exits,
            directExitId is not null ? [armEdge] : [],
            [],
            [],
            [],
            []);
        index.RegisterRegion(new RegionRecord(armId, parentWholeId, info, entryG, entryStmtIdx, armInteriorG, armSharedG, IsWholeBranchRegion: false));
    }

    private static bool TryCollectThrowOnlyArm(
        Block startG,
        Block entryG,
        Block otherTargetG,
        MachineFunction graphG,
        Dominators domG,
        out HashSet<Block> interiorG,
        out HashSet<Block> sharedG)
    {
        interiorG = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        sharedG = new HashSet<Block>(ReferenceEqualityComparer.Instance);

        var visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var queue = new Queue<Block>();
        queue.Enqueue(startG);

        while (queue.Count > 0)
        {
            var b = queue.Dequeue();
            if (!visited.Add(b)) continue;
            if (visited.Count > MaxRegionBlocks) return false;
            if (ReferenceEquals(b, entryG) || ReferenceEquals(b, otherTargetG) || ReferenceEquals(b, graphG.EntryBlock))
                return false;
            if (HasFunctionExitStatement(b))
                return false;

            foreach (var succ in b.NormalSuccessors)
                queue.Enqueue(succ);
        }

        if (visited.Count == 0) return false;
        // 至少包含一个无正常出边的终结块（典型为不返回抛出调用）
        if (!visited.Any(b => b.NormalSuccessorCount == 0))
            return false;

        return PartitionVisitedBlocks(visited, entryG, stopAtG: null, graphG.Blocks.Count, domG, interiorG, sharedG);
    }

    private static bool TryCollectArmToTarget(
        Block startG,
        Block entryG,
        Block targetG,
        MachineFunction graphG,
        Dominators domG,
        out HashSet<Block> interiorG,
        out HashSet<Block> sharedG)
    {
        interiorG = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        sharedG = new HashSet<Block>(ReferenceEqualityComparer.Instance);

        var visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var queue = new Queue<Block>();
        var reachedTarget = false;
        queue.Enqueue(startG);

        while (queue.Count > 0)
        {
            var b = queue.Dequeue();
            if (ReferenceEquals(b, targetG))
            {
                reachedTarget = true;
                continue;
            }
            if (!visited.Add(b)) continue;
            if (visited.Count > MaxRegionBlocks) return false;
            if (ReferenceEquals(b, entryG) || ReferenceEquals(b, graphG.EntryBlock))
                return false;
            if (HasFunctionExitStatement(b))
                return false;

            foreach (var succ in b.NormalSuccessors)
                queue.Enqueue(succ);
        }

        if (!reachedTarget || visited.Count == 0) return false;
        return PartitionVisitedBlocks(visited, entryG, targetG, graphG.Blocks.Count, domG, interiorG, sharedG);
    }

    private static bool TryCollectSymmetricDiamond(
        Block trueG,
        Block falseG,
        Block entryG,
        MachineFunction graphG,
        Dominators domG,
        out Block? joinG,
        out HashSet<Block> tInt,
        out HashSet<Block> tShared,
        out HashSet<Block> fInt,
        out HashSet<Block> fShared)
    {
        joinG = null;
        tInt = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        tShared = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        fInt = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        fShared = new HashSet<Block>(ReferenceEqualityComparer.Instance);

        var reachT = CollectReachableWithDistance(trueG, entryG, MaxRegionBlocks);
        var reachF = CollectReachableWithDistance(falseG, entryG, MaxRegionBlocks);
        var common = reachT.Keys
            .Where(b => reachF.ContainsKey(b) && !ReferenceEquals(b, trueG) && !ReferenceEquals(b, falseG) && !ReferenceEquals(b, entryG))
            .OrderBy(b => reachT[b] + reachF[b])
            .ThenBy(b => b.Index)
            .ToList();

        foreach (var cand in common)
        {
            if (TryCollectArmToTarget(trueG, entryG, cand, graphG, domG, out var ctInt, out var ctShared)
                && TryCollectArmToTarget(falseG, entryG, cand, graphG, domG, out var cfInt, out var cfShared)
                && !ctInt.Overlaps(cfInt))
            {
                joinG = cand;
                tInt = ctInt;
                tShared = ctShared;
                fInt = cfInt;
                fShared = cfShared;
                return true;
            }
        }
        // 允许双臂在区域内部合流到同一内部块（例如接口查找空表直接跳转至循环耗尽共用的慢路径块），整体仍为单入口单出口支配区域
        foreach (var cand in common)
        {
            if (TryCollectRawReachToTarget(trueG, entryG, cand, graphG, out var visT)
                && TryCollectRawReachToTarget(falseG, entryG, cand, graphG, out var visF))
            {
                var combined = new HashSet<Block>(visT, ReferenceEqualityComparer.Instance);
                combined.UnionWith(visF);
                if (combined.Count > MaxRegionBlocks) continue;
                var combInt = new HashSet<Block>(ReferenceEqualityComparer.Instance);
                var combShared = new HashSet<Block>(ReferenceEqualityComparer.Instance);
                if (PartitionVisitedBlocks(combined, entryG, cand, graphG.Blocks.Count, domG, combInt, combShared)
                    && combShared.Count == 0)
                {
                    joinG = cand;
                    tInt = new HashSet<Block>(visT.Where(combInt.Contains), ReferenceEqualityComparer.Instance);
                    tShared = new HashSet<Block>(ReferenceEqualityComparer.Instance);
                    fInt = new HashSet<Block>(visF.Where(combInt.Contains), ReferenceEqualityComparer.Instance);
                    fShared = new HashSet<Block>(ReferenceEqualityComparer.Instance);
                    return true;
                }
            }
        }
        return false;
    }

    /// <summary>
    /// 双出口短接单入口区域（例如 A &amp;&amp; B 的两级条件分支，或二级计算块与共享失败块各自通向同一合流块）：
    /// 仅在全部单出口菱形与仅抛出守卫尝试失败后调用，保持纯图论判定。
    /// </summary>
    private static bool TryCollectTwoExitShortCircuit(
        Block trueG,
        Block falseG,
        Block entryG,
        MachineFunction graphG,
        Dominators domG,
        out bool armIsTrue,
        out HashSet<Block> interiorG)
    {
        armIsTrue = false;
        interiorG = new HashSet<Block>(ReferenceEqualityComparer.Instance);

        foreach (var (isTrue, armStart, sharedExit) in new[] { (true, trueG, falseG), (false, falseG, trueG) })
        {
            if (ReferenceEquals(armStart, entryG) || ReferenceEquals(armStart, graphG.EntryBlock)
                || ReferenceEquals(armStart, sharedExit) || HasFunctionExitStatement(armStart))
                continue;
            if ((uint)armStart.Index >= (uint)graphG.Blocks.Count || !domG.Dominates(entryG.Index, armStart.Index))
                continue;
            if (armStart.Predecessors.Count == 0 || armStart.Predecessors.Any(p => !ReferenceEquals(p, entryG)))
                continue;

            // 形态 A：armStart 为二路条件分支，其中一路通向 sharedExit，另一路通向其他外部块
            if (armStart.NormalSuccessorCount == 2)
            {
                var s0 = armStart.Successors[0];
                var s1 = armStart.Successors[1];
                if (!ReferenceEquals(s0, s1) && (ReferenceEquals(s0, sharedExit) || ReferenceEquals(s1, sharedExit)))
                {
                    var other = ReferenceEquals(s0, sharedExit) ? s1 : s0;
                    if (!ReferenceEquals(other, entryG) && !ReferenceEquals(other, armStart) && !ReferenceEquals(other, sharedExit))
                    {
                        armIsTrue = isTrue;
                        interiorG.Add(armStart);
                        return true;
                    }
                }
            }

            // 形态 B：armStart 与共享失败块 sharedExit 各自唯一正常跳向同一个合流块
            if (armStart.NormalSuccessorCount == 1 && sharedExit.NormalSuccessorCount == 1)
            {
                var armNext = armStart.Successors[0];
                var sharedNext = sharedExit.Successors[0];
                if (ReferenceEquals(armNext, sharedNext)
                    && !ReferenceEquals(armNext, entryG)
                    && !ReferenceEquals(armNext, armStart)
                    && !ReferenceEquals(armNext, sharedExit))
                {
                    armIsTrue = isTrue;
                    interiorG.Add(armStart);
                    return true;
                }
            }
        }

        return false;
    }

    private static bool TryCollectRawReachToTarget(
        Block startG,
        Block entryG,
        Block targetG,
        MachineFunction graphG,
        out HashSet<Block> visited)
    {
        visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var queue = new Queue<Block>();
        var reachedTarget = false;
        queue.Enqueue(startG);

        while (queue.Count > 0)
        {
            var b = queue.Dequeue();
            if (ReferenceEquals(b, targetG))
            {
                reachedTarget = true;
                continue;
            }
            if (!visited.Add(b)) continue;
            if (visited.Count > MaxRegionBlocks) return false;
            if (ReferenceEquals(b, entryG) || ReferenceEquals(b, graphG.EntryBlock)) return false;
            if (HasFunctionExitStatement(b)) return false;
            foreach (var succ in b.NormalSuccessors)
                queue.Enqueue(succ);
        }

        return reachedTarget && visited.Count > 0;
    }

    private static Dictionary<Block, int> CollectReachableWithDistance(Block start, Block forbid, int limit)
    {
        var dist = new Dictionary<Block, int>(ReferenceEqualityComparer.Instance) { [start] = 0 };
        var queue = new Queue<Block>();
        queue.Enqueue(start);
        while (queue.Count > 0 && dist.Count < limit)
        {
            var b = queue.Dequeue();
            var d = dist[b] + 1;
            foreach (var succ in b.NormalSuccessors)
            {
                if (ReferenceEquals(succ, forbid) || dist.ContainsKey(succ)) continue;
                dist[succ] = d;
                queue.Enqueue(succ);
            }
        }
        return dist;
    }

    private static bool PartitionVisitedBlocks(
        HashSet<Block> visited,
        Block entryG,
        Block? stopAtG,
        int blockCount,
        Dominators domG,
        HashSet<Block> interiorG,
        HashSet<Block> sharedG)
    {
        // 初筛：由 entry 严格支配的块归入内部块候选
        foreach (var b in visited)
        {
            if ((uint)b.Index < (uint)blockCount && domG.Dominates(entryG.Index, b.Index))
                interiorG.Add(b);
            else
                sharedG.Add(b);
        }

        // 不动点收缩：有区域外前驱的块不能作为独占内部块，移至共享终结块候选
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var b in interiorG.ToArray())
            {
                if (b.Predecessors.Any(p => !ReferenceEquals(p, entryG) && !interiorG.Contains(p)))
                {
                    interiorG.Remove(b);
                    sharedG.Add(b);
                    changed = true;
                }
            }
        }

        // 共享终结块不得存在通向外部正常流（含 stopAtG）的正常出边
        foreach (var s in sharedG)
        {
            if (s.NormalSuccessors.Any(n => !sharedG.Contains(n)))
                return false;
        }

        // 内部块的正常出边只能留在 interiorG / sharedG 内，或落到 stopAtG
        foreach (var b in interiorG)
        {
            foreach (var n in b.NormalSuccessors)
            {
                if (!interiorG.Contains(n) && !sharedG.Contains(n) && (stopAtG is null || !ReferenceEquals(n, stopAtG)))
                    return false;
            }
        }

        return interiorG.Count > 0 || sharedG.Count > 0;
    }

    private static bool HasFunctionExitStatement(Block block)
    {
        foreach (var stmt in block.Statements)
        {
            if (stmt is Return or Call { IsTail: true } or IndirectJump { Targets.Length: 0 })
                return true;
        }
        return false;
    }

    private static List<ValueId> CollectEscapingValues(
        Block entryG,
        int entryStmtIdx,
        HashSet<Block> interiorG,
        List<EdgeId> exitEdges,
        AnalysisSnapshot snapshot)
    {
        var index = snapshot.Index;
        var owned = new HashSet<Block>(interiorG, ReferenceEqualityComparer.Instance) { entryG };
        var regionDefs = new HashSet<Variable>();
        for (var i = entryStmtIdx; i < entryG.Statements.Count; i++)
            foreach (var d in entryG.Statements[i].Definitions()) regionDefs.Add(d);
        foreach (var b in interiorG)
            foreach (var st in b.Statements)
                foreach (var d in st.Definitions()) regionDefs.Add(d);

        var result = new List<ValueId>();
        if (regionDefs.Count == 0) return result;

        var coveredPredsByExit = new Dictionary<Block, HashSet<int>>(ReferenceEqualityComparer.Instance);
        foreach (var eid in exitEdges)
        {
            var er = index.Edge(eid);
            var pi = MachineFunction.PredecessorIndex(er.FromG, er.SuccessorSlot);
            if (!coveredPredsByExit.TryGetValue(er.ToG, out var set))
                coveredPredsByExit[er.ToG] = set = [];
            if (pi >= 0) set.Add(pi);
        }

        var seen = new HashSet<ValueId>();
        foreach (var blk in snapshot.GraphG.Blocks)
        {
            if (owned.Contains(blk)) continue;
            foreach (var st in blk.Statements)
            {
                if (st is Phi phi)
                {
                    coveredPredsByExit.TryGetValue(blk, out var covered);
                    for (var k = 0; k < phi.Sources.Length; k++)
                    {
                        if (covered is not null && covered.Contains(k)) continue;
                        if (phi.Sources[k] is { } v && regionDefs.Contains(v))
                        {
                            var vid = index.InternValue(snapshot.Values.Of(v));
                            if (seen.Add(vid)) result.Add(vid);
                        }
                    }
                }
                else
                {
                    foreach (var input in st.Inputs())
                    {
                        if (regionDefs.Contains(input))
                        {
                            var vid = index.InternValue(snapshot.Values.Of(input));
                            if (seen.Add(vid)) result.Add(vid);
                        }
                    }
                }
            }
        }
        return result;
    }
}

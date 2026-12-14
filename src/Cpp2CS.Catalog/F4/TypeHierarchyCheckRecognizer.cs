using System.Reflection;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F4;

/// <summary>
/// 目录项 f4.type-hierarchy-check（模板目录 §2.14；ClassInlines.h:16；il2cpp-codegen-il2cpp.h:243-253；ECMA-335 III.4.6）：
/// 识别内联 HasParentUnsafe 深度检查与 typeHierarchy[targetDepth - 1] == target 比较的单入口区域
/// （含双出口短接 BranchExit 与单出口菱形 SingleExit），替换为 OpKind.TypeCheck 或内联 OpKind.IsInst。
/// </summary>
public sealed class TypeHierarchyCheckRecognizer : IRecognizer
{
    public string Id => "f4.type-hierarchy-check";
    public string Family => "F4";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        var busyBlocks = BuildEffectBlocks(vocabulary);

        foreach (var branchId in vocabulary.Branches)
        {
            var region = vocabulary.Region(branchId);
            if (region is null || region.Exits.Count is not (1 or 2)
                || region.SharedTerminalBlocks.Count != 0 || region.ExceptionExits.Count != 0)
                continue;
            if (vocabulary.Effects(region.Id).Count != 0)
                continue;

            var branch = vocabulary.Branch(branchId);
            if (!TryMatchDepthBranch(branch, vocabulary, out var klassVal, out var objVal, out var targetVal, out var targetType, out var targetDepthVal, out var failEdge, out var passEdge))
                continue;

            if (!vocabulary.AvailableBefore(klassVal, region.Entry)
                || !vocabulary.AvailableBefore(objVal, region.Entry)
                || !vocabulary.AvailableBefore(targetVal, region.Entry))
                continue;

            var failTarget = vocabulary.TargetBlock(failEdge);
            var checkBlock = vocabulary.TargetBlock(passEdge);
            if (!region.InteriorBlocks.Contains(checkBlock))
                continue;

            if (region.Exits.Count == 2)
            {
                TryEmitTwoExit(vocabulary, sink, region, branchId, checkBlock, failTarget, busyBlocks,
                    klassVal, objVal, targetVal, targetType, targetDepthVal);
            }
            else
            {
                TryEmitSingleExit(vocabulary, sink, region, branchId, checkBlock, failTarget,
                    klassVal, objVal, targetVal, targetType, targetDepthVal);
            }
        }
    }

    private void TryEmitTwoExit(
        IVocabulary vocabulary,
        IFactSink sink,
        RegionInfo region,
        BranchSiteId branchId,
        BlockId checkBlock,
        BlockId failTarget,
        HashSet<BlockId> busyBlocks,
        ValueId klassVal,
        ValueId objVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal)
    {
        if (region.InteriorBlocks.Count != 1)
            return;

        // 形态 1a：checkBlock 以 entry == target 条件分支结束，两出口分别为 trueTarget 与 failTarget
        if (vocabulary.BranchIn(checkBlock) is { } innerBranchId)
        {
            var innerBranch = vocabulary.Branch(innerBranchId);
            if (!TryMatchEntryBranch(innerBranch, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal, out var eqEdge, out var neEdge))
                return;
            if (vocabulary.TargetBlock(neEdge) != failTarget)
                return;

            var trueTarget = vocabulary.TargetBlock(eqEdge);
            if (trueTarget == failTarget || !region.Exits.Contains(trueTarget) || !region.Exits.Contains(failTarget))
                return;

            var useIsInst = false;
            var exitMappings = new List<ExitValueMapping>();

            foreach (var esc in region.EscapingValues)
            {
                if (TryMatchSelectObjOrZero(esc, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal))
                {
                    useIsInst = true;
                    exitMappings.Add(new ExitValueMapping(esc, null, new ReplacementResultSource(0)));
                }
                else
                {
                    return;
                }
            }

            // 核对 trueTarget 与 failTarget 出口块的 φ
            var failEdges = region.ExitEdges.Where(e => vocabulary.TargetBlock(e) == failTarget).ToArray();
            var trueEdges = region.ExitEdges.Where(e => vocabulary.TargetBlock(e) == trueTarget).ToArray();
            if (trueEdges.Length != 1 || trueEdges[0] != eqEdge || failEdges.Length != 2)
                return;

            foreach (var phiVal in vocabulary.BlockPhis(failTarget))
            {
                if (!TryMapUniformEdges(vocabulary, phiVal, failTarget, failEdges, region.Entry, exitMappings))
                    return;
            }

            foreach (var phiVal in vocabulary.BlockPhis(trueTarget))
            {
                var inVal = vocabulary.EdgeValue(phiVal, eqEdge);
                if (inVal is null) return;
                if (TryMatchSelectObjOrZero(inVal.Value, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal))
                {
                    useIsInst = true;
                    exitMappings.Add(new ExitValueMapping(phiVal, trueTarget, new ReplacementResultSource(0)));
                    continue;
                }
                if (vocabulary.AvailableBefore(inVal.Value, region.Entry))
                {
                    exitMappings.Add(new ExitValueMapping(phiVal, trueTarget, new PreRegionValueSource(inVal.Value)));
                    continue;
                }
                if (vocabulary.Constant(inVal.Value) is { } cst)
                {
                    exitMappings.Add(new ExitValueMapping(phiVal, trueTarget, new ConstantExitSource(cst)));
                    continue;
                }
                if (!useIsInst && TryMatchBoolResult(inVal.Value, vocabulary, klassVal, targetVal, targetType, targetDepthVal))
                {
                    exitMappings.Add(new ExitValueMapping(phiVal, trueTarget, new ReplacementResultSource(0)));
                    continue;
                }
                return;
            }

            var replacement = useIsInst
                ? new OperationRegion(new RuntimeOp(OpKind.IsInst, targetType), [objVal, targetVal], ResultCount: 1)
                : new OperationRegion(new RuntimeOp(OpKind.TypeCheck, targetType), [klassVal], ResultCount: 1);

            var credential = new FactCredential(
                Id,
                region.Entry,
                [region.Entry, SiteRef.From(innerBranchId)],
                ["has-parent-unsafe", "two-exit-branch", useIsInst ? "isinst-select-escape" : "typecheck-branch"]);

            sink.Emit(new RegionFact(
                region.Id,
                region.Entry,
                region.InteriorBlocks,
                region.SharedTerminalBlocks,
                replacement,
                [],
                new BranchExit(trueTarget, failTarget),
                region.ExitEdges,
                null,
                exitMappings,
                credential));
            return;
        }

        // 形态 1b：checkBlock 与共享失败块 failTarget 均无条件跳往同一 joinTarget，且 failTarget 无副作用
        if (region.EscapingValues.Count != 0 || busyBlocks.Contains(failTarget) || vocabulary.BranchIn(failTarget) is not null)
            return;

        var checkOuts = vocabulary.OutgoingEdges(checkBlock);
        var failOuts = vocabulary.OutgoingEdges(failTarget);
        if (checkOuts.Count != 1 || vocabulary.IsExceptionalEdge(checkOuts[0])
            || failOuts.Count != 1 || vocabulary.IsExceptionalEdge(failOuts[0]))
            return;

        var checkToJoin = checkOuts[0];
        var failToJoin = failOuts[0];
        var joinTarget = vocabulary.TargetBlock(checkToJoin);
        if (vocabulary.TargetBlock(failToJoin) != joinTarget || joinTarget == failTarget)
            return;
        if (!region.Exits.Contains(joinTarget) || !region.Exits.Contains(failTarget))
            return;

        // 核对 failTarget 的 φ（如有）与 joinTarget 的全部 φ
        var mappings = new List<ExitValueMapping>();
        var failEntryEdges = region.ExitEdges.Where(e => vocabulary.TargetBlock(e) == failTarget).ToArray();
        if (failEntryEdges.Length != 1)
            return;

        foreach (var phiVal in vocabulary.BlockPhis(failTarget))
        {
            if (!TryMapUniformEdges(vocabulary, phiVal, failTarget, failEntryEdges, region.Entry, mappings))
                return;
        }

        OpKind? chosenOp = null;
        foreach (var phiVal in vocabulary.BlockPhis(joinTarget))
        {
            var passIn = vocabulary.EdgeValue(phiVal, checkToJoin);
            var failIn = vocabulary.EdgeValue(phiVal, failToJoin);
            if (passIn is null || failIn is null)
                return;

            if (IsZeroConst(vocabulary, failIn.Value))
            {
                if (TryMatchBoolResult(passIn.Value, vocabulary, klassVal, targetVal, targetType, targetDepthVal))
                {
                    if (chosenOp is not null && chosenOp != OpKind.TypeCheck) return;
                    chosenOp = OpKind.TypeCheck;
                    mappings.Add(new ExitValueMapping(phiVal, joinTarget, new ReplacementResultSource(0)));
                    continue;
                }
                if (TryMatchSelectObjOrZero(passIn.Value, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal))
                {
                    if (chosenOp is not null && chosenOp != OpKind.IsInst) return;
                    chosenOp = OpKind.IsInst;
                    mappings.Add(new ExitValueMapping(phiVal, joinTarget, new ReplacementResultSource(0)));
                    continue;
                }
            }

            if (!vocabulary.SameValue(passIn.Value, failIn.Value))
                return;
            if (vocabulary.AvailableBefore(passIn.Value, region.Entry))
                mappings.Add(new ExitValueMapping(phiVal, joinTarget, new PreRegionValueSource(passIn.Value)));
            else if (vocabulary.Constant(passIn.Value) is { } cst)
                mappings.Add(new ExitValueMapping(phiVal, joinTarget, new ConstantExitSource(cst)));
            else
                return;
        }

        if (chosenOp is null)
            return;

        var repl = chosenOp == OpKind.IsInst
            ? new OperationRegion(new RuntimeOp(OpKind.IsInst, targetType), [objVal, targetVal], ResultCount: 1)
            : new OperationRegion(new RuntimeOp(OpKind.TypeCheck, targetType), [klassVal], ResultCount: 1);

        var cred = new FactCredential(
            Id,
            region.Entry,
            [region.Entry, SiteRef.From(checkBlock)],
            ["has-parent-unsafe", "shared-fail-join", chosenOp == OpKind.IsInst ? "isinst-select" : "typecheck-bool"]);

        sink.Emit(new RegionFact(
            region.Id,
            region.Entry,
            region.InteriorBlocks,
            region.SharedTerminalBlocks,
            repl,
            [],
            new BranchExit(joinTarget, failTarget),
            region.ExitEdges,
            null,
            mappings,
            cred));
    }

    private void TryEmitSingleExit(
        IVocabulary vocabulary,
        IFactSink sink,
        RegionInfo region,
        BranchSiteId branchId,
        BlockId checkBlock,
        BlockId failTarget,
        ValueId klassVal,
        ValueId objVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal)
    {
        if (region.EscapingValues.Count != 0 || region.InteriorBlocks.Count != 2 || !region.InteriorBlocks.Contains(failTarget))
            return;

        var joinTarget = region.Exits[0];
        var failOuts = vocabulary.OutgoingEdges(failTarget);
        if (failOuts.Count != 1 || vocabulary.IsExceptionalEdge(failOuts[0]) || vocabulary.TargetBlock(failOuts[0]) != joinTarget)
            return;
        var failToJoin = failOuts[0];

        EdgeId matchToJoin;
        bool allowConstOrObj;
        SiteRef checkEvidence;
        if (vocabulary.BranchIn(checkBlock) is { } innerBranchId)
        {
            var innerBranch = vocabulary.Branch(innerBranchId);
            if (!TryMatchEntryBranch(innerBranch, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal, out var eqEdge, out var neEdge))
                return;
            if (vocabulary.TargetBlock(eqEdge) != joinTarget || vocabulary.TargetBlock(neEdge) != failTarget)
                return;
            matchToJoin = eqEdge;
            allowConstOrObj = true;
            checkEvidence = SiteRef.From(innerBranchId);
        }
        else
        {
            var checkOuts = vocabulary.OutgoingEdges(checkBlock);
            if (checkOuts.Count != 1 || vocabulary.IsExceptionalEdge(checkOuts[0]) || vocabulary.TargetBlock(checkOuts[0]) != joinTarget)
                return;
            matchToJoin = checkOuts[0];
            allowConstOrObj = false;
            checkEvidence = SiteRef.From(checkBlock);
        }

        if (region.ExitEdges.Count != 2 || !region.ExitEdges.Contains(matchToJoin) || !region.ExitEdges.Contains(failToJoin))
            return;

        var mappings = new List<ExitValueMapping>();
        OpKind? chosenOp = null;
        var seenPhis = new HashSet<ValueId>();

        foreach (var phiVal in region.ExitPhis)
        {
            if (!seenPhis.Add(phiVal)) continue;
            var matchIn = vocabulary.EdgeValue(phiVal, matchToJoin);
            var failIn = vocabulary.EdgeValue(phiVal, failToJoin);
            if (matchIn is null || failIn is null)
                return;

            if (IsZeroConst(vocabulary, failIn.Value))
            {
                var isTypeCheckVal = (allowConstOrObj && IsOneConst(vocabulary, matchIn.Value))
                    || TryMatchBoolResult(matchIn.Value, vocabulary, klassVal, targetVal, targetType, targetDepthVal);
                var isIsInstVal = (allowConstOrObj && vocabulary.SameValue(matchIn.Value, objVal))
                    || TryMatchSelectObjOrZero(matchIn.Value, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal);

                if (isIsInstVal && !isTypeCheckVal)
                {
                    if (chosenOp is not null && chosenOp != OpKind.IsInst) return;
                    chosenOp = OpKind.IsInst;
                    mappings.Add(new ExitValueMapping(phiVal, joinTarget, new ReplacementResultSource(0)));
                    continue;
                }
                if (isTypeCheckVal)
                {
                    if (chosenOp is not null && chosenOp != OpKind.TypeCheck) return;
                    chosenOp = OpKind.TypeCheck;
                    mappings.Add(new ExitValueMapping(phiVal, joinTarget, new ReplacementResultSource(0)));
                    continue;
                }
            }

            if (vocabulary.SameValue(matchIn.Value, failIn.Value))
            {
                if (vocabulary.AvailableBefore(matchIn.Value, region.Entry))
                {
                    mappings.Add(new ExitValueMapping(phiVal, joinTarget, new PreRegionValueSource(matchIn.Value)));
                    continue;
                }
                if (vocabulary.Constant(matchIn.Value) is { } cst)
                {
                    mappings.Add(new ExitValueMapping(phiVal, joinTarget, new ConstantExitSource(cst)));
                    continue;
                }
            }
            return;
        }

        if (chosenOp is null)
            return;

        var repl = chosenOp == OpKind.IsInst
            ? new OperationRegion(new RuntimeOp(OpKind.IsInst, targetType), [objVal, targetVal], ResultCount: 1)
            : new OperationRegion(new RuntimeOp(OpKind.TypeCheck, targetType), [klassVal], ResultCount: 1);

        var cred = new FactCredential(
            Id,
            region.Entry,
            [region.Entry, checkEvidence],
            ["has-parent-unsafe", "single-exit-diamond", chosenOp == OpKind.IsInst ? "isinst-phi" : "typecheck-phi"]);

        sink.Emit(new RegionFact(
            region.Id,
            region.Entry,
            region.InteriorBlocks,
            region.SharedTerminalBlocks,
            repl,
            [],
            new SingleExit(joinTarget),
            region.ExitEdges,
            null,
            mappings,
            cred));
    }

    private static bool TryMapUniformEdges(
        IVocabulary vocab,
        ValueId phiVal,
        BlockId exitBlock,
        EdgeId[] edges,
        SiteRef entrySite,
        List<ExitValueMapping> mappings)
    {
        ValueId? first = null;
        foreach (var e in edges)
        {
            var ev = vocab.EdgeValue(phiVal, e);
            if (ev is null) return false;
            if (first is null) first = ev;
            else if (!vocab.SameValue(first.Value, ev.Value)) return false;
        }
        if (first is null) return false;
        if (vocab.AvailableBefore(first.Value, entrySite))
        {
            mappings.Add(new ExitValueMapping(phiVal, exitBlock, new PreRegionValueSource(first.Value)));
            return true;
        }
        if (vocab.Constant(first.Value) is { } cst)
        {
            mappings.Add(new ExitValueMapping(phiVal, exitBlock, new ConstantExitSource(cst)));
            return true;
        }
        return false;
    }

    private static HashSet<BlockId> BuildEffectBlocks(IVocabulary vocabulary)
    {
        var busy = new HashSet<BlockId>();
        foreach (var c in vocabulary.Calls)
            busy.Add(vocabulary.Call(c).Block);
        foreach (var a in vocabulary.Accesses)
        {
            var info = vocabulary.Access(a);
            if (info.Kind == AccessKind.Write || info.IsOrdered)
                busy.Add(info.Block);
        }
        return busy;
    }

    // ---- 共用纯词汇 HasParentUnsafe 匹配辅助 ----

    internal static bool IsValidHierarchyClass(TypeRef? type) =>
        type is DefinitionRef { Definition: var def }
        && !def.IsInterface
        && (!def.IsValueType || ManagedTypes.AlwaysBoxesToObject(type))
        && !def.GenericParameters.Any(p => (p.Attributes & GenericParameterAttributes.VarianceMask) != 0);

    internal static bool TryKlassOwner(IVocabulary vocab, ValueId klassVal, out ValueId objVal)
    {
        objVal = default;
        if (vocab.LoadAccess(klassVal) is not { } acc) return false;
        if (vocab.Location(acc) is RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.Object or RuntimeStructKind.Array or RuntimeStructKind.String or RuntimeStructKind.Delegate,
                Field: RuntimeFieldKind.ObjectKlass,
                Base: var owner,
            })
        {
            objVal = owner;
            return true;
        }
        return false;
    }

    internal static bool TryMatchDepthBranch(
        BranchInfo branch,
        IVocabulary vocab,
        out ValueId klassVal,
        out ValueId objVal,
        out ValueId targetVal,
        out DefinitionRef targetType,
        out ValueId targetDepthVal,
        out EdgeId failEdge,
        out EdgeId passEdge)
    {
        klassVal = default;
        objVal = default;
        targetVal = default;
        targetType = null!;
        targetDepthVal = default;
        failEdge = default;
        passEdge = default;

        foreach (var (candFail, candPass) in new[] { (branch.TrueEdge, branch.FalseEdge), (branch.FalseEdge, branch.TrueEdge) })
        {
            var pred = branch.ConditionForEdge(candFail);
            if (pred is null) continue;
            ValueId leftDepth, rightDepth;
            if (pred is { Kind: ConditionKind.UnsignedLess, Right: { } r1 })
            {
                leftDepth = pred.Left;
                rightDepth = r1;
            }
            else if (pred is { Kind: ConditionKind.UnsignedGreater, Right: { } r2 })
            {
                leftDepth = r2;
                rightDepth = pred.Left;
            }
            else continue;

            if (TryMatchDepthOperands(leftDepth, rightDepth, vocab, out klassVal, out objVal, out targetVal, out targetType, out targetDepthVal))
            {
                failEdge = candFail;
                passEdge = candPass;
                return true;
            }
        }
        return false;
    }

    internal static bool TryMatchDepthLessValue(
        ValueId condVal,
        IVocabulary vocab,
        out ValueId klassVal,
        out ValueId objVal,
        out ValueId targetVal,
        out DefinitionRef targetType,
        out ValueId targetDepthVal)
    {
        klassVal = default;
        objVal = default;
        targetVal = default;
        targetType = null!;
        targetDepthVal = default;

        var inverted = false;
        var cur = condVal;
        for (var i = 0; i < 6; i++)
        {
            var op = vocab.Operation(cur);
            if (op is { Op: ValueOpKind.LogicalNot, Operands: [var inner] }) { inverted = !inverted; cur = inner; continue; }
            if (op is { Op: ValueOpKind.ZeroExtend or ValueOpKind.Truncate, Operands: [var inner2] }) { cur = inner2; continue; }
            break;
        }
        if (vocab.Operation(cur) is not { Operands: [var a, var b] } cmp) return false;

        ValueId leftDepth, rightDepth;
        if ((!inverted && cmp.Op == ValueOpKind.UnsignedLess) || (inverted && cmp.Op == ValueOpKind.UnsignedGreaterOrEqual))
        {
            leftDepth = a;
            rightDepth = b;
        }
        else if ((!inverted && cmp.Op == ValueOpKind.UnsignedGreater) || (inverted && cmp.Op == ValueOpKind.UnsignedLessOrEqual))
        {
            leftDepth = b;
            rightDepth = a;
        }
        else return false;

        return TryMatchDepthOperands(leftDepth, rightDepth, vocab, out klassVal, out objVal, out targetVal, out targetType, out targetDepthVal);
    }

    internal static bool TryMatchDepthOperands(
        ValueId leftDepth,
        ValueId rightDepth,
        IVocabulary vocab,
        out ValueId klassVal,
        out ValueId objVal,
        out ValueId targetVal,
        out DefinitionRef targetType,
        out ValueId targetDepthVal)
    {
        klassVal = default;
        objVal = default;
        targetVal = default;
        targetType = null!;
        targetDepthVal = default;

        var uLeft = UnwrapZeroExtend(vocab, leftDepth);
        var uRight = UnwrapZeroExtend(vocab, rightDepth);

        if (vocab.LoadAccess(uLeft) is not { } leftAcc
            || vocab.Location(leftAcc) is not RuntimeFieldLocation { Struct: RuntimeStructKind.Class, Field: RuntimeFieldKind.ClassTypeHierarchyDepth, Base: var kVal })
            return false;
        if (!TryKlassOwner(vocab, kVal, out objVal))
            return false;

        if (vocab.LoadAccess(uRight) is not { } rightAcc
            || vocab.Location(rightAcc) is not RuntimeFieldLocation { Struct: RuntimeStructKind.Class, Field: RuntimeFieldKind.ClassTypeHierarchyDepth, Base: var tVal })
            return false;
        if (vocab.Entity(tVal) is not { Kind: MetadataEntityKind.Class, Type: DefinitionRef tDef, IsSlotAddress: false }
            || !IsValidHierarchyClass(tDef))
            return false;

        klassVal = kVal;
        targetVal = tVal;
        targetType = tDef;
        targetDepthVal = uRight;
        return true;
    }

    internal static bool TryMatchEntryBranch(
        BranchInfo branch,
        IVocabulary vocab,
        ValueId klassVal,
        ValueId objVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal,
        out EdgeId eqEdge,
        out EdgeId neEdge)
    {
        eqEdge = default;
        neEdge = default;
        foreach (var (candEq, candNe) in new[] { (branch.TrueEdge, branch.FalseEdge), (branch.FalseEdge, branch.TrueEdge) })
        {
            var pred = branch.ConditionForEdge(candEq);
            if (pred is { Kind: ConditionKind.Equal, Right: { } right }
                && MatchesEntryAndTarget(pred.Left, right, vocab, klassVal, targetVal, targetType, targetDepthVal))
            {
                eqEdge = candEq;
                neEdge = candNe;
                return true;
            }
            if (pred is { Kind: ConditionKind.NotEqualZero }
                && TryMatchSelectObjOrZero(pred.Left, vocab, klassVal, objVal, targetVal, targetType, targetDepthVal))
            {
                eqEdge = candEq;
                neEdge = candNe;
                return true;
            }
        }
        return false;
    }

    internal static bool TryMatchEntryMismatchValue(
        ValueId condVal,
        IVocabulary vocab,
        ValueId klassVal,
        ValueId objVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal)
    {
        if (TryMatchEntryComparisonValue(condVal, vocab, klassVal, targetVal, targetType, targetDepthVal, out var isEqual) && !isEqual)
            return true;

        var inverted = false;
        var cur = condVal;
        for (var i = 0; i < 6; i++)
        {
            var op = vocab.Operation(cur);
            if (op is { Op: ValueOpKind.LogicalNot, Operands: [var inner] }) { inverted = !inverted; cur = inner; continue; }
            if (op is { Op: ValueOpKind.ZeroExtend or ValueOpKind.Truncate, Operands: [var inner2] }) { cur = inner2; continue; }
            break;
        }
        if (vocab.Operation(cur) is { Op: ValueOpKind.Equal or ValueOpKind.NotEqual, Operands: [var a, var b] } cmp)
        {
            var isZeroTest = (cmp.Op == ValueOpKind.Equal) != inverted;
            if (isZeroTest)
            {
                ValueId? subject = IsZeroConst(vocab, b) ? a : IsZeroConst(vocab, a) ? b : null;
                if (subject is not null && TryMatchSelectObjOrZero(subject.Value, vocab, klassVal, objVal, targetVal, targetType, targetDepthVal))
                    return true;
            }
        }
        return false;
    }

    internal static bool TryMatchBoolResult(
        ValueId val,
        IVocabulary vocab,
        ValueId klassVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal)
    {
        var cur = UnwrapZeroExtend(vocab, val);
        if (TryMatchEntryComparisonValue(cur, vocab, klassVal, targetVal, targetType, targetDepthVal, out var isEqual) && isEqual)
            return true;
        if (vocab.Operation(cur) is { Op: ValueOpKind.Select, Operands: [var cond, var t, var f] })
        {
            if (IsOneConst(vocab, t) && IsZeroConst(vocab, f)
                && TryMatchEntryComparisonValue(cond, vocab, klassVal, targetVal, targetType, targetDepthVal, out var eq1) && eq1)
                return true;
            if (IsZeroConst(vocab, t) && IsOneConst(vocab, f)
                && TryMatchEntryComparisonValue(cond, vocab, klassVal, targetVal, targetType, targetDepthVal, out var eq2) && !eq2)
                return true;
        }
        return false;
    }

    internal static bool TryMatchSelectObjOrZero(
        ValueId val,
        IVocabulary vocab,
        ValueId klassVal,
        ValueId objVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal)
    {
        if (vocab.Operation(val) is not { Op: ValueOpKind.Select, Operands: [var cond, var t, var f] })
            return false;
        if (vocab.SameValue(t, objVal) && IsZeroConst(vocab, f))
            return TryMatchEntryComparisonValue(cond, vocab, klassVal, targetVal, targetType, targetDepthVal, out var isEq) && isEq;
        if (IsZeroConst(vocab, t) && vocab.SameValue(f, objVal))
            return TryMatchEntryComparisonValue(cond, vocab, klassVal, targetVal, targetType, targetDepthVal, out var isEq) && !isEq;
        return false;
    }

    internal static bool TryMatchEntryComparisonValue(
        ValueId val,
        IVocabulary vocab,
        ValueId klassVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal,
        out bool isEqual)
    {
        isEqual = false;
        var inverted = false;
        var cur = val;
        for (var i = 0; i < 8; i++)
        {
            var op = vocab.Operation(cur);
            if (op is { Op: ValueOpKind.LogicalNot, Operands: [var inner] }) { inverted = !inverted; cur = inner; continue; }
            if (op is { Op: ValueOpKind.ZeroExtend or ValueOpKind.Truncate, Operands: [var inner2] }) { cur = inner2; continue; }
            if (op is { Op: ValueOpKind.BitAnd, Operands: [var m, var mask] } && IsOneConst(vocab, mask)) { cur = m; continue; }
            if (op is { Op: ValueOpKind.Equal or ValueOpKind.NotEqual, Operands: [var a, var b] })
            {
                if (IsZeroConst(vocab, b))
                {
                    if (op.Op == ValueOpKind.Equal) inverted = !inverted;
                    cur = a;
                    continue;
                }
                if (IsZeroConst(vocab, a))
                {
                    if (op.Op == ValueOpKind.Equal) inverted = !inverted;
                    cur = b;
                    continue;
                }
                if (MatchesEntryAndTarget(a, b, vocab, klassVal, targetVal, targetType, targetDepthVal))
                {
                    isEqual = (op.Op == ValueOpKind.Equal) != inverted;
                    return true;
                }
                return false;
            }
            break;
        }
        return false;
    }

    private static bool MatchesEntryAndTarget(
        ValueId left,
        ValueId right,
        IVocabulary vocab,
        ValueId klassVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal)
    {
        return (MatchesTargetClass(vocab, left, targetVal, targetType) && IsHierarchyEntryLoad(right, vocab, klassVal, targetType, targetDepthVal))
            || (MatchesTargetClass(vocab, right, targetVal, targetType) && IsHierarchyEntryLoad(left, vocab, klassVal, targetType, targetDepthVal));
    }

    private static bool IsHierarchyEntryLoad(
        ValueId val,
        IVocabulary vocab,
        ValueId klassVal,
        DefinitionRef targetType,
        ValueId targetDepthVal)
    {
        if (vocab.LoadAccess(val) is not { } entryAcc
            || vocab.Location(entryAcc) is not RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.TypeHierarchy,
                Field: RuntimeFieldKind.TypeHierarchyEntry,
                Base: var hierVal,
                ConstantIndex: var constIdx,
                DynamicIndex: { } dynIdx,
            })
            return false;

        if (vocab.LoadAccess(hierVal) is not { } hierAcc
            || vocab.Location(hierAcc) is not RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.Class,
                Field: RuntimeFieldKind.ClassTypeHierarchy,
                Base: var hKlass,
            }
            || !vocab.SameValue(hKlass, klassVal))
            return false;

        if (constIdx == -1)
            return SameTargetDepth(vocab, dynIdx, targetDepthVal, targetType);
        if (constIdx is null or 0)
            return IsDepthMinusOne(vocab, dynIdx, targetDepthVal, targetType);
        return false;
    }

    private static bool SameTargetDepth(IVocabulary vocab, ValueId candidate, ValueId targetDepthVal, DefinitionRef targetType)
    {
        var u = UnwrapZeroExtend(vocab, candidate);
        if (vocab.SameValue(u, targetDepthVal)) return true;
        return vocab.LoadAccess(u) is { } acc
            && vocab.Location(acc) is RuntimeFieldLocation { Struct: RuntimeStructKind.Class, Field: RuntimeFieldKind.ClassTypeHierarchyDepth, Base: var b }
            && vocab.Entity(b) is { Kind: MetadataEntityKind.Class, Type: { } t, IsSlotAddress: false }
            && TypeRefs.Representations.Equals(t, targetType);
    }

    private static bool IsDepthMinusOne(IVocabulary vocab, ValueId candidate, ValueId targetDepthVal, DefinitionRef targetType)
    {
        var u = UnwrapZeroExtend(vocab, candidate);
        if (vocab.Operation(u) is not { Operands: [var a, var b] } op) return false;
        if (op.Op == ValueOpKind.Subtract && IsOneConst(vocab, b))
            return SameTargetDepth(vocab, a, targetDepthVal, targetType);
        if (op.Op == ValueOpKind.Add)
        {
            if (IsMinusOneConst(vocab, b)) return SameTargetDepth(vocab, a, targetDepthVal, targetType);
            if (IsMinusOneConst(vocab, a)) return SameTargetDepth(vocab, b, targetDepthVal, targetType);
        }
        return false;
    }

    private static bool MatchesTargetClass(IVocabulary vocab, ValueId candidate, ValueId targetVal, DefinitionRef targetType) =>
        vocab.SameValue(candidate, targetVal)
        || (vocab.Entity(candidate) is { Kind: MetadataEntityKind.Class, Type: { } t, IsSlotAddress: false }
            && TypeRefs.Representations.Equals(t, targetType));

    internal static ValueId UnwrapZeroExtend(IVocabulary vocab, ValueId value)
    {
        for (var i = 0; i < 8; i++)
        {
            var op = vocab.Operation(value);
            if (op is { Op: ValueOpKind.ZeroExtend or ValueOpKind.Truncate, Operands: [var inner] })
            {
                value = inner;
                continue;
            }
            if (op is { Op: ValueOpKind.BitAnd, Operands: [var m, var mask] } && IsOneConst(vocab, mask))
            {
                value = m;
                continue;
            }
            break;
        }
        return value;
    }

    internal static bool IsZeroConst(IVocabulary vocab, ValueId v) =>
        vocab.Constant(UnwrapZeroExtend(vocab, v)) is { RawBits: 0 };

    internal static bool IsOneConst(IVocabulary vocab, ValueId v) =>
        vocab.Constant(UnwrapZeroExtend(vocab, v)) is { RawBits: 1 };

    private static bool IsMinusOneConst(IVocabulary vocab, ValueId v) =>
        vocab.Constant(v) is { } c && (c.BitWidth >= 64 ? c.RawBits == ulong.MaxValue : c.RawBits == ((1UL << c.BitWidth) - 1));
}

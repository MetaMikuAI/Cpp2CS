using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Kernel.Spine;

/// <summary>
/// F4 内联类继承检查（HasParentUnsafe，模板目录 §2.14 / ClassInlines.h:16）的内核独立核对器：
/// 对 OpKind.TypeCheck、内联 OpKind.IsInst 与 OpKind.CheckType 区域事实做完全独立的语义核对，
/// 防止识别器伪造目标类、颠倒分支极性、吞并无关效果或伪造出口值。
/// </summary>
internal static class TypeHierarchyVerification
{
    public static bool IsValidHierarchyClass(TypeRef? type) =>
        type is DefinitionRef { Definition: var def }
        && !def.IsInterface
        && (!def.IsValueType || ManagedTypes.AlwaysBoxesToObject(type))
        && !def.GenericParameters.Any(p => (p.Attributes & GenericParameterAttributes.VarianceMask) != 0);

    public static bool VerifyInlineTypeCheckRegion(
        RegionFact fact,
        OperationRegion opReg,
        Block entryBlockG,
        HashSet<Block> interiorG,
        HashSet<Block> sharedG,
        Block? singleExitTarget,
        Block? branchTrueTarget,
        Block? branchFalseTarget,
        Block? retainedExTarget,
        IReadOnlyList<ObservedRegionEffect> observedEffects,
        Dictionary<Variable, ExitValueSource> mappingsByEscape,
        Dictionary<(Block ExitBlock, Variable PhiTarget), ExitValueSource> mappingsByExitPhi,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out string? reason)
    {
        if (fact.Entry.AsBranch is not { } branchId)
        {
            reason = $"{opReg.Operation.Kind} 内联类继承检查区域入口必须是条件分支";
            return false;
        }
        if (observedEffects.Count != 0 || sharedG.Count != 0 || retainedExTarget is not null)
        {
            reason = $"{opReg.Operation.Kind} 内联类继承检查区域不允许包含副作用、共享终结块或异常出口";
            return false;
        }
        if (opReg.Operation.Operand is not DefinitionRef claimedType || !IsValidHierarchyClass(claimedType))
        {
            reason = $"{opReg.Operation.Kind} 要求非接口、非 Nullable、无型变的类操作数";
            return false;
        }

        var branch = vocabulary.Branch(branchId);
        if (!TryMatchDepthBranch(branch, vocabulary, out var klassVal, out var objVal, out var targetVal, out var targetType, out var targetDepthVal, out var failEdge, out var passEdge))
        {
            reason = "入口分支不符合 HasParentUnsafe 深度比较（klass->typeHierarchyDepth < target->typeHierarchyDepth）";
            return false;
        }
        if (!TypeRefs.Representations.Equals(claimedType, targetType))
        {
            reason = $"声明的目标类 {claimedType} 与深度检查目标类 {targetType} 不一致";
            return false;
        }

        if (opReg.Operation.Kind == OpKind.TypeCheck)
        {
            if (opReg.Arguments.Count != 1 || !vocabulary.SameValue(opReg.Arguments[0], klassVal))
            {
                reason = "TypeCheck 实参 #0 与深度检查的被检类指针不一致";
                return false;
            }
        }
        else if (opReg.Operation.Kind == OpKind.IsInst)
        {
            if (opReg.Arguments.Count != 2
                || !vocabulary.SameValue(opReg.Arguments[0], objVal)
                || !MatchesTargetClass(vocabulary, opReg.Arguments[1], targetVal, targetType))
            {
                reason = "内联 IsInst 实参与深度检查的对象或目标类不一致";
                return false;
            }
        }
        else
        {
            reason = $"不支持对 {opReg.Operation.Kind} 执行内联继承检查核对";
            return false;
        }

        var index = snapshot.Index;
        var failTargetId = vocabulary.TargetBlock(failEdge);
        var checkBlockId = vocabulary.TargetBlock(passEdge);
        var failTargetG = index.GraphBlock(failTargetId);
        var checkBlockG = index.GraphBlock(checkBlockId);

        if (!interiorG.Contains(checkBlockG))
        {
            reason = "深度检查通过侧基本块不在区域内部块中";
            return false;
        }

        if (fact.Exits is BranchExit)
        {
            if (interiorG.Count != 1 || branchTrueTarget is null || branchFalseTarget is null)
            {
                reason = "双出口内联继承检查要求唯一内部检查块与有效双出口";
                return false;
            }
            if (!ReferenceEquals(branchFalseTarget, failTargetG))
            {
                reason = "BranchExit.FalseTarget 与深度检查失败出口不一致（禁止翻转极性）";
                return false;
            }

            if (vocabulary.BranchIn(checkBlockId) is { } innerBranchId)
            {
                var innerBranch = vocabulary.Branch(innerBranchId);
                if (!TryMatchEntryBranch(innerBranch, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal, out var eqEdge, out var neEdge))
                {
                    reason = "内部检查块分支不符合 typeHierarchy[targetDepth - 1] == target";
                    return false;
                }
                if (!ReferenceEquals(index.GraphBlock(vocabulary.TargetBlock(eqEdge)), branchTrueTarget)
                    || !ReferenceEquals(index.GraphBlock(vocabulary.TargetBlock(neEdge)), branchFalseTarget))
                {
                    reason = "内部检查块分支目标与 BranchExit(TrueTarget, FalseTarget) 极性不符";
                    return false;
                }
                if (!VerifyBranchExitMappings(opReg.Operation.Kind, branchTrueTarget, branchFalseTarget, eqEdge,
                    mappingsByEscape, mappingsByExitPhi, klassVal, objVal, targetVal, targetType, targetDepthVal,
                    snapshot, vocabulary, out reason))
                    return false;
                reason = null;
                return true;
            }

            // 形态 1b：检查块直接跳向 join（branchTrueTarget），共享失败块（branchFalseTarget）无副作用直接跳向同一 join
            if (mappingsByEscape.Count != 0)
            {
                reason = "共享失败块形态的内联继承检查不允许有直接逃逸变量";
                return false;
            }
            if (checkBlockG.NormalSuccessorCount != 1 || !ReferenceEquals(checkBlockG.Successors[0], branchTrueTarget))
            {
                reason = "检查块未唯一跳向 BranchExit.TrueTarget";
                return false;
            }
            if (failTargetG.NormalSuccessorCount != 1 || !ReferenceEquals(failTargetG.Successors[0], branchTrueTarget)
                || failTargetG.Handler is not null || !IsPureJumpBlock(failTargetG))
            {
                reason = "共享失败块不是直达合流块的无副作用基本块";
                return false;
            }

            var checkToJoin = FindNormalEdge(vocabulary, checkBlockId, index.TryGetGraphBlockId(branchTrueTarget, out var joinId) ? joinId : default);
            var failToJoin = FindNormalEdge(vocabulary, failTargetId, joinId);
            if (checkToJoin is null || failToJoin is null)
            {
                reason = "无法定位检查块与共享失败块通向合流块的边";
                return false;
            }

            var sawResultPhi = false;
            foreach (var stmt in branchTrueTarget.Statements)
            {
                if (stmt is not Phi phi) break;
                var phiVal = index.InternValue(snapshot.Values.Of(phi.Target));
                var passIn = vocabulary.EdgeValue(phiVal, checkToJoin.Value);
                var failIn = vocabulary.EdgeValue(phiVal, failToJoin.Value);
                if (passIn is null || failIn is null)
                {
                    reason = $"合流块 φ {phi.Target} 缺少检查块或共享失败块入边来源";
                    return false;
                }
                if (mappingsByExitPhi.TryGetValue((branchTrueTarget, phi.Target), out var mapped))
                {
                    if (mapped is ReplacementResultSource { ResultIndex: 0 })
                    {
                        if (!IsZeroConst(vocabulary, failIn.Value))
                        {
                            reason = $"合流块 φ {phi.Target} 在共享失败块入边的值不是常量 0";
                            return false;
                        }
                        if (!MatchesCheckResultValue(opReg.Operation.Kind, passIn.Value, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal, allowConstantOneOrObj: false))
                        {
                            reason = $"合流块 φ {phi.Target} 在检查块入边的值不符合 {opReg.Operation.Kind} 语义";
                            return false;
                        }
                        sawResultPhi = true;
                        continue;
                    }
                    if (!vocabulary.SameValue(passIn.Value, failIn.Value))
                    {
                        reason = $"合流块 φ {phi.Target} 在检查块与失败块入边的值不等价";
                        return false;
                    }
                }
                else if (!vocabulary.SameValue(passIn.Value, failIn.Value))
                {
                    reason = $"合流块 φ {phi.Target} 在检查块与失败块入边的值不等价，不能安全转向共享失败块";
                    return false;
                }
            }
            if (!sawResultPhi)
            {
                reason = "共享失败块形态的内联继承检查缺少映射到替换结果的出口 φ";
                return false;
            }
            foreach (var kv in mappingsByExitPhi)
            {
                if (ReferenceEquals(kv.Key.ExitBlock, branchFalseTarget) && kv.Value is ReplacementResultSource)
                {
                    reason = "FalseTarget 出口 φ 不允许映射到 ReplacementResultSource";
                    return false;
                }
            }
            reason = null;
            return true;
        }

        if (fact.Exits is SingleExit && singleExitTarget is not null)
        {
            if (mappingsByEscape.Count != 0)
            {
                reason = "单出口内联继承检查不允许有直接逃逸变量";
                return false;
            }
            if (interiorG.Count != 2 || !interiorG.Contains(failTargetG))
            {
                reason = "单出口内联继承检查要求内部块恰好为检查块与失败块";
                return false;
            }
            if (failTargetG.NormalSuccessorCount != 1 || !ReferenceEquals(failTargetG.Successors[0], singleExitTarget))
            {
                reason = "单出口内联继承检查的失败块未直达出口合流块";
                return false;
            }
            if (!index.TryGetGraphBlockId(singleExitTarget, out var joinId))
            {
                reason = "单出口合流块句柄无效";
                return false;
            }
            var failToJoin = FindNormalEdge(vocabulary, failTargetId, joinId);
            if (failToJoin is null)
            {
                reason = "无法定位失败块到合流块的边";
                return false;
            }

            EdgeId matchToJoin;
            bool allowConstOrObj;
            if (vocabulary.BranchIn(checkBlockId) is { } innerBranchId)
            {
                var innerBranch = vocabulary.Branch(innerBranchId);
                if (!TryMatchEntryBranch(innerBranch, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal, out var eqEdge, out var neEdge))
                {
                    reason = "单出口菱形的内部检查块分支不符合 typeHierarchy[targetDepth - 1] == target";
                    return false;
                }
                if (!ReferenceEquals(index.GraphBlock(vocabulary.TargetBlock(eqEdge)), singleExitTarget)
                    || !ReferenceEquals(index.GraphBlock(vocabulary.TargetBlock(neEdge)), failTargetG))
                {
                    reason = "单出口菱形的内部检查块分支目标与合流/失败块不符";
                    return false;
                }
                matchToJoin = eqEdge;
                allowConstOrObj = true;
            }
            else if (checkBlockG.NormalSuccessorCount == 1 && ReferenceEquals(checkBlockG.Successors[0], singleExitTarget)
                && FindNormalEdge(vocabulary, checkBlockId, joinId) is { } directEdge)
            {
                matchToJoin = directEdge;
                allowConstOrObj = false;
            }
            else
            {
                reason = "单出口内联继承检查的检查块控制流形态不匹配";
                return false;
            }

            var sawResultPhi = false;
            foreach (var kv in mappingsByExitPhi)
            {
                if (kv.Value is not ReplacementResultSource { ResultIndex: 0 }) continue;
                if (!ReferenceEquals(kv.Key.ExitBlock, singleExitTarget))
                {
                    reason = "ReplacementResultSource 只能映射到单出口合流块的 φ";
                    return false;
                }
                var phiVal = index.InternValue(snapshot.Values.Of(kv.Key.PhiTarget));
                var matchIn = vocabulary.EdgeValue(phiVal, matchToJoin);
                var failIn = vocabulary.EdgeValue(phiVal, failToJoin.Value);
                if (matchIn is null || failIn is null || !IsZeroConst(vocabulary, failIn.Value))
                {
                    reason = $"出口 φ {kv.Key.PhiTarget} 在失败入边的值不是常量 0";
                    return false;
                }
                if (!MatchesCheckResultValue(opReg.Operation.Kind, matchIn.Value, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal, allowConstOrObj))
                {
                    reason = $"出口 φ {kv.Key.PhiTarget} 在匹配入边的值不符合 {opReg.Operation.Kind} 语义";
                    return false;
                }
                sawResultPhi = true;
            }
            if (!sawResultPhi)
            {
                reason = "单出口内联继承检查缺少映射到 ReplacementResultSource(0) 的出口 φ";
                return false;
            }
            reason = null;
            return true;
        }

        reason = $"内联继承检查不支持出口形态 {fact.Exits.GetType().Name}";
        return false;
    }

    public static bool VerifyCheckTypeRegion(
        RegionFact fact,
        OperationRegion opReg,
        Block entryBlockG,
        int entryStmtIndexG,
        HashSet<Block> interiorG,
        HashSet<Block> sharedG,
        Block? singleExitTarget,
        IReadOnlyList<ObservedRegionEffect> observedEffects,
        Dictionary<Variable, ExitValueSource> mappingsByEscape,
        Dictionary<(Block ExitBlock, Variable PhiTarget), ExitValueSource> mappingsByExitPhi,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out string? reason)
    {
        if (fact.Entry.AsCall is not { } c1Id || fact.Exits is not SingleExit || singleExitTarget is null)
        {
            reason = "CheckType 区域入口必须是首个 ThrowIf 调用且出口必须是 SingleExit";
            return false;
        }
        if (sharedG.Count != 0 || mappingsByEscape.Count != 0 || mappingsByExitPhi.Values.Any(v => v is ReplacementResultSource))
        {
            reason = "CheckType 区域不允许共享终结块、逃逸变量或结果映射";
            return false;
        }
        if (opReg.Operation.Operand is not ValueTuple<TypeRef, TypeRef> (var rawTarget, var claimedEx)
            || rawTarget is not DefinitionRef claimedTarget || !IsValidHierarchyClass(claimedTarget))
        {
            reason = "CheckType 操作数必须是 (非接口非 Nullable 无型变类, 异常类型)";
            return false;
        }
        if (opReg.Arguments.Count != 1)
        {
            reason = "CheckType 要求恰好 1 个类指针实参";
            return false;
        }
        if (observedEffects.Count != 2
            || observedEffects.Any(e => e.Kind != EffectKind.Call || e.ExistingOpKind != OpKind.ThrowIf
                || e.ThrownExceptionType is null || !TypeRefs.Representations.Equals(e.ThrownExceptionType, claimedEx)))
        {
            reason = "CheckType 区域必须且仅包含两条异常类型一致的 ThrowIf 调用";
            return false;
        }

        var index = snapshot.Index;
        var c1Rec = index.Call(c1Id);
        if (!ReferenceEquals(c1Rec.GraphBlock, entryBlockG))
        {
            reason = "CheckType 入口调用与入口块不匹配";
            return false;
        }

        // 定位第二条 ThrowIf 调用
        Call? c2Graph = null;
        Block? c2BlockG = null;
        if (interiorG.Count == 1)
        {
            var checkG = interiorG.First();
            if (entryStmtIndexG + 2 != entryBlockG.Statements.Count
                || entryBlockG.Statements[entryStmtIndexG + 1] is not Jump
                || entryBlockG.NormalSuccessorCount != 1
                || !ReferenceEquals(entryBlockG.Successors[0], checkG))
            {
                reason = "CheckType 首个 ThrowIf 之后须直接跳向唯一内部检查块";
                return false;
            }
            if (checkG.Predecessors.Count != 1 || !ReferenceEquals(checkG.Predecessors[0], entryBlockG))
            {
                reason = "CheckType 内部检查块必须以入口块为唯一前驱";
                return false;
            }
            if (!ReferenceEquals(entryBlockG.Handler, checkG.Handler))
            {
                reason = "CheckType 两条 ThrowIf 所在块的异常处理器不一致";
                return false;
            }
            if (checkG.Statements is not [.., Call { Op.Kind: OpKind.ThrowIf } lastThrow, Jump]
                || checkG.NormalSuccessorCount != 1
                || !ReferenceEquals(checkG.Successors[0], singleExitTarget))
            {
                reason = "CheckType 内部检查块须以第二条 ThrowIf 与唯一跳转至出口块结束";
                return false;
            }
            c2Graph = lastThrow;
            c2BlockG = checkG;
        }
        else
        {
            reason = "CheckType 区域要求恰好包含 1 个内部检查块";
            return false;
        }

        var c2Rec = index.FindCallBySite(c2Graph.Site);
        if (c2Rec is null || c2Rec.Id == c1Id)
        {
            reason = "无法定位 CheckType 第二条 ThrowIf 调用句柄";
            return false;
        }

        var c1Site = c1Rec.GraphCall.NativeExceptionSite ?? c1Rec.GraphCall.Address;
        var c2Site = c2Graph.NativeExceptionSite ?? c2Graph.Address;
        if (snapshot.GraphG.Range.HasExceptionRegions
            && !NativePaths.SameExceptionContext(snapshot.GraphG.Range, c1Site, c2Site))
        {
            reason = "CheckType 两条 ThrowIf 处于不同的原生异常上下文";
            return false;
        }

        // 独立核对两条 ThrowIf 的条件：c1 为 klassDepth < targetDepth，c2 为 entry != target 或 Select(entry == target, obj, 0) == 0
        if (vocabulary.Argument(c1Id, 0) is not { } cond1
            || !TryMatchDepthLessValue(cond1, vocabulary, out var klassVal, out var objVal, out var targetVal, out var targetType, out var targetDepthVal))
        {
            reason = "CheckType 首个 ThrowIf 条件不符合 klass->typeHierarchyDepth < target->typeHierarchyDepth";
            return false;
        }
        if (!TypeRefs.Representations.Equals(claimedTarget, targetType))
        {
            reason = $"CheckType 声明的目标类 {claimedTarget} 与深度检查目标类 {targetType} 不一致";
            return false;
        }
        if (!vocabulary.SameValue(opReg.Arguments[0], klassVal))
        {
            reason = "CheckType 实参 #0 与深度检查的被检类指针不一致";
            return false;
        }
        if (vocabulary.Argument(c2Rec.Id, 0) is not { } cond2
            || !TryMatchEntryMismatchValue(cond2, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal))
        {
            reason = "CheckType 第二条 ThrowIf 条件不符合 typeHierarchy[targetDepth - 1] != target";
            return false;
        }

        reason = null;
        return true;
    }

    private static bool VerifyBranchExitMappings(
        OpKind kind,
        Block trueTargetG,
        Block falseTargetG,
        EdgeId eqEdge,
        Dictionary<Variable, ExitValueSource> mappingsByEscape,
        Dictionary<(Block ExitBlock, Variable PhiTarget), ExitValueSource> mappingsByExitPhi,
        ValueId klassVal,
        ValueId objVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal,
        AnalysisSnapshot snapshot,
        VocabularyView vocabulary,
        out string? reason)
    {
        var index = snapshot.Index;
        foreach (var (escVar, src) in mappingsByEscape)
        {
            if (src is not ReplacementResultSource { ResultIndex: 0 }) continue;
            if (kind != OpKind.IsInst)
            {
                reason = "只有内联 IsInst 允许将逃逸变量映射到 ReplacementResultSource(0)";
                return false;
            }
            var escVal = index.InternValue(snapshot.Values.Of(escVar));
            if (!TryMatchSelectObjOrZero(escVal, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal))
            {
                reason = $"逃逸变量 {escVar} 不是 Select(entry == target, obj, 0)";
                return false;
            }
        }
        foreach (var (key, src) in mappingsByExitPhi)
        {
            if (src is not ReplacementResultSource { ResultIndex: 0 }) continue;
            if (ReferenceEquals(key.ExitBlock, falseTargetG))
            {
                reason = "FalseTarget 出口 φ 不允许映射到 ReplacementResultSource";
                return false;
            }
            var phiVal = index.InternValue(snapshot.Values.Of(key.PhiTarget));
            var inVal = vocabulary.EdgeValue(phiVal, eqEdge);
            if (inVal is null || !MatchesCheckResultValue(kind, inVal.Value, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal, allowConstantOneOrObj: true))
            {
                reason = $"TrueTarget 出口 φ {key.PhiTarget} 入边值不符合 {kind} 语义";
                return false;
            }
        }
        reason = null;
        return true;
    }

    private static bool IsPureJumpBlock(Block block)
    {
        foreach (var st in block.Statements)
        {
            if (st is Call or Store or OrderedAccess or Fence or Opaque or Trap or Return or IndirectJump or Branch)
                return false;
        }
        return true;
    }

    private static EdgeId? FindNormalEdge(IVocabulary vocab, BlockId from, BlockId to)
    {
        foreach (var e in vocab.OutgoingEdges(from))
        {
            if (!vocab.IsExceptionalEdge(e) && vocab.TargetBlock(e) == to)
                return e;
        }
        return null;
    }

    private static bool TryMatchDepthBranch(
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
            if (TryMatchDepthLessPredicate(pred, vocab, out klassVal, out objVal, out targetVal, out targetType, out targetDepthVal))
            {
                failEdge = candFail;
                passEdge = candPass;
                return true;
            }
        }
        return false;
    }

    private static bool TryMatchDepthLessPredicate(
        ConditionPredicate pred,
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
        else return false;

        return TryMatchDepthOperands(leftDepth, rightDepth, vocab, out klassVal, out objVal, out targetVal, out targetType, out targetDepthVal);
    }

    private static bool TryMatchDepthLessValue(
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
            if (op is { Op: ValueOpKind.LogicalNot, Operands: [var inner] })
            {
                inverted = !inverted;
                cur = inner;
                continue;
            }
            if (op is { Op: ValueOpKind.ZeroExtend or ValueOpKind.Truncate, Operands: [var inner2] })
            {
                cur = inner2;
                continue;
            }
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

    private static bool TryMatchDepthOperands(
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

    private static bool TryMatchEntryBranch(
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

    private static bool TryMatchEntryMismatchValue(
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

    private static bool MatchesCheckResultValue(
        OpKind kind,
        ValueId val,
        IVocabulary vocab,
        ValueId klassVal,
        ValueId objVal,
        ValueId targetVal,
        DefinitionRef targetType,
        ValueId targetDepthVal,
        bool allowConstantOneOrObj)
    {
        if (kind == OpKind.TypeCheck)
        {
            if (allowConstantOneOrObj && IsOneConst(vocab, val)) return true;
            return TryMatchBoolResult(val, vocab, klassVal, targetVal, targetType, targetDepthVal);
        }
        if (kind == OpKind.IsInst)
        {
            if (allowConstantOneOrObj && vocab.SameValue(val, objVal)) return true;
            return TryMatchSelectObjOrZero(val, vocab, klassVal, objVal, targetVal, targetType, targetDepthVal);
        }
        return false;
    }

    private static bool TryMatchBoolResult(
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

    private static bool TryMatchSelectObjOrZero(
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

    private static bool TryMatchEntryComparisonValue(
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

    private static bool TryKlassOwner(IVocabulary vocab, ValueId klassVal, out ValueId objVal)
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

    private static ValueId UnwrapZeroExtend(IVocabulary vocab, ValueId value)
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

    private static bool IsZeroConst(IVocabulary vocab, ValueId v) =>
        vocab.Constant(UnwrapZeroExtend(vocab, v)) is { RawBits: 0 };

    private static bool IsOneConst(IVocabulary vocab, ValueId v) =>
        vocab.Constant(UnwrapZeroExtend(vocab, v)) is { RawBits: 1 };

    private static bool IsMinusOneConst(IVocabulary vocab, ValueId v) =>
        vocab.Constant(v) is { } c && (c.BitWidth >= 64 ? c.RawBits == ulong.MaxValue : c.RawBits == ((1UL << c.BitWidth) - 1));
}

using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F7;

/// <summary>
/// 目录项 f7.array-element-type-check（模板目录 §2.3；图纸 K4 D1；ECMA-335 III.4.27）：
/// 识别引用数组元素写入前的协变元素类型检查区域
/// （if (value != null) { if (IsInst(value, array->klass->element_class) == null) throw ArrayTypeMismatchException; }），
/// 替换为 OperationRegion(OpKind.IsInstArrayElement, [value, array])。
/// </summary>
public sealed class ArrayElementTypeCheckRecognizer : IRecognizer
{
    public string Id => "f7.array-element-type-check";
    public string Family => "F7";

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
            if (fastArm is null || checkArm is null)
                continue;
            if (vocabulary.Effects(fastArm.ArmRegion).Count != 0)
                continue;

            var outerPred = vocabulary.Branch(branchId).ConditionForEdge(fastArm.EntryEdge);
            if (outerPred is not { Kind: ConditionKind.EqualZero })
                continue;
            var checkedValue = outerPred.Left;
            if (!vocabulary.AvailableBefore(checkedValue, region.Entry))
                continue;

            var checkBlock = vocabulary.TargetBlock(checkArm.EntryEdge);
            if (vocabulary.BranchIn(checkBlock) is not { } innerBranchId)
                continue;

            var guard = vocabulary.Guard(innerBranchId);
            if (guard is not { ThrowKind: GuardThrowKind.ArrayTypeMismatch, ExceptionType: { } exType })
                continue;

            // 存活边直达区域出口，或经无效果的纯重载块直达区域出口（例如调用 IsInst 后重载不可变数组长度）
            var exitBlock = region.Exits[0];
            var survivingTarget = vocabulary.TargetBlock(guard.SurvivingEdge);
            if (survivingTarget != exitBlock)
            {
                if (!region.InteriorBlocks.Contains(survivingTarget))
                    continue;
                var reloadEdges = vocabulary.OutgoingEdges(survivingTarget);
                if (reloadEdges.Count != 1
                    || vocabulary.IsExceptionalEdge(reloadEdges[0])
                    || vocabulary.TargetBlock(reloadEdges[0]) != exitBlock)
                    continue;
            }

            var innerPred = vocabulary.Branch(innerBranchId).ConditionForEdge(guard.ThrowEdge);
            if (innerPred is not { Kind: ConditionKind.EqualZero })
                continue;
            if (vocabulary.CallResult(innerPred.Left) is not { ResultIndex: 0, Call: var isInstCall })
                continue;

            var isInstHelper = vocabulary.Helper(isInstCall);
            var isInstInfo = vocabulary.Call(isInstCall);
            if (isInstHelper is not { Kind: HelperKind.IsInst }
                && isInstInfo.ResolvedOp is not { Kind: OpKind.IsInst })
                continue;

            if (vocabulary.Argument(isInstCall, 0) is not { } isInstVal
                || !vocabulary.SameValue(isInstVal, checkedValue))
                continue;

            if (vocabulary.Argument(isInstCall, 1) is not { } elemClassVal
                || !TryExtractElementClassArray(vocabulary, elemClassVal, out var arrayValue))
                continue;
            if (!vocabulary.AvailableBefore(arrayValue, region.Entry))
                continue;

            // 核对整个区域内仅有 c_is 与抛出 ArrayTypeMismatchException 的终结调用
            var regionEffects = vocabulary.Effects(region.Id);
            var throwEffects = vocabulary.Effects(guard.ThrowRegion);
            if (throwEffects.Count is not (1 or 2) || regionEffects.Count != 1 + throwEffects.Count)
                continue;

            var throwSites = new HashSet<SiteRef>(throwEffects.Select(e => e.Site));
            var declared = new List<DeclaredEffect>(regionEffects.Count);
            var involved = new List<SiteRef>(regionEffects.Count + 2) { region.Entry, SiteRef.From(innerBranchId) };
            var sawIsInst = false;
            var validEffects = true;

            foreach (var eff in regionEffects)
            {
                if (eff.Kind != EffectKind.Call || eff.Call is not { } cid)
                {
                    validEffects = false;
                    break;
                }
                if (cid == isInstCall)
                {
                    sawIsInst = true;
                }
                else if (!throwSites.Contains(eff.Site))
                {
                    validEffects = false;
                    break;
                }
                declared.Add(new DeclaredEffect(eff.Id, eff.Kind, eff.Site, EffectDisposition.AbsorbedByReplacement));
                involved.Add(eff.Site);
            }

            if (!validEffects || !sawIsInst)
                continue;

            var exitMappings = vocabulary.PreRegionExitMappings(region.Id);
            if (exitMappings is null)
                continue;

            BlockId? exceptionExit = region.ExceptionExits.Count == 1 ? region.ExceptionExits[0] : null;
            var credential = new FactCredential(
                Id,
                region.Entry,
                involved,
                [
                    "null-bypass-fast-arm",
                    "isinst-array-element-class",
                    "throw-array-type-mismatch-only",
                ]);

            sink.Emit(new RegionFact(
                region.Id,
                region.Entry,
                region.InteriorBlocks,
                region.SharedTerminalBlocks,
                new OperationRegion(
                    new RuntimeOp(OpKind.IsInstArrayElement, null),
                    [checkedValue, arrayValue],
                    ResultCount: 0,
                    ExceptionSource: guard.ThrowCall),
                declared,
                new SingleExit(exitBlock),
                region.ExitEdges,
                exceptionExit,
                exitMappings,
                credential));
        }
    }

    internal static bool TryExtractElementClassArray(IVocabulary vocabulary, ValueId elemClassVal, out ValueId arrayValue)
    {
        arrayValue = default;
        if (vocabulary.LoadAccess(elemClassVal) is not { } elemAccess)
            return false;
        if (vocabulary.Location(elemAccess) is not RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.Class,
                Field: RuntimeFieldKind.ClassElementClass,
                Base: var klassVal,
            })
            return false;
        if (vocabulary.LoadAccess(klassVal) is not { } klassAccess)
            return false;
        if (vocabulary.Location(klassAccess) is not RuntimeFieldLocation
            {
                Struct: RuntimeStructKind.Object or RuntimeStructKind.Array,
                Field: RuntimeFieldKind.ObjectKlass,
                Base: var arrVal,
            })
            return false;

        arrayValue = arrVal;
        return true;
    }
}

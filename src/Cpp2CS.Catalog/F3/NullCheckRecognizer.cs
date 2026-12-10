using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F3;

/// <summary>
/// 目录项 f3.null-check（模板目录 §2.2；il2cpp-codegen-il2cpp.h:298-304）：
/// 识别“判零一侧仅抛出 NullReferenceException”的守卫分支（含私有抛出块与共享抛出块），
/// 替换为 NullCheck(tested) 运行时操作。
/// </summary>
public sealed class NullCheckRecognizer : IRecognizer
{
    public string Id => "f3.null-check";
    public string Family => "F3";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var branchId in vocabulary.Branches)
        {
            var guard = vocabulary.Guard(branchId);
            if (guard is not { ThrowKind: GuardThrowKind.NullReference, ExceptionType: { } exType })
                continue;

            var region = vocabulary.Region(branchId);
            if (region is null || region.Exits.Count != 1 || region.ExceptionExits.Count > 1)
                continue;

            var pred = vocabulary.Branch(branchId).ConditionForEdge(guard.ThrowEdge);
            if (pred is not { Kind: ConditionKind.EqualZero })
                continue;

            var tested = pred.Left;
            if (!vocabulary.AvailableBefore(tested, region.Entry))
                continue;

            if (!TryCollectThrowEffects(vocabulary, region, exType, allowNullCheckHelper: true, out var declared, out var involved))
                continue;

            var credential = new FactCredential(
                Id,
                region.Entry,
                involved,
                ["guard-null-reference", "equal-zero-on-throw-edge", "throw-arm-matching-exception-only"]);

            sink.Emit(new RegionFact(
                region.Id,
                region.Entry,
                region.InteriorBlocks,
                region.SharedTerminalBlocks,
                new OperationRegion(new RuntimeOp(OpKind.NullCheck, null), [tested], ExceptionSource: guard.ThrowCall),
                declared,
                new SingleExit(region.Exits[0]),
                region.ExitEdges,
                guard.ExceptionExit,
                [],
                credential));
        }
    }

    internal static bool TryCollectThrowEffects(
        IVocabulary vocabulary,
        RegionInfo region,
        TypeRef expectedExceptionType,
        bool allowNullCheckHelper,
        out List<DeclaredEffect> declared,
        out List<SiteRef> involved)
    {
        declared = [];
        involved = [region.Entry];

        var effects = vocabulary.Effects(region.Id);
        if (effects.Count == 0)
            return false;

        foreach (var eff in effects)
        {
            if (eff.Kind != EffectKind.Call || eff.Call is not { } callId)
                return false;

            var helper = vocabulary.Helper(callId);
            var callInfo = vocabulary.Call(callId);

            var matches = (allowNullCheckHelper && (helper is { Kind: HelperKind.NullCheck } || callInfo.ResolvedOp is { Kind: OpKind.NullCheck }))
                || (helper is { Kind: HelperKind.Throw, ExceptionType: { } helperEx }
                    && TypeRefs.Representations.Equals(helperEx, expectedExceptionType))
                || (callInfo.ResolvedOp is { Kind: OpKind.ThrowNew, Operand: TypeRef opEx }
                    && TypeRefs.Representations.Equals(opEx, expectedExceptionType));

            if (!matches)
                return false;

            declared.Add(new DeclaredEffect(eff.Id, eff.Kind, eff.Site, EffectDisposition.AbsorbedByReplacement));
            involved.Add(eff.Site);
        }

        return true;
    }
}

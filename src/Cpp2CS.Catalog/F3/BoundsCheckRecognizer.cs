using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F3;

/// <summary>
/// 目录项 f3.bounds-check（模板目录 §2.2；il2cpp-codegen-il2cpp.h:474-480）：
/// 识别“无符号越界比较一侧仅抛出 IndexOutOfRangeException”的守卫分支（含私有抛出块与共享抛出块），
/// 替换为 BoundsCheck(index, length) 运行时操作。
/// </summary>
public sealed class BoundsCheckRecognizer : IRecognizer
{
    public string Id => "f3.bounds-check";
    public string Family => "F3";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var branchId in vocabulary.Branches)
        {
            var guard = vocabulary.Guard(branchId);
            if (guard is not { ThrowKind: GuardThrowKind.IndexOutOfRange, ExceptionType: { } exType })
                continue;

            var region = vocabulary.Region(branchId);
            if (region is null || region.Exits.Count != 1 || region.ExceptionExits.Count > 1)
                continue;

            var pred = vocabulary.Branch(branchId).ConditionForEdge(guard.ThrowEdge);
            if (!TryExtractBoundsOperands(pred, out var indexVal, out var lengthVal))
                continue;

            if (!vocabulary.AvailableBefore(indexVal, region.Entry)
                || !vocabulary.AvailableBefore(lengthVal, region.Entry))
                continue;

            if (!NullCheckRecognizer.TryCollectThrowEffects(vocabulary, region, exType, allowNullCheckHelper: false, out var declared, out var involved))
                continue;

            var credential = new FactCredential(
                Id,
                region.Entry,
                involved,
                ["guard-index-out-of-range", "unsigned-bounds-compare-on-throw-edge", "throw-arm-matching-exception-only"]);

            sink.Emit(new RegionFact(
                region.Id,
                region.Entry,
                region.InteriorBlocks,
                region.SharedTerminalBlocks,
                new OperationRegion(new RuntimeOp(OpKind.BoundsCheck, null), [indexVal, lengthVal], ExceptionSource: guard.ThrowCall),
                declared,
                new SingleExit(region.Exits[0]),
                region.ExitEdges,
                guard.ExceptionExit,
                [],
                credential));
        }
    }

    internal static bool TryExtractBoundsOperands(ConditionPredicate? pred, out ValueId indexVal, out ValueId lengthVal)
    {
        switch (pred)
        {
            case { Kind: ConditionKind.UnsignedGreaterOrEqual, Right: { } len }:
                indexVal = pred.Left;
                lengthVal = len;
                return true;

            case { Kind: ConditionKind.UnsignedLessOrEqual, Right: { } idx }:
                indexVal = idx;
                lengthVal = pred.Left;
                return true;

            default:
                indexVal = default;
                lengthVal = default;
                return false;
        }
    }
}

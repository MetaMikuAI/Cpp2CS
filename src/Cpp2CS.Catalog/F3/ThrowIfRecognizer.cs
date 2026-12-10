using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F3;

/// <summary>
/// 目录项 f3.throw-if（模板目录 §2.2、§2.19、§2.29；il2cpp-codegen-il2cpp.h:653-659）：
/// 识别“一般条件成立即直接抛出固定运行时异常”的守卫分支（如除零检查、常量 0 下标折叠后的 length == 0、
/// 无效转换检查等未被 f3.null-check 与 f3.bounds-check 覆盖的守卫），替换为 ThrowIf(exType, [throwCond])。
/// </summary>
public sealed class ThrowIfRecognizer : IRecognizer
{
    public string Id => "f3.throw-if";
    public string Family => "F3";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var branchId in vocabulary.Branches)
        {
            var guard = vocabulary.Guard(branchId);
            if (guard is null || guard.ThrowKind == GuardThrowKind.ManagedThrow || guard.ExceptionType is not { } exType)
                continue;

            var region = vocabulary.Region(branchId);
            if (region is null || region.Exits.Count != 1 || region.ExceptionExits.Count > 1)
                continue;

            var branch = vocabulary.Branch(branchId);
            var pred = branch.ConditionForEdge(guard.ThrowEdge);

            // 与 f3.null-check 和 f3.bounds-check 保持同站点严格互斥
            if (guard.ThrowKind == GuardThrowKind.NullReference
                && pred is { Kind: ConditionKind.EqualZero }
                && vocabulary.AvailableBefore(pred.Left, region.Entry))
                continue;

            if (guard.ThrowKind == GuardThrowKind.IndexOutOfRange
                && BoundsCheckRecognizer.TryExtractBoundsOperands(pred, out var idxVal, out var lenVal)
                && vocabulary.AvailableBefore(idxVal, region.Entry)
                && vocabulary.AvailableBefore(lenVal, region.Entry))
                continue;

            if (branch.ConditionValueForEdge(guard.ThrowEdge) is not { } throwCond
                || !vocabulary.AvailableBefore(throwCond, region.Entry))
                continue;

            if (!NullCheckRecognizer.TryCollectThrowEffects(vocabulary, region, exType, allowNullCheckHelper: false, out var declared, out var involved))
                continue;

            var credential = new FactCredential(
                Id,
                region.Entry,
                involved,
                ["guard-runtime-exception", "throw-edge-condition-available", "throw-arm-matching-exception-only"]);

            sink.Emit(new RegionFact(
                region.Id,
                region.Entry,
                region.InteriorBlocks,
                region.SharedTerminalBlocks,
                new OperationRegion(new RuntimeOp(OpKind.ThrowIf, exType), [throwCond], ExceptionSource: guard.ThrowCall),
                declared,
                new SingleExit(region.Exits[0]),
                region.ExitEdges,
                guard.ExceptionExit,
                [],
                credential));
        }
    }
}

using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F1;

/// <summary>
/// 目录项 f1.metadata-guard（模板目录 §1.5、§2.5；il2cpp-codegen-il2cpp.cpp:101-110；口径 K3）：
/// 识别“读取零初值可写守卫字节并判零 → 冷侧仅做元数据槽初始化并写回非零守卫字节 → 汇合”的幂等初始化守卫，
/// 产出整段消去区域事实（EliminateRegion）。
/// </summary>
public sealed class MetadataGuardRecognizer : IRecognizer
{
    public string Id => "f1.metadata-guard";
    public string Family => "F1";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var branchId in vocabulary.Branches)
        {
            var region = vocabulary.Region(branchId);
            if (region is null || region.Exits.Count != 1 || region.ExceptionExits.Count != 0
                || region.SharedTerminalBlocks.Count != 0 || region.Arms.Count != 2)
                continue;

            var arm0 = region.Arms[0];
            var arm1 = region.Arms[1];
            RegionArm coldArm;
            if (arm0.GoesDirectlyToExit && !arm1.GoesDirectlyToExit && !arm1.OnlyThrows)
                coldArm = arm1;
            else if (arm1.GoesDirectlyToExit && !arm0.GoesDirectlyToExit && !arm0.OnlyThrows)
                coldArm = arm0;
            else
                continue;

            var branch = vocabulary.Branch(branchId);
            var coldPred = branch.ConditionForEdge(coldArm.EntryEdge);
            if (coldPred is not ({ Kind: ConditionKind.EqualZero } or { Kind: ConditionKind.BitZero, BitIndex: 0 }))
                continue;

            if (vocabulary.LoadAccess(coldPred.Left) is not { } flagReadAccess)
                continue;
            if (vocabulary.Location(flagReadAccess) is not GuardFlagLocation { IsZeroInitializedWritableByte: true } guardFlag)
                continue;

            var effects = vocabulary.Effects(region.Id);
            if (effects.Count < 2)
                continue;

            var initCallCount = 0;
            var flagWriteCount = 0;
            var allValid = true;
            var declared = new List<DeclaredEffect>(effects.Count);
            var involved = new List<SiteRef> { region.Entry, SiteRef.From(flagReadAccess) };

            foreach (var eff in effects)
            {
                switch (eff.Kind)
                {
                    case EffectKind.Call when eff.Call is { } callId:
                        var helper = vocabulary.Helper(callId);
                        if (helper is not { Kind: HelperKind.InitMetadata })
                        {
                            allValid = false;
                            break;
                        }
                        if (vocabulary.Argument(callId, 0) is not { } slotArg || !IsMetadataSlotAddress(vocabulary, slotArg))
                        {
                            allValid = false;
                            break;
                        }
                        initCallCount++;
                        declared.Add(new DeclaredEffect(eff.Id, eff.Kind, eff.Site, EffectDisposition.EliminatedBookkeeping));
                        involved.Add(eff.Site);
                        break;

                    case EffectKind.MemoryWrite when eff.Access is { } writeId:
                    case EffectKind.OrderedAccess when eff.OrderedKind == OrderedAccessKind.Store && eff.Access is { } ordWriteId:
                        var accessId = eff.Access!.Value;
                        var writeInfo = vocabulary.Access(accessId);
                        if (writeInfo.Location is not GuardFlagLocation { IsZeroInitializedWritableByte: true } writtenFlag
                            || writtenFlag.Flag != guardFlag.Flag)
                        {
                            allValid = false;
                            break;
                        }
                        if (writeInfo.Value is not { } writtenVal
                            || vocabulary.Constant(writtenVal) is not { RawBits: not 0 })
                        {
                            allValid = false;
                            break;
                        }
                        flagWriteCount++;
                        declared.Add(new DeclaredEffect(eff.Id, eff.Kind, eff.Site, EffectDisposition.EliminatedBookkeeping));
                        involved.Add(eff.Site);
                        break;

                    case EffectKind.OrderedAccess when eff.OrderedKind == OrderedAccessKind.Load && eff.Access is { } ordReadId:
                        if (vocabulary.Location(ordReadId) is not GuardFlagLocation { IsZeroInitializedWritableByte: true } ordFlag
                            || ordFlag.Flag != guardFlag.Flag)
                        {
                            allValid = false;
                            break;
                        }
                        declared.Add(new DeclaredEffect(eff.Id, eff.Kind, eff.Site, EffectDisposition.EliminatedBookkeeping));
                        involved.Add(eff.Site);
                        break;

                    default:
                        allValid = false;
                        break;
                }

                if (!allValid) break;
            }

            if (!allValid || initCallCount == 0 || flagWriteCount == 0)
                continue;

            if (vocabulary.PreRegionExitMappings(region.Id) is not { } exitMappings)
                continue;

            var credential = new FactCredential(
                Id,
                region.Entry,
                involved,
                ["guard-flag-zero-check", "cold-arm-init-metadata-only", "guard-flag-nonzero-store"]);

            sink.Emit(new RegionFact(
                region.Id,
                region.Entry,
                region.InteriorBlocks,
                region.SharedTerminalBlocks,
                new EliminateRegion(),
                declared,
                new SingleExit(region.Exits[0]),
                region.ExitEdges,
                null,
                exitMappings,
                credential));
        }
    }

    internal static bool IsMetadataSlotAddress(IVocabulary vocabulary, ValueId arg) =>
        vocabulary.Entity(arg) is { IsSlotAddress: true }
        || vocabulary.AddressOf(arg) is MetadataSlotLocation;
}

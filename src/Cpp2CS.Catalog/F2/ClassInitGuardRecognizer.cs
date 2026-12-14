using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F2;

/// <summary>
/// 目录项 f2.class-init-guard（模板目录 §2.4；il2cpp-codegen-il2cpp.h:667-671）：
/// 识别“读取 Il2CppClass.cctor_finished_or_no_cctor 判零 → 冷侧仅调用 il2cpp_codegen_runtime_class_init(klass) → 汇合”
/// 的类初始化守卫区域，替换为单个 RunClassConstructor(ownerType) 运行时操作。
/// </summary>
public sealed class ClassInitGuardRecognizer : IRecognizer
{
    public string Id => "f2.class-init-guard";
    public string Family => "F2";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var branchId in vocabulary.Branches)
        {
            var pair = vocabulary.PairedBranchRegion(branchId);
            var region = pair ?? vocabulary.Region(branchId);
            if (region is null || region.Exits.Count != (pair is null ? 1 : 2) || region.ExceptionExits.Count > (pair is null ? 1 : 0)
                || region.SharedTerminalBlocks.Count != 0 || region.Arms.Count != 2)
                continue;

            var arm0 = region.Arms[0];
            var arm1 = region.Arms[1];
            if (arm0.OnlyThrows || arm1.OnlyThrows)
                continue;

            var branch = vocabulary.Branch(branchId);
            RegionArm? coldArm = null;
            RegionArm? fastArm = null;
            AccessSiteId flagReadAccess = default;
            ValueId klassVal = default;
            TypeRef? ownerType = null;

            foreach (var (candidateCold, candidateFast) in new[] { (arm0, arm1), (arm1, arm0) })
            {
                if (vocabulary.Effects(candidateFast.ArmRegion).Count != 0)
                    continue;
                var pred = branch.ConditionForEdge(candidateCold.EntryEdge);
                if (pred is not ({ Kind: ConditionKind.EqualZero } or { Kind: ConditionKind.BitZero, BitIndex: 0 }))
                    continue;
                if (vocabulary.LoadAccess(pred.Left) is not { } readAccess)
                    continue;
                if (vocabulary.Location(readAccess) is not RuntimeFieldLocation
                    {
                        Struct: RuntimeStructKind.Class,
                        Field: RuntimeFieldKind.ClassCctorFinishedOrNoCctor,
                        Base: var kVal,
                    })
                    continue;
                if (vocabulary.Entity(kVal) is not { Kind: MetadataEntityKind.Class, Type: { } owner })
                    continue;

                coldArm = candidateCold;
                fastArm = candidateFast;
                flagReadAccess = readAccess;
                klassVal = kVal;
                ownerType = owner;
                break;
            }

            if (coldArm is null || fastArm is null || ownerType is null)
                continue;

            var effects = vocabulary.Effects(region.Id);
            var protectedInit = region.ExceptionExits.Count == 1;
            if (effects.Count == 0 || (pair is not null || protectedInit) && effects.Count != 1)
                continue;

            CallSiteId? initCall = null;
            var allValid = true;
            var declared = new List<DeclaredEffect>(effects.Count);
            var involved = new List<SiteRef> { region.Entry, SiteRef.From(flagReadAccess) };

            foreach (var eff in effects)
            {
                switch (eff.Kind)
                {
                    case EffectKind.Call when eff.Call is { } callId:
                        var helper = vocabulary.Helper(callId);
                        var callInfo = vocabulary.Call(callId);
                        var isClassInitCall = helper is { Kind: HelperKind.ClassInit }
                            || callInfo.ResolvedOp is { Kind: OpKind.RunClassConstructor };
                        if (!isClassInitCall || pair is not null && callInfo.ResolvedOp is not { Kind: OpKind.RunClassConstructor })
                        {
                            allValid = false;
                            break;
                        }
                        if (!MatchesClassArgument(vocabulary, callId, klassVal, ownerType))
                        {
                            allValid = false;
                            break;
                        }
                        initCall = callId;
                        declared.Add(new DeclaredEffect(eff.Id, eff.Kind, eff.Site, EffectDisposition.AbsorbedByReplacement));
                        involved.Add(eff.Site);
                        break;

                    case EffectKind.OrderedAccess when eff.OrderedKind == OrderedAccessKind.Load && eff.Access is { } ordReadId:
                        if (vocabulary.Location(ordReadId) is not RuntimeFieldLocation
                            {
                                Struct: RuntimeStructKind.Class,
                                Field: RuntimeFieldKind.ClassCctorFinishedOrNoCctor or RuntimeFieldKind.ClassCctorStarted,
                                Base: var ordKlass,
                            }
                            || !SameClassValue(vocabulary, ordKlass, klassVal, ownerType))
                        {
                            allValid = false;
                            break;
                        }
                        declared.Add(new DeclaredEffect(eff.Id, eff.Kind, eff.Site, EffectDisposition.AbsorbedByReplacement));
                        involved.Add(eff.Site);
                        break;

                    default:
                        allValid = false;
                        break;
                }

                if (!allValid) break;
            }

            if (!allValid || initCall is not { } init)
                continue;

            // 仅保留冷臂唯一初始化调用本身的异常边，快臂直接汇合。
            if (protectedInit && (!fastArm.GoesDirectlyToExit || region.InteriorBlocks is not [var cold]
                || region.ExceptionEdges is not [var edge] || vocabulary.SourceBlock(edge) != cold
                || vocabulary.Call(init) is not { Block: var source, Form: CallForm.Direct, ResolvedOp.Kind: OpKind.RunClassConstructor }
                || source != cold || vocabulary.Helper(init)?.Kind != HelperKind.ClassInit))
                continue;

            // 双出口只允许原样留下的入口前值；不声明任何逃逸值或 φ 的替代来源。
            IReadOnlyList<ExitValueMapping>? exitMappings = pair is null ? vocabulary.PreRegionExitMappings(region.Id) : [];
            if (exitMappings is null)
                continue;

            var conditions = new List<string> { "cctor-finished-zero-check", "cold-arm-class-init-only", "matching-class-entity" };
            if (pair is not null) conditions.Add("paired-branch-exits");
            if (protectedInit) conditions.Add("protected-class-init");
            var credential = new FactCredential(Id, region.Entry, involved, conditions);

            sink.Emit(new RegionFact(
                region.Id,
                region.Entry,
                region.InteriorBlocks,
                region.SharedTerminalBlocks,
                new OperationRegion(new RuntimeOp(OpKind.RunClassConstructor, ownerType), [], ExceptionSource: protectedInit ? init : null),
                declared,
                pair is null ? new SingleExit(region.Exits[0]) : new RepeatedBranchExit(fastArm.EntryEdge),
                region.ExitEdges,
                protectedInit ? region.ExceptionExits[0] : null,
                exitMappings,
                credential));
        }
    }

    private static bool MatchesClassArgument(IVocabulary vocabulary, CallSiteId callId, ValueId klassVal, TypeRef ownerType)
    {
        if (vocabulary.Argument(callId, 0) is { } arg0)
            return SameClassValue(vocabulary, arg0, klassVal, ownerType);
        return vocabulary.Call(callId).ResolvedOp is { Kind: OpKind.RunClassConstructor, Operand: TypeRef opType }
            && TypeRefs.Representations.Equals(opType, ownerType);
    }

    private static bool SameClassValue(IVocabulary vocabulary, ValueId candidate, ValueId klassVal, TypeRef ownerType)
    {
        if (vocabulary.SameValue(candidate, klassVal))
            return true;
        return vocabulary.Entity(candidate) is { Kind: MetadataEntityKind.Class, Type: { } candType }
            && TypeRefs.Representations.Equals(candType, ownerType);
    }
}

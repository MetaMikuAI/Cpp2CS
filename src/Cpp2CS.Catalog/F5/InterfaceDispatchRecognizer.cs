using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F5;

/// <summary>
/// 目录项 f5.interface-dispatch（模板目录 §2.10；il2cpp-codegen-il2cpp.h:384-394；ECMA-335 III.4.2）：
/// 识别单入口单出口的接口偏移表快路径搜索 + HelperKind.InterfaceLookup 慢路径区域，
/// 替换为 OperationRegion(OpKind.InterfaceInvokeData, (ifaceType, slot), [receiver, iface, slot])。
/// </summary>
public sealed class InterfaceDispatchRecognizer : IRecognizer
{
    public string Id => "f5.interface-dispatch";
    public string Family => "F5";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var branchId in vocabulary.Branches)
        {
            var region = vocabulary.Region(branchId);
            if (region is null || region.Arms.Count != 2 || region.Exits.Count != 1
                || region.SharedTerminalBlocks.Count != 0 || region.ExceptionExits.Count > 1
                || region.EscapingValues.Count != 0)
                continue;

            var branch = vocabulary.Branch(branchId);
            ValueId receiverVal = default;
            var matchedHead = false;
            foreach (var arm in region.Arms)
            {
                var pred = branch.ConditionForEdge(arm.EntryEdge);
                if (pred is not { Kind: ConditionKind.EqualZero })
                    continue;
                var countVal = pred.Left;
                for (var depth = 0; depth < 4 && vocabulary.Operation(countVal) is { Op: ValueOpKind.ZeroExtend, Operands: [var inner] }; depth++)
                    countVal = inner;
                if (vocabulary.LoadAccess(countVal) is not { } countAccess)
                    continue;
                if (vocabulary.Location(countAccess) is not RuntimeFieldLocation
                    {
                        Struct: RuntimeStructKind.Class,
                        Field: RuntimeFieldKind.ClassInterfaceOffsetsCount,
                        Base: var klassVal,
                    })
                    continue;
                if (!VirtualCallRecognizer.TryKlassOwner(vocabulary, klassVal, out var objVal))
                    continue;

                receiverVal = objVal;
                matchedHead = true;
                break;
            }
            if (!matchedHead)
                continue;

            var effects = vocabulary.Effects(region.Id);
            if (effects.Count != 1 || effects[0].Kind != EffectKind.Call || effects[0].Call is not { } lookupCall)
                continue;

            var helper = vocabulary.Helper(lookupCall);
            if (helper is not { Kind: HelperKind.InterfaceLookup })
                continue;

            if (vocabulary.Argument(lookupCall, 0) is not { } argReceiver
                || !vocabulary.SameValue(argReceiver, receiverVal))
                continue;

            if (vocabulary.Argument(lookupCall, 1) is not { } argIface
                || vocabulary.Entity(argIface) is not
                {
                    Kind: MetadataEntityKind.Class,
                    Type: DefinitionRef { Definition.IsInterface: true } ifaceType,
                    IsSlotAddress: false,
                })
                continue;

            if (vocabulary.Argument(lookupCall, 2) is not { } argSlot
                || vocabulary.Constant(argSlot) is not { RawBits: < ushort.MaxValue } slotConst)
                continue;

            if (!vocabulary.AvailableBefore(receiverVal, region.Entry)
                || !vocabulary.AvailableBefore(argIface, region.Entry)
                || !vocabulary.AvailableBefore(argSlot, region.Entry))
                continue;

            var lookupInfo = vocabulary.Call(lookupCall);
            if (lookupInfo.Results.Count == 0)
                continue;
            var lookupResult = lookupInfo.Results[0];

            // 找到出口块中将慢路径 InterfaceLookup 结果与快路径偏移表地址汇合的唯一 VirtualInvokeData* φ
            if (region.ExitEdges.Count != 2)
                continue;

            var exitBlock = region.Exits[0];
            ValueId? dataPhi = null;
            var multipleDataPhis = false;
            var otherMappings = new List<ExitValueMapping>();
            var exitPhisValid = true;
            var seenPhis = new HashSet<ValueId>();

            foreach (var phiVal in region.ExitPhis)
            {
                if (!seenPhis.Add(phiVal))
                    continue;

                var e0 = vocabulary.EdgeValue(phiVal, region.ExitEdges[0]);
                var e1 = vocabulary.EdgeValue(phiVal, region.ExitEdges[1]);
                if (e0 is null || e1 is null)
                {
                    exitPhisValid = false;
                    break;
                }

                var isSlow0 = vocabulary.SameValue(e0.Value, lookupResult);
                var isSlow1 = vocabulary.SameValue(e1.Value, lookupResult);
                if (isSlow0 ^ isSlow1)
                {
                    var fastVal = isSlow0 ? e1.Value : e0.Value;
                    if (vocabulary.Kind(fastVal) == ValueKind.Unknown)
                    {
                        exitPhisValid = false;
                        break;
                    }
                    if (dataPhi is not null)
                    {
                        multipleDataPhis = true;
                        break;
                    }
                    dataPhi = phiVal;
                    continue;
                }

                // 其余出口 φ 若双边皆非未知且等价于区域前既有值，显式补充对应；含慢路径调用破坏项的 φ 交由应用器核对
                var k0 = vocabulary.Kind(e0.Value);
                var k1 = vocabulary.Kind(e1.Value);
                if (k0 != ValueKind.Unknown && k1 != ValueKind.Unknown)
                {
                    if (vocabulary.SameValue(e0.Value, e1.Value) && vocabulary.AvailableBefore(e0.Value, region.Entry))
                        otherMappings.Add(new ExitValueMapping(phiVal, exitBlock, new PreRegionValueSource(e0.Value)));
                    else
                    {
                        exitPhisValid = false;
                        break;
                    }
                }
            }

            if (!exitPhisValid || multipleDataPhis || dataPhi is null)
                continue;

            var slot = (int)slotConst.RawBits;
            var mappings = new List<ExitValueMapping>(otherMappings.Count + 1)
            {
                new(dataPhi.Value, exitBlock, new ReplacementResultSource(0)),
            };
            mappings.AddRange(otherMappings);

            var declared = new[]
            {
                new DeclaredEffect(effects[0].Id, effects[0].Kind, effects[0].Site, EffectDisposition.AbsorbedByReplacement),
            };
            BlockId? exceptionExit = region.ExceptionExits.Count == 1 ? region.ExceptionExits[0] : null;
            var credential = new FactCredential(
                Id,
                region.Entry,
                [region.Entry, effects[0].Site],
                ["interface-offsets-count-guard", "single-interface-lookup-slow-path", "invoke-data-exit-phi"]);

            sink.Emit(new RegionFact(
                region.Id,
                region.Entry,
                region.InteriorBlocks,
                region.SharedTerminalBlocks,
                new OperationRegion(
                    new RuntimeOp(OpKind.InterfaceInvokeData, ValueTuple.Create<object?, int>(ifaceType, slot)),
                    [receiverVal, argIface, argSlot],
                    ResultCount: 1,
                    ExceptionSource: lookupCall),
                declared,
                new SingleExit(exitBlock),
                region.ExitEdges,
                exceptionExit,
                mappings,
                credential));
        }
    }
}

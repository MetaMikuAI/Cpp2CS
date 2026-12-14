using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Catalog.F4;

/// <summary>
/// 目录项 f4.type-hierarchy-throw（模板目录 §2.14；ClassInlines.h:16；il2cpp-codegen-il2cpp.h:259-296；ECMA-335 III.4.3）：
/// 识别已被 f3.throw-if 归约出的两条连续 HasParentUnsafe 异常守卫（先深度不足抛出 exType，后继承表项不匹配抛出同一 exType），
/// 合并替换为单条 OpKind.CheckType((targetType, exType), [klass])。
/// </summary>
public sealed class TypeHierarchyThrowRecognizer : IRecognizer
{
    public string Id => "f4.type-hierarchy-throw";
    public string Family => "F4";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        var callsByBlock = new Dictionary<BlockId, List<CallSiteId>>();
        foreach (var cid in vocabulary.Calls)
        {
            var blk = vocabulary.Call(cid).Block;
            if (!callsByBlock.TryGetValue(blk, out var list))
                callsByBlock[blk] = list = [];
            list.Add(cid);
        }

        var writeBlocks = new HashSet<BlockId>();
        foreach (var aid in vocabulary.Accesses)
        {
            var acc = vocabulary.Access(aid);
            if (acc.Kind == AccessKind.Write || acc.IsOrdered)
                writeBlocks.Add(acc.Block);
        }

        foreach (var c1 in vocabulary.Calls)
        {
            var c1Info = vocabulary.Call(c1);
            if (c1Info.ResolvedOp is not { Kind: OpKind.ThrowIf, Operand: TypeRef exType })
                continue;

            var entryBlock = c1Info.Block;
            if (vocabulary.BranchIn(entryBlock) is not null)
                continue;
            if (!callsByBlock.TryGetValue(entryBlock, out var entryCalls) || entryCalls[^1] != c1)
                continue;

            var entryNormalOuts = new List<EdgeId>();
            BlockId? entryEx = null;
            foreach (var e in vocabulary.OutgoingEdges(entryBlock))
            {
                if (vocabulary.IsExceptionalEdge(e)) entryEx = vocabulary.TargetBlock(e);
                else entryNormalOuts.Add(e);
            }
            if (entryNormalOuts.Count != 1)
                continue;

            var checkBlock = vocabulary.TargetBlock(entryNormalOuts[0]);
            if (checkBlock == entryBlock || vocabulary.BranchIn(checkBlock) is not null || writeBlocks.Contains(checkBlock))
                continue;

            var checkIns = vocabulary.IncomingEdges(checkBlock);
            if (checkIns.Count != 1 || vocabulary.SourceBlock(checkIns[0]) != entryBlock)
                continue;

            if (!callsByBlock.TryGetValue(checkBlock, out var checkCalls) || checkCalls.Count != 1)
                continue;
            var c2 = checkCalls[0];
            var c2Info = vocabulary.Call(c2);
            if (c2Info.ResolvedOp is not { Kind: OpKind.ThrowIf, Operand: TypeRef exType2 }
                || !TypeRefs.Representations.Equals(exType, exType2))
                continue;

            var checkNormalOuts = new List<EdgeId>();
            BlockId? checkEx = null;
            foreach (var e in vocabulary.OutgoingEdges(checkBlock))
            {
                if (vocabulary.IsExceptionalEdge(e)) checkEx = vocabulary.TargetBlock(e);
                else checkNormalOuts.Add(e);
            }
            if (checkNormalOuts.Count != 1 || checkEx != entryEx)
                continue;

            var exitEdge = checkNormalOuts[0];
            var exitBlock = vocabulary.TargetBlock(exitEdge);
            if (exitBlock == entryBlock || exitBlock == checkBlock)
                continue;

            if (vocabulary.Argument(c1, 0) is not { } cond1
                || !TypeHierarchyCheckRecognizer.TryMatchDepthLessValue(cond1, vocabulary, out var klassVal, out var objVal, out var targetVal, out var targetType, out var targetDepthVal))
                continue;

            var entrySite = SiteRef.From(c1);
            if (!vocabulary.AvailableBefore(klassVal, entrySite))
                continue;

            if (vocabulary.Argument(c2, 0) is not { } cond2
                || !TypeHierarchyCheckRecognizer.TryMatchEntryMismatchValue(cond2, vocabulary, klassVal, objVal, targetVal, targetType, targetDepthVal))
                continue;

            var exitMappings = new List<ExitValueMapping>();
            var exitPhisOk = true;
            foreach (var phiVal in vocabulary.BlockPhis(exitBlock))
            {
                var incoming = vocabulary.EdgeValue(phiVal, exitEdge);
                if (incoming is null) { exitPhisOk = false; break; }
                if (vocabulary.AvailableBefore(incoming.Value, entrySite))
                    exitMappings.Add(new ExitValueMapping(phiVal, exitBlock, new PreRegionValueSource(incoming.Value)));
                else if (vocabulary.Constant(incoming.Value) is { } cst)
                    exitMappings.Add(new ExitValueMapping(phiVal, exitBlock, new ConstantExitSource(cst)));
                else { exitPhisOk = false; break; }
            }
            if (!exitPhisOk)
                continue;

            var declared = new[]
            {
                new DeclaredEffect(default, EffectKind.Call, SiteRef.From(c1), EffectDisposition.AbsorbedByReplacement),
                new DeclaredEffect(default, EffectKind.Call, SiteRef.From(c2), EffectDisposition.AbsorbedByReplacement),
            };
            var credential = new FactCredential(
                Id,
                entrySite,
                [entrySite, SiteRef.From(c2)],
                ["has-parent-unsafe", "consecutive-throw-if", "matching-exception-type"]);

            sink.Emit(new RegionFact(
                default,
                entrySite,
                [checkBlock],
                [],
                new OperationRegion(
                    new RuntimeOp(OpKind.CheckType, ValueTuple.Create<TypeRef, TypeRef>(targetType, exType)),
                    [klassVal],
                    ResultCount: 0,
                    ExceptionSource: c1),
                declared,
                new SingleExit(exitBlock),
                [exitEdge],
                entryEx,
                exitMappings,
                credential));
        }
    }
}

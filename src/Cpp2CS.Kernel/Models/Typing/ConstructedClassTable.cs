using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

// 只有正常构造返回与该接收者对应，且所有原生路径都保持表的发布条件，调用点才取得此凭据。
internal sealed record ConstructedTableUse(ClassTableSlot Slot, NativeConstruction Origin, ReadSym Read, ulong Call, Func<ulong, ulong, bool> At);

/// <summary>构造正常返回前，同一闭合声明类是否已实际解引用自己的 RGCTX 表。</summary>
internal static class ConstructedClassTable
{
    internal static ulong[] NormalReturns(MethodAnalysis analysis, TypeOracle oracle)
    {
        if (!analysis.Method.Method.IsReferenceConstructor || analysis.Method.DeclaringType is not DefinitionRef { Arguments.Count: > 0 } owner
            || owner.ContainsGenericParameter() || analysis.Function.Blocks.Any(b => b.Handler is not null || b.IsLandingPad || b.Statements.Any(s => s is Opaque))) return [];
        var values = analysis.Values;
        bool Preserved(Stmt statement) => Preserves(analysis, oracle, statement, null);
        var reads = (from block in analysis.Function.Blocks from definition in block.Statements.OfType<Define>()
            from read in values.RequiredReadsAt(definition)
            where read.Order == MemoryOrder.None && ReferenceEquals(read.Site, definition)
                && oracle.UnverifiedRgctxRead(read)?.Slot is { Table.Owner: { Kind: SymbolKind.Class, Value: DefinitionRef type } }
                && TypeRefs.Representations.Equals(type, owner) && Snapshot(oracle, read) is { } snapshot
                && Between(analysis, snapshot.Site, Point(values, definition), Preserved)
            select definition).ToArray();
        if (reads.Length == 0) return [];
        var witnesses = new HashSet<ulong>();
        foreach (var exit in analysis.Function.Blocks.Where(b => b.Successors.Count == 0))
        {
            if (exit.Statements.LastOrDefault() is Trap or Call { Op.Kind: OpKind.Throw or OpKind.ThrowNew or OpKind.Rethrow }) continue;
            if (exit.Statements.LastOrDefault() is not (Return or Call { Kind: CallKind.Tail })) return [];
            var witness = reads.FirstOrDefault(read => Between(analysis, read, new(exit, exit.Statements.Count), Preserved));
            if (witness is null) return [];
            witnesses.Add(witness.Address);
        }
        return witnesses.Order().ToArray();
    }

    private sealed record HiddenInput(ReadSym Snapshot, ReadSym Read, ClassTableSlot Slot, Sym Receiver, Call Call);

    private static Sym? Receiver(ValueModel values, CallShape shape) =>
        shape.Signature?.Arguments is [{ Index: -1, Pieces: [var piece] }, ..] ? values.BoundInput(shape.Call, piece, -1)?.Value : null;

    private static IEnumerable<HiddenInput> Inputs(MethodAnalysis analysis, TypeOracle oracle, IEnumerable<CallShape> calls)
    {
        var values = analysis.Values;
        foreach (var shape in calls)
        {
            var call = shape.Call;
            if (shape.MethodInfoInput is not { } info
                || values.BoundInput(call, info, MachineSignature.MethodInfoIndex)?.Value is not ReadSym { Order: MemoryOrder.None } read
                || oracle.UnverifiedRgctxRead(read)?.Slot is not { Table.Owner: { Kind: SymbolKind.Class, Value: DefinitionRef owner } } slot
                || owner.ContainsGenericParameter() || Snapshot(oracle, read) is not { } snapshot
                || GenericContext.Entry(slot) is not { Kind: SymbolKind.Method, Value: MethodRef named }
                || !shape.ProvesInstance(named) || !NativeBindings.MethodInstances.Equals(named, oracle.Binding(call).Method)
                || !TypeRefs.Representations.Equals(owner, named.DeclaringType)
                || Receiver(values, shape) is not { } receiver) continue;
            yield return new(snapshot, read, new(owner, slot.Offset, named), receiver, call);
        }
    }

    private static IEnumerable<CallShape> DirectCalls(MethodAnalysis analysis) => analysis.Function.Blocks.SelectMany(b => b.Statements.OfType<Call>())
        .Where(c => c is { Kind: CallKind.Direct or CallKind.Tail, Target: Const, Op: null }).Select(analysis.Environment.Shape);

    internal static IReadOnlyCollection<ConstructedTableUse> HiddenInputs(MethodAnalysis analysis, TypeOracle oracle, Func<MethodRef, MethodRecoveryResult?> summary)
    {
        var all = DirectCalls(analysis).ToArray();
        var values = analysis.Values;
        ILookup<Sym?, CallShape>? constructors = null;
        var proven = new List<ConstructedTableUse>();
        foreach (var (snapshot, read, slot, raw, use) in Inputs(analysis, oracle, all))
        {
            if (raw is not ResultSym { IsAllocatedObject: true } receiver
                || !TypeRefs.Representations.Equals(slot.Owner, oracle.ClassOperand(receiver.Site))) continue;
            bool Preserved(Stmt statement) => Preserves(analysis, oracle, statement, receiver);
            if (!Between(analysis, snapshot.Site, Point(values, read.Site), Preserved)) continue;
            constructors ??= all.Where(shape => shape.Candidates.Any(m => m.Method.IsReferenceConstructor))
                .ToLookup<CallShape, Sym?>(shape => Receiver(values, shape), ReferenceEqualityComparer.Instance);
            foreach (var ctorShape in constructors[receiver])
            {
                var ctor = ctorShape.Call;
                if (oracle.Binding(ctor).Method is not { Method.IsReferenceConstructor: true } method
                    || !ctorShape.ProvesInstance(method) || !TypeRefs.Representations.Equals(method.DeclaringType, slot.Owner)) continue;
                if (!Between(analysis, ctor, Point(values, snapshot.Site), Preserved)
                    || summary(method) is not { NormalReturnClassTableWitnesses.Count: > 0 } result
                    || ctor.Target is not Const entry || result.Entry != entry.Value || !NativeBindings.MethodInstances.Equals(result.Method, method)) continue;
                bool At(ulong block, ulong address)
                {
                    if (analysis.Function.Blocks.FirstOrDefault(b => b.Start == block) is not { } b) return false;
                    var index = b.Statements.FindIndex(st => st.Address == address);
                    return index >= 0 && Between(analysis, ctor, new(b, index), Preserved);
                }
                proven.Add(new(slot, new(receiver.Site.Address, ctor.Address, slot.Owner, method), read, use.Address, At));
                break;
            }
        }
        return proven;
    }

    // 独立方法仍然有洞。只有本类 this 调用读取的已登记隐藏参数可成为具名前置条件，
    // 而且模板内从入口到读到该槽均不得失效；表项读取的机器值在托管体中也必须完全未使用。
    internal static ConditionalInlineTemplate? Template(MethodRecoveryResult result, MethodAnalysis analysis, TypeOracle oracle)
    {
        if (result is not { Partial: { Regions.Count: 0 } body, Holes: [{ Code: "recovery.GenericContext" } missing] }
            || body.Method.Method.IsStatic || body.Method.Method.IsReferenceConstructor) return null;
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var holes = statements.OfType<ManagedAssignment>().Where(s => s.Address == missing.Address
            && s.Value is HoleValue { Inputs.Count: 0 } hole && hole.Address == missing.Address).ToArray();
        if (holes is not [var assignment] || statements.Any(s => !ReferenceEquals(s, assignment)
            && (s is ManagedHole || ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)).SelectMany(ManagedValues.Walk)
                .Any(v => v is HoleValue || v is LocalValue local && local.Variable == assignment.Target.Variable)))) return null;
        var candidates = Inputs(analysis, oracle, DirectCalls(analysis)).Where(i => i.Read.Site.Address == missing.Address).ToArray();
        if (candidates is not [var input] || input.Receiver is not ArgSym { Index: -1 }
            || !TypeRefs.Representations.Equals(input.Slot.Owner, body.Method.DeclaringType)) return null;
        bool Preserved(Stmt statement) => Preserves(analysis, oracle, statement, null);
        if (!NativePaths.AllBetween(analysis.Function, new(analysis.Function.EntryBlock, 0), Point(analysis.Values, input.Snapshot.Site), Preserved)
            || !Between(analysis, input.Snapshot.Site, Point(analysis.Values, input.Read.Site), Preserved)) return null;
        return new(body with { Blocks = body.Blocks.Select(b => b with
            { Statements = b.Statements.Where(s => !ReferenceEquals(s, assignment)).ToArray() }).ToArray() }, input.Slot, result.Entry, missing.Address);
    }

    private static ReadSym? Snapshot(TypeOracle oracle, ReadSym read) =>
        read.Site is Define && oracle.Decompose(read.Address) is (ReadSym { Order: MemoryOrder.None, Site: Define } table, _, null, _) ? table : null;

    private static StatementPoint Point(ValueModel values, Stmt statement)
    {
        var block = values.BlockOf(statement);
        return new(block, block.Statements.IndexOf(statement));
    }

    private static bool Between(MethodAnalysis analysis, Stmt source, StatementPoint use, Func<Stmt, bool> preserves)
    {
        var point = Point(analysis.Values, source);
        return point.Index >= 0 && NativePaths.AllBetween(analysis.Function, point with { Index = point.Index + 1 }, use, preserves);
    }

    private static bool Preserves(MethodAnalysis analysis, TypeOracle oracle, Stmt statement, ResultSym? receiver)
    {
        bool ObjectField(Sym address, int width) =>
            oracle.Locate(address, width) is { Kind: LocationKind.Instance, Path.Count: > 0, Base: { } root }
            && (receiver is null ? root is ArgSym { Index: -1 } : ReferenceEquals(receiver, root));
        if (statement is Store store) return ObjectField(analysis.Values.Operands(store)[0], store.Value.Width);
        // DirectPass 将写引用的屏障还原为 Store。纯通知也只接受已证对象字段的地址。
        if (statement is Call { Op.Kind: OpKind.WriteBarrier } notify)
            return analysis.Values.Operands(notify) is [_, var destination] && ObjectField(destination, oracle.Types.Layouts.DataLayout.PointerBits);
        return statement is Define or Phi or Jump or Branch or Return or Trap or Nop
            or Call { Op.Kind: OpKind.InitClass or OpKind.NullCheck or OpKind.BoundsCheck or OpKind.ThrowIf or OpKind.CheckType };
    }
}

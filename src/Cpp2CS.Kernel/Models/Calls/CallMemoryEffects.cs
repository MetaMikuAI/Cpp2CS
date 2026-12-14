using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Kernel.Models.Effects;
using Cpp2CS.Kernel.Models.Runtime;

namespace Cpp2CS.Kernel.Models.Calls;

/// <summary>按调用形状与运行时操作表回答调用对帧内存的影响；目标未确定时保守。</summary>
/// <param name="settled">调用目标的解析已结束：仍未解析的调用只会成为洞，不再需要为它保留可能的栈实参。</param>
internal sealed class CallMemoryEffects(Func<Call, CallShape> shapes, IManagedAbi abi, bool settled = false, Func<ulong, CallSignature?>? nativePrototype = null, IReadOnlyDictionary<CallSite, int>? unboundIndirectStackReads = null) : IFrameCallEffects
{
    /// <summary>把签名或运行时操作给出的读写效果绑定到此次调用实际捕获的指针实参。</summary>
    internal IEnumerable<(int Argument, int Value, int Size, MemoryAccess Access, bool ByReference)> PointerArguments(Call call, CallShape shape)
    {
        if (call.Op is { } op && shape.IsRuntime)
        {
            foreach (var effect in RuntimeOps.Of(op.Kind)?.PointerEffects?.Invoke(call, abi) ?? [])
                if ((uint)effect.Argument < (uint)call.Arguments.Length)
                    yield return (effect.Argument, effect.Value, effect.Size, effect.Access, false);
            yield break;
        }
        foreach (var value in shape.Signature?.Indirections ?? [])
            if (value.PointerArgumentIndex(call, abi.DataLayout) is >= 0 and var index)
                yield return (index, value.Index, value.Size, value.Access, value.Transfer == Transfer.Reference);
    }

    public ArgumentUse Argument(Call call, int index)
    {
        var shape = shapes(call);
        foreach (var effect in PointerArguments(call, shape))
            if (effect.Argument == index) return new(effect.Size, effect.Access, false);
        if (call.Op is { } op && shape.IsRuntime)
        {
            if (RuntimeOps.Of(op.Kind) is not { } rule) return ArgumentUse.Unknown;
            // 操作会读内存但这里给不出范围（类操作数尚未确定）时，实参可能被读取，不能当作不访问。
            if (rule.Behavior.InvalidatesMemory) return ArgumentUse.Unknown;
            return (rule.Behavior.Kinds & EffectKind.Read) != 0 ? new(-1, MemoryAccess.Read, false) : ArgumentUse.None;
        }
        // 按引用类型传递的栈地址只能是栈上临时对象：codegen 保证它只在这次调用期间存在，调用不改写它。
        foreach (var value in shape.Signature?.Arguments ?? [])
            if (value.Transfer == Transfer.Value && ManagedTypes.IsReferenceType(value.Type) && value.PointerArgumentIndex(call, abi.DataLayout) == index)
                return new(-1, MemoryAccess.Read, false);
        return ArgumentUse.Unknown;
    }

    // 只接受物理范围唯一、来源和全部其他观察均已核对的按栈传值。返回每个写入实际交给的调用与参数片段。
    internal Dictionary<(CallSite Call, int ValueBit), ulong> ExclusiveStackWrites(MachineFunction function, int parameter)
    {
        var inputs = new Dictionary<(CallSite, int), ulong>();
        FrameModel? frame = null;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { StackPointer: not null, Op: null } call
                    || shapes(call) is not { Signature: { } signature, TargetProblem: null } || signature.StackSize <= 0) continue;
                var pieces = signature.StackInputs().ToArray();
                foreach (var (argument, piece) in pieces)
                {
                    if ((argument?.Index ?? MachineSignature.MethodInfoIndex) != parameter) continue;
                    var offset = piece.Register.Index;
                    var size = piece.Width / 8;
                    if (argument is { Transfer: not Transfer.Value } || size <= 0 || piece.Width % 8 != 0
                        || offset < 0 || offset > signature.StackSize - size
                        || pieces.Count(other => FrameOffsets.Overlaps(other.Piece.Register.Index, (other.Piece.Width + 7) / 8, offset, size)) != 1) continue;
                    frame ??= new FrameModel(function, settled ? new CallMemoryEffects(shapes, abi) : this);
                    if (frame.ExclusiveStackInput(block, i, offset, size) is { } store)
                        inputs.Add((call.Site, piece.Offset * 8), store.Address);
                }
            }
        return inputs;
    }

    public bool WritesEscaped(Call call) => call.Op is not { } op || !shapes(call).IsRuntime
        || RuntimeOps.Of(op.Kind)?.Behavior.InvalidatesMemory != false;

    public int? StackRead(Call call, bool requireProof = false)
    {
        var shape = shapes(call);
        if (shape.IsRuntime && (call.Op is { Kind: not (OpKind.Import or OpKind.Export) }
            || MemoryImport.From(call) is { } transfer && transfer.RegisterArguments(call, abi.Convention, abi.DataLayout))) return 0;
        if (shape.Signature is { } signature) return signature.StackSize;
        // 原始 SSA 尚未提升为运行时操作；完整的固定寄存器原型同样证明没有栈实参。
        if (call is { Kind: CallKind.Direct, Op: null, Target: Const target } && nativePrototype?.Invoke(target.Value) is { HelperPrototype: not null } known
            && known.HelperPrototype.ParameterCount <= abi.Convention.IntegerArguments.Length
            && call.Sources.AsSpan().SequenceEqual(known.Reads)) return 0;
        if (unboundIndirectStackReads is not null && call.Op is null && call.Kind is CallKind.Indirect or CallKind.TailIndirect
            && unboundIndirectStackReads.TryGetValue(call.Site, out var unboundBytes))
            return unboundBytes;
        return settled && !requireProof ? 0 : null;
    }
}

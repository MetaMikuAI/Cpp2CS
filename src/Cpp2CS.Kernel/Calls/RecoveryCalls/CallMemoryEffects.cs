using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Runtime;

namespace Cpp2CS.Recovery.Calls;

/// <summary>按调用形状与运行时操作表回答调用对帧内存的影响；目标未确定时保守。</summary>
/// <param name="settled">调用目标的解析已结束：仍未解析的调用只会成为洞，不再需要为它保留可能的栈实参。</param>
internal sealed class CallMemoryEffects(Func<Call, CallShape> shapes, IManagedAbi abi, bool settled = false) : IFrameCallEffects
{
    public ArgumentUse Argument(Call call, int index)
    {
        var shape = shapes(call);
        if (call.Op is { } op && shape.IsRuntime)
        {
            if (RuntimeOps.Of(op.Kind) is not { } rule) return ArgumentUse.Unknown;
            foreach (var effect in rule.PointerEffects?.Invoke(call, abi) ?? [])
                if (effect.Argument == index) return new(effect.Size, effect.Access, false);
            // 操作会读内存但这里给不出范围（类操作数尚未确定）时，实参可能被读取，不能当作不访问。
            if (rule.Behavior.InvalidatesMemory) return ArgumentUse.Unknown;
            return (rule.Behavior.Kinds & EffectKind.Read) != 0 ? new(-1, MemoryAccess.Read, false) : ArgumentUse.None;
        }
        // 调用解析结束后，完整签名以外的寄存器只保留先前的值，不会把其中的帧地址传出。
        if (settled && call is { Op: null, Kind: CallKind.Direct or CallKind.Tail } && shape.Signature is { } known
            && call.Sources.Length == call.Arguments.Length && call.Sources[index].Bank is Bank.Gpr or Bank.Vec
            && !CallShapes.InputPieces(known).Any(p => p.Piece.Register == call.Sources[index])) return ArgumentUse.None;
        foreach (var value in shape.Signature?.Indirections ?? [])
            if (call.ArgumentIndex(value.Pieces[0].Register) == index) return new(value.Size, value.Access, false);
        // 按引用类型传递的栈地址只能是栈上临时对象：codegen 保证它只在这次调用期间存在，调用不改写它。
        foreach (var value in shape.Signature?.Arguments ?? [])
            if (value.Transfer == Transfer.Value && ManagedTypes.IsReferenceType(value.Type) && call.ArgumentIndex(value.Pieces[0].Register) == index)
                return new(-1, MemoryAccess.Read, false);
        return ArgumentUse.Unknown;
    }

    /// <summary>与寄存器实参同样按签名回答：ref、副本与结果缓冲区指针有确定的范围，引用类型的栈上临时对象只供读取；其余位置不作说明。</summary>
    public ArgumentUse? StackPointerUse(Call call, long offset)
    {
        if (shapes(call) is not { IsRuntime: false, Signature: { } signature }) return null;
        var slot = offset - abi.Convention.CallStackArgumentOffset(abi.DataLayout, call.Kind is CallKind.Tail or CallKind.TailIndirect);
        bool At(MachineValue value) => value.Pieces[0].Register is { Bank: Bank.Stack } register && register.Index == slot;
        if (signature.Indirections.FirstOrDefault(At) is { } pointed) return new(pointed.Size, pointed.Access, false);
        return signature.Arguments.Any(a => a.Transfer == Transfer.Value && ManagedTypes.IsReferenceType(a.Type) && At(a)) ? new(-1, MemoryAccess.Read, false) : null;
    }

    public bool WritesEscaped(Call call) => call.Op is not { } op || !shapes(call).IsRuntime
        || RuntimeOps.Of(op.Kind)?.Behavior.InvalidatesMemory != false;

    public int? StackRead(Call call)
    {
        var shape = shapes(call);
        if (call.Op is { Kind: not (OpKind.Import or OpKind.Export) } && shape.IsRuntime) return 0;
        if (shape.Signature is { } signature) return StackArgumentBytes(signature);
        if (shape.HasMixedAbi) return shape.CandidateForms.Where(f => f.Signature is not null).Max(f => StackArgumentBytes(f.Signature!));
        return settled ? 0 : null;
    }

    /// <summary>签名的栈长度从槽 0 算起，含影子空间；被调方只读取其后的实参。</summary>
    private int StackArgumentBytes(MachineSignature signature) => Math.Max(0, signature.StackSize - abi.Convention.ShadowSpaceSize);

    public int StackReadOffset(Call call) => abi.Convention.CallStackReadOffset(abi.DataLayout, call.Kind is CallKind.Tail or CallKind.TailIndirect);

    public int StackScratch(Call call) => abi.Convention.ShadowSpaceSize;
}

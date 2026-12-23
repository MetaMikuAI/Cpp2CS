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
            && call.Sources.Length == call.Arguments.Length && !known.Inputs.Any(i => i.Piece.Register == call.Sources[index])) return ArgumentUse.None;
        foreach (var value in shape.Signature?.Indirections ?? [])
            if (call.ArgumentIndex(value.Pieces[0].Register) == index) return new(value.Size, value.Access, value.Transfer == Transfer.Reference && CarriesOut(shape.Signature!, value.Index));
        // 按引用类型传递的栈地址只能是栈上临时对象：codegen 保证它只在这次调用期间存在，调用不改写它。
        foreach (var value in shape.Signature?.Arguments ?? [])
            if (value.Transfer == Transfer.Value && ManagedTypes.IsReferenceType(value.Type) && call.ArgumentIndex(value.Pieces[0].Register) == index)
                return new(-1, MemoryAccess.Read, false);
        return ArgumentUse.Unknown;
    }

    /// <summary>
    /// 被调方可以把收到的 ref 带出去，之后经它访问所指的内存：返回值是 ref、指针或含有它们的结构体；
    /// 或者写进另一个按 ref 传入的这种结构体，如构造函数的 this，其余的要求那里的地址指向这个实参里有的类型。
    /// 引用存不进堆上的对象，别的去处只在调用期间有效。直接按 ref、out 传的原生整数是大小或句柄，不算装着别的实参的地址。
    /// </summary>
    public static bool CarriesOut(MachineSignature signature, int reference)
    {
        static TypeRef Target(MachineValue value) => value.Type is ByRefRef type ? type.Element : value.Type;
        if (signature.Return is { } result && ManagedTypes.Addresses(result.Type).Any()) return true;
        var lent = signature.Arguments.Where(a => a.Index == reference).Select(Target).FirstOrDefault();
        return signature.Arguments.Any(a => a.Transfer == Transfer.Reference && a.Index != reference && (a.Access & MemoryAccess.Write) != 0
            && (a.Index == -1 || Target(a) is PointerRef || !ManagedTypes.IsNativePointer(Target(a))) && ManagedTypes.Addresses(Target(a)).Any(target => a.Index == -1 || target is null || lent is null || ManagedTypes.Contains(lent, target)));
    }

    public bool WritesEscaped(Call call) => call.Op is not { } op || !shapes(call).IsRuntime
        || RuntimeOps.Of(op.Kind)?.Behavior.InvalidatesMemory != false;

    /// <summary>输入已经列全的调用和登记过的运行时操作不再经 SP 读取实参；其余的目标还没有定下。</summary>
    public int? StackRead(Call call) => settled || !TakesStack(call) ? 0 : null;

    public bool TakesStack(Call call) => call.StackPointer is not null
        && !(call.Op is { Kind: not (OpKind.Import or OpKind.Export) and var kind } && shapes(call).IsRuntime && RuntimeOps.Of(kind) is not null);

    public int StackReadOffset(Call call) => abi.Convention.CallStackReadOffset(abi.DataLayout, call.Kind is CallKind.Tail or CallKind.TailIndirect);
}

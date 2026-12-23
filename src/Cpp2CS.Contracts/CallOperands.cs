using Cpp2CS.Ir;

namespace Cpp2CS.Contracts;

/// <summary>
/// 调用处的实参操作数。合同给出的位置只在这里换算：寄存器由 SSA 跟踪，栈槽写成调用时对它的读取，与寄存器实参一样列在调用上，
/// 以位置作身份（<see cref="Call.ArgumentIndex"/>）。之后各层按原型的序号或签名取实参，不再区分它经寄存器还是经栈传入。
/// </summary>
public static class CallOperands
{
    /// <summary>栈槽 input 在这次调用时的内容。尾调用时栈顶还留着本函数的返回地址。</summary>
    public static Expr OnStack(Expr stackPointer, CallKind kind, CallInput input, CallingConvention convention)
    {
        var width = convention.StackPointer.Width;
        var skipped = kind is CallKind.Tail or CallKind.TailIndirect && convention.ReturnAddressOnStack ? width / 8 : 0;
        return new Load(Fold.Binary(BinOp.Add, stackPointer, Expr.C((ulong)(input.Location.Index + skipped), width), width), input.Width);
    }

    /// <summary>这次调用在合同位置 input 上的实参；调用没有列出它、又不知道 SP 时为 null。</summary>
    public static Expr? At(this Call call, CallInput input, CallingConvention convention) =>
        call.ArgumentIndex(input.Location) is >= 0 and var at ? call.Arguments[at]
            : input.Location.Bank == Bank.Stack && call.StackPointer is { } stackPointer ? OnStack(stackPointer, call.Kind, input, convention) : null;

    /// <summary>C 原型的第 ordinal 个实参；原型的各实参都是整数或指针。</summary>
    public static Expr? Integer(this Call call, int ordinal, CallingConvention convention) => call.At(convention.IntegerArgument(ordinal), convention);

    /// <summary>补上签名列出而调用还没有的栈上实参。complete 表示输入已经列全，调用不再依赖 SP。</summary>
    public static Call WithInputs(this Call call, IEnumerable<CallInput> inputs, CallingConvention convention, bool complete = true)
    {
        if (call.StackPointer is not { } stackPointer) return call;
        var missing = inputs.Where(i => i.Location.Bank == Bank.Stack && call.ArgumentIndex(i.Location) < 0)
            .GroupBy(i => i.Location, (location, same) => new CallInput(location, same.Max(i => i.Width))).ToArray();
        return call with
        {
            Arguments = [.. call.Arguments, .. missing.Select(i => OnStack(stackPointer, call.Kind, i, convention))],
            Sources = [.. call.Sources, .. missing.Select(i => i.Location)],
            StackPointer = complete ? null : stackPointer,
        };
    }
}

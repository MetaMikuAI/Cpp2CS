using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Recovery.Calls;

/// <summary>
/// 提升时目标还没有定下的调用（分派、共享入口），目标确定后按签名补齐栈上的实参。同址折叠的候选签名不同时，补上被调方机器码确实读取的位置，
/// 由核对决定是哪个方法：读不到的位置里可能是给上一次调用的实参，留给目标定下之后再取。
/// </summary>
internal static class CallInputs
{
    public static void Complete(MachineFunction function, Func<Call, CallShape> shapes, IManagedAbi abi)
    {
        static CallInput[] Inputs(MachineSignature signature) => [.. signature.Inputs.Select(p => new CallInput(p.Piece.Register, p.Piece.Width))];
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call { StackPointer: not null } call)
                {
                    var shape = shapes(call);
                    if (shape.Signature is { } signature) block.Statements[i] = call.WithInputs(Inputs(signature), abi.Convention);
                    else if (shape.HasMixedAbi)
                        block.Statements[i] = call.WithInputs(shape.CandidateForms.Where(f => f.Signature is not null).SelectMany(f => Inputs(f.Signature!))
                            .Where(input => shape.ReadsStack?.Invoke(input.Location) != false), abi.Convention, complete: false);
                }
    }
}

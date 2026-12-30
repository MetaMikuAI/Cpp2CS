using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class ThrowBlockPass
{
    /// <summary>
    /// 从这里起只抛出一个异常：抛出它的运行时函数与那次调用。抛出之前可以经过只算地址、只写自己的帧的块（对齐栈的压栈）：异常直接离开函数，之后没有人看得到。
    /// </summary>
    internal static (RuntimeHelper Helper, Call Call)? ThrowPath(this IdiomState state, Block block)
    {
        for (var steps = 0; steps < 4; steps++)
        {
            if (state.ThrowBlock(block) is { } helper) return (helper, (Call)block.Statements[^1]);
            if (block.Handler is not null || block.NormalSuccessors.ToArray() is not [var next] || next.Handler is not null
                || !block.Statements.All(s => s is Phi or Nop or Jump or Define or Store { Target: FrameAddress } && !ExprMap.Operands(s).SelectMany(ExprMap.Walk).Any(e => e is Load or Intrinsic))) return null;
            block = next;
        }
        return null;
    }

    internal static RuntimeHelper? ThrowBlock(this IdiomState state, Block block)
    {
        if (block.NormalSuccessors.Any() || block.Statements.Count == 0 || block.Statements[^1] is not Call call)
            return null;
        if (state.owner.HelperOf(call) is not { Kind: HelperKind.Throw } helper)
            return null;
        return block.Statements.Take(block.Statements.Count - 1).All(s => s is Phi or Nop or Define { Value: Const }) ? helper : null;
    }
}

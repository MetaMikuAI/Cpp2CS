using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Recovery.Lowering;

/// <summary>
/// 值类型方法里的 base.M()：编译器把 *this 装箱，紧接着在装箱结果上直接调用基类的虚方法（ECMA-335 III.3.19 只允许对 this 或刚装箱的值这样调用）。
/// 装箱结果先存进局部再取出来，校验时就看不出它是装箱值。只为这次调用服务的装箱写回接收者的位置，求值次序不变。
/// </summary>
internal static class BoxedReceivers
{
    public static ManagedBody Run(ManagedBody body)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        // 局部只在这里赋值一次、只作这一次的接收者。
        bool Only(LocalValue local) => statements.Count(s => Program.Definitions(s).Contains(local.Variable)) == 1
            && !statements.SelectMany(ManagedValues.Edges).SelectMany(e => e.Copies).Any(c => c.Target.Variable.Equals(local.Variable))
            && statements.SelectMany(Program.Uses).Count(v => v.Equals(local.Variable)) == 1;
        ManagedCall? Folded(ManagedStatement first, ManagedStatement second) =>
            first is ManagedAssignment { Target: var held, Value: BoxValue boxed }
            && second is ManagedCall { Invocation: { Virtual: false, Constraint: null, Receiver: LocalValue receiver, Method.Method.IsOverridable: true } invocation } call
            && receiver.Variable.Equals(held.Variable) && Only(held) ? call with { Invocation = invocation with { Receiver = boxed } } : null;
        var changed = false;
        var blocks = body.Blocks.Select(block =>
        {
            var output = new List<ManagedStatement>(block.Statements.Count);
            for (var i = 0; i < block.Statements.Count; i++)
                if (i + 1 < block.Statements.Count && Folded(block.Statements[i], block.Statements[i + 1]) is { } call)
                {
                    (changed, i) = (true, i + 1);
                    output.Add(call);
                }
                else output.Add(block.Statements[i]);
            return output.Count == block.Statements.Count ? block : block with { Statements = output };
        }).ToArray();
        return changed ? body with { Blocks = blocks } : body;
    }
}

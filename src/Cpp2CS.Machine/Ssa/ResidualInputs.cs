using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>
/// 调用前的残值。共用地址的调用按全部候选的机器签名读取寄存器，其中有些只属于个别候选；某条路径上刚被别的调用破坏、
/// 没有重新写入的寄存器不可能是实参。传播会把 φ(被破坏, x) 并成 x（未定义值可取任意值），这个证据随之消失，因此在传播之前记到调用上。
/// </summary>
public static class ResidualInputs
{
    public static void Mark(MachineFunction function)
    {
        var phis = function.Blocks.SelectMany(b => b.Statements).OfType<Phi>().ToArray();
        var residual = new HashSet<Variable>();
        bool Residual(Variable variable) => variable.Version < 0 || residual.Contains(variable);
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var phi in phis)
                if (!residual.Contains(phi.Target) && phi.Sources.Any(Residual)) changed |= residual.Add(phi.Target);
        }
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Sources.Length: > 0 } call) continue;
                var first = call.Arguments.Length - call.Sources.Length;
                var found = call.Sources.Where((_, k) => Read(call.Arguments[first + k])).ToArray();
                if (found.Length > 0) block.Statements[i] = call with { Residual = found };
            }

        bool Read(Expr argument) => argument switch
        {
            Use use => Residual(use.Variable),
            Ir.Convert { Kind: ConvKind.Truncate } low => Read(low.Operand),
            _ => false,
        };
    }
}

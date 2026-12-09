using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;



/// <summary>寄存器层的 SSA 降级：填写调用约定 → 构建 SSA → 校验 → 传播与清理 → 再校验。</summary>
public static class Lowering
{
    /// <summary>建立未经传播的寄存器 SSA。用途和原生访存证明要在删去死定义前读取它。</summary>
    internal static List<string> BuildRegisters(MachineFunction function, CallingConvention convention, ICallModel calls,
        out Dominators dominators, Expr? returnValue = null, ReturnPiece[]? returnPieces = null)
    {
        dominators = Dominators.Compute(function);
        SsaBuilder.PrepareCalls(function, calls, returnValue, convention.StackPointer, returnPieces);
        SsaBuilder.Build(function, dominators, s => s.Bank is Bank.Gpr or Bank.Vec or Bank.Flags or Bank.Temp, calls, convention.StackPointer);
        return SsaCheck.Verify(function, dominators);
    }

    /// <summary>返回 SSA 不变量错误（构建阶段的错误带“构建: ”前缀）；空表示成功。</summary>
    public static List<string> Registers(MachineFunction function, CallingConvention convention, ICallModel calls, Expr? returnValue)
    {
        var errors = BuildRegisters(function, convention, calls, out var dominators, returnValue);
        if (errors.Count > 0) return errors.Select(e => "构建: " + e).ToList();
        Propagate.Run(function, dominators);
        return SsaCheck.Verify(function, dominators);
    }

    /// <summary>改动控制流之后：删除不可达块、重算支配树、再传播一次，返回 SSA 不变量错误。</summary>
    public static List<string> Cleanup(MachineFunction function)
    {
        // 传播、删去确定不可达的边、重新计算 φ。每次继续都已删去一条正常边，或绕过至少一个仅由该边到达的空块。
        do
        {
            function.Renumber();
            var dominators = Dominators.Compute(function);
            Propagate.Run(function, dominators);
            var errors = SsaCheck.Verify(function, dominators);
            if (errors.Count != 0) return errors;
        } while (ControlFlow.Simplify(function, constantsOnly: true));
        return [];
    }
}

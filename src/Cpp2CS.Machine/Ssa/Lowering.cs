using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;



/// <summary>寄存器层的 SSA 降级：填写调用约定 → 构建 SSA → 校验 → 传播与清理 → 再校验。</summary>
public static class Lowering
{
    /// <summary>返回 SSA 不变量错误（构建阶段的错误带“构建: ”前缀）；空表示成功。</summary>
    public static List<string> Registers(MachineFunction function, CallingConvention convention, ICallModel calls, Expr? returnValue)
    {
        function.EntryStackRemainder = convention.ReturnAddressOnStack ? convention.StackPointer.Width / 8 : 0;
        var dominators = Dominators.Compute(function);
        SsaBuilder.PrepareCalls(function, calls, returnValue, convention.StackPointer);
        SsaBuilder.Build(function, dominators, s => s.Bank is Bank.Gpr or Bank.Vec or Bank.Flags or Bank.Temp, calls, convention.StackPointer);
        var errors = SsaCheck.Verify(function, dominators);
        if (errors.Count > 0) return errors.Select(e => "构建: " + e).ToList();
        Propagate.Run(function, dominators, convention.StackPointer);
        CanonicalForm.DropUndefinedSpills(function, convention);
        return Verify(function, dominators);
    }

    /// <summary>SSA 不变量；打开核对时还有规范写法。</summary>
    internal static List<string> Verify(MachineFunction function, Dominators dominators)
    {
        var errors = SsaCheck.Verify(function, dominators);
        if (function.CheckForm) errors.AddRange(CanonicalForm.Violations(function).Select(v => "写法: " + v));
        return errors;
    }

    /// <summary>改动控制流之后：删除不可达块、重算支配树、再传播一次，并去掉没有作用的条件分支，返回 SSA 不变量错误。</summary>
    public static List<string> Cleanup(MachineFunction function)
    {
        while (true)
        {
            function.Renumber();
            var dominators = Dominators.Compute(function);
            Propagate.Run(function, dominators);
            if (!ControlFlow.Simplify(function)) return Verify(function, dominators);
        }
    }
}

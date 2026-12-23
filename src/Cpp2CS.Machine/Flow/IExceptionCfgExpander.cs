using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Machine.Flow;

/// <summary>前端可选的异常控制流展开器：在闭包内联与 SSA 构建之前把平台异常表与处理体按所有者展开到机器 CFG。</summary>
public interface IExceptionCfgExpander
{
    void ExpandExceptions(MachineFunction function, CfgBuilder cfg, IFunctionFacts facts, ICallModel calls);

    /// <summary>
    /// 函数捕获异常之后去哪里：每个处理体的入口，与它做完之后回到本函数的地址（没有列出时由处理体自己给出，为空）。
    /// 函数不捕获异常时为空；异常表读不出来时为 null。
    /// </summary>
    IReadOnlyList<(ulong Handler, ulong[] Continuations)>? Catches(CodeFunction function);
}

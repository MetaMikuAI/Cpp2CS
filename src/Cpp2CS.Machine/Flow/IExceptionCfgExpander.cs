using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Machine.Flow;

/// <summary>前端可选的异常控制流展开器：在闭包内联与 SSA 构建之前把平台异常表与处理体按所有者展开到机器 CFG。</summary>
public interface IExceptionCfgExpander
{
    void ExpandExceptions(MachineFunction function, CfgBuilder cfg, IFunctionFacts facts, ICallModel calls);
}

using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Waist;

/// <summary>W3 指令提升契约：把单条机器指令提升为 IR 语句，并向下暴露该前端的调用约定、异常、跳转表与栈保护契约。</summary>
public interface IInstructionLifter
{
    IImageContract ImageContract { get; }
    ImageDocument Image => ImageContract.Image;
    CallingConvention Convention { get; }
    IExceptionContract Exceptions { get; }
    IJumpTableContract JumpTables { get; }
    IStackGuardContract StackGuard { get; }
    IPlatformImports PlatformImports { get; }

    /// <summary>提升 address 处的一条指令并返回其字节长度；不可读时返回 0。不认识的指令写出 Opaque。</summary>
    int Lift(ulong address, List<Stmt> output);

    /// <summary>物理区间 [start, end) 内是否存在页相对/RIP 相对全局数据取址指令。</summary>
    bool HasGlobalDataReference(ulong start, ulong end);
}

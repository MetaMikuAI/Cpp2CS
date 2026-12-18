using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Contracts;

/// <summary>指令集相关的提升与约定。</summary>
public interface IMachine
{
    Architecture Architecture { get; }
    ImageDocument Image { get; }
    CallingConvention Convention { get; }
    IExceptionContract Exceptions { get; }
    IStackGuardContract StackGuard { get; }
    IPlatformImports PlatformImports => NullPlatformImports.Instance;
    /// <summary>区间 [start, end) 内是否存在全局数据引用；无法读取指令时返回 true（不能证明不存在）。</summary>
    bool HasGlobalDataReference(ulong start, ulong end);
    /// <summary>提升 address 处的一条指令并返回其长度；地址不可读时返回 0。</summary>
    int Lift(ulong address, List<Stmt> output);
}

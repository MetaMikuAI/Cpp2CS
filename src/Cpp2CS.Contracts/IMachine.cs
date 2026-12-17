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
    /// <summary>提升 address 处的一条指令并返回其长度；地址不可读时返回 0。</summary>
    int Lift(ulong address, List<Stmt> output);
}

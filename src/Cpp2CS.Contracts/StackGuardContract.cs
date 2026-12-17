using Cpp2CS.Ir;

namespace Cpp2CS.Contracts;

/// <summary>栈保护与栈帧探测契约：声明平台栈保护 cookie 的读取形式、线程指针形式、校验失败符号及大栈帧探测辅助函数。</summary>
public interface IStackGuardContract
{
    bool IsThreadPointer(Expr value);
    bool IsGuardLoad(Expr expression);
    bool IsFailureImport(string importSymbol);

    /// <summary>平台大栈帧探测辅助函数用于传入帧大小的寄存器；不使用大栈帧探测的平台返回 null。</summary>
    Storage? StackProbeSizeRegister => null;

    /// <summary>判断 target 是否为平台大栈帧探测辅助函数。</summary>
    bool IsStackProbe(ulong target) => false;
}

/// <summary>未接入前端时的空栈保护合同：不识别任何线程指针、保护读取或失败符号。</summary>
public sealed class NullStackGuardContract : IStackGuardContract
{
    public static NullStackGuardContract Instance { get; } = new();
    public bool IsThreadPointer(Expr value) => false;
    public bool IsGuardLoad(Expr expression) => false;
    public bool IsFailureImport(string importSymbol) => false;
}

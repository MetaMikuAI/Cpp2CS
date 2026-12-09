using Cpp2CS.Ir;

namespace Cpp2CS.Waist;

/// <summary>W9 栈保护契约：声明平台栈保护 cookie 的读取形式、线程指针形式与校验失败的导入符号。</summary>
public interface IStackGuardContract
{
    bool IsThreadPointer(Expr value);
    bool IsGuardLoad(Expr expression);
    bool IsFailureImport(string importSymbol);
}

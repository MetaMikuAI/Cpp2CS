using Cpp2CS.Ir;

namespace Cpp2CS.Front.Arm64;

/// <summary>ARM64 的线程指针 TLS 栈保护：保护值从线程指针 + 40 读取，校验失败调用 __stack_chk_fail。</summary>
public sealed class Arm64StackGuard : IStackGuardContract
{
    public bool IsThreadPointer(Expr value) => value is Intrinsic { Name: "sysreg_tpidr_el0", Arguments.Length: 0 };

    public bool IsGuardLoad(Expr expression) => expression is Load
    {
        Width: 64,
        Address: Binary { Op: BinOp.Add, Left: var threadPointer, Right: Const { Value: 40 } },
    } && IsThreadPointer(threadPointer);

    public bool IsFailureImport(string importSymbol) => importSymbol == "__stack_chk_fail";
}

using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Contracts;

/// <summary>C 与 C++ 运行库导入函数的原型。原型由库的头文件规定，与平台无关；平台只决定实参放在哪里。</summary>
public static class NativeImports
{
    public static CallSignature? Signature(string? name, CallingConvention convention) => name switch
    {
        "memcpy" or "memmove" or "memset" => convention.CCallSignature([CArgKind.Integer, CArgKind.Integer, CArgKind.Integer], CArgKind.Integer, "libc"),
        "bzero" => convention.CCallSignature([CArgKind.Integer, CArgKind.Integer], CArgKind.Void, "libc"),
        "__stack_chk_fail" => convention.CCallSignature([], CArgKind.Void, "libc"),
        // double modf(double, double*)；void sincosf(float, float* sin, float* cos)
        "modf" => convention.CCallSignature([CArgKind.Float, CArgKind.Integer], CArgKind.Float, "libm"),
        "sincosf" => convention.CCallSignature([CArgKind.Float, CArgKind.Integer, CArgKind.Integer], CArgKind.Void, "libm"),
        "__cxa_begin_catch" => convention.CCallSignature([CArgKind.Integer], CArgKind.Integer, "libc++abi"),
        "__cxa_end_catch" => convention.CCallSignature([], CArgKind.Void, "libc++abi"),
        "_Unwind_Resume" => convention.CCallSignature([CArgKind.Integer], CArgKind.Void, "libunwind"),
        _ => MathImportSignature.Find(name) is { } signature ? convention.MathCallSignature(signature) : null,
    };
}

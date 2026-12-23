using Cpp2CS.Contracts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Tests;

/// <summary>腰以上的 IR 与平台无关：同一件事，两个前端给出同一种写法、同一份合同。</summary>
internal static class WaistChecks
{
    public static void Run(Assertions check)
    {
        Imports(check);
    }

    /// <summary>有 C 原型的导入都有寄存器签名：结束 catch 不读也不写寄存器，否则它看起来有结果，清理时删不掉。</summary>
    private static void Imports(Assertions check)
    {
        var (imports, convention) = (SysVX64PlatformImports.Instance, X64Machine.CreateSysVConvention());
        foreach (var (name, reads, results) in new[] { ("__cxa_begin_catch", 1, 1), ("__cxa_end_catch", 0, 0), ("_Unwind_Resume", 1, 0) })
        {
            var signature = imports.ImportSignature(name, convention);
            check.True(signature is not null && signature.Reads.AsSpan().SequenceEqual(convention.IntegerArguments.AsSpan(0, reads))
                && signature.Results.AsSpan().SequenceEqual(convention.IntegerResults.AsSpan(0, results)), $"x64 导入合同：{name} 读 {reads} 个、写 {results} 个寄存器");
        }
        check.True(imports.ImportSignature("__cxa_unknown", convention) is null, "x64 导入合同反例：没有原型的导入仍按保守约定");
    }
}

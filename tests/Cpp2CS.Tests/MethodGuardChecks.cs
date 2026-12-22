using System.Reflection;
using Cpp2CS.Pipeline;
using Cpp2CS.Recovery;

namespace Cpp2CS.Tests;

/// <summary>逐方法保护：墙上时限超时转为带原因的洞并更换恢复器，不抛异常中断整次运行。</summary>
internal static class MethodGuardChecks
{
    public static void Run(Assertions check)
    {
        var owner = new TypeDef
        {
            Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = "Slow", Token = 0x02000001,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var method = new MethodRef(new MethodDef
        {
            Index = 0, Owner = owner, Name = "Stuck", Token = 0x06000001,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1,
        }, [], []);
        var recreated = 0;
        var logs = new List<string>();
        var guard = new MethodGuard(() => { recreated++; return null!; }, logs.Add, TimeSpan.FromMilliseconds(50));
        MethodDecompiler worker = null!;
        using var gate = new ManualResetEventSlim(false);
        try
        {
            var result = guard.Run(method, 0x100, ref worker, _ =>
            {
                gate.Wait();
                return new MethodRecoveryResult(method, 0x100, null, []);
            });
            check.True(result.Body is null && result.Holes.Count == 1 && result.Holes[0].Reason.Contains("超过墙上时限"), "超时转为带原因的洞");
            check.Equal(1, guard.Timeouts, "记录超时计数");
            check.Equal(0, guard.Crashes, "超时不计入崩溃计数");
            check.Equal(1, recreated, "超时后更换恢复器");
            check.Equal(1, logs.Count, "记录超时日志");
        }
        finally
        {
            gate.Set();
        }
    }
}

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
        CheckCooperativeLimit(check, method);
        CheckHeapLimit(check);
    }

    /// <summary>有自查点的恢复自己退出，不留在后台；建立共用事实的时间不算，直接花掉的时间照算。</summary>
    private static void CheckCooperativeLimit(Assertions check, MethodRef method)
    {
        MethodDecompiler worker = null!;
        var logs = new List<string>();
        (MethodGuard Guard, MethodRecoveryResult Result) Run(int milliseconds, Action body)
        {
            var guard = new MethodGuard(() => null!, logs.Add, TimeSpan.FromMilliseconds(milliseconds));
            return (guard, guard.Run(method, 0x100, ref worker, _ =>
            {
                body();
                return new MethodRecoveryResult(method, 0x100, null, []);
            }));
        }
        static void Spin(TimeSpan time)
        {
            for (var watch = System.Diagnostics.Stopwatch.StartNew(); watch.Elapsed < time;) RecoveryBudget.Check();
        }
        using var left = new ManualResetEventSlim(false);
        var (spinning, stopped) = Run(50, () =>
        {
            try { Spin(TimeSpan.FromMinutes(5)); }
            finally { left.Set(); }
        });
        check.True(left.Wait(TimeSpan.FromSeconds(20)), "超时的恢复线程在自查点退出");
        check.True(stopped.Holes is [{ Reason: var reason }] && reason.Contains("超过墙上时限"), "自己退出的超时与留在后台的写成同一种洞");
        check.True(spinning is { Timeouts: 1, Crashes: 0 }, "自己退出的计为超时，不计为崩溃");

        var (sharing, built) = Run(1000, () => RecoveryBudget.Shared(() => { Spin(TimeSpan.FromMilliseconds(1500)); return 0; }));
        check.True(sharing.Timeouts == 0 && built.Holes.Count == 0, "建立共用事实时不检查，也不计时");
        var (spending, spent) = Run(1000, () => Spin(TimeSpan.FromMilliseconds(1500)));
        check.True(spending.Timeouts == 1 && spent.Holes.Count == 1, "反例：同样的时间花在方法自己身上就超时");
        Spin(TimeSpan.FromMilliseconds(5));
        check.True(true, "没有登记上限的线程不检查");
    }

    /// <summary>堆的水位只放弃已经运行较久的方法，没有给出水位时不看堆。</summary>
    private static void CheckHeapLimit(Assertions check)
    {
        static bool Stopped(RecoveryBudget budget)
        {
            try { return budget.Run(() => { for (var i = 0; i < 10_000; i++) RecoveryBudget.Check(); return false; }); }
            catch (RecoveryBudgetException) { return true; }
        }
        var hour = TimeSpan.FromHours(1);
        check.True(Stopped(new(hour, 1) { HeapAge = TimeSpan.Zero }), "堆超过水位时放弃久跑的方法");
        check.True(!Stopped(new(hour, 1)), "反例：刚开始的方法不因为堆而放弃");
        check.True(!Stopped(new(hour) { HeapAge = TimeSpan.Zero }), "反例：没有给出水位时不看堆");
    }
}

using Cpp2CS.Recovery;

namespace Cpp2CS.Pipeline;

/// <summary>
/// --keep-going 的逐方法保护：在独立线程上恢复一个方法，崩溃与墙上时限超时都变成带原因的洞，不拖垮整次运行。
/// 恢复线程按 <see cref="RecoveryBudget"/> 自己退出；卡在没有自查点的地方时，过了宽限就留在后台，不再等它。
/// 恢复器的缓存可能停在中间状态，崩溃与超时后都换新的。
/// 栈溢出不能捕获，这里给足够大的栈，真的溢出时进程仍然会退出。
/// </summary>
/// <param name="wallClockLimit">单个方法的时限。</param>
/// <param name="heapBytes">托管堆的水位，0 表示不看堆。</param>
internal sealed class MethodGuard(Func<MethodDecompiler> create, Action<string> log, TimeSpan? wallClockLimit = null, long heapBytes = 0)
{
    private const int StackBytes = 64 * 1024 * 1024;
    private static readonly TimeSpan DefaultWallClockLimit = TimeSpan.FromSeconds(600);
    private readonly TimeSpan limit = wallClockLimit ?? DefaultWallClockLimit;
    /// <summary>到时限后再等多久：自查点之间的运算、异常穿过深栈都要时间。</summary>
    private readonly TimeSpan patience = (wallClockLimit ?? DefaultWallClockLimit) * 1.1;
    private int crashes;
    private int timeouts;

    /// <summary>堆超过水位时，运行不到这么久的方法不放弃；不给出时用 <see cref="RecoveryBudget"/> 的默认值。</summary>
    internal TimeSpan? HeapAge { get; init; }

    public int Crashes => crashes;
    public int Timeouts => timeouts;

    /// <summary>worker 在失败或超时后换成新的。</summary>
    public MethodRecoveryResult Run(MethodRef method, ulong entry, ref MethodDecompiler worker, Func<MethodDecompiler, MethodRecoveryResult> recover) =>
        Attempt(method, entry, ref worker, recover, false)!;

    /// <summary>与 <see cref="Run"/> 相同，只是因为堆超过水位而放弃时返回 null，不算失败：等别的方法都完成、堆空出来之后再试。</summary>
    public MethodRecoveryResult? TryRun(MethodRef method, ulong entry, ref MethodDecompiler worker, Func<MethodDecompiler, MethodRecoveryResult> recover) =>
        Attempt(method, entry, ref worker, recover, true);

    private MethodRecoveryResult? Attempt(MethodRef method, ulong entry, ref MethodDecompiler worker, Func<MethodDecompiler, MethodRecoveryResult> recover, bool postpone)
    {
        MethodRecoveryResult? result = null;
        Exception? failure = null;
        var current = worker;
        var budget = HeapAge is { } age ? new RecoveryBudget(limit, heapBytes) { HeapAge = age } : new RecoveryBudget(limit, heapBytes);
        var thread = new Thread(() =>
        {
            try { result = budget.Run(() => recover(current)); }
            // 这里是这个选项唯一的用途：记录失败并继续，原因写进洞。
            catch (Exception e) { failure = e; }
        }, StackBytes) { IsBackground = true };
        thread.Start();
        string reason;
        if (!Finished(thread, budget))
        {
            Interlocked.Increment(ref timeouts);
            reason = RecoveryBudget.TimedOut(limit);
        }
        else if (postpone && failure is RecoveryBudgetException { Crowded: true } crowded)
        {
            log($"0x{entry:x} {method}：{crowded.Message}，其余方法完成之后单独重跑");
            worker = create();
            return null;
        }
        else if (failure is RecoveryBudgetException stopped)
        {
            Interlocked.Increment(ref timeouts);
            reason = stopped.Message;
        }
        else if (failure is not null)
        {
            Interlocked.Increment(ref crashes);
            var at = failure.StackTrace?.Split('\n').FirstOrDefault()?.Trim();
            reason = $"恢复 崩溃 {failure.GetType().Name}：{failure.Message}（{at}）";
        }
        else return result!;
        log($"0x{entry:x} {method}：{reason}");
        worker = create();
        return new MethodRecoveryResult(method, entry, null, [new RecoveryHole(entry, reason)]);
    }

    /// <summary>等到线程结束，或算在这个方法上的时间过了宽限。建立共用事实的时间不算，所以要重新算剩余时间。</summary>
    private bool Finished(Thread thread, RecoveryBudget budget)
    {
        for (var left = patience; left > TimeSpan.Zero; left = patience - budget.Elapsed)
            if (thread.Join(left)) return true;
        return false;
    }
}

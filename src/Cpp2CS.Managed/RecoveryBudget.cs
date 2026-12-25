using System.Diagnostics;

namespace Cpp2CS.Recovery;

/// <summary>
/// 恢复一个方法的上限。.NET 不能中止线程，恢复线程在新建值和遍历值时自查，超限就在自己的栈里抛出异常退出；线程上没有登记上限时不检查。
/// 几个方法共用的事实在 <see cref="Shared{T}"/> 里建立：中途退出会让共用的缓存留下异常，建立和等待它的时间也不该算在某一个方法上。
/// </summary>
/// <param name="limit">时限。</param>
/// <param name="heapBytes">托管堆的水位，0 表示不看堆。超过后只放弃已经运行较久的方法，结果因此取决于机器和并行度。</param>
public sealed class RecoveryBudget(TimeSpan limit, long heapBytes = 0)
{
    /// <summary>每隔多少次自查才看一次时钟。</summary>
    private const int Interval = 1024;

    /// <summary>堆超过水位时，运行不到这么久的方法不放弃。</summary>
    internal TimeSpan HeapAge { get; init; } = TimeSpan.FromSeconds(120);

    [ThreadStatic] private static RecoveryBudget? current;

    private readonly long started = Stopwatch.GetTimestamp();
    private readonly Lock gate = new();
    private long excluded;
    private long pausedAt;
    private int pauses;
    private int checks;

    /// <summary>算在这个方法上的时间，不含建立和等待共用事实的部分。</summary>
    public TimeSpan Elapsed
    {
        get
        {
            lock (gate) return Stopwatch.GetElapsedTime(started + excluded, pauses > 0 ? pausedAt : Stopwatch.GetTimestamp());
        }
    }

    /// <summary>在当前线程上带着这个上限运行。</summary>
    public T Run<T>(Func<T> body)
    {
        var outer = current;
        current = this;
        try { return body(); }
        finally { current = outer; }
    }

    /// <summary>自查点：超限时抛出 <see cref="RecoveryBudgetException"/>。</summary>
    public static void Check()
    {
        if (current is { } budget && ++budget.checks % Interval == 0) budget.Verify();
    }

    /// <summary>建立或等待几个方法共用的事实：期间不检查，也不计时。</summary>
    public static T Shared<T>(Func<T> build)
    {
        if (current is not { } budget) return build();
        budget.Pause();
        try { return build(); }
        finally { budget.Resume(); }
    }

    private void Verify()
    {
        if (pauses > 0) return;
        var elapsed = Elapsed;
        if (elapsed >= limit) throw new RecoveryBudgetException(TimedOut(limit));
        if (heapBytes > 0 && elapsed >= HeapAge && GC.GetTotalMemory(false) >= heapBytes)
            throw new RecoveryBudgetException($"恢复 托管堆超过水位 {heapBytes >> 30} GB") { Crowded = true };
    }

    private void Pause()
    {
        lock (gate)
            if (pauses++ == 0) pausedAt = Stopwatch.GetTimestamp();
    }

    private void Resume()
    {
        lock (gate)
            if (--pauses == 0) excluded += Stopwatch.GetTimestamp() - pausedAt;
    }

    public static string TimedOut(TimeSpan limit) => $"恢复 超过墙上时限 {limit.TotalSeconds:F0} s";
}

/// <summary>一个方法的恢复超过了 <see cref="RecoveryBudget"/>。</summary>
public sealed class RecoveryBudgetException(string message) : Exception(message)
{
    /// <summary>放弃的原因是整个进程的堆，不是这个方法自己的时限：占着堆的可能是同时在跑的其他方法。</summary>
    public bool Crowded { get; init; }
}

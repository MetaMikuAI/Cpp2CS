using System.Collections.Concurrent;
using System.Diagnostics;
using Cpp2CS.Facts;
using Cpp2CS.Recovery;

namespace Cpp2CS.Pipeline;

internal static class RecoveryStage
{
    internal sealed record RecoveryBatch(MethodDecompiler Recovery, MethodRecoveryResult[] Targets);

    /// <summary>并行恢复选中的方法。因为堆超过水位而放弃的方法，在其余方法完成、各线程的缓存释放之后逐个重跑：占着堆的多半是同时在跑的其他方法。</summary>
    /// <param name="create">新建一个恢复器；各线程和返回的恢复器经它共用已完成的结果。</param>
    /// <param name="recover">恢复一个方法；不给出时就是 <see cref="RecoveryTarget.Recover"/>。</param>
    internal static RecoveryBatch RecoverMethods(RecoveryTarget[] selected, Func<MethodDecompiler> create, int jobs, Action<string> Log, MethodGuard? guard = null,
        Func<RecoveryTarget, MethodDecompiler, MethodRecoveryResult>? recover = null)
    {
        recover ??= (target, worker) => target.Recover(worker);
        var postponed = new ConcurrentQueue<int>();
        var methods = selected;
        var watch = Stopwatch.StartNew();
        var recovery = create();
        var targets = new MethodRecoveryResult[methods.Length];
        var completed = 0;
        var active = new ConcurrentDictionary<int, long>();
        using var timer = new Timer(_ =>
        {
            foreach (var (index, started) in active.ToArray().OrderBy(p => p.Key))
            {
                var elapsed = Stopwatch.GetElapsedTime(started).TotalSeconds;
                if (elapsed >= 30) Log($"恢复中 {elapsed:F1} s：0x{selected[index].Entry:x} {selected[index].Instance}");
            }
        }, null, TimeSpan.FromSeconds(30), TimeSpan.FromSeconds(30));
        void Recover(int i, ref MethodDecompiler worker, bool alone = false)
        {
            active[i] = Stopwatch.GetTimestamp();
            var result = guard is null ? recover(selected[i], worker)
                : alone ? guard.Run(selected[i].Method, selected[i].Entry, ref worker, w => recover(selected[i], w))
                : guard.TryRun(selected[i].Method, selected[i].Entry, ref worker, w => recover(selected[i], w));
            active.TryRemove(i, out _);
            if (result is null)
            {
                postponed.Enqueue(i);
                return;
            }
            targets[i] = result;
            var count = Interlocked.Increment(ref completed);
            if (count % 1000 == 0 || count == methods.Length)
                Log($"恢复进度 {count}/{methods.Length}，{watch.Elapsed.TotalSeconds:F1} s");
        }
        Log($"方法恢复并行度：{jobs}");
        if (jobs == 1 && guard is null)
            for (var i = 0; i < methods.Length; i++) Recover(i, ref recovery);
        else
        {
            // 工作线程独享恢复器和分析缓存，已完成的恢复跨线程共用；结果按原清单索引汇总。
            // 逐个分发：默认分块会把清单中相邻的大方法留在同一线程上串行，其他线程却已空闲。
            using var workers = new ThreadLocal<MethodDecompiler>(create, trackAllValues: true);
            Parallel.ForEach(Partitioner.Create(Enumerable.Range(0, methods.Length), EnumerablePartitionerOptions.NoBuffering), new ParallelOptions { MaxDegreeOfParallelism = jobs }, i =>
            {
                var worker = workers.Value!;
                Recover(i, ref worker);
                workers.Value = worker;
            });
        }
        foreach (var i in postponed.Order())
        {
            GC.Collect();
            var worker = create();
            Recover(i, ref worker, true);
        }
        return new(recovery, targets);
    }
}

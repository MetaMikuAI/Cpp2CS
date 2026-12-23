using System.Runtime.ExceptionServices;

namespace Cpp2CS.Kernel.Callees;

/// <summary>
/// 几个线程分头处理互不相干的若干项，每个线程一次取一项。路径比较遇到分支要递归，线程池的栈在有的系统上只有一兆多，
/// 这里与恢复单个方法时给一样大的栈。某一项抛出异常时其余的停下，异常照原样抛出。
/// </summary>
internal static class Workers
{
    private const int StackBytes = 64 * 1024 * 1024;

    public static void Run(int count, Action<int> body)
    {
        var next = -1;
        Exception? failure = null;
        var threads = new Thread[Math.Min(count, Environment.ProcessorCount)];
        for (var i = 0; i < threads.Length; i++)
        {
            threads[i] = new Thread(() =>
            {
                try { for (int index; Volatile.Read(ref failure) is null && (index = Interlocked.Increment(ref next)) < count;) body(index); }
                // 线程里没有接住的异常会让整个进程退出；记下第一个，等各线程停下再抛出。
                catch (Exception e) { Interlocked.CompareExchange(ref failure, e, null); }
            }, StackBytes) { IsBackground = true };
            threads[i].Start();
        }
        foreach (var thread in threads) thread.Join();
        if (failure is not null) ExceptionDispatchInfo.Throw(failure);
    }
}

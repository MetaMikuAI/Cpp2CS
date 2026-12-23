namespace Cpp2CS.Judge.Execution;

/// <summary>
/// 一个方法对照时的执行预算，按执行的步数计，与机器快慢和负载无关：同一份产物判多少次，用尽的都在同一步。
/// 一步是一条 CIL 指令或四个字节的原生代码；进入一个原生基本块另算一步，成块的内存操作每 64 字节、合成的运行时数据每 128 字节算一步。
/// 预算管住一组输入的两侧和整个方法，异常注入的预跑、进入调用点之后的重跑也从同一份预算里出，不重置。
/// </summary>
internal sealed class ExecutionBudget(long methodSteps = ExecutionBudget.MethodSteps, long caseSteps = ExecutionBudget.CaseSteps, TimeSpan? hang = null)
{
    /// <summary>一组输入在一侧最多执行的步数。同一段循环写成 CIL 的条数是机器码的好几倍，要留足余量，不能让原生跑得完的在这里停下。</summary>
    public const long CaseSteps = 4_000_000;
    /// <summary>一个方法全部输入、两侧合计最多执行的步数。</summary>
    public const long MethodSteps = 40_000_000;

    public const string MethodReason = "执行超过方法步数上限";
    public const string CaseReason = "执行超过单组输入的步数上限";
    /// <summary>原生已经跑完而 CIL 用尽步数：可能是恢复错了的循环，也可能只是写得更长，不下结论，但不能算一致。</summary>
    public const string DivergingReason = "疑似发散：CIL 用尽步数而原生已跑完";

    private readonly long started = System.Diagnostics.Stopwatch.GetTimestamp();
    private long current;

    /// <summary>整个方法已经用掉的步数。</summary>
    public long Used { get; private set; }

    public bool MethodExhausted => Used >= methodSteps;

    /// <summary>开始在一侧执行一组输入。</summary>
    public void Begin()
    {
        current = 0;
        CheckHang();
    }

    /// <summary>用掉若干步；单组或整个方法的步数用尽时返回假。</summary>
    public bool Spend(long steps)
    {
        Used += steps;
        current += steps;
        return current <= caseSteps && !MethodExhausted;
    }

    /// <summary>用掉若干步，用尽时抛出不可检查。</summary>
    public void Charge(long steps)
    {
        if (!Spend(steps)) throw new Unsupported(Reason);
    }

    public string Reason => MethodExhausted ? MethodReason : CaseReason;

    /// <summary>防止卡死的最后一道限制。时间不参与结论：到了就中止整次运行，不留下任何结果。</summary>
    public void CheckHang()
    {
        if (hang is { } limit && System.Diagnostics.Stopwatch.GetElapsedTime(started) > limit) throw new HangException();
    }

    /// <summary>成块读写折算的步数。</summary>
    public static long Bytes(ulong count) => (long)(count / 64) + 1;
}

/// <summary>一个方法执行太久，整次运行作废。不是不可检查，不能记成某个方法的结论。</summary>
internal sealed class HangException() : Exception("一个方法的对照超过防卡死时限，整次运行作废");

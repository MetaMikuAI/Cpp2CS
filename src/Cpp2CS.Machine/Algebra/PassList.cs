using System.Diagnostics;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Algebra;

/// <summary>按声明顺序运行机器步骤；追踪不参与恢复判定。</summary>
internal sealed class PassList(MachineFunction function, List<PassStep> steps)
{
    public void Inspect(string name, Action inspect)
    {
        var started = Stopwatch.GetTimestamp();
        inspect();
        var count = function.Blocks.Sum(b => b.Statements.Count);
        steps.Add(new(name, false, count, count,
            1, PassConvergence.Single, Stopwatch.GetElapsedTime(started).TotalMilliseconds));
    }

    /// <summary>使用改写提交时返回的结果记录变更，包括语句数相同的替换和控制流边的改动。</summary>
    public PassStep Rewrite(string name, Func<bool> edit)
    {
        var before = function.Blocks.Sum(b => b.Statements.Count);
        var started = Stopwatch.GetTimestamp();
        var changed = edit();
        var step = new PassStep(name, changed, before, function.Blocks.Sum(b => b.Statements.Count),
            1, PassConvergence.Single, Stopwatch.GetElapsedTime(started).TotalMilliseconds);
        steps.Add(step);
        return step;
    }

    public PassStep Fixpoint(string name, int budget, Func<bool> round, Action? cleanup = null)
    {
        var before = function.Blocks.Sum(b => b.Statements.Count);
        var started = Stopwatch.GetTimestamp();
        var rounds = 0;
        var stable = false;
        var changed = false;
        while (rounds < budget)
        {
            rounds++;
            if (!round()) { stable = true; break; }
            changed = true;
            cleanup?.Invoke();
        }
        var step = new PassStep(name, changed, before, function.Blocks.Sum(b => b.Statements.Count), rounds,
            stable ? PassConvergence.Stable : PassConvergence.BudgetExhausted, Stopwatch.GetElapsedTime(started).TotalMilliseconds);
        steps.Add(step);
        return step;
    }
}

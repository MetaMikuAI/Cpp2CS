
namespace Cpp2CS.Diagnostics;

public enum PassConvergence { Single, Stable, BudgetExhausted }
public sealed record PassStep(string Name, bool Changed, int InputStatements, int OutputStatements,
    int Rounds, PassConvergence Convergence, double Milliseconds)
{
    /// <summary>规则表以实际改写为准。仅替换语句引用不算命中，表外步骤为 null。</summary>
    public bool? RuleHit { get; init; }
}

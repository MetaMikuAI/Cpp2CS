using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Algebra;

/// <summary>按语句顺序索引变量用途；重复读取保留次数。</summary>
internal sealed class UseIndex
{
    private readonly ILookup<Variable, Stmt> uses;
    public UseIndex(IEnumerable<Stmt> statements) => uses = statements.SelectMany(statement =>
        statement.Inputs()
        .Select(variable => (variable, statement))).ToLookup(p => p.variable, p => p.statement);
    public IEnumerable<Stmt> this[Variable variable] => uses[variable];
    /// <summary>不重复的实际读语句；需要核对操作数次数的调用方仍使用原始索引。</summary>
    internal IEnumerable<Stmt> DistinctStatements(Variable variable) => uses[variable].Distinct<Stmt>(ReferenceEqualityComparer.Instance);
    public int Count(Variable variable) => uses[variable].Count();

    /// <summary>沿 φ（可选也沿 Define）传播，观察者收到该语句实际使用的来源。环上的每个 SSA 值只访问一次。</summary>
    internal bool AnyUse(Variable origin, Func<Stmt, Variable, bool> observes, bool throughDefinitions = false)
    {
        var seen = new HashSet<Variable> { origin };
        var pending = new Stack<Variable>();
        pending.Push(origin);
        while (pending.TryPop(out var value))
            foreach (var user in uses[value])
            {
                if (observes(user, value)) return true;
                var next = user switch { Phi p => p.Target, Define d when throughDefinitions => d.Target, _ => null };
                if (next is not null && seen.Add(next)) pending.Push(next);
            }
        return false;
    }
}

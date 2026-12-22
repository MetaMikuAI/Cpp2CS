using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

/// <summary>
/// 把 SSA 变量展开到底，每个变量只展开一次。展开后超过 <see cref="Limit"/> 个节点的变量保留原样，当作认不出来：
/// 每步用两次前值的长链（哈希、伪随机数）展开后按 2 的次方增长。
/// </summary>
internal sealed class Expansion(Func<Variable, Expr?> definition)
{
    internal const int Limit = 1024;
    private readonly Dictionary<Variable, Expr?> known = [];

    public Expr Of(Expr expression)
    {
        var work = new Stack<Variable>(Uses(expression));
        var opened = new HashSet<Variable>();
        while (work.TryPeek(out var variable))
        {
            if (known.ContainsKey(variable) || definition(variable) is not { } value)
            {
                work.Pop();
                known.TryAdd(variable, null);
                continue;
            }
            // 先展开它用到的变量，再回到它自己；定义成环时环上的变量保留原样。
            if (opened.Add(variable))
            {
                foreach (var use in Uses(value))
                    if (!known.ContainsKey(use) && !opened.Contains(use)) work.Push(use);
                continue;
            }
            work.Pop();
            var expanded = Expand(value);
            known[variable] = ExprMap.Walk(expanded).Take(Limit + 1).Count() > Limit ? null : expanded;
        }
        return Expand(expression);
    }

    private static IEnumerable<Variable> Uses(Expr expression) => ExprMap.Walk(expression).OfType<Use>().Select(u => u.Variable);

    private Expr Expand(Expr expression) => Fold.Simplify(ExprMap.Map(expression,
        e => e is Use use && known.GetValueOrDefault(use.Variable) is { } value ? Fold.Convert(ConvKind.Truncate, value, use.Width) : null));
}

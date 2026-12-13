using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

/// <summary>
/// 把语句复制到另一条控制路径。这是复制路径的唯一入口：操作数按映射改写，定义得到新变量，调用得到独立身份。
/// 映射先给出块入口 φ 在这条路径上的来源，之后随复制的定义增长。
/// </summary>
public sealed class PathCopy(Func<Variable, Variable> fresh, Dictionary<Variable, Variable>? initial = null)
{
    public Dictionary<Variable, Variable> Map { get; } = initial ?? [];

    public static Variable Project(Variable source, IReadOnlyDictionary<Variable, Variable> sources) =>
        sources.GetValueOrDefault(source, source);

    public Expr Rewrite(Expr expression) => Rewrite(expression, Map);

    public static Expr Rewrite(Expr expression, IReadOnlyDictionary<Variable, Variable> sources) => ExprMap.Map(expression,
        value => (value as Use ?? (value as Unknown)?.Source) is { } use && sources.TryGetValue(use.Variable, out var replacement)
            ? replacement.Read(use.Width) : null);

    // 活语句和 DCE 归档共享同一行映射。先分配归档目标，双方操作数均可引用归档定义。
    public void CopyTo(MachineFunction function, Block target, IEnumerable<Stmt> body, Define[] archived, Func<Variable, Variable> version)
    {
        foreach (var d in archived) Map.Add(d.Target, version(d.Target));
        foreach (var statement in body) target.Statements.Add(Copy(statement));
        foreach (var d in archived)
            function.Dead.Add((target, d with { Target = Map[d.Target], Value = Rewrite(d.Value) }));
    }

    public Stmt Copy(Stmt statement)
    {
        var mapped = ExprMap.MapOperands(statement, Rewrite);
        switch (mapped)
        {
            case OrderedAccess { Defined: { } oldResult } access:
                var result = fresh(oldResult);
                Map[oldResult] = result;
                return access with { Defined = result };
            case Define define:
                {
                    var variable = fresh(define.Target);
                    Map[define.Target] = variable;
                    return define with { Target = variable };
                }
            case CatchEntry catchEntry:
                {
                    var variable = fresh(catchEntry.Target);
                    Map[catchEntry.Target] = variable;
                    return catchEntry with { Target = variable };
                }
            case Call call:
                {
                    var variables = call.Defines.Select(v => v is null ? null! : fresh(v)).ToArray();
                    for (var i = 0; i < variables.Length; i++)
                        if (call.Defines[i] is { } old) Map[old] = variables[i];
                    var copy = call.Duplicate() with { Defines = variables };
                    call.Site.CopyClobbersTo(copy.Site, Map);
                    return copy;
                }
            default:
                // 操作数未变时改写器返回原对象；每条路径仍需独立的语句身份。
                return mapped with { };
        }
    }
}

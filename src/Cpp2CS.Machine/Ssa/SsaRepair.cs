using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// SSA 修复：控制流复制后，给定变量有多个定义。把这些变量的定义与使用换成各自新的存储单元，再只对这些单元构建 SSA；
/// 其他 φ 以它们为来源时，在对应前驱末尾读出到达的版本。变量不能是 φ 的目标或调用的结果。
/// </summary>
public static class SsaRepair
{
    public static void Run(MachineFunction function, IReadOnlyCollection<Variable> variables, ICallModel calls, Storage stackPointer)
    {
        if (variables.Count == 0) return;
        var renamed = new Dictionary<Variable, Storage>();
        foreach (var variable in variables) renamed[variable] = function.FreshTemporary(variable.Width).Storage;
        Expr Map(Expr expression) => ExprMap.Map(expression, e => e is Use u && renamed.TryGetValue(u.Variable, out var s) ? new Read(s, u.Width) : null);
        var inserts = new List<(Block Block, Stmt Statement)>();
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                switch (statement)
                {
                    case Phi phi:
                        {
                            if (renamed.ContainsKey(phi.Target)) throw new InvalidOperationException($"SSA 修复不处理 φ 目标 {phi.Target}");
                            var sources = phi.Sources.ToArray();
                            for (var j = 0; j < sources.Length; j++)
                            {
                                if (sources[j] is not { } source || !renamed.TryGetValue(source, out var storage)) continue;
                                var temp = function.FreshTemporary(source.Width);
                                inserts.Add((block.Predecessors[j], new Define(phi.Address, temp, new Read(storage, source.Width))));
                                sources[j] = temp;
                            }
                            block.Statements[i] = phi with { Sources = sources };
                            break;
                        }
                    case Define define when renamed.TryGetValue(define.Target, out var target):
                        block.Statements[i] = new Assign(define.Address, target, Map(define.Value));
                        break;
                    case OrderedAccess { Defined: { } old } access when renamed.TryGetValue(old, out var replacement):
                        block.Statements[i] = ExprMap.MapOperands(access with { Result = replacement, Defined = null }, Map);
                        break;
                    case Call call when call.Defines.Any(d => d is not null && renamed.ContainsKey(d)):
                        throw new InvalidOperationException($"SSA 修复不处理调用结果 {call}");
                    case CatchEntry catchEntry when renamed.ContainsKey(catchEntry.Target):
                        throw new InvalidOperationException($"SSA 修复不处理异常入口定义 {catchEntry}");
                    default:
                        block.Statements[i] = ExprMap.MapOperands(statement, Map);
                        break;
                }
            }
        foreach (var (block, statement) in inserts)
        {
            var at = block.Statements.Count > 0 && block.Statements[^1] is Jump or Branch or IndirectJump or Return or Rethrow or ContinueUnwind or Call { Kind: CallKind.Tail or CallKind.TailIndirect }
                ? block.Statements.Count - 1 : block.Statements.Count;
            block.Statements.Insert(at, statement);
        }
        var targets = renamed.Values.ToHashSet();
        SsaBuilder.Build(function, Dominators.Compute(function), targets.Contains, calls, stackPointer);
    }

}

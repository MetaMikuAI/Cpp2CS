using System.Reflection;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

/// <summary>精确类指针检查成功后，细化同一 SSA 引用与后续拆箱的类型。</summary>
internal static class CheckedClassValues
{
    public static bool Run(MachineFunction function, Func<Use, Expr?> definition, Func<Variable> fresh)
    {
        var dominators = Dominators.Compute(function);
        var changed = false;
        foreach (var block in function.Blocks.ToArray())
        {
            for (var index = 0; index < block.Statements.Count; index++)
            {
                if (block.Statements[index] is not Define { Value: Select { Condition: Compare { Cond: Cond.Eq or Cond.Ne } test } select } selected) continue;
                var (compared, selectedType) = MatchClassCompare(test, definition);
                if (compared is null || selectedType is not { Definition.IsValueType: false }
                    || (selectedType.Definition.Attributes & TypeAttributes.Sealed) == 0
                    || UnwrapLoadAddress(compared, definition) is not Use original
                    || (test.Cond == Cond.Eq ? select.True : select.False) != original
                    || (test.Cond == Cond.Eq ? select.False : select.True) is not Const { Value: 0 }) continue;
                block.Statements[index] = new Call(selected.Address, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new(OpKind.IsInst, selectedType), Arguments = [original], Results = [selected.Target.Storage], Defines = [selected.Target],
                };
                changed = true;
            }
            if (block.Statements.LastOrDefault() is not Branch { Condition: Compare { Cond: Cond.Eq or Cond.Ne } compare } branch)
                continue;
            var (left, type) = MatchClassCompare(compare, definition);
            if (left is null || type is null
                || type.Definition.FullName == "System.Nullable" || UnwrapLoadAddress(left, definition) is not Use value)
                continue;
            var success = block.NormalSuccessors.SingleOrDefault(b => b.Start == (compare.Cond == Cond.Eq ? branch.Target : branch.Fallthrough));
            if (success is null) continue;
            if (!type.Definition.IsValueType)
            {
                success = SuccessEdge(function, block, branch, success.Start, value);
                if (success is null) continue;
                dominators = Dominators.Compute(function);
                var position = success.Statements.TakeWhile(s => s is Phi).Count();
                var cast = fresh();
                if (!Refine(function, success, position, value, cast, dominators)) continue;
                success.Statements.Insert(position, new Call(branch.Address, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new RuntimeOp(OpKind.IsInst, type), Arguments = [value], Results = [cast.Storage], Defines = [cast],
                });
                changed = true;
                continue;
            }
            if (success.Predecessors.Count != 1) continue;
            for (var index = 0; index < success.Statements.Count; index++)
                if (success.Statements[index] is Call { Op: { Kind: OpKind.Unbox, Operand: null } op, Arguments: [var obj, ..] } unbox && obj == value)
                {
                    success.Statements[index] = unbox with { Op = op with { Operand = type } };
                    changed = true;
                }
        }
        // 类型不符即抛出（castclass 的 InvalidCast，或 as 之后访问的空引用检查）之后，密封类的 isinst 结果等于原对象。
        foreach (var block in function.Blocks)
            for (var index = 0; index < block.Statements.Count; index++)
            {
                if (block.Statements[index] is not Call
                    {
                        Op.Kind: OpKind.ThrowIf, Op.Operand: "System.InvalidCastException" or "System.NullReferenceException",
                        Arguments: [Compare { Cond: Cond.Ne } checkCompare]
                    } check) continue;
                var (klassExpr, type) = MatchClassCompare(checkCompare, definition);
                if (klassExpr is null || type is not { Definition.IsValueType: false }
                    || (type.Definition.Attributes & TypeAttributes.Sealed) == 0
                    || UnwrapLoadAddress(klassExpr, definition) is not Use { Width: 64 } value) continue;
                var cast = fresh();
                if (!Refine(function, block, index + 1, value, cast, dominators)) continue;
                block.Statements.Insert(++index, new Call(check.Address, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new RuntimeOp(OpKind.IsInst, type),
                    Arguments = [value],
                    Results = [cast.Storage],
                    Defines = [cast],
                });
                changed = true;
            }
        return changed;
    }

    /// <summary>
    /// 路径拆分把合流块复制到各路径后，类型检查转换产生的 isinst 结果重新支配这些副本里的使用，
    /// 把仍读原对象的位置改为读 isinst 结果。只处理结果已证明等于原对象的 isinst：
    /// 紧跟类型不符抛出检查之后，或提到判空分支之前（判空条件仍测原对象）；普通 isinst 失败路径上是 null。
    /// </summary>
    internal static void RefineSyntheticCasts(MachineFunction function)
    {
        var dominators = Dominators.Compute(function);
        foreach (var block in function.Blocks.ToArray())
            for (var index = 0; index < block.Statements.Count; index++)
            {
                if (block.Statements[index] is not Call { Op.Kind: OpKind.IsInst, Op.Operand: TypeRef, Arguments: [Use obj], Defines: [var cast] }) continue;
                // 只有紧跟在类型不符抛出检查之后的 isinst 才保证结果等于原对象；普通 isinst 的失败路径结果是 null。
                var guarded = index > 0 && block.Statements[index - 1] is Call { Op.Kind: OpKind.ThrowIf } call
                    && call.Op?.Operand is "System.InvalidCastException" or "System.NullReferenceException";
                if (guarded)
                {
                    Refine(function, block, index + 1, obj, cast, dominators);
                    continue;
                }
                // 提到判空分支之前（castclass 让 null 通过）的 isinst：只细化判空分支之后的后继块。
                if (index + 1 < block.Statements.Count && block.Statements[index + 1] is Branch
                    {
                        Condition: Compare { Cond: Cond.Eq or Cond.Ne, Left: Use tested, Right: Const { Value: 0 } }
                    } && tested.Variable == obj.Variable)
                    Refine(function, block, int.MaxValue, obj, cast, dominators);
            }
    }

    // 成功边直接进入合流时，转换只作用于该入边，不能覆盖其他来源。
    internal static Block? SuccessEdge(MachineFunction function, Block parent, Branch branch, ulong address, Use value)
    {
        var target = parent.NormalSuccessors.FirstOrDefault(b => b.Start == address);
        if (target is null || target.Predecessors.Count == 1) return target;
        if (function.Range.HasExceptionRegions || function.Blocks.Any(b => b.Handler is not null || b.IsLandingPad) || parent.Handler is not null || target.IsLandingPad
            || branch.Target == branch.Fallthrough || target.Predecessors.Count(p => p == parent) != 1
            || parent.Successors.Count(b => b == target) != 1) return null;
        var side = target.Predecessors.IndexOf(parent);
        if (!target.Statements.OfType<Phi>().Any(p => p.Sources.Length == target.Predecessors.Count && p.Sources[side] == value.Variable)) return null;
        var label = Math.Max(NameSupply.JoinedEdgeBase, function.Blocks.Max(b => b.Start) + 1);
        var edge = new Block(label) { End = label + 1, Statements = [new Jump(branch.Address, target.Start)] };
        edge.Predecessors.Add(parent);
        edge.Successors.Add(target);
        parent.Successors[parent.Successors.IndexOf(target)] = edge;
        target.Predecessors[side] = edge;
        parent.Statements[^1] = branch with
        {
            Target = branch.Target == address ? label : branch.Target,
            Fallthrough = branch.Fallthrough == address ? label : branch.Fallthrough,
        };
        function.Blocks.Add(edge);
        function.Renumber();
        return edge;
    }

    internal static bool Refine(MachineFunction function, Block start, int position, Use value, Variable cast, Dominators dominators)
    {
        var changed = false;
        foreach (var block in function.Blocks)
            for (var index = 0; index < block.Statements.Count; index++)
            {
                if (block.Statements[index] is Phi phi)
                {
                    var sources = phi.Sources.Select((source, edge) => source == value.Variable
                        && dominators.Dominates(start.Index, block.Predecessors[edge].Index) ? cast : source).ToArray();
                    changed |= !sources.SequenceEqual(phi.Sources);
                    block.Statements[index] = phi with { Sources = sources };
                }
                else if (dominators.Dominates(start.Index, block.Index) && (block != start || index >= position))
                    block.Statements[index] = ExprMap.MapOperands(block.Statements[index], expression => ExprMap.Map(expression,
                        part =>
                        {
                            // 类型细化不改变对象身份；类指针继续使用原引用，便于跨成功分支合流。
                            if (part is Load { Width: 64, Address: Use header } && header.Variable == value.Variable) return part;
                            if (part is not Use use || use.Variable != value.Variable) return null;
                            changed = true;
                            return new Use(cast, use.Width);
                        }));
            }
        return changed;
    }

    private static (Expr? ClassExpr, DefinitionRef? Type) MatchClassCompare(Compare compare, Func<Use, Expr?> definition)
    {
        Symbol? AsClassSymbol(Expr expr) => expr switch
        {
            Symbol { Kind: SymbolKind.Class } sym => sym,
            Use u when definition(u) is Symbol { Kind: SymbolKind.Class } sym => sym,
            _ => null,
        };
        if (AsClassSymbol(compare.Right) is { Value: DefinitionRef rightType })
            return (compare.Left, rightType);
        if (AsClassSymbol(compare.Left) is { Value: DefinitionRef leftType })
            return (compare.Right, leftType);
        return (null, null);
    }

    private static Expr? UnwrapLoadAddress(Expr expr, Func<Use, Expr?> definition) => expr switch
    {
        Load { Width: 64, Address: var addr } => addr,
        Use use when definition(use) is Load { Width: 64, Address: var addr } => addr,
        _ => null,
    };
}

using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

internal static class SuccessfulTypeCheckValuesPass
{
    internal static bool SuccessfulTypeCheckValues(this IdiomState state) => Run(state.function, state.RawDefinition, state.Fresh);

    /// <param name="scope">只处理这些检查；每次应用都会新增一次转换，已处理过的检查不能再来一次。</param>
    internal static bool Run(MachineFunction function, Func<Use, Expr?> definitionOf, Func<Variable> fresh, Func<Call, bool>? scope = null)
    {
        var dominators = Dominators.Compute(function);
        var phiMap = function.Blocks
            .SelectMany(b => b.Statements.OfType<Phi>().Select(p => (Block: b, Phi: p)))
            .ToDictionary(x => x.Phi.Target, x => x);
        var checks = function.Blocks
            .SelectMany(b => b.Statements.OfType<Call>()
                .Where(c => c.Op?.Kind == OpKind.TypeCheck && scope?.Invoke(c) != false)
                .Select(c => (Block: b, Call: c)))
            .ToArray();
        var changed = false;
        foreach (var (checkBlock, check) in checks)
        {
            if (check.Op?.Operand is not TypeRef type || check.Arguments is not [var klass] || (klass is Use read ? definitionOf(read) : klass) is not Load { Width: 64, Address: Use obj } || check.Defines.FirstOrDefault() is not { } flag)
                continue;
            bool DirectFlag(Expr value, int depth = 0) => depth < 12 && value switch
            {
                Use u when u.Variable == flag => true,
                Use u when definitionOf(u) is { } definition => DirectFlag(definition, depth + 1),
                Ir.Convert { Kind: ConvKind.Truncate or ConvKind.ZeroExtend or ConvKind.SignExtend } c => DirectFlag(c.Operand, depth + 1),
                Binary { Op: BinOp.And, Right: Const { Value: 1 } } b => DirectFlag(b.Left, depth + 1),
                _ => false,
            };
            int? ConstFlag(Variable variable)
            {
                Expr? current = new Use(variable, variable.Width);
                for (var depth = 0; depth < 8 && current is not null; depth++)
                {
                    current = Fold.Simplify(current);
                    if (current is Const { Value: var value })
                        return value is 0 or 1 ? (int)value : null;
                    if (current is Ir.Convert { Kind: ConvKind.Truncate or ConvKind.ZeroExtend or ConvKind.SignExtend } conv)
                    {
                        current = conv.Operand;
                        continue;
                    }
                    if (current is Use u && definitionOf(u) is { } def)
                    {
                        current = def;
                        continue;
                    }
                    return null;
                }
                return null;
            }
            int? EdgeFlagTruth(Block from, Block to, int depth, HashSet<Block> visiting)
            {
                if (from.Statements.LastOrDefault() is Branch br && br.Target != br.Fallthrough)
                {
                    var cond = Fold.Simplify(br.Condition);
                    var negated = false;
                    while (cond is Not inner)
                    {
                        negated = !negated;
                        cond = Fold.Simplify(inner.Operand);
                    }
                    if (cond is Compare { Cond: Cond.Eq or Cond.Ne } cmp)
                    {
                        var tested = cmp.Right is Const { Value: 0 } ? cmp.Left
                            : cmp.Left is Const { Value: 0 } ? cmp.Right : null;
                        if (tested is not null && DirectFlag(tested))
                        {
                            var isEqTaken = (cmp.Cond == Cond.Eq) != negated;
                            var eqSide = isEqTaken ? br.Target : br.Fallthrough;
                            var neSide = isEqTaken ? br.Fallthrough : br.Target;
                            if (to.Start == eqSide && to.Start != neSide) return 0;
                            if (to.Start == neSide && to.Start != eqSide) return 1;
                        }
                    }
                }
                if (depth <= 0 || from.Predecessors.Count == 0 || !visiting.Add(from)) return null;
                try
                {
                    int? agreed = null;
                    foreach (var pred in from.Predecessors)
                    {
                        var truth = EdgeFlagTruth(pred, from, depth - 1, visiting);
                        if (truth is null) return null;
                        if (agreed is null) agreed = truth;
                        else if (agreed != truth) return null;
                    }
                    return agreed;
                }
                finally
                {
                    visiting.Remove(from);
                }
            }
            bool IsTypeCheckPhi(Block phiBlock, Phi phi)
            {
                if (!dominators.Dominates(checkBlock.Index, phiBlock.Index)) return false;
                if (phiBlock.Predecessors.Any(p => dominators.Dominates(phiBlock.Index, p.Index))) return false;
                if (phi.Sources.Length < 2 || phi.Sources.Length != phiBlock.Predecessors.Count) return false;
                bool saw0 = false, saw1 = false;
                for (var i = 0; i < phi.Sources.Length; i++)
                {
                    if (ConstFlag(phi.Sources[i]) is not { } value || value is not (0 or 1)) return false;
                    if (EdgeFlagTruth(phiBlock.Predecessors[i], phiBlock, 3, []) != value) return false;
                    saw0 |= value == 0;
                    saw1 |= value == 1;
                }
                return saw0 && saw1;
            }
            bool Flag(Expr value, int depth = 0) => depth < 12 && value switch
            {
                Use u when u.Variable == flag => true,
                Use u when phiMap.TryGetValue(u.Variable, out var phiEntry) && IsTypeCheckPhi(phiEntry.Block, phiEntry.Phi) => true,
                Use u when definitionOf(u) is { } definition => Flag(definition, depth + 1),
                Ir.Convert { Kind: ConvKind.Truncate or ConvKind.ZeroExtend or ConvKind.SignExtend } c => Flag(c.Operand, depth + 1),
                Binary { Op: BinOp.And, Right: Const { Value: 1 } } b => Flag(b.Left, depth + 1),
                _ => false,
            };
            foreach (var block in function.Blocks)
            {
                for (var index = 0; index < block.Statements.Count; index++)
                    if (type is DefinitionRef { Definition.IsValueType: false }
                        && block.Statements[index] is Define { Value: Select select } definition
                        && Fold.Simplify(select.Condition) is Compare { Cond: Cond.Eq or Cond.Ne, Left: var tested, Right: Const { Value: 0 } } comparison
                        && Flag(tested)
                        && (comparison.Cond == Cond.Ne ? select.True : select.False) == obj
                        && (comparison.Cond == Cond.Ne ? select.False : select.True) is Const { Value: 0 })
                    {
                        block.Statements[index] = new Call(definition.Address, CallKind.Direct, Expr.C(0, 64))
                        {
                            Op = new(OpKind.IsInst, type), Arguments = [obj],
                            Results = [definition.Target.Storage], Defines = [definition.Target],
                        };
                        changed = true;
                    }
            }
            foreach (var block in function.Blocks.ToArray())
            {
                // 类型不符即抛出（castclass 的 InvalidCast，或 (x as T).M() 合成的空引用）之后，x 就是 T。
                var at = block.Statements.FindIndex(s => s is Call { Op.Kind: OpKind.ThrowIf, Op.Operand: "System.InvalidCastException" or "System.NullReferenceException", Arguments: [Compare { Cond: Cond.Eq, Left: var result, Right: Const { Value: 0 } }] } && Flag(result)
                    || s is Call { Op.Kind: OpKind.NullCheck, Arguments: [var required] } && Flag(required));
                Block? start = at >= 0 ? block : null;
                var position = at + 1;
                if (start is null && block.Statements.LastOrDefault() is Branch { Condition: Compare { Cond: Cond.Eq or Cond.Ne, Left: var result, Right: Const { Value: 0 } } test } branch && Flag(result))
                {
                    var address = test.Cond == Cond.Eq ? branch.Fallthrough : branch.Target;
                    start = CheckedClassValues.SuccessEdge(function, block, branch, address, obj);
                    if (start is not null) dominators = Dominators.Compute(function);
                    position = start?.Statements.TakeWhile(s => s is Phi).Count() ?? 0;
                }

                if (start is null)
                    continue;
                var cast = fresh();
                // castclass 让 null 通过：clang 常在非空分支里做类型检查，判空失败一侧直接沿用原值。
                // 把 isinst 提到判空分支之前（判空条件仍测原值），结果在所有后继路径上都等于原值：
                // null 路径结果为 null，非空错误类型由检查抛出，其余路径结果是检查成功的同一对象。
                if (HoistBeforeNullTest(function, start, position, obj) is (Block pred, var branchIndex))
                {
                    CheckedClassValues.Refine(function, pred, int.MaxValue, obj, cast, dominators);
                    pred.Statements.Insert(branchIndex, new Call(check.Address, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.IsInst, type), SameObject = CastEquality.AfterBlock, Arguments = [obj], Results = [cast.Storage], Defines = [cast], });
                    changed = true;
                    break;
                }
                CheckedClassValues.Refine(function, start, position, obj, cast, dominators);
                start.Statements.Insert(position, new Call(check.Address, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.IsInst, type), SameObject = CastEquality.AfterCall, Arguments = [obj], Results = [cast.Storage], Defines = [cast], });
                changed = true;
                break;
            }
        }

        return changed;
    }

    /// <summary>
    /// 检查块只有一个前驱，前驱以“对象是否为空”分支，且检查块在非空一侧：返回前驱和分支语句位置。
    /// 要求函数没有异常区，避免把错误类型路径在异常处理体里的原值也换成 isinst 结果；
    /// 检查之前除了读类指针也不能用到原对象，类型不符时那里的 isinst 结果是 null。
    /// </summary>
    private static (Block? Block, int Index) HoistBeforeNullTest(MachineFunction function, Block start, int position, Use obj)
    {
        if (function.Blocks.Any(b => b.Handler is not null || b.IsLandingPad)
            || start.Predecessors is not [var pred]
            || pred.Statements.LastOrDefault() is not Branch branch
            || branch.Condition is not Compare { Cond: Cond.Eq or Cond.Ne, Left: var tested, Right: Const { Value: 0 } } test
            || tested is not Use use || use.Variable != obj.Variable
            || start.Statements.Take(position).SelectMany(ExprMap.Operands).Any(UsesObject)) return (null, -1);
        var nonNull = test.Cond == Cond.Eq ? branch.Fallthrough : branch.Target;
        return nonNull == start.Start ? (pred, pred.Statements.Count - 1) : (null, -1);

        bool UsesObject(Expr operand)
        {
            var used = false;
            ExprMap.Map(operand, part =>
            {
                if (part is Load { Width: 64, Address: Use header } && header.Variable == obj.Variable) return part;
                used |= part is Use u && u.Variable == obj.Variable;
                return null;
            });
            return used;
        }
    }
}

using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

/// <summary>
/// castclass 让空引用通过：检查类型只在非空的一侧做，几条路径合流之后，对象要么是空、要么已经查过是 T。合流处补一次等于原对象的转换，
/// 之后的使用改用它。到达合流的每条路径都要有依据：比较过空、检查成功，或者不成功时已经抛出。
/// </summary>
internal static class CheckedReferenceValuesPass
{
    /// <summary>对象在某处可能是什么：空、查过是 T、说不清。</summary>
    [Flags]
    private enum States { None = 0, Null = 1, Checked = 2, Other = 4, Any = Null | Checked | Other }

    internal static bool CheckedReferenceValues(this IdiomState state)
    {
        var flags = new Dictionary<Variable, (Variable Object, DefinitionRef Type)>();
        var checks = new HashSet<(Variable Object, DefinitionRef Type)>();
        foreach (var statement in state.function.Blocks.SelectMany(b => b.Statements))
            if (statement is Call { Op: { Kind: OpKind.TypeCheck, Operand: DefinitionRef { Definition.IsValueType: false } type }, Arguments: [var klass], Defines: [{ } flag, ..] } && Header(state, klass) is { } obj)
                checks.Add(flags[flag] = (obj, type));
            else if (statement is Call { Op: { Kind: OpKind.ThrowIf, Operand: "System.InvalidCastException" }, Arguments: [Compare compare] } && Exact(state, compare) is { } exact) checks.Add(exact);
            else if (statement is Branch { Condition: Compare tested } && Exact(state, tested) is { } same) checks.Add(same);
        if (checks.Count == 0) return false;

        var changed = false;
        var dominators = Dominators.Compute(state.function);
        foreach (var (obj, type) in checks)
        {
            var entry = Solve(state, obj, type, flags);
            foreach (var join in state.function.Blocks)
            {
                if (join.Predecessors.Count < 2 || join.IsLandingPad || entry.GetValueOrDefault(join) is var known && ((known & States.Other) != 0 || (known & States.Checked) == 0)
                    || state.function.Blocks[dominators.Idom[join.Index]] is var before && (After(state, before, entry.GetValueOrDefault(before), obj, type, flags) & States.Other) == 0) continue;
                var use = new Use(obj, 64);
                // 每轮都会再来一次：已经补过时只把新露出来的使用换过去，不再补一条接在前一条后面。
                var done = join.Statements.FindIndex(s => s is Call { Op.Operand: TypeRef same, SameObject: not CastEquality.None, Arguments: [Use subject] } && subject.Variable == obj && same.Equals(type));
                if (done >= 0)
                {
                    changed |= CheckedClassValues.Refine(state.function, join, done + 1, use, ((Call)join.Statements[done]).Defines[0], dominators);
                    continue;
                }
                var cast = state.Fresh();
                // 没有人再用原对象时不必补。
                if (!CheckedClassValues.Refine(state.function, join, 0, use, cast, dominators)) continue;
                join.Statements.Insert(join.Statements.TakeWhile(s => s is Phi).Count(), new Call(join.Start, CallKind.Direct, Expr.C(0, 64))
                    { Op = new RuntimeOp(OpKind.IsInst, type), SameObject = CastEquality.AfterCall, Arguments = [use], Results = [cast.Storage], Defines = [cast] });
                changed = true;
            }
        }
        return changed;
    }

    /// <summary>各块入口处对象可能是什么；到不了的块没有列出。处理块看到的是抛出之前的，按块入口算。</summary>
    private static Dictionary<Block, States> Solve(IdiomState state, Variable obj, DefinitionRef type, Dictionary<Variable, (Variable, DefinitionRef)> flags)
    {
        var entry = new Dictionary<Block, States> { [state.function.EntryBlock] = States.Any };
        for (var pending = new Stack<Block>([state.function.EntryBlock]); pending.TryPop(out var block);)
        {
            var after = After(state, block, entry[block], obj, type, flags);
            foreach (var next in block.Successors.Distinct())
            {
                var arriving = next == block.Handler ? entry[block] : States.None;
                if (block.NormalSuccessors.Contains(next)) arriving |= Along(state, block, next, after, obj, type, flags);
                var known = entry.GetValueOrDefault(next);
                if ((arriving & ~known) == 0) continue;
                entry[next] = known | arriving;
                pending.Push(next);
            }
        }
        return entry;
    }

    /// <summary>块里的语句执行完之后。</summary>
    private static States After(IdiomState state, Block block, States known, Variable obj, DefinitionRef type, Dictionary<Variable, (Variable, DefinitionRef)> flags)
    {
        foreach (var call in block.Statements.OfType<Call>())
            switch (call)
            {
                case { Op: { Kind: OpKind.ThrowIf, Operand: "System.InvalidCastException" or "System.NullReferenceException" }, Arguments: [Compare compare] }:
                    if (compare is { Cond: Cond.Eq, Left: Use result, Right: Const { Value: 0 } } && flags.TryGetValue(result.Variable, out var tested) && tested == (obj, type)
                        || compare.Cond == Cond.Ne && Exact(state, compare) == (obj, type)) known &= States.Checked;
                    break;
                case { Op.Kind: OpKind.NullCheck, Arguments: [Use required] } when required.Variable == obj: known &= ~States.Null; break;
            }
        return known;
    }

    /// <summary>沿分支的这一侧出去之后。</summary>
    private static States Along(IdiomState state, Block block, Block next, States known, Variable obj, DefinitionRef type, Dictionary<Variable, (Variable, DefinitionRef)> flags)
    {
        if (block.Statements.LastOrDefault() is not Branch { Condition: Compare { Cond: Cond.Eq or Cond.Ne } compare } branch || branch.Target == branch.Fallthrough) return known;
        var equal = (compare.Cond == Cond.Eq) == (next.Start == branch.Target);
        if (Exact(state, compare) == (obj, type)) return equal ? known & States.Checked : known;
        if (compare is not { Left: Use left, Right: Const { Value: 0 } }) return known;
        if (left.Variable == obj && left.Width == 64) return equal ? known & States.Null : known & ~States.Null;
        return flags.TryGetValue(left.Variable, out var tested) && tested == (obj, type) ? equal ? known & ~States.Checked : known & States.Checked : known;
    }

    /// <summary>对象的类指针与一个类比较相等，对象就是那个类。</summary>
    private static (Variable Object, DefinitionRef Type)? Exact(IdiomState state, Compare compare) =>
        compare is { Cond: Cond.Eq or Cond.Ne, Right: Symbol { Kind: SymbolKind.Class, Value: DefinitionRef { Definition.IsValueType: false } type } } && Header(state, compare.Left) is { } obj ? (obj, type) : null;

    /// <summary>类指针是从哪个对象读出的。</summary>
    private static Variable? Header(IdiomState state, Expr klass) =>
        klass is Use { Width: 64 } use && state.RawDefinition(use) is Load { Width: 64, Address: Use { Width: 64 } obj } ? obj.Variable : klass is Load { Width: 64, Address: Use { Width: 64 } direct } ? direct.Variable : null;
}

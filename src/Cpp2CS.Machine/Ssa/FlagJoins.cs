using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// 标志位不跨块：几条路径各自比较、合流之后才按条件码判断的（clang 与 MSVC 把两处判断的跳转合成一条），改成各入边先算出条件，合流的是条件。
/// 标志位的来源沿 φ 一直找到比较为止，循环里的也一样；有一路没有比较过时原样保留。
/// </summary>
internal static class FlagJoins
{
    public static bool Run(MachineFunction function)
    {
        var joins = new Dictionary<Variable, (Block Block, Phi Phi)>();
        var defined = new HashSet<Variable>();
        foreach (var block in function.Blocks)
            foreach (var statement in block.Statements)
                if (statement is Phi { Target.Storage.Bank: Bank.Flags } phi) joins[phi.Target] = (block, phi);
                else if (statement is Define { Target.Storage.Bank: Bank.Flags } define) defined.Add(define.Target);
        if (joins.Count == 0) return false;

        var next = function.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
            { Define d => new[] { d.Target }, Phi p => [p.Target], Call c => c.Defines.OfType<Variable>(), _ => [] })
            .Concat(function.Dead.Select(d => d.Define.Target)).Where(v => v.Storage.Bank == Bank.Temp).Select(v => v.Storage.Index).DefaultIfEmpty(-1).Max() + 1;
        Variable Fresh() => new(Storage.Temp(next++), 1);

        // 处理边上的值是抛出那一刻的，不是块末的。
        bool Compared(Variable flags, HashSet<Variable> seen) => defined.Contains(flags) || joins.TryGetValue(flags, out var join)
            && (!seen.Add(flags) || join.Phi.Sources.Length == join.Block.Predecessors.Count && join.Block.Predecessors.All(p => p.Handler != join.Block)
                && join.Phi.Sources.All(s => Compared(s, seen)));
        var conditions = new Dictionary<(Variable, FlagCondition), Variable>();
        Variable Condition(Variable flags, FlagCondition code)
        {
            if (conditions.TryGetValue((flags, code), out var known)) return known;
            var (block, phi) = joins[flags];
            var result = conditions[(flags, code)] = Fresh();
            var sources = phi.Sources.Select((source, i) =>
            {
                if (joins.ContainsKey(source)) return Condition(source, code);
                var input = Fresh();
                var statements = block.Predecessors[i].Statements;
                var end = statements.Count - (statements.LastOrDefault() is Jump or Branch or IndirectJump ? 1 : 0);
                statements.Insert(end, new Define(phi.Address, input, new TestFlags(new Use(source, 0), code)));
                return input;
            }).ToArray();
            block.Statements.Insert(0, new Phi(phi.Address, result, sources));
            return result;
        }

        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is Phi) continue;
                var statement = block.Statements[i];
                var mapped = ExprMap.MapOperands(statement, e => ExprMap.Map(e, x => x is TestFlags { FlagsValue: Use { Variable: var flags } } test
                    && joins.ContainsKey(flags) && Compared(flags, []) ? new Use(Condition(flags, test.Code), 1) : null));
                if (ReferenceEquals(mapped, statement)) continue;
                block.Statements[block.Statements.IndexOf(statement)] = mapped;
                changed = true;
            }
        return changed;
    }
}

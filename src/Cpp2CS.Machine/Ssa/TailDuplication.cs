using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>整段尾部沿独占正常入边重放。合流定义仅可由该块或它向唯一出口传递的 φ 实参观察。</summary>
internal static class TailDuplication
{
    internal static bool Run(MachineFunction function, Func<Block, bool> select)
    {
        var fresh = function.PathVersions();
        var changed = false;
        foreach (var merge in function.Blocks.ToArray())
        {
            if (merge == function.EntryBlock || merge.IsLandingPad || merge.Handler is not null || merge.NormalSuccessorCount > 1
                || merge.Predecessors.Count is < 2 or > 16 || merge.Statements.Count > 96 || !select(merge)) continue;
            var body = merge.Statements.Where(s => s is not (Phi or Nop)).ToArray();
            var exit = merge.NormalSuccessors.SingleOrDefault();
            if (body.Length == 0 || body.Take(body.Length - 1).Any(s => !FallsThrough(s))) continue;
            if (exit is null)
            {
                if (body[^1] is not (Return or Call { Kind: CallKind.Tail or CallKind.TailIndirect })) continue;
            }
            else if (body[^1] is Jump jump ? jump.Target != exit.Start : !FallsThrough(body[^1])) continue;

            var incoming = NativePaths.EffectPlacements(merge);
            if (incoming.Length == 0 || incoming.Any(p => p.Predecessor.Handler is not null || p.Predecessor == exit)) continue;
            if (function.Range.ExceptionRegions.Length > 0 && (body.Any(s => !Unprotected((s as Call)?.NativeExceptionSite ?? s.Address))
                || incoming.Any(p => !Unprotected(p.Predecessor.Statements.LastOrDefault()?.Address ?? p.Predecessor.Start)))) continue;

            var outgoing = exit is null ? null : NativePaths.Incoming(exit, merge);
            if (exit is not null && outgoing is null) continue;
            var archived = function.Dead.Where(d => d.Block == merge).Select(d => d.Define).ToArray();
            if (merge.Statements.Count + archived.Length > 96) continue;
            var defined = MachineFunction.DefinedIn([merge]);
            if (archived.Any(d => !defined.Add(d.Target))) continue;
            var exitIndex = exit is null ? -1 : MachineFunction.PredecessorIndex(merge, 0);
            if (incoming.Any(p => p.Sources.Values.Any(defined.Contains)) || function.Dead.Any(d => d.Block != merge && Reads(d.Define, defined))
                || function.Blocks.Where(b => b != merge)
                .Any(b => b.Statements.Any(s => s is Phi phi
                    ? phi.Sources.Where((_, i) => b != exit || i != exitIndex).Any(defined.Contains)
                    : Reads(s, defined)))) continue;

            // 块内归档的寄存器写按原生地址排序。尾部在前驱之前时，保留该入边和原块。
            var start = body.Select(s => s.Address).Concat(archived.Select(d => d.Address)).Min();
            var arms = incoming.Where(p => p.Predecessor.Start <= start
                && p.Predecessor.Statements.Take(p.Index).All(s => s is Phi or Nop || s.Address < start)
                && !function.Dead.Any(d => d.Block == p.Predecessor && d.Define.Address >= start)).ToArray();
            if (arms.Length == 0) continue;
            foreach (var arm in arms)
            {
                var parent = arm.Predecessor;
                var path = new PathCopy(fresh, new(arm.Sources));
                parent.Statements.RemoveRange(arm.Index, parent.Statements.Count - arm.Index);
                path.CopyTo(function, parent, body.Where(s => s is not Jump), archived, fresh);
                MachineFunction.RemoveEdgeAt(parent, 0);
                if (exit is null) continue;
                MachineFunction.AddEdge(parent, exit, phi => PathCopy.Project(outgoing![phi.Target], path.Map));
                parent.Statements.Add(new Jump(body[^1] is Jump ? body[^1].Address : merge.End, exit.Start));
            }
            function.Renumber();
            changed = true;
        }
        return changed;

        bool Unprotected(ulong address) => function.Range.Contains(address) && function.Range.ExceptionTargetAt(address) == default;
    }

    private static bool FallsThrough(Stmt statement) => statement is Define or Store
        or Call { Kind: not (CallKind.Tail or CallKind.TailIndirect), DoesNotReturn: false };

    private static bool Reads(Stmt statement, HashSet<Variable> values) =>
        ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Use>().Any(u => values.Contains(u.Variable));
}

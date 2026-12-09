using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Effects;

/// <summary>当前值图上的非空事实。支配树包含异常边，可能抛出的检查只在正常完成之后提供事实。</summary>
internal sealed class NonNullFacts(ValueModel values, TypeOracle oracle)
{
    private readonly MachineEffects semantics = new(values, oracle);
    private readonly Dictionary<Block, HashSet<Sym>> entries = new() { [values.Function.EntryBlock] = [] };
    private readonly Dictionary<Block, HashSet<Sym>> exits = [];
    private Dominators? dominators;

    public HashSet<Sym> At(Block block, int index)
    {
        var known = new HashSet<Sym>(Entry(block));
        Observe(block, index, known);
        return known;
    }

    private HashSet<Sym> Entry(Block block)
    {
        if (entries.TryGetValue(block, out var known)) return known;
        var tree = dominators ??= Dominators.Compute(values.Function);
        var pending = new Stack<Block>();
        var parent = block;
        while (!entries.ContainsKey(parent))
        {
            pending.Push(parent);
            parent = values.Function.Blocks[tree.Idom[parent.Index]];
        }
        while (pending.TryPop(out var child))
        {
            known = entries[parent];
            if (child.IsLandingPad) known = [];
            else
            {
                // 即使 parent 支配 child，处理路径也可能在 parent 中的操作成功前离开并重新汇合。
                if (parent.Handler is null || parent.NormalSuccessors.Any(to => BranchEdge.NormalEntryDominates(parent, to, child, tree)))
                {
                    if (!exits.TryGetValue(parent, out var normal))
                    {
                        normal = new(known);
                        Observe(parent, parent.Statements.Count, normal);
                        exits.Add(parent, normal);
                    }
                    known = normal;
                }
                if (parent.Statements.LastOrDefault() is Branch branch && values.Operands(branch) is [var condition]
                    && SymTable.Resolve(condition) is OpSym { Op: { Kind: OperatorKind.Compare, Cond: Cond.Eq or Cond.Ne } test, Args: [var tested, ConstSym { Value: 0 }] }
                    && BranchEdge.Get(parent, branch, test.Cond == Cond.Ne) is { } edge && edge.DominatesEntry(child, tree))
                {
                    var nonNull = SymTable.Resolve(tested);
                    if (!known.Contains(nonNull)) known = new(known) { nonNull };
                }
            }
            entries.Add(child, known);
            parent = child;
        }
        return entries[block];
    }

    private void Observe(Block block, int end, HashSet<Sym> known)
    {
        for (var i = 0; i < Math.Min(end, block.Statements.Count); i++)
        {
            var statement = block.Statements[i];
            if (statement is Call lookup && EffectAnalysis.IsDispatchLookup(lookup)) continue;
            if (statement is Call { Op.Kind: OpKind.NullCheck } check && values.Operands(check) is [_, var tested, ..])
                known.Add(SymTable.Resolve(tested));
            if (statement is Call allocated && (allocated.Op?.Kind is OpKind.NewObject or OpKind.NewArray
                || allocated.Op?.Kind == OpKind.Box && ManagedTypes.AlwaysBoxesToObject(oracle.ClassOperand(allocated))))
                known.Add(values.Syms.Result(allocated, 0, 64));
            foreach (var read in values.RequiredReadsAt(statement))
                if (semantics.Read(read, known).DereferencedReceiver is { } receiver) known.Add(receiver);
            if (statement is Store store && semantics.StoredReceiver(store) is { } stored) known.Add(stored);
        }
    }
}

using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

/// <summary>
/// 几条路径各分配一个同类型的对象，除了合流没有别的用处：等于合流处只分配一个。clang 把几处抛出的尾部合在一起时，
/// 各路径先分配异常对象、备好实参，再共用后面的构造调用；合流可以有几层，从里往外逐层下沉。
/// 只移到合流块的开头，后面是构造调用、别的合流还是字段写入都不相干。
/// </summary>
internal static class MergedAllocationNormalizer
{
    public static bool Run(MachineFunction function)
    {
        var changed = DropChecks(function);
        foreach (var block in function.Blocks)
            foreach (var phi in block.Statements.OfType<Phi>().ToArray())
                if (block.Statements.Contains(phi) && Allocations(function, block, phi) is { } allocations)
                {
                    foreach (var (from, call) in allocations) from.Statements.Remove(call);
                    var aliases = Aliases(block, phi);
                    // 类的实参各条路径自己取过，合流处只留下它是谁。
                    var first = allocations[0].Call;
                    var merged = first with { Address = block.Start, Defines = [phi.Target], Sources = first.Sources.Take(1).ToArray(), Arguments = [new Symbol(SymbolKind.Class, first.Op!.Operand!)] };
                    foreach (var alias in aliases) block.Statements.Remove(alias);
                    block.Statements.Insert(block.Statements.TakeWhile(s => s is Phi).Count(), merged);
                    Rename(function, aliases.Select(p => p.Target).Where(v => v != phi.Target).ToHashSet(), phi.Target);
                    changed = true;
                }
        return changed;
    }

    /// <summary>刚分配的对象不为空。有的版本在调用构造函数之前照样判一次空，判空夹在分配与合流之间就移不过去。</summary>
    private static bool DropChecks(MachineFunction function)
    {
        var allocated = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Where(c => c.Op?.Kind == OpKind.NewObject).Select(c => c.Defines.FirstOrDefault()).OfType<Variable>().ToHashSet();
        if (allocated.Count == 0) return false;
        allocated.IntersectWith(function.Blocks.SelectMany(b => b.Statements).OfType<Phi>().SelectMany(p => p.Sources));
        return allocated.Count > 0 && function.Blocks.Sum(b => b.Statements.RemoveAll(s => s is Call { Op.Kind: OpKind.NullCheck, Arguments: [Use { Width: 64 } subject] } && allocated.Contains(subject.Variable))) > 0;
    }

    /// <summary>同一个块里来源完全相同的 φ 是同一个值。</summary>
    private static Phi[] Aliases(Block block, Phi phi) => block.Statements.OfType<Phi>().Where(p => p.Sources.SequenceEqual(phi.Sources)).ToArray();

    private static List<(Block Block, Call Call)>? Allocations(MachineFunction function, Block block, Phi phi)
    {
        if (phi.Sources.Length < 2 || phi.Sources.Length != block.Predecessors.Count || phi.Sources.Distinct().Count() != phi.Sources.Length) return null;
        var allocations = new List<(Block Block, Call Call)>();
        foreach (var (edge, from, source) in block.Predecessors.Zip(phi.Sources).Select((p, i) => (i, p.First, p.Second)))
        {
            if (Allocation(from, block, source) is not { } found || !SeenByHandler(found.Block, block, edge)
                || AllocationPairing.MotionProblem(function.Range, found.Block, found.Call, block, found.Middle, source) is not null) return null;
            allocations.Add((found.Block, found.Call));
        }
        if (allocations.Select(a => a.Call.Op!.Operand).Distinct().ToArray() is not [DefinitionRef]) return null;
        var aliases = Aliases(block, phi);
        if (function.Blocks.SelectMany(b => b.Statements).Except(aliases).Any(s => phi.Sources.Any(v => AllocationPairing.Uses(s, v)))) return null;
        return allocations;
    }

    /// <summary>
    /// 有处理块时，分配抛出之后处理块读到的值不变。原来的块在调用处结束，边上的值就是抛出那一刻的；移过来之后抛出改走合流块的边，
    /// 那里的值是这个块末尾的，途中或合流块里刚赋的值会被处理块提前看到。
    /// </summary>
    private static bool SeenByHandler(Block source, Block merge, int edge)
    {
        if (source.Handler is not { } handler || merge.Handler != handler) return true;
        if (merge.Statements.TakeWhile(s => s is not Call).Any(s => s is Store or OrderedAccess)) return false;
        var (before, after) = (handler.Predecessors.IndexOf(source), handler.Predecessors.IndexOf(merge));
        return handler.Statements.OfType<Phi>().All(p => p.Sources[before] is var seen && (seen.Version < 0
            || seen == (merge.Statements.OfType<Phi>().FirstOrDefault(m => m.Target == p.Sources[after]) is { } joined ? joined.Sources[edge] : p.Sources[after])));
    }

    /// <summary>从合流的入边沿直线往回找分配，连同它之后要越过的语句。</summary>
    private static (Block Block, Call Call, List<Stmt> Middle)? Allocation(Block from, Block merge, Variable source)
    {
        var middle = new List<Stmt>();
        var visited = new HashSet<Block>();
        for (var (at, next) = (from, merge); visited.Add(at) && at.NormalSuccessors.ToArray() is [var only] && only == next; (at, next) = (at.Predecessors[0], at))
        {
            var index = at.Statements.FindIndex(s => s is Call { Op.Kind: OpKind.NewObject } c && c.Defines.FirstOrDefault() == source);
            middle.InsertRange(0, at.Statements.Skip(index + 1).Where(s => s is not Jump));
            if (index >= 0) return (at, (Call)at.Statements[index], middle);
            if (at.Predecessors.Count != 1 || at.IsLandingPad) return null;
        }
        return null;
    }

    private static void Rename(MachineFunction function, HashSet<Variable> from, Variable to)
    {
        if (from.Count == 0) return;
        foreach (var current in function.Blocks)
            for (var i = 0; i < current.Statements.Count; i++)
                current.Statements[i] = current.Statements[i] is Phi phi ? phi with { Sources = phi.Sources.Select(v => from.Contains(v) ? to : v).ToArray() }
                    : ExprMap.MapOperands(current.Statements[i], e => ExprMap.Map(e, x => x is Use use && from.Contains(use.Variable) ? use with { Variable = to } : null));
    }
}

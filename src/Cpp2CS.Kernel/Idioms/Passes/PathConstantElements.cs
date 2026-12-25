using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;
using Convert = Cpp2CS.Ir.Convert;

namespace Cpp2CS.Idioms;

/// <summary>
/// 按下标读取帧上的 32 位数组，下标沿每条路径都是常量：读到的就是各路径上写进那个元素的常量。
/// 2021.1 及以前的 finally 用一个小栈记下离开之后跳到哪，栈深随路径而定；读取留着带下标的地址，它够得着的局部就都提升不了。
/// 没有写过那个元素的路径读到的内容未定义，走不到读取处的路径（读取之前判过栈不空）内容无关；别的路径只有一种常量时就取它，否则取 0。
/// </summary>
internal static class PathConstantElements
{
    private const int ElementSize = 4;

    public static bool Run(MachineFunction function, IFrameCallEffects effects, Func<Variable> fresh)
    {
        var definitions = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target);
        Expr Expand(Expr e) => ExprMap.Map(e, v => v is Use use && definitions.TryGetValue(use.Variable, out var d) && !ExprMap.Walk(d.Value).Any(p => p is Load) ? Expand(d.Value) : null);
        var changed = false;
        foreach (var block in function.Blocks.ToArray())
            foreach (var (statement, read) in block.Statements.Where(s => s is not Phi).SelectMany(s => ExprMap.Operands(s).SelectMany(ExprMap.Walk).OfType<Load>()
                .Where(l => l is { Width: 32, Address: not FrameAddress }).Select(l => (s, l))).DistinctBy(p => p.s, ReferenceEqualityComparer.Instance).ToArray())
            {
                var terms = TermsPass.Terms(Expand(read.Address));
                if (terms.Where(t => t is not Const).ToArray() is not [var a, var b] || (a as FrameAddress ?? b as FrameAddress) is not { } frame
                    || (a is FrameAddress ? b : a) is not Binary { Op: BinOp.Shl, Left: var index, Right: Const { Value: 2 } }) continue;
                var resolver = new Resolver(function, effects, definitions, Excluded(block), frame.Offset + terms.OfType<Const>().Sum(c => c.Signed));
                if (resolver.Index(index, 0, [], block, block.Statements.IndexOf(statement), 0) is not { } content) continue;
                var known = content.Leaves.Select(l => l.Value).OfType<uint>().Distinct().ToArray();
                if (known.Length == 0) continue;
                Expr value = known is [var only] ? Expr.C(only, 32) : new Use(Name(content, block, []), 32);
                block.Statements[block.Statements.IndexOf(statement)] = ExprMap.MapOperands(statement, e => ExprMap.Map(e, part => part == read ? value : null));
                changed = true;

                Variable Name(Content given, Block at, Dictionary<Merge, Variable> named)
                {
                    if (given is Merge merge)
                    {
                        if (named.TryGetValue(merge, out var existing)) return existing;
                        var target = named[merge] = fresh();
                        merge.At.Statements.Insert(0, new Phi(statement.Address, target, merge.Sources.Select((s, k) => Name(s, merge.At.Predecessors[k], named)).ToArray()));
                        return target;
                    }
                    var constant = fresh();
                    var last = at.Statements.LastOrDefault() is null or Define or Phi or Store or Nop ? at.Statements.Count : at.Statements.Count - 1;
                    at.Statements.Insert(last, new Define(statement.Address, constant, Expr.C(((Leaf)given).Value ?? 0, 32)));
                    return constant;
                }
            }
        return changed;
    }

    /// <summary>沿唯一前驱到达这个块的分支排除掉的取值。</summary>
    private static ILookup<Variable, long> Excluded(Block block)
    {
        var excluded = new List<(Variable Variable, long Value)>();
        var seen = new HashSet<Block>();
        for (; seen.Add(block) && block.Predecessors is [var from]; block = from)
            if (from.Statements.LastOrDefault() is Branch { Condition: Compare { Cond: Cond.Eq or Cond.Ne, Left: var left, Right: Const tested } condition } branch && branch.Target != branch.Fallthrough
                && block.Start == (condition.Cond == Cond.Eq ? branch.Fallthrough : branch.Target) && (left is Convert { Kind: ConvKind.Truncate, Operand: var whole } ? whole : left) is Use use)
                excluded.Add((use.Variable, tested.Signed));
        return excluded.ToLookup(e => e.Variable, e => e.Value);
    }

    /// <summary>某一点上那个元素的内容：一个常量（没有写过时为空），或在合流处随入边而定。</summary>
    private abstract class Content
    {
        public abstract IReadOnlyCollection<Leaf> Leaves { get; }
    }

    private sealed class Leaf(uint? value, long? address) : Content
    {
        public uint? Value => value;
        public long? Address => address;
        public override IReadOnlyCollection<Leaf> Leaves => [this];
    }

    private sealed class Merge(Block at, Content[] sources) : Content
    {
        public Block At => at;
        public Content[] Sources => sources;
        public override IReadOnlyCollection<Leaf> Leaves { get; } = [.. sources.SelectMany(s => s.Leaves)];
    }

    private sealed class Resolver(MachineFunction function, IFrameCallEffects effects, Dictionary<Variable, Define> definitions, ILookup<Variable, long> excluded, long root)
    {
        private const int MaxDepth = 32;
        private readonly FrameModel model = new(function, effects);
        private readonly Dictionary<Variable, (Phi Phi, Block Block)> phis = function.Blocks.SelectMany(b => b.Statements.OfType<Phi>().Select(p => (p, b))).ToDictionary(p => p.p.Target);
        private readonly Dictionary<(object What, long Delta, string Barred, Block At), Content?> merges = [];

        /// <summary>下标是 index + delta 时，at 的第 end 条语句之前那个元素的内容。barred 是到得了读取处就不会取的下标。</summary>
        public Content? Index(Expr index, long delta, long[] barred, Block at, int end, int depth)
        {
            if (depth > MaxDepth) return null;
            if (index is Use tested && excluded.Contains(tested.Variable)) barred = [.. barred.Union(excluded[tested.Variable].Select(v => v + delta)).Order()];
            switch (index)
            {
                case Convert convert: return Index(convert.Operand, delta, barred, at, end, depth + 1);
                case Const constant when barred.Contains(constant.Signed + delta): return new Leaf(null, null);
                case Const constant: return Element(root + (constant.Signed + delta) * ElementSize, at, end, depth + 1);
                case Binary { Op: BinOp.Add, Left: var left, Right: Const added }: return Index(left, delta + added.Signed, barred, at, end, depth + 1);
                case Binary { Op: BinOp.Sub, Left: var left, Right: Const removed }: return Index(left, delta - removed.Signed, barred, at, end, depth + 1);
                case Load { Width: 32, Address: FrameAddress slot }: return Held(slot.Offset, delta, barred, at, end, depth + 1);
                case Use use when phis.TryGetValue(use.Variable, out var merge):
                    return Unwritten(Joined(use.Variable, delta, barred, merge.Block, k => Index(new Use(merge.Phi.Sources[k], use.Width), delta, barred, merge.Block.Predecessors[k], merge.Block.Predecessors[k].Statements.Count, depth + 1)),
                        merge.Block, 0, at, end);
                case Use use when definitions.TryGetValue(use.Variable, out var definition):
                    if (!ExprMap.Walk(definition.Value).Any(e => e is Load)) return Index(definition.Value, delta, barred, at, end, depth + 1);
                    // 读取看到的是它执行时的内存。
                    var home = function.Blocks.First(b => b.Statements.Contains(definition));
                    var position = home.Statements.IndexOf(definition);
                    return Unwritten(Index(definition.Value, delta, barred, home, position, depth + 1), home, position, at, end);
                default: return null;
            }
        }

        /// <summary>下标存在帧槽 slot 里。</summary>
        private Content? Held(long slot, long delta, long[] barred, Block at, int end, int depth)
        {
            if (model.Reach(at, end, slot, ElementSize) is not { Complete: true } reach) return null;
            var values = reach.Stores.Select(s => Piece(s, slot)).Distinct().ToArray();
            if (values is [{ } constant]) return Index(Expr.C(constant, 32), delta, barred, at, end, depth);
            if (reach.Stores is [{ Value.Width: 32 } written]) return Index(written.Value, delta, barred, at, end, depth);
            return Merging(at) is { } merge ? Unwritten(Joined(slot, delta, barred, merge, k => Held(slot, delta, barred, merge.Predecessors[k], merge.Predecessors[k].Statements.Count, depth + 1)), merge, 0, at, end) : null;
        }

        /// <summary>address 处的 32 位内容。入口 SP 以上不是本函数的局部。</summary>
        private Content? Element(long address, Block at, int end, int depth)
        {
            if (address >= 0 || depth > MaxDepth || model.Escaped(address, ElementSize) || model.Reach(at, end, address, ElementSize) is not { Clobber: null, Exhausted: false } reach) return null;
            var values = reach.Stores.Select(s => Piece(s, address)).Distinct().ToArray();
            if (values.Contains(null)) return null;
            if (values.Length < 2) return new Leaf(values.FirstOrDefault(), address);
            return Merging(at) is { } merge ? Joined(address, 0, [], merge, k => Element(address, merge.Predecessors[k], merge.Predecessors[k].Statements.Count, depth + 1)) : null;
        }

        /// <summary>写入的常量里落在 address 处的 32 位。</summary>
        private static uint? Piece(Store store, long address) => store is { Target: FrameAddress target, Value: Const { Width: <= 64 } constant } && address >= target.Offset
            && address + ElementSize <= target.Offset + constant.Width / 8 ? (uint)(constant.Value >> (int)(address - target.Offset) * 8) : null;

        /// <summary>沿唯一前驱往上，最近的合流处。</summary>
        private static Block? Merging(Block at)
        {
            for (var seen = new HashSet<Block>(); seen.Add(at); at = at.Predecessors[0])
                if (at.Predecessors.Count != 1) return at.Predecessors.Count > 1 ? at : null;
            return null;
        }

        /// <summary>合流处的内容。求值途中又回到同一处时说不出是哪一轮的内容，不处理。</summary>
        private Content? Joined(object what, long delta, long[] barred, Block at, Func<int, Content?> source)
        {
            var key = (what, delta, string.Join(",", barred), at);
            if (merges.TryGetValue(key, out var known)) return known;
            merges[key] = null;
            var sources = new Content[at.Predecessors.Count];
            for (var k = 0; k < sources.Length; k++)
                if (source(k) is { } content) sources[k] = content; else return null;
            return merges[key] = new Merge(at, sources);
        }

        /// <summary>从 from 的第 start 条语句到 to 的第 end 条语句之前，没有语句改写 content 所在的那些元素。</summary>
        private Content? Unwritten(Content? content, Block from, int start, Block to, int end)
        {
            if (content is null) return null;
            var addresses = content.Leaves.Select(l => l.Address).OfType<long>().Distinct().ToArray();
            bool Writes(IEnumerable<Stmt> statements) => statements.Any(s => addresses.Any(a => model.Writes(s, a, ElementSize)));
            if (from == to) return Writes(from.Statements.Take(end).Skip(start)) ? null : content;
            var between = Reached(from, to, b => b.Successors);
            between.IntersectWith(Reached(to, from, b => b.Predecessors));
            return between.Any(b => Writes(b == from ? b.Statements.Skip(start) : b == to ? b.Statements.Take(end) : b.Statements)) ? null : content;
        }

        private static HashSet<Block> Reached(Block start, Block stop, Func<Block, IEnumerable<Block>> next)
        {
            var reached = new HashSet<Block>();
            var pending = new Stack<Block>([start]);
            while (pending.TryPop(out var current))
                if (reached.Add(current) && current != stop)
                    foreach (var following in next(current)) pending.Push(following);
            return reached;
        }
    }
}

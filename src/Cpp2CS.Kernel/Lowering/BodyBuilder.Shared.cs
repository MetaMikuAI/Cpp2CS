using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Lowering;

/// <summary>落成局部的运算（<see cref="SharedComputations"/>）：在机器码第一次求它的语句处求值一次，之后引用局部。</summary>
internal sealed partial class BodyBuilder
{
    private readonly Dictionary<Block, HashSet<Block>> afterHandler = [];
    /// <summary>试过一次、不能落成局部的运算。每试一次都要展开，换一处多半还是不行。</summary>
    private readonly HashSet<OpSym> refused = [];

    /// <summary>把这条语句求值的、还没有局部可用的运算落成局部，内层在前。</summary>
    private void Share(Stmt statement, IReadOnlyList<Sym> operands, Block block, int index, List<ManagedStatement> output)
    {
        var seen = new HashSet<Sym>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<(Sym Value, bool Ready)>(operands.Reverse().Select(o => (o, false)));
        while (pending.TryPop(out var next))
        {
            if (next.Ready)
            {
                Share((OpSym)next.Value, block, index, statement.Address, output);
                continue;
            }
            if (!seen.Add(next.Value) || Computed(next.Value)) continue;
            if (next.Value is OpSym op && shared.Contains(op) && !refused.Contains(op)) pending.Push((op, true));
            foreach (var part in SharedComputations.Parts(values.Syms, next.Value, materialized, true)) pending.Push((part, false));
        }
    }

    /// <summary>
    /// 只收没有副作用的数值；写不出来时不留痕迹，用到它的地方照旧展开。
    /// 会抛出的不收：有的机器除以零得零而不抛出，用到它的可能只是条件选择的一路，提前求值会多抛一次。
    /// </summary>
    private void Share(OpSym op, Block block, int index, ulong address, List<ManagedStatement> output)
    {
        if (oracle.OperationTypes(op, null).Result is not { } type || types.Kind(type) is not (TypeKind.Int or TypeKind.Float or TypeKind.Double))
        {
            refused.Add(op);
            return;
        }
        var (known, written) = (holes.Count, output.Count);
        var value = View(op, type, address);
        if (holes.Count > known || !value.Type.Equals(type) || !NoEffect(value) || ManagedValues.Walk(value).Any(OnReference))
        {
            refused.Add(op);
            holes.RemoveRange(known, holes.Count - known);
            output.RemoveRange(written, output.Count - written);
            return;
        }
        var assignment = new ManagedAssignment(address, Local(op, type), value);
        output.Add(assignment);
        omissibleReads.Add(assignment);
        if (!computed.TryGetValue(op, out var places)) computed[op] = places = [];
        places.Add((block, index));
    }

    /// <summary>窄运算所属的运算已经是局部时，从局部里取那一段。</summary>
    private ManagedValue? Cut(Sym piece, TypeRef target, ulong address) =>
        shared.Count > 0 && values.Syms.Origin(piece) is var (whole, low) && Computed(whole) && locals[whole] is var local && types.Kind(local.Type) == TypeKind.Int
            ? IntegerSlice(local, low, piece.Width, target, address) : null;

    /// <summary>引用参与的算术是在算元素或字段的地址，归位置的写法管；照数值写出来不是合法的 CIL。</summary>
    private static bool OnReference(ManagedValue value) => value is BinaryValue or ConversionValue or UnaryValue
        && ManagedValues.Children(value).Any(c => c.Type is ByRefRef || ManagedTypes.IsReferenceType(c.Type));

    /// <summary>
    /// 走到当前位置时，运算的局部一定已经赋过值。相同的运算可以在几处各自求值，机器码里另一处算过不等于这里算过。
    /// 异常可能在赋值之前就离开那个块，处理体和它之后的代码不算；异常边上的赋值不接受语句，排在块的最前面。
    /// </summary>
    private bool Computed(Sym value)
    {
        if (value is not OpSym op || currentBlock is not { } here || !computed.TryGetValue(op, out var places)) return false;
        dominance ??= Dominators.Compute(analysis.Function);
        return places.Any(p => ReferenceEquals(p.Block, here) ? p.Index < currentIndex || p.Index == currentIndex && currentOutput is not null
            : dominance.Dominates(p.Block.Index, here.Index) && (p.Block.Handler is not { } handler || !AfterHandler(handler).Contains(here)));
    }

    private HashSet<Block> AfterHandler(Block handler)
    {
        if (afterHandler.TryGetValue(handler, out var known)) return known;
        var reached = new HashSet<Block>();
        var pending = new Stack<Block>([handler]);
        while (pending.TryPop(out var block))
            if (reached.Add(block)) foreach (var next in block.Successors) pending.Push(next);
        return afterHandler[handler] = reached;
    }
}

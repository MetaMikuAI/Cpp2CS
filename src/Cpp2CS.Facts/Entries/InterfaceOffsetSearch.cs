using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Facts;

/// <summary>证明快路径命中同一接收者的接口偏移表项，并由该项的 offset 与请求槽构成 VirtualInvokeData 地址。</summary>
public static class InterfaceOffsetSearch
{
    public sealed record Hit(Expr Receiver, Expr Contract, Const Slot, Stmt Comparison);

    public static Hit? Match(RuntimeStructLayout layout, Block hit, Block slow, Expr fast, InterfaceLookupOperands lookup, IReadOnlyDictionary<Variable, Expr> definitions)
    {
        if (ExprMap.Expand(lookup.Slot, definitions, 8) is not Const { Value: < ushort.MaxValue } slot
            || DispatchLookup.Source(lookup.Receiver, definitions) is not { } receiver
            || DispatchLookup.Source(lookup.Contract, definitions) is not { } contract)
            return null;
        return Comparison(layout, hit, slow, fast, receiver, contract, slot, definitions) is { } comparison ? new(receiver, contract, slot, comparison) : null;
    }

    public static Stmt? Comparison(RuntimeStructLayout layout, Block hit, Block slow, Expr fast, Expr receiver, Expr contract, Expr slot, IReadOnlyDictionary<Variable, Expr> definitions)
    {
        if (hit.Predecessors is not [var loop] || loop.Predecessors.Count != 2) return null;
        Expr Expand(Expr e) => ExprMap.Expand(e, definitions, 32, (receiver as Use)?.Variable);
        if (EqualOn(loop, hit, e => ExprMap.Expand(e, definitions, 32, (contract as Use)?.Variable)) is not { } match) return null;
        var klass = new Load(receiver, 64);
        if (OffsetField(layout, Expand(fast), klass, slot) is not { } offset) return null;
        var member = SameContract(match.Left, contract) ? match.Right : SameContract(match.Right, contract) ? match.Left : null;
        if (member is not Load { Width: 64 } interfaceType || AddressForm.Decompose(offset, 64) is not { Root: Use cursor, Terms: [] } field
            || AddressForm.Decompose(interfaceType.Address, 64) is not { Root: Use current, Terms: [] } owner
            || current != cursor || field.Offset - owner.Offset != layout.InterfaceOffsetPairOffset) return null;

        var next = loop.NormalSuccessors.Single(b => b != hit);
        var back = loop.Predecessors.IndexOf(next);
        if (back < 0 || EqualOn(next, slow, Expand) is not { } exhausted || !next.NormalSuccessors.Contains(loop)
            || next.Predecessors is not [var from] || from != loop) return null;
        var seed = 1 - back;
        var initial = loop.Predecessors[seed];
        if (initial.Predecessors is not [var head] || initial.NormalSuccessors.ToArray() is not [var first] || first != loop
            || EqualOn(head, slow, Expand) is not { } empty || !head.NormalSuccessors.Contains(initial)) return null;
        var search = new[] { initial, loop, next, hit }.SelectMany(b => b.Statements).ToArray();
        if (search.Any(s => s is not (Define or Phi or Branch or Jump or Nop))) return null;
        var phis = loop.Statements.OfType<Phi>().Where(p => p.Sources.Length == 2).ToArray();
        var iterator = phis.FirstOrDefault(p => p.Target == cursor.Variable);
        Expr Incoming(Phi phi, int side) => Expand(new Use(phi.Sources[side], phi.Target.Width));
        if (iterator is null || AddressForm.Decompose(Incoming(iterator, seed), 64) is not { Root: Load { Width: 64 } table, Terms: [] } start
            || start.Offset + owner.Offset != 0 || !ClassField(table.Address, klass, layout.ClassInterfaceOffsets)
            || AddressForm.Decompose(Incoming(iterator, back), 64) is not { Root: var advanced, Offset: var step, Terms: [] }
            || step != layout.InterfaceOffsetPairSize
            || advanced != cursor) return null;

        // count 为 16 位无符号类字段。每次未命中只前进一步，耗尽和空表都由同一个慢路径接管。
        if (Other(empty, 0) is not { } count || Unsigned(count) is not Load { Width: 16 } length
            || !ClassField(length.Address, klass, layout.ClassInterfaceOffsetsCount)) return null;
        // 折去搜索区域时，不得顺带删去其他可能触发异常的读取。
        var reads = new HashSet<Expr> { klass, table, interfaceType, new Load(offset, 32), length };
        if (search.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>().Any(read => !reads.Contains(Expand(read)))) return null;
        foreach (var phi in phis)
        {
            if (Unsigned(Incoming(phi, seed)) != length || Incoming(phi, back) is not { } decrement) continue;
            var counter = new Use(phi.Target, phi.Target.Width);
            if (decrement == Fold.Binary(BinOp.Sub, counter, Expr.C(1, counter.Width), counter.Width)
                && (Other(exhausted, 1) == counter || Other(exhausted, 0) == decrement)) return loop.Statements[^1];
        }
        return null;
    }

    private static Expr? OffsetField(RuntimeStructLayout layout, Expr fast, Load klass, Expr slot)
    {
        var address = AddressForm.Decompose(fast, 64, t => t == klass);
        if (address.Root is null || address.Terms is not [Binary { Op: BinOp.Shl, Width: 64, Right: Const { Value: 4 },
            Left: Ir.Convert { Kind: ConvKind.SignExtend, Width: 64, Operand: { Width: 32 } index } }]) return null;
        if (address.Offset == layout.ClassVtable && slot is not Const { Value: 0 })
        {
            if (index is not Binary { Op: BinOp.Add, Width: 32 } add) return null;
            var requested = Fold.Convert(ConvKind.Truncate, slot, 32);
            if (add.Right == requested) index = add.Left;
            else if (add.Left == requested) index = add.Right;
            else return null;
        }
        else if (slot is not Const { Value: < ushort.MaxValue } n || address.Offset != layout.VtableMethodPointer((int)n.Value)) return null;
        return index is Load { Width: 32 } load ? load.Address : null;
    }

    private static bool ClassField(Expr address, Load klass, int offset) =>
        AddressForm.Decompose(address, 64) is { Root: var root, Offset: var at, Terms: [] } && root == klass && at == offset;

    private static Expr Unsigned(Expr value) => value is Ir.Convert { Kind: ConvKind.ZeroExtend } c ? Unsigned(c.Operand) : value;

    private static bool SameContract(Expr a, Expr b) => a is Symbol { Kind: SymbolKind.Class, Value: TypeRef left }
        && b is Symbol { Kind: SymbolKind.Class, Value: TypeRef right } ? TypeRefs.Representations.Equals(left, right) : a == b;

    private static Expr? Other(Compare compare, ulong constant) => compare.Right is Const right && right.Value == constant ? compare.Left
        : compare.Left is Const left && left.Value == constant ? compare.Right : null;

    private static Compare? EqualOn(Block block, Block equal, Func<Expr, Expr> expand)
    {
        if (block.Statements.LastOrDefault() is not Branch branch || block.NormalSuccessors.ToArray() is not [var yes, var no] || yes == no
            || expand(branch.Condition) is not Compare test) return null;
        return test.Cond == Cond.Eq && yes == equal || test.Cond == Cond.Ne && no == equal ? test : null;
    }
}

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
        Expr ExpandFull(Expr e) => ExprMap.Expand(e, definitions, 32);
        if (EqualOn(loop, hit, e => ExpandToCompare(e, definitions)) is not { } rawMatch) return null;
        var klass = new Load(receiver, 64);
        if (OffsetField(layout, Expand(fast), klass, slot) is not { } offset) return null;
        var rawMember = SameContract(rawMatch.Left, contract, ExpandFull) ? rawMatch.Right
            : SameContract(rawMatch.Right, contract, ExpandFull) ? rawMatch.Left : null;
        if (rawMember is null || Expand(rawMember) is not Load { Width: 64 } interfaceType) return null;

        var next = loop.NormalSuccessors.Single(b => b != hit);
        var back = loop.Predecessors.IndexOf(next);
        if (back < 0 || !next.NormalSuccessors.Contains(loop)
            || next.Predecessors is not [var from] || from != loop) return null;
        var nextSlowTarget = next.NormalSuccessors.FirstOrDefault(b => b != loop);
        if (nextSlowTarget is null || !ReachesSlowDirectly(nextSlowTarget, slow, out var bridge)) return null;
        if (EqualOn(next, nextSlowTarget, Expand) is not { } exhausted) return null;

        var seed = 1 - back;
        var initial = loop.Predecessors[seed];
        if (initial.Predecessors is not [var head] || initial.NormalSuccessors.ToArray() is not [var first] || first != loop
            || EqualOn(head, slow, Expand) is not { } empty || !head.NormalSuccessors.Contains(initial)) return null;

        var searchBlocks = bridge is not null ? new[] { initial, loop, next, bridge, hit } : new[] { initial, loop, next, hit };
        var search = searchBlocks.SelectMany(b => b.Statements).ToArray();
        if (search.Any(s => s is not (Define or Phi or Branch or Jump or Nop))) return null;

        // count 为 16 位无符号类字段。每次未命中只前进一步，耗尽和空表都由同一个慢路径接管。
        if (Other(empty, 0) is not { } count || Unsigned(count) is not Load { Width: 16 } length
            || !ClassField(length.Address, klass, layout.ClassInterfaceOffsetsCount)) return null;

        var phis = loop.Statements.OfType<Phi>().Where(p => p.Sources.Length == 2).ToArray();
        Expr Incoming(Phi phi, int side) => Expand(new Use(phi.Sources[side], phi.Target.Width));

        // 形态 A：指针游标（cursor = phi(table + delta, cursor + pairSize)）配合递减计数器（counter = phi(length, counter - 1)）
        if (AddressForm.Decompose(offset, 64) is { Root: Use cursor, Terms: [] } field
            && AddressForm.Decompose(interfaceType.Address, 64) is { Root: Use current, Terms: [] } owner
            && current == cursor && field.Offset - owner.Offset == layout.InterfaceOffsetPairOffset)
        {
            var iterator = phis.FirstOrDefault(p => p.Target == cursor.Variable);
            if (iterator is not null
                && AddressForm.Decompose(Incoming(iterator, seed), 64) is { Root: Load { Width: 64 } table, Terms: [] } start
                && start.Offset + owner.Offset == 0 && ClassField(table.Address, klass, layout.ClassInterfaceOffsets)
                && AddressForm.Decompose(Incoming(iterator, back), 64) is { Root: var advanced, Offset: var step, Terms: [] }
                && step == layout.InterfaceOffsetPairSize && advanced == cursor)
            {
                var reads = new HashSet<Expr> { klass, table, interfaceType, new Load(offset, 32), length };
                if (search.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>().All(read => reads.Contains(Expand(read))))
                {
                    foreach (var phi in phis)
                    {
                        if (Unsigned(Incoming(phi, seed)) != length || Incoming(phi, back) is not { } decrement) continue;
                        var counter = new Use(phi.Target, phi.Target.Width);
                        if (decrement == Fold.Binary(BinOp.Sub, counter, Expr.C(1, counter.Width), counter.Width)
                            && (Other(exhausted, 1) == counter || Other(exhausted, 0) == decrement))
                            return loop.Statements[^1];
                    }
                }
            }
        }

        // 形态 B：基址 + 下标/字节偏移游标（interfaceType = [table + idx] 或 [table + idx * pairSize]，offset = [addr + pairOffset]）
        if (MatchIndexedSearch(layout, klass, length, interfaceType, offset, phis, seed, back, Incoming, exhausted, search, Expand))
            return loop.Statements[^1];

        return null;
    }

    private static bool MatchIndexedSearch(
        RuntimeStructLayout layout,
        Load klass,
        Load length,
        Load interfaceType,
        Expr offset,
        Phi[] phis,
        int seed,
        int back,
        Func<Phi, int, Expr> incoming,
        Compare exhausted,
        Stmt[] search,
        Func<Expr, Expr> expand)
    {
        var typeAddr = AddressForm.Decompose(interfaceType.Address, 64, t => t is Load l && ClassField(l.Address, klass, layout.ClassInterfaceOffsets));
        var offAddr = AddressForm.Decompose(offset, 64, t => t is Load l && ClassField(l.Address, klass, layout.ClassInterfaceOffsets));
        if (typeAddr.Root is not Load { Width: 64 } table || !ClassField(table.Address, klass, layout.ClassInterfaceOffsets))
            return false;
        if (offAddr.Root != table || typeAddr.Offset != 0 || offAddr.Offset != layout.InterfaceOffsetPairOffset)
            return false;
        if (typeAddr.Terms.Count != 1 || offAddr.Terms.Count != 1 || typeAddr.Terms[0] != offAddr.Terms[0])
            return false;

        var reads = new HashSet<Expr> { klass, table, interfaceType, new Load(offset, 32), length };
        if (search.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>().Any(read => !reads.Contains(expand(read))))
            return false;

        var pairSize = layout.InterfaceOffsetPairSize;
        var shiftBits = pairSize > 0 && (pairSize & (pairSize - 1)) == 0 ? int.TrailingZeroCount(pairSize) : -1;

        var idxTerm = typeAddr.Terms[0];
        Use? idxUse = null;
        int stride = 0;
        bool byteOffsetMode = false;

        if (idxTerm is Use directIdx)
        {
            idxUse = directIdx;
            stride = pairSize;
            byteOffsetMode = true;
        }
        else if (shiftBits > 0 && idxTerm is Binary { Op: BinOp.Shl, Right: Const sh } shl && (int)sh.Value == shiftBits && shl.Left is Use shIdx)
        {
            idxUse = shIdx;
            stride = 1;
        }
        else if (idxTerm is Binary { Op: BinOp.Mul, Right: Const mul } m && (int)mul.Value == pairSize && m.Left is Use mulIdx)
        {
            idxUse = mulIdx;
            stride = 1;
        }
        if (idxUse is null || stride <= 0) return false;

        var idxPhi = phis.FirstOrDefault(p => p.Target == idxUse.Variable);
        if (idxPhi is null) return false;
        var initExpr = Unsigned(incoming(idxPhi, seed));
        if (initExpr is not Const { Value: 0 }) return false;

        var nextIdx = incoming(idxPhi, back);
        var expectedNext = Fold.Binary(BinOp.Add, idxUse, Expr.C((ulong)stride, idxUse.Width), idxUse.Width);
        if (nextIdx != expectedNext) return false;

        // 核对循环耗尽条件：nextIdx == bound（bound 为 length << log2(pairSize) 或 length * pairSize，元素下标模式则为 length）
        var boundSide = exhausted.Left == nextIdx ? exhausted.Right
            : exhausted.Right == nextIdx ? exhausted.Left
            : null;
        if (boundSide is null) return false;
        return MatchesBound(boundSide, length, byteOffsetMode, pairSize, shiftBits);
    }

    private static bool MatchesBound(Expr bound, Load length, bool byteOffsetMode, int pairSize, int shiftBits)
    {
        if (!byteOffsetMode)
            return Unsigned(bound) == length;

        if (shiftBits > 0 && bound is Binary { Op: BinOp.Shl, Right: Const sh } shl && (int)sh.Value == shiftBits)
            return Unsigned(shl.Left) == length;
        if (bound is Binary { Op: BinOp.Mul, Right: Const mul } m && (int)mul.Value == pairSize)
            return Unsigned(m.Left) == length;
        if (bound is Binary { Op: BinOp.Mul, Left: Const lmul } lm && (int)lmul.Value == pairSize)
            return Unsigned(lm.Right) == length;
        return false;
    }

    private static bool ReachesSlowDirectly(Block target, Block slow, out Block? bridge)
    {
        bridge = null;
        if (target == slow) return true;
        if (target.Predecessors.Count == 1 && target.Handler is null
            && target.NormalSuccessors.ToArray() is [var only] && only == slow
            && target.Statements.All(s => s is Jump or Nop))
        {
            bridge = target;
            return true;
        }
        return false;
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

    private static bool SameContract(Expr a, Expr b, Func<Expr, Expr> expandFull)
    {
        if (a is Symbol { Kind: SymbolKind.Class, Value: TypeRef left }
            && b is Symbol { Kind: SymbolKind.Class, Value: TypeRef right })
            return TypeRefs.Representations.Equals(left, right);
        if (a == b) return true;
        return expandFull(a) == expandFull(b);
    }

    private static Expr? Other(Compare compare, ulong constant) => compare.Right is Const right && right.Value == constant ? compare.Left
        : compare.Left is Const left && left.Value == constant ? compare.Right : null;

    private static Expr ExpandToCompare(Expr e, IReadOnlyDictionary<Variable, Expr> definitions)
    {
        for (var depth = 0; depth < 8 && e is Use u && definitions.TryGetValue(u.Variable, out var rhs); depth++)
        {
            e = rhs;
            if (e is Compare) return e;
        }
        return e;
    }

    private static Compare? EqualOn(Block block, Block equal, Func<Expr, Expr> expand)
    {
        if (block.Statements.LastOrDefault() is not Branch branch || block.NormalSuccessors.ToArray() is not [var yes, var no] || yes == no
            || expand(branch.Condition) is not Compare test) return null;
        return test.Cond == Cond.Eq && yes == equal || test.Cond == Cond.Ne && no == equal ? test : null;
    }
}

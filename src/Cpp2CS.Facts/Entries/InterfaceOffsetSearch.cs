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
        var exhaustedEq = EqualOn(next, nextSlowTarget, Expand);
        var exhaustedUge = exhaustedEq is null ? UnsignedExhaustedOn(next, nextSlowTarget, Expand) : null;
        if (exhaustedEq is null && exhaustedUge is null) return null;

        var seed = 1 - back;
        var initial = loop.Predecessors[seed];
        if (initial.Predecessors is not [var head] || initial.NormalSuccessors.ToArray() is not [var first] || first != loop
            || ZeroOn(head, slow, Expand) is not { } count || !head.NormalSuccessors.Contains(initial)) return null;

        var searchBlocks = bridge is not null ? new[] { initial, loop, next, bridge, hit } : new[] { initial, loop, next, hit };
        var search = searchBlocks.SelectMany(b => b.Statements).ToArray();
        if (search.Any(s => s is not (Define or Phi or Branch or Jump or Nop))) return null;

        // count 为 16 位无符号类字段。每次未命中只前进一步，耗尽和空表都由同一个慢路径接管。
        if (Unsigned(count) is not Load { Width: 16 } length
            || !ClassField(length.Address, klass, layout.ClassInterfaceOffsetsCount)) return null;

        var phis = loop.Statements.OfType<Phi>().Where(p => p.Sources.Length == 2).ToArray();
        Expr Incoming(Phi phi, int side) => Expand(new Use(phi.Sources[side], phi.Target.Width));

        // 形态 A：指针游标（cursor = phi(table + delta, cursor + pairSize)）配合递减计数器（counter = phi(length, counter - 1)）
        if (exhaustedEq is not null
            && AddressForm.Decompose(offset, 64) is { Root: Use cursor, Terms: [] } field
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
                            && (Other(exhaustedEq, 1) == counter || Other(exhaustedEq, 0) == decrement))
                            return loop.Statements[^1];
                    }
                }
            }
        }

        // 形态 B：基址 + 下标/字节偏移游标（interfaceType = [table + idx] 或 [table + idx * pairSize]，offset = [addr + pairOffset]）
        if (MatchIndexedSearch(layout, klass, length, interfaceType, offset, phis, seed, back, Incoming, exhaustedEq, exhaustedUge, search, Expand))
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
        Compare? exhaustedEq,
        (Expr Counter, Expr Bound)? exhaustedUge,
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
        if (!TryExtractIndexTerm(idxTerm, pairSize, shiftBits, out var idxUse, out var idxLaneWidth, out var stride, out var byteOffsetMode))
            return false;

        var idxPhi = phis.FirstOrDefault(p => p.Target == idxUse.Variable);
        if (idxPhi is null) return false;
        var initExpr = incoming(idxPhi, seed);
        if (idxLaneWidth > 0)
        {
            if (LowBits(initExpr, idxLaneWidth) is not Const { Value: 0 }) return false;
        }
        else if (Unsigned(initExpr) is not Const { Value: 0 })
        {
            return false;
        }

        var nextIdx = incoming(idxPhi, back);
        Expr nextCounter;
        if (idxLaneWidth > 0 && stride == 1 && MatchesLaneIncrement(nextIdx, idxUse, idxLaneWidth, out var laneNext))
        {
            nextCounter = laneNext;
        }
        else
        {
            var expectedNext = Fold.Binary(BinOp.Add, idxUse, Expr.C((ulong)stride, idxUse.Width), idxUse.Width);
            if (nextIdx != expectedNext) return false;
            nextCounter = nextIdx;
        }

        // 核对循环耗尽条件：
        // 1) nextIdx == bound（bound 为 length << log2(pairSize) 或 length * pairSize，元素下标模式则为 length）
        // 2) nextCounter >=_u length（仅元素步长 stride == 1 且入口已证 length > 0，故首次满足时恰为 nextCounter == length 且不回绕）
        if (exhaustedEq is not null)
        {
            var boundSide = SameCounter(exhaustedEq.Left, nextCounter, nextIdx, idxLaneWidth) ? exhaustedEq.Right
                : SameCounter(exhaustedEq.Right, nextCounter, nextIdx, idxLaneWidth) ? exhaustedEq.Left
                : null;
            if (boundSide is null) return false;
            return MatchesBound(boundSide, length, byteOffsetMode, pairSize, shiftBits);
        }

        if (exhaustedUge is var (counterSide, boundExpr) && !byteOffsetMode && stride == 1)
        {
            if (!SameCounter(counterSide, nextCounter, nextIdx, idxLaneWidth)) return false;
            return Unsigned(boundExpr) == length;
        }

        return false;
    }

    private static bool TryExtractIndexTerm(
        Expr idxTerm,
        int pairSize,
        int shiftBits,
        out Use idxUse,
        out int idxLaneWidth,
        out int stride,
        out bool byteOffsetMode)
    {
        idxUse = null!;
        idxLaneWidth = 0;
        stride = 0;
        byteOffsetMode = false;

        if (idxTerm is Use directIdx)
        {
            idxUse = directIdx;
            stride = pairSize;
            byteOffsetMode = true;
            return true;
        }

        if (TryExtractScaledIndex(idxTerm, pairSize, shiftBits) is { } scaledExpr)
        {
            if (scaledExpr is Use direct && direct.Width == direct.Variable.Width)
            {
                idxUse = direct;
                stride = 1;
                return true;
            }
            if (UnwrapLowZeroExtend(scaledExpr, out var baseUse, out var laneWidth) && laneWidth is 16 or 32)
            {
                idxUse = baseUse;
                idxLaneWidth = laneWidth;
                stride = 1;
                return true;
            }
            if (Unsigned(scaledExpr) is Use unsignedDirect && unsignedDirect.Width == unsignedDirect.Variable.Width)
            {
                idxUse = unsignedDirect;
                stride = 1;
                return true;
            }
        }

        return false;
    }

    private static Expr? TryExtractScaledIndex(Expr term, int pairSize, int shiftBits)
    {
        if (shiftBits > 0 && term is Binary { Op: BinOp.Shl, Right: Const sh } shl && (int)sh.Value == shiftBits)
            return shl.Left;
        if (term is Binary { Op: BinOp.Mul, Right: Const mul } m)
        {
            if ((int)mul.Value == pairSize) return m.Left;
            if (mul.Value > 0 && pairSize % (int)mul.Value == 0)
            {
                var factor = pairSize / (int)mul.Value;
                if (factor == 2 && m.Left is Binary { Op: BinOp.Add } dbl && dbl.Left == dbl.Right)
                    return dbl.Left;
                if (factor > 1 && (factor & (factor - 1)) == 0
                    && m.Left is Binary { Op: BinOp.Shl, Right: Const innerSh } innerShl
                    && (int)innerSh.Value == int.TrailingZeroCount(factor))
                    return innerShl.Left;
            }
        }
        return null;
    }

    private static bool UnwrapLowZeroExtend(Expr expr, out Use baseUse, out int laneWidth)
    {
        baseUse = null!;
        laneWidth = 0;
        var cur = Unsigned(expr);
        if (cur is Use narrow && narrow.Width < narrow.Variable.Width)
        {
            baseUse = new Use(narrow.Variable, narrow.Variable.Width);
            laneWidth = narrow.Width;
            return true;
        }
        if (cur is Ir.Convert { Kind: ConvKind.Truncate, Operand: var inner } trunc)
        {
            cur = Unsigned(inner);
            if (cur is Use u && trunc.Width <= u.Variable.Width)
            {
                baseUse = new Use(u.Variable, u.Variable.Width);
                laneWidth = trunc.Width;
                return true;
            }
        }
        if (cur is Extract { Low: 0, Width: var w, Operand: var src })
        {
            var innerSrc = Unsigned(src);
            if (innerSrc is Use u && w <= u.Variable.Width)
            {
                baseUse = new Use(u.Variable, u.Variable.Width);
                laneWidth = w;
                return true;
            }
        }
        return false;
    }

    private static Expr LowBits(Expr expr, int width)
    {
        var cur = Unsigned(expr);
        if (cur is Const c) return Expr.C(c.Value & ((1UL << width) - 1), width);
        if (cur is Ir.Convert { Kind: ConvKind.Truncate } t && t.Width == width) return t;
        if (cur is Extract { Low: 0 } ex && ex.Width == width) return ex;
        return cur;
    }

    private static bool MatchesLaneIncrement(Expr nextExpr, Use idxUse, int laneWidth, out Expr laneNext)
    {
        laneNext = null!;
        if (nextExpr is not Insert { Low: 0 } ins || ins.Base != idxUse || ins.Value.Width != laneWidth)
            return false;
        var expectedLane = Fold.Binary(BinOp.Add, Fold.Extract(idxUse, 0, laneWidth), Expr.C(1, laneWidth), laneWidth);
        var expectedTrunc = Fold.Binary(BinOp.Add, Fold.Convert(ConvKind.Truncate, idxUse, laneWidth), Expr.C(1, laneWidth), laneWidth);
        if (ins.Value == expectedLane || ins.Value == expectedTrunc)
        {
            laneNext = ins.Value;
            return true;
        }
        return false;
    }

    private static bool SameCounter(Expr side, Expr nextCounter, Expr nextIdx, int idxLaneWidth)
    {
        if (side == nextIdx || side == nextCounter) return true;
        if (idxLaneWidth > 0)
        {
            var sideLow = Unsigned(side);
            if (sideLow == nextCounter) return true;
            if (sideLow is Extract { Low: 0 } ex && ex.Width == idxLaneWidth && ex.Operand == nextIdx) return true;
            if (sideLow is Ir.Convert { Kind: ConvKind.Truncate } tr && tr.Width == idxLaneWidth && tr.Operand == nextIdx) return true;
        }
        return false;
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
        if (address.Offset == layout.ClassVtable)
        {
            var requested = Fold.Convert(ConvKind.Truncate, slot, 32);
            if (index is Binary { Op: BinOp.Add, Width: 32 } add)
            {
                if (add.Right == requested) index = add.Left;
                else if (add.Left == requested) index = add.Right;
                else return null;
            }
            else if (slot is not Const { Value: 0 })
            {
                return null;
            }
        }
        else if (slot is not Const { Value: < ushort.MaxValue } n || address.Offset != layout.VtableMethodPointer((int)n.Value)) return null;
        return UnwrapLow32(index) is Load { Width: 32 } load ? load.Address : null;
    }

    private static Expr UnwrapLow32(Expr expr) => expr switch
    {
        Extract { Low: 0, Width: 32, Operand: var src } when Unsigned(src) is { Width: 32 } inner => inner,
        Ir.Convert { Kind: ConvKind.Truncate, Width: 32, Operand: var src } when Unsigned(src) is { Width: 32 } inner => inner,
        _ => expr,
    };

    private static bool ClassField(Expr address, Load klass, int offset) =>
        AddressForm.Decompose(address, 64) is { Root: var root, Offset: var at, Terms: [] } && root == klass && at == offset;

    private static Expr Unsigned(Expr value) => value switch
    {
        Ir.Convert { Kind: ConvKind.ZeroExtend } c => Unsigned(c.Operand),
        Extract { Low: 0, Width: var w, Operand: var src } when Unsigned(src) is { Width: var innerW } inner && innerW <= w => inner,
        Ir.Convert { Kind: ConvKind.Truncate, Width: var w, Operand: var src } when Unsigned(src) is { Width: var innerW } inner && innerW <= w => inner,
        _ => value,
    };

    private static Expr? ZeroOn(Block block, Block zeroTarget, Func<Expr, Expr> expand)
    {
        if (block.Statements.LastOrDefault() is not Branch branch || block.NormalSuccessors.ToArray() is not [var yes, var no] || yes == no
            || expand(branch.Condition) is not Compare test) return null;
        var zeroOnYes = yes == zeroTarget;
        var zeroOnNo = no == zeroTarget;
        if (zeroOnYes == zeroOnNo) return null;
        var cond = zeroOnYes ? test.Cond : InvertCond(test.Cond);
        return cond switch
        {
            Cond.Eq => Other(test, 0),
            Cond.Uge when test.Left is Const { Value: 0 } => test.Right,
            Cond.Ule when test.Right is Const { Value: 0 } => test.Left,
            _ => null,
        };
    }

    private static (Expr Counter, Expr Bound)? UnsignedExhaustedOn(Block block, Block exhaustedTarget, Func<Expr, Expr> expand)
    {
        if (block.Statements.LastOrDefault() is not Branch branch || block.NormalSuccessors.ToArray() is not [var yes, var no] || yes == no
            || expand(branch.Condition) is not Compare test) return null;
        var exOnYes = yes == exhaustedTarget;
        var exOnNo = no == exhaustedTarget;
        if (exOnYes == exOnNo) return null;
        var cond = exOnYes ? test.Cond : InvertCond(test.Cond);
        return cond switch
        {
            Cond.Uge => (test.Left, test.Right),
            Cond.Ule => (test.Right, test.Left),
            _ => null,
        };
    }

    private static Cond InvertCond(Cond cond) => cond switch
    {
        Cond.Eq => Cond.Ne,
        Cond.Ne => Cond.Eq,
        Cond.Ult => Cond.Uge,
        Cond.Uge => Cond.Ult,
        Cond.Ule => Cond.Ugt,
        Cond.Ugt => Cond.Ule,
        _ => cond,
    };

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

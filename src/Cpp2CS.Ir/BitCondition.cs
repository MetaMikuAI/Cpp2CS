namespace Cpp2CS.Ir;

/// <summary>条件只观察一个来源的哪些位。分支方向 0 为目标边，1 为顺序边。</summary>
internal sealed record BitCondition<T>(T Source, ulong Bits, bool TestsZero, Expr Condition) where T : Expr
{
    internal int? FullZeroSide => TestsZero && Bits == Expr.Mask(Source.Width) ? Side(0) : null;
    internal int? ClearBitSide(int bit) => (uint)bit < (uint)Source.Width && Bits == (1UL << bit) ? OppositeSides(Bits) : null;

    // 仅供来源已证明只能取 0/1 的标记；两个值穷尽该字段的整个域。
    internal int? BinaryClearSide => OppositeSides(1);

    private int? OppositeSides(ulong set) => Side(0) is { } clear && Side(set) == 1 - clear ? clear : null;
    private int? Side(ulong value) => Fold.Simplify(ExprMap.Map(Condition, e => e == Source ? Expr.C(value, Source.Width) : null))
        is Const result ? result.Value == 0 ? 1 : 0 : null;

    internal static BitCondition<T>? Parse(Expr condition)
    {
        var value = condition;
        while (value is Not not) value = not.Operand;
        if (value is Compare { Cond: Cond.Eq or Cond.Ne, Left: Const } swapped)
            value = swapped with { Left = swapped.Right, Right = swapped.Left };
        ulong bits;
        bool zero;
        if (value is Compare { Left: var left, Right: Const expected } compare && left.Width == expected.Width && left.Width is > 0 and <= 64)
        {
            zero = expected.Value == 0;
            if (compare.Cond is Cond.Eq or Cond.Ne) bits = Expr.Mask(left.Width);
            else if (zero && compare.Cond is Cond.Slt or Cond.Sge) bits = 1UL << (left.Width - 1);
            else return null;
            value = left;
        }
        else if (value.Width == 1) { bits = 1; zero = true; }
        else return null;

        // 这些操作的受测输出位全零，当且仅当映射回去的输入位全零。
        while (bits != 0 && value.Width is > 0 and <= 64)
        {
            switch (value)
            {
                case T source: return new(source, bits, zero, condition);
                case Binary { Op: BinOp.And, Left: var input, Right: Const mask } when input.Width == value.Width && mask.Width == value.Width:
                    bits &= mask.Value;
                    value = input;
                    break;
                case Extract { InBounds: true, Operand.Width: <= 64 } extract:
                    bits <<= extract.Low;
                    value = extract.Operand;
                    break;
                case Convert conversion when conversion.Operand.Width is > 0 and <= 64:
                    var width = conversion.Operand.Width;
                    if (conversion.Kind == ConvKind.SignExtend && width <= value.Width && (bits & ~Expr.Mask(width)) != 0)
                        bits |= 1UL << (width - 1);
                    if (!((conversion.Kind is ConvKind.SignExtend or ConvKind.ZeroExtend) && width <= value.Width
                        || conversion.Kind == ConvKind.Truncate && width >= value.Width
                        || conversion.Kind == ConvKind.Bitcast && width == value.Width)) return null;
                    bits &= Expr.Mask(width);
                    value = conversion.Operand;
                    break;
                case Binary { Op: BinOp.LShr or BinOp.Shl, Left: var source, Right: Const shift } binary
                    when source.Width == value.Width && shift.Value < (ulong)value.Width:
                    bits = binary.Op == BinOp.LShr ? (bits << (int)shift.Value) & Expr.Mask(value.Width) : bits >> (int)shift.Value;
                    value = source;
                    break;
                default: return null;
            }
        }
        return null;
    }
}

using System.Numerics;
using Cpp2CS.Ir;

namespace Cpp2CS.Recovery.Values;

/// <summary>
/// 值的线性式：常量加若干“系数 × 原子”，按值的位宽取模。数学上相等的写法（移位、乘、移位加、先截断再移位、常量分在几处）得到同一个结果。
/// 只用恒等式：扩展里面的加法不拆开，溢出时两边不等。
/// </summary>
internal sealed class LinearForm
{
    private readonly List<Sym> order = [];
    private readonly Dictionary<Sym, ulong> factors = [];
    private readonly SymTable syms;
    private readonly int width;

    private LinearForm(SymTable syms, int width) => (this.syms, this.width) = (syms, width);

    public ulong Constant { get; private set; }

    /// <summary>各项按首次出现的次序；系数按有符号数看，不为零。</summary>
    public IReadOnlyList<(Sym Atom, long Factor)> Terms { get; private set; } = [];

    public static LinearForm Of(SymTable syms, Sym value)
    {
        value = SymTable.Resolve(value);
        var form = new LinearForm(syms, Math.Min(value.Width, 64));
        form.Collect(value, 1, 0);
        form.Constant &= Expr.Mask(form.width);
        form.Terms = [.. form.order.Select(a => (a, form.Signed(form.factors[a]))).Where(t => t.Item2 != 0)];
        return form;
    }

    private long Signed(ulong factor) => new Const(factor & Expr.Mask(width), width).Signed;

    /// <summary>低位恒为零的位数。φ 取各入边的最小值；绕回自己的边按归纳假设不限制，结果是整个环共同的下界。</summary>
    private static int LowZeros(Sym start)
    {
        var active = new HashSet<Sym>();
        return Math.Min(start.Width, Zeros(start));
        int Zeros(Sym? sym) => sym is null ? 0 : SymTable.Resolve(sym) switch
        {
            ConstSym constant => constant.Value == 0 ? constant.Width : BitOperations.TrailingZeroCount(constant.Value),
            ConcatSym { Parts: [ConstSym { Value: 0 } low, ..] } => low.Width,
            OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } sum when sum.Op.Binary is BinOp.Add or BinOp.Sub => Math.Min(Zeros(left), Zeros(right)),
            PhiSym phi => !active.Add(phi) ? int.MaxValue : active.Count > 32 ? 0 : phi.Sources.Select(Zeros).DefaultIfEmpty(0).Min(),
            _ => 0,
        };
    }

    /// <summary>加上 factor × value。value 比模数窄多少位，factor 的低位就至少有多少个零：缺少的高位乘上系数之后都已溢出，怎样扩展都一样。</summary>
    private void Collect(Sym value, ulong factor, int depth)
    {
        value = SymTable.Resolve(value);
        if ((factor & Expr.Mask(width)) == 0) return;
        if (depth < 24)
            switch (value)
            {
                case ConstSym constant:
                    Constant += factor * constant.Value;
                    return;
                case OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } sum when sum.Op.Binary is BinOp.Add or BinOp.Sub && left.Width == value.Width && right.Width == value.Width:
                    Collect(left, factor, depth + 1);
                    Collect(right, sum.Op.Binary == BinOp.Add ? factor : 0 - factor, depth + 1);
                    return;
                case OpSym { Op.Kind: OperatorKind.Unary, Args: [var negated] } negation when negation.Op.Unary == UnOp.Neg && negated.Width == value.Width:
                    Collect(negated, 0 - factor, depth + 1);
                    return;
                case OpSym { Op.Kind: OperatorKind.Binary, Args: [var multiplied, ConstSym times] } product when product.Op.Binary == BinOp.Mul && multiplied.Width == value.Width:
                    Collect(multiplied, factor * times.Value, depth + 1);
                    return;
                // 左移，以及与元素内偏移按位或在一起的左移。
                case ConcatSym { Parts: [ConstSym low, _, ..] }:
                    Constant += factor * low.Value;
                    Collect(syms.Slice(value, low.Width, value.Width - low.Width), factor << low.Width, depth + 1);
                    return;
                // 移位前先截断：被截掉的高位移出去之后没有影响。
                case SliceSym { Low: 0, Base: var whole } when whole.Width <= 64 || value.Width < 64:
                    Collect(whole.Width <= 64 ? whole : syms.Slice(whole, 0, 64), factor, depth + 1);
                    return;
                case PhiSym { Projection: { Low: 0, Whole: var joined } } when joined.Width <= 64 || value.Width < 64:
                    Collect(joined.Width <= 64 ? joined : syms.Slice(joined, 0, 64), factor, depth + 1);
                    return;
                // 低位恒为零的值，符号扩展时 2 的幂可以提出来：强度削减的下标每次加 k << 32，用时算术右移。
                case OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [var shifted] } when Math.Min(LowZeros(shifted), shifted.Width - 1) is > 0 and var zeros:
                    Collect(syms.Convert(ConvKind.SignExtend, syms.Slice(shifted, zeros, shifted.Width - zeros), value.Width), factor << zeros, depth + 1);
                    return;
                // 同一个窄值扩展到不同宽度，在模数以内是同一个数。
                case ConcatSym { Parts: [.., ConstSym { Value: 0 } high] } extended when extended.Width != width && extended.Width > high.Width:
                    Collect(syms.ZeroExtend(syms.Slice(extended, 0, extended.Width - high.Width), width), factor, 24);
                    return;
                case OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [var narrow] } when value.Width != width:
                    Collect(syms.Convert(ConvKind.SignExtend, narrow, width), factor, 24);
                    return;
            }
        if (!factors.TryGetValue(value, out var known)) order.Add(value);
        factors[value] = known + factor;
    }
}

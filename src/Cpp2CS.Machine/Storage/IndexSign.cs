using System.Numerics;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Storage;

/// <summary>
/// 变量下标有没有可能是负数。编译器把 a[i + 1] 里的常量并进基址，下标 -1 指到的地方就在这个基址之下：
/// while (i >= 0 &amp;&amp; a[i] > x) i--; a[i + 1] = x 里的写入，i 是 -1 时落在 a[0]。所以证明了非负才从基址往上算，说不清的按可能为负。
/// 逐个变量求它的值占几位（无符号看待），没有占满就是非负；回路里的变量从零位起求不动点。
/// </summary>
public sealed class IndexSign(IReadOnlyDictionary<Variable, Expr> definitions, IReadOnlyDictionary<Variable, Phi> phis)
{
    private readonly Dictionary<Variable, int> known = [];

    /// <summary>
    /// 下标或它乘以元素大小之后的字节偏移，不会是负数。两个非负数之和、非负数乘以元素大小都不算溢出：溢出之后的偏移早就不在栈上了。
    /// </summary>
    public bool NonNegative(Expr index, int depth = 0) => index switch
    {
        Binary { Op: BinOp.Shl, Right: Const } scaled => NonNegative(scaled.Left, depth),
        Binary { Op: BinOp.Mul, Right: Const { Signed: > 0 } } scaled => NonNegative(scaled.Left, depth),
        Binary { Op: BinOp.Add } sum when depth < 8 => NonNegative(sum.Left, depth + 1) && NonNegative(sum.Right, depth + 1),
        Use use when depth < 8 && definitions.TryGetValue(use.Variable, out var value) && value.Width == use.Width => NonNegative(value, depth + 1),
        _ => Bits(index) < index.Width,
    };

    /// <summary>值作无符号数看待时最多占几位；占满时可能是负数，也可能只是说不清。</summary>
    private int Bits(Expr value)
    {
        var width = value.Width;
        return Math.Clamp(value switch
        {
            Const constant => 64 - BitOperations.LeadingZeroCount(constant.Value & Expr.Mask(width)),
            Use use => Of(use.Variable),
            Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.Truncate } same => Bits(same.Operand),
            Ir.Convert { Kind: ConvKind.SignExtend, Operand: var narrow } => Bits(narrow) is var bits && bits < narrow.Width ? bits : width,
            Extract part => Bits(part.Operand) - part.Low,
            Select select => Math.Max(Bits(select.True), Bits(select.False)),
            Binary { Op: var op } binary => Bits(op, binary.Right, Bits(binary.Left), Bits(binary.Right), width),
            _ => width,
        }, 0, width);
    }

    /// <summary>两个操作数最多各占 left、right 位时，结果最多占几位。有符号的运算要两边都不是负数才说得清。</summary>
    private static int Bits(BinOp op, Expr amount, int left, int right, int width) => op switch
    {
        BinOp.And => Math.Min(left, right),
        BinOp.Or or BinOp.Xor => Math.Max(left, right),
        BinOp.Shl when amount is Const { Value: < 64 } by => left + (int)by.Value,
        BinOp.LShr when amount is Const { Value: < 64 } by => left - (int)by.Value,
        BinOp.AShr when amount is Const { Value: < 64 } by && left < width => left - (int)by.Value,
        BinOp.Add when left < width && right < width => Math.Min(width - 1, Math.Max(left, right) + 1),
        BinOp.Mul => left + right,
        BinOp.UDiv => left,
        BinOp.SDiv when left < width && right < width => left,
        BinOp.URem => Math.Min(left, right),
        BinOp.SRem when left < width => left,
        _ => width,
    };

    private int Of(Variable variable)
    {
        if (known.TryGetValue(variable, out var bits)) return bits;
        // 先收齐它用到的变量，都从零位起往上加，加到不再变为止；每个变量最多加到自己的宽度。
        var open = new List<(Variable Variable, Expr[] Sources)>();
        var pending = new Stack<Variable>([variable]);
        while (pending.TryPop(out var next))
        {
            if (known.ContainsKey(next)) continue;
            Expr[]? sources = definitions.TryGetValue(next, out var value) ? [value]
                : phis.TryGetValue(next, out var phi) && phi.Sources.All(s => s is not null) ? [.. phi.Sources.Select(s => new Use(s, s.Width))] : null;
            // 入口的值、调用的结果。
            known[next] = sources is null ? next.Width : 0;
            if (sources is null) continue;
            open.Add((next, sources));
            foreach (var source in sources) Collect(source);
        }
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var (at, sources) in open)
            {
                var most = Math.Min(at.Width, sources.Max(Bits));
                if (most <= known[at]) continue;
                known[at] = most;
                changed = true;
            }
        }
        return known[variable];

        // 读出的值不看地址是怎样算的。
        void Collect(Expr value)
        {
            if (value is Use use) pending.Push(use.Variable);
            else if (value is not Load) foreach (var part in ExprMap.Children(value)) Collect(part);
        }
    }
}

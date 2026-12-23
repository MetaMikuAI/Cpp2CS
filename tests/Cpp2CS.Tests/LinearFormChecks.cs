using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>线性式：相等的写法得到同一个结果，溢出时不相等的写法不合并。</summary>
internal static class LinearFormChecks
{
    public static void Run(Assertions check)
    {
        var syms = new SymTable();
        var (x, y, n) = (syms.Arg(0, 64), syms.Arg(1, 64), syms.Arg(2, 32));
        Sym C(long value) => syms.Const(unchecked((ulong)value), 64);
        Sym Add(Sym a, Sym b) => syms.Binary(BinOp.Add, a, b, 64);
        Sym Sub(Sym a, Sym b) => syms.Binary(BinOp.Sub, a, b, 64);
        Sym Mul(Sym a, long times) => syms.Binary(BinOp.Mul, a, C(times), 64);
        Sym Shl(Sym a, int bits) => syms.Binary(BinOp.Shl, a, C(bits), 64);
        string Show(Sym value) => LinearForm.Of(syms, value) is var form ? string.Join(" ", form.Terms.Select(t => $"{t.Factor}*{t.Atom}").Order(StringComparer.Ordinal)) + $" {unchecked((long)form.Constant):+0;-0}" : "";
        void Same(string name, params Sym[] forms) => check.True(forms.Select(Show).Distinct().Count() == 1, $"线性式：{name}（{string.Join(" | ", forms.Select(Show).Distinct())}）");

        Same("移位、乘和移位加", Mul(x, 24), Shl(Mul(x, 3), 3), Shl(Add(x, Shl(x, 1)), 3), Add(Shl(x, 4), Shl(x, 3)), Mul(Shl(x, 2), 6));
        Same("常量放在哪一层", Add(Mul(x, 8), C(32)), Mul(Add(x, C(4)), 8), Shl(Add(x, C(4)), 3), Add(Add(Mul(x, 8), C(40)), C(-8)));
        Same("元素内偏移按位或进低位", Add(Shl(x, 4), C(4)), syms.Concat(syms.Const(4, 4), syms.Slice(x, 0, 60)));
        Same("加减的结合次序", Sub(Add(x, y), Mul(x, 3)), Add(Sub(y, x), Sub(C(0), x)), Sub(y, Shl(x, 1)));
        Same("移位前先截断", Shl(x, 3), syms.Concat(syms.Zero(3), syms.Slice(syms.Binary(BinOp.And, x, C((1L << 61) - 1), 64), 0, 61)));
        var (signed, unsigned) = (syms.Convert(ConvKind.SignExtend, n, 64), syms.ZeroExtend(n, 64));
        Same("窄值扩展后再乘", Add(Mul(signed, 8), Mul(signed, 4)), Mul(signed, 12), Add(Shl(signed, 3), Shl(signed, 2)));
        Same("抵消为零的项不留", Add(Sub(x, x), y), y);
        // 强度削减的下标每次加 1 << 32，用时算术右移 31 位，等于下标乘 2。
        var merge = new Block(8);
        MachineFunction.AddEdge(new Block(0), merge);
        MachineFunction.AddEdge(new Block(4), merge);
        Sym Walk(string name, Sym seed) { var walked = syms.Phi(merge, name, 64); syms.SetSource(walked, 0, seed); syms.SetSource(walked, 1, Add(walked, C(1L << 32))); return walked; }
        Sym Shifted(Sym value, int bits) => syms.Convert(ConvKind.SignExtend, syms.Slice(value, bits, 64 - bits), 64);
        var walk = Walk("steps", C(0));
        Same("低位恒为零的值先右移少几位", Shifted(walk, 31), Mul(Shifted(walk, 32), 2));
        string Different(params Sym[] forms) => forms.Select(Show).Distinct().Count() == forms.Length ? "" : string.Join(" | ", forms.Select(Show));
        check.Equal("", Different(Mul(syms.Convert(ConvKind.SignExtend, syms.Binary(BinOp.Add, n, syms.Const(1, 32), 32), 64), 8), Add(Mul(signed, 8), C(8))), "反例：扩展里面的加法溢出时与外面的不等，不拆开");
        check.Equal("", Different(Mul(signed, 8), Mul(unsigned, 8)), "反例：符号扩展与零扩展不是同一个数");
        check.Equal("", Different(Shifted(Walk("others", C(1L << 31)), 31), Mul(Shifted(Walk("others", C(1L << 31)), 32), 2)), "反例：初值的低位不为零时右移不能换成乘法");
        check.Equal("", Different(syms.ZeroExtend(syms.Slice(x, 0, 32), 64), x), "反例：没有移出去的截断不能去掉");
        check.True(LinearForm.Of(syms, Add(x, y)).Terms.SequenceEqual(LinearForm.Of(syms, Add(y, x)).Terms), "x + y 与 y + x 的各项次序相同");
        check.True(LinearForm.Of(syms, syms.Concat(syms.Const(5, 64), x)) is { Constant: 5, Terms: [] }, "移出 64 位的部分不算在内");
        var random = new Random(20240607);
        var wrong = Enumerable.Range(0, 4000).Select(_ => Mismatch(syms, random)).FirstOrDefault(m => m is not null);
        check.True(wrong is null, $"线性式：随机的式子代入随机的值，与原式相等（{wrong}）");
        check.True(LinearForm.Of(syms, syms.Binary(BinOp.Add, n, syms.Const(uint.MaxValue, 32), 32)) is { Constant: uint.MaxValue, Terms: [(var narrow, 1)] } && narrow == n, "32 位的和按 32 位取模");
    }

    /// <summary>随机造一个式子，代入随机的值：线性式的值应与原式相等，不等时说明是哪个。</summary>
    private static string? Mismatch(SymTable syms, Random random)
    {
        var inputs = Enumerable.Range(0, 4).Select(_ => random.Next(3) switch { 0 => (ulong)random.NextInt64(), 1 => ulong.MaxValue - (ulong)random.Next(64), _ => (ulong)random.Next(64) }).ToArray();
        ulong Any() => random.Next(3) == 0 ? unchecked((ulong)random.NextInt64()) : (ulong)random.Next(20);
        Sym Make(int width, int depth) => depth == 0 || random.Next(6) == 0 ? random.Next(4) == 0 ? syms.Const(Any(), width) : syms.Slice(syms.Arg(random.Next(4), 64), random.Next(2) * (64 - width), width) : random.Next(9) switch
        {
            0 or 1 => syms.Binary(BinOp.Add, Make(width, depth - 1), Make(width, depth - 1), width),
            2 => syms.Binary(BinOp.Sub, Make(width, depth - 1), Make(width, depth - 1), width),
            3 => syms.Binary(BinOp.Mul, Make(width, depth - 1), syms.Const(Any(), width), width),
            4 => syms.Binary(BinOp.Shl, Make(width, depth - 1), syms.Const((ulong)random.Next(width), width), width),
            5 => syms.Unary(UnOp.Neg, Make(width, depth - 1), width),
            6 when width > 8 => syms.Convert(ConvKind.SignExtend, Make(width / 2, depth - 1), width),
            7 when width > 8 => syms.ZeroExtend(Make(width / 2, depth - 1), width),
            8 when width > 8 && random.Next(1, 8) is var low => syms.Concat(syms.Const(Any(), low), syms.Slice(Make(width, depth - 1), 0, width - low)),
            _ => Make(width, depth - 1),
        };
        UInt128 Value(Sym sym)
        {
            sym = SymTable.Resolve(sym);
            var mask = (UInt128.One << sym.Width) - 1;
            UInt128 Signed(Sym part) => Value(part) is var bits && (bits >> (part.Width - 1) & 1) != 0 ? bits | ~((UInt128.One << part.Width) - 1) : bits;
            switch (sym)
            {
                case ConstSym constant: return constant.Value;
                case ArgSym argument: return inputs[argument.Index] & mask;
                case SliceSym slice: return Value(slice.Base) >> slice.Low & mask;
                case ConcatSym concat:
                    var (sum, at) = (UInt128.Zero, 0);
                    foreach (var part in concat.Parts) { sum |= Value(part) << at; at += part.Width; }
                    return sum;
                case OpSym { Op.Kind: OperatorKind.Convert } extend: return Signed(extend.Args[0]) & mask;
                case OpSym { Op.Kind: OperatorKind.Unary } negate: return unchecked(negate.Op.Unary == UnOp.Not ? ~Value(negate.Args[0]) : 0 - Value(negate.Args[0])) & mask;
                case OpSym op:
                    var (l, r) = (Value(op.Args[0]), Value(op.Args[1]));
                    return unchecked(op.Op.Binary switch { BinOp.Add => l + r, BinOp.Sub => l - r, BinOp.Mul => l * r, BinOp.And => l & r, BinOp.Or => l | r, BinOp.Xor => l ^ r, _ => throw new InvalidOperationException(op.ToString()) }) & mask;
                default: throw new InvalidOperationException(sym.ToString());
            }
        }
        var width = random.Next(3) == 0 ? 32 : 64;
        var made = Make(width, 5);
        var form = LinearForm.Of(syms, made);
        var total = form.Terms.Aggregate(form.Constant, (sum, t) => unchecked(sum + (ulong)t.Factor * (ulong)Value(t.Atom)));
        return (total & Expr.Mask(width)) == Value(made) ? null : $"{made}，常量 {form.Constant:x}，{string.Join(" ", form.Terms)}";
    }
}

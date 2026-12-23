using Cpp2CS.Ir;

namespace Cpp2CS.Tests;

/// <summary>加减法标志位按条件码展开：8 位的操作数全部走一遍，更宽的走边界值，展开前后真假相同，不留没有归一的标志位。</summary>
internal static class FlagConditionChecks
{
    private static readonly FlagKind[] Kinds = [FlagKind.Add, FlagKind.Sub, FlagKind.AddInvertedCarry];
    private static readonly FlagCondition[] Codes = [.. Enum.GetValues<FlagCondition>().Where(c => c is not (FlagCondition.Parity or FlagCondition.NoParity))];

    public static void Run(Assertions check)
    {
        var wrong = new List<string>();
        var left = new List<string>();
        void Compare(FlagKind kind, FlagCondition code, int width, ulong[] first, ulong[] second)
        {
            var (x, y) = (Register(0, width), Register(1, width));
            var plain = Fold.TestFlags(new Flags(kind, x, y, width), code);
            if (Residual(plain)) left.Add($"{kind} {code} {width}");
            foreach (var b in second)
            {
                // 常量在右边时走另一条写法。
                var constant = Fold.TestFlags(new Flags(kind, x, Expr.C(b, width), width), code);
                if (Residual(constant)) left.Add($"{kind} {code} {width} 0x{b:x}");
                foreach (var a in first)
                {
                    var expected = Holds(new TestFlags(new Flags(kind, x, y, width), code), a, b);
                    if (Holds(plain, a, b) != expected) wrong.Add($"{kind} {code} {width}：0x{a:x}，0x{b:x} → {plain}");
                    if (Holds(constant, a, b) != expected) wrong.Add($"{kind} {code} {width}：0x{a:x}，常量 0x{b:x} → {constant}");
                }
            }
        }

        var bytes = Enumerable.Range(0, 256).Select(v => (ulong)v).ToArray();
        foreach (var kind in Kinds)
            foreach (var code in Codes)
            {
                Compare(kind, code, 8, bytes, bytes);
                foreach (var width in new[] { 16, 32, 64 })
                {
                    var (mask, top) = (Expr.Mask(width), 1UL << (width - 1));
                    ulong[] edges = [0, 1, 2, 0x7f, 0x80, 0xff, 0x1234, top - 2, top - 1, top, top + 1, top + 2, mask - 1, mask];
                    Compare(kind, code, width, edges, edges);
                }
            }
        check.Equal("", string.Join("；", wrong.Take(5)), "标志位展开：与按位算出的标志位真假相同");
        check.Equal("", string.Join("；", left.Take(5)), "标志位展开：加减法的条件都写得成算术");

        // 操作数会出现不止一次：里面有内存读取时不能展开。
        var load = new Load(Register(0, 64), 32);
        check.True(Residual(Fold.TestFlags(new Flags(FlagKind.Add, load, Register(1, 32), 32), FlagCondition.Vs)), "标志位展开：操作数读内存时不把一次读取写成几次");
        var computed = new Intrinsic("clz", [Register(0, 32)], 32);
        check.True(Residual(Fold.TestFlags(new Flags(FlagKind.Add, computed, Register(1, 32), 32), FlagCondition.Vs)), "标志位展开：操作数是内建运算时也不重复");
        check.True(!Residual(Fold.TestFlags(new Flags(FlagKind.Sub, load, Expr.C(1, 32), 32), FlagCondition.Lt)), "标志位展开：操作数只出现一次的比较照样展开");
    }

    private static Use Register(int number, int width) => new(new(Storage.Gpr(number), 0), width);
    private static bool Residual(Expr expression) => ExprMap.Walk(expression).Any(e => e is TestFlags or Flags);

    private static bool Holds(Expr condition, ulong a, ulong b)
    {
        var evaluator = new Evaluator { Registers = { [Storage.Gpr(0)] = a, [Storage.Gpr(1)] = b } };
        var value = evaluator.Eval(ExprMap.Map(condition, e => e is Use use ? new Read(use.Variable.Storage, use.Width) : null));
        return evaluator.Failure is null ? value != 0 : throw new InvalidOperationException(evaluator.Failure);
    }
}

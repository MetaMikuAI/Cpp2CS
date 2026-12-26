using Cpp2CS.Ir;
using Cpp2CS.Image;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Tests;

/// <summary>规范写法只换写法、不改值：随机式子改写前后在同一组寄存器值上求值相同，改写之后没有还能改写的地方。</summary>
internal static class CanonicalFormChecks
{
    private static readonly ulong[] Edges = [0, 1, 2, 3, 7, 8, 24, 31, 32, 63, 64, 0x7f, 0x80, 0xff, 0x100, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000, long.MaxValue, 0x8000000000000000, ulong.MaxValue, ulong.MaxValue - 4];

    public static void Run(Assertions check)
    {
        var random = new Random(20260719);
        var (wrong, unsettled, rewritten) = (new List<string>(), new List<string>(), 0);
        for (var n = 0; n < 60000 && wrong.Count < 5 && unsettled.Count < 5; n++)
        {
            var before = Value(random, new[] { 8, 16, 32, 32, 32, 64, 64 }[random.Next(7)], random.Next(1, 5));
            var after = CanonicalForm.Of(before);
            if (after != before) rewritten++;
            if (CanonicalForm.Of(after) != after) unsettled.Add($"{before} → {after} → {CanonicalForm.Of(after)}");
            for (var round = 0; round < 6; round++)
            {
                var registers = Enumerable.Range(0, 3).Select(_ => random.Next(2) == 0 ? Edges[random.Next(Edges.Length)] : (ulong)random.NextInt64(long.MinValue, long.MaxValue)).ToArray();
                if (Evaluated(before, registers) is not { } expected) break;
                if (Evaluated(after, registers) is { } actual && actual == expected) continue;
                wrong.Add($"{before} → {after}（{string.Join("，", registers.Select(r => $"0x{r:x}"))}）");
                break;
            }
        }
        check.Equal("", string.Join("；", wrong), "规范写法：改写前后的值相同");
        check.Equal("", string.Join("；", unsettled), "规范写法：一次改到底");
        check.True(rewritten > 20000, $"规范写法：随机式子确实有改写（{rewritten} 个）");
        Corners(check);
    }

    /// <summary>随机式子碰不到的边角。</summary>
    private static void Corners(Assertions check)
    {
        static Use Register(int number, int width = 64) => new(new(Storage.Gpr(number), 0), width);
        var (x, y) = (Register(0), Register(1));
        var vector = new Use(new(Storage.Vec(0), 0), 128);
        check.True(Fold.Simplify(new Binary(BinOp.And, vector, new Ir.Convert(ConvKind.ZeroExtend, Expr.C(ulong.MaxValue, 64), 128), 128)) != vector, "128 位的值与 64 个一：高 64 位要清零，掩码不能去掉");
        foreach (var amount in new[] { ulong.MaxValue, ulong.MaxValue - 31, 64UL })
        {
            var shifted = new Ir.Convert(ConvKind.Truncate, new Binary(BinOp.LShr, x, Expr.C(amount, 64), 64), 8);
            check.Equal(Evaluated(shifted, [0x8000000000000001, 0]), Evaluated(CanonicalForm.Of(shifted), [0x8000000000000001, 0]), $"移位量超出宽度（0x{amount:x}）时只看低 6 位，不当作取位段的起点");
        }
        var flag = new Ir.Convert(ConvKind.ZeroExtend, new Compare(Cond.Ne, x, Expr.C(0, 64)), 32);
        check.True(Fold.Simplify(new Compare(Cond.Eq, new Binary(BinOp.Add, flag, Expr.C(3, 32), 32), Expr.C(5, 32))) is Const { Value: 0 }
            && Fold.Simplify(new Compare(Cond.Ne, flag, Expr.C(2, 32))) is Const { Value: 1 }, "0 或 1 不会等于 2");

        // 只有内存屏障的一侧不是空的。
        MachineFunction Around(string text)
        {
            var (head, side, rest) = (new Block(0) { End = 0x10 }, new Block(0x10) { End = 0x20 }, new Block(0x20) { End = 0x30 });
            head.Statements.Add(new Branch(0x8, new Compare(Cond.Eq, x, Expr.C(0, 64)), rest.Start, side.Start));
            side.Statements.AddRange([new Nop(0x10, text), new Jump(0x18, rest.Start)]);
            rest.Statements.Add(new Return(0x20));
            MachineFunction.AddEdge(head, rest);
            MachineFunction.AddEdge(head, side);
            MachineFunction.AddEdge(side, rest);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default), Blocks = [head, side, rest] };
            function.Renumber();
            return function;
        }
        check.True(ControlFlow.Simplify(Around("nop")) && !ControlFlow.Simplify(Around("barrier")), "一侧只有内存屏障的分支不能当作没有作用");

        // 除以 60 要加回被除数；被除数自己是和时，加回的各项散在加法链里。
        bool Divides(Expr added)
        {
            var dividend = new Binary(BinOp.Add, y, Expr.C(5, 64), 64);
            var high = new Binary(BinOp.Add, new Binary(BinOp.Add, new Binary(BinOp.MulHighS, dividend, Expr.C(0x8888888888888889, 64), 64), added, 64), Expr.C(5, 64), 64);
            var quotient = new Binary(BinOp.Add, new Binary(BinOp.AShr, high, Expr.C(5, 64), 64), new Binary(BinOp.LShr, high, Expr.C(63, 64), 64), 64);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x10, CodeRegion.Managed, default), Blocks = [new Block(0) { End = 0x10, Statements = [new Return(0) { Pieces = [new(0, quotient)] }] }] };
            function.Renumber();
            Cpp2CS.Idioms.ConstantDivisionNormalizer.Run(function);
            return function.Blocks[0].Statements[0] is Return { Pieces: [{ Value: Binary { Op: BinOp.SDiv, Left: var left, Right: Const { Value: 60 } } }] } && left == dividend;
        }
        // 按下标查只读表：检查的是下标零扩展之后的值，取表时按有符号扩展，用的是同一组位。
        bool Looked(Expr tested, bool code = false, bool called = false)
        {
            var (head, inside, rest) = (new Block(0) { End = 0x10 }, new Block(0x10) { End = 0x20 }, new Block(0x20) { End = 0x30 });
            var found = new Variable(Storage.Gpr(2), 1);
            head.Statements.Add(new Branch(0x8, new Compare(Cond.Ugt, new Ir.Convert(ConvKind.ZeroExtend, tested, 32), Expr.C(3, 32)), rest.Start, inside.Start));
            inside.Statements.AddRange([new Define(0x10, found, new Ir.Convert(ConvKind.ZeroExtend, new Load(new Binary(BinOp.Add, new Ir.Convert(ConvKind.SignExtend, Register(0, 16), 64), Expr.C(StaticMathChecks.Strings, 64), 64), 8), 64)), new Jump(0x18, rest.Start)]);
            if (called) inside.Statements[^1] = new Call(0x18, CallKind.TailIndirect, new Use(found, 64));
            rest.Statements.Add(new Return(0x20));
            MachineFunction.AddEdge(head, rest);
            MachineFunction.AddEdge(head, inside);
            if (!called) MachineFunction.AddEdge(inside, rest);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default), Blocks = [head, inside, rest] };
            function.Renumber();
            return Cpp2CS.Idioms.ReadOnlyDataNormalizer.Run(function, StaticMathChecks.TextImage(code)) && function.Blocks.SelectMany(b => b.Statements).OfType<Define>().Single(d => d.Target == found).Value is { } value && ExprMap.Walk(value).OfType<Select>().Count() == 3;
        }
        check.True(Looked(Register(0, 16)) && !Looked(Register(1, 16)), "零扩展后检查过上界的窄下标可以查只读表，检查的是别的值时不行");
        check.True(Looked(Register(0, 16), code: true, called: true) && !Looked(Register(0, 16), code: true), "代码段里的表只有用来求尾调用的目标时才读，当数据用的不读");
        check.True(Divides(y) && !Divides(x), "常量除法加回的被除数是和时照样认得，加回的不是被除数时不认");
    }

    private static UInt128? Evaluated(Expr expression, ulong[] registers)
    {
        var evaluator = new Evaluator();
        for (var i = 0; i < registers.Length; i++) evaluator.Registers[Storage.Gpr(i)] = registers[i];
        var value = evaluator.Eval(ExprMap.Map(expression, e => e is Use use ? new Read(use.Variable.Storage, use.Width) : null));
        return evaluator.Failure is null ? value & ((UInt128.One << expression.Width) - 1) : null;
    }

    private static Expr Constant(Random random, int width) => Expr.C(random.Next(3) switch
    {
        0 => (ulong)random.Next(0, 5), 1 => Edges[random.Next(Edges.Length)], _ => (ulong)width - (ulong)random.Next(0, 9),
    }, width);

    private static Expr Value(Random random, int width, int depth)
    {
        if (depth == 0) return random.Next(4) == 0 ? Constant(random, width) : new Use(new(Storage.Gpr(random.Next(3)), 0), width);
        Expr Next(int w) => Value(random, w, depth - 1);
        int Narrower() => new[] { 8, 16, 32 }.Where(w => w < width).DefaultIfEmpty(0).ElementAt(random.Next(Math.Max(1, new[] { 8, 16, 32 }.Count(w => w < width))));
        switch (random.Next(12))
        {
            case 0 or 1 or 2:
                BinOp[] plain = [BinOp.Add, BinOp.Sub, BinOp.Mul, BinOp.And, BinOp.Or, BinOp.Xor];
                return new Binary(plain[random.Next(plain.Length)], Next(width), random.Next(2) == 0 ? Constant(random, width) : Next(width), width);
            case 3 or 4:
                BinOp[] shifts = [BinOp.Shl, BinOp.LShr, BinOp.AShr, BinOp.Ror, BinOp.Rol];
                return new Binary(shifts[random.Next(shifts.Length)], Next(width), random.Next(3) > 0 ? Expr.C((ulong)random.Next(width), width) : Next(width), width);
            case 5: return new Unary(random.Next(2) == 0 ? UnOp.Neg : UnOp.Not, Next(width), width);
            case 6 when Narrower() is > 0 and var narrow: return new Ir.Convert(random.Next(2) == 0 ? ConvKind.ZeroExtend : ConvKind.SignExtend, Next(narrow), width);
            case 7 when width < 64: return new Ir.Convert(ConvKind.Truncate, Next(width == 32 ? 64 : width * 2), width);
            case 8 when width >= 32:
                var bits = random.Next(1, width - 1);
                return new Ir.Convert(random.Next(2) == 0 ? ConvKind.ZeroExtend : ConvKind.SignExtend, new Extract(Next(width), random.Next(1, width - bits), bits), width);
            case 9 when Narrower() is > 0 and var part: return new Insert(random.Next(2) == 0 ? Expr.C(0, width) : Next(width), Next(part), random.Next(2) == 0 ? 0 : width - part);
            case 10: return new Select(Condition(random, depth - 1), Next(width), Next(width), width);
            default: return new Ir.Convert(ConvKind.ZeroExtend, Condition(random, depth - 1), width);
        }
    }

    private static Expr Condition(Random random, int depth)
    {
        if (depth > 0 && random.Next(5) == 0) return random.Next(2) == 0 ? new Not(Condition(random, depth - 1)) : new Logical(random.Next(2) == 0, Condition(random, depth - 1), Condition(random, depth - 1));
        var width = new[] { 8, 16, 32, 64 }[random.Next(4)];
        var (left, right) = (Value(random, width, depth), random.Next(3) > 0 ? Constant(random, width) : Value(random, width, depth));
        return random.Next(4) == 0 ? new Compare((Cond)random.Next((int)Cond.Uge + 1), right, left) : new Compare((Cond)random.Next((int)Cond.Uge + 1), left, right);
    }
}

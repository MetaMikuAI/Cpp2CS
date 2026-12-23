using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>
/// 数组长度与各维长度在对象里占 64 位，值不超过 int。`a.LongLength != n` 按 64 位读出、按 64 位比较：写出的运算要和机器一样宽，不能跟着长度的类型截成 32 位。
/// </summary>
internal static class ArrayLengthChecks
{
    private const int Length = 3;

    internal static void Run(Assertions check)
    {
        Widths(check);
        Merges(check);
    }

    private static Expr Argument(int index, int width = 64) => new Use(new Variable(Storage.Gpr(index), 0), width);
    private static Expr Moved(Expr a, long by) => new Binary(BinOp.Add, a, Expr.C((ulong)by, 64), 64);

    private static FoldedCallChecks.Fixture Fixture(out MethodDef caller)
    {
        var f = new FoldedCallChecks.Fixture();
        caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000601,
            f.Param("result", new ByRefRef(f.Int64)), f.Param("items", new ArrayRef(f.Int32, 1) { IsVector = true }), f.Param("n", f.Int64), f.Param("grid", new ArrayRef(f.Int64, 2)), f.Param("i", f.Int32));
        return f;
    }

    private static void Widths(Assertions check)
    {
        var f = Fixture(out var caller);
        var loaded = new Variable(Storage.Gpr(9), 1);
        Expr whole = new Use(loaded, 64), given = Argument(2);
        static Expr Of(BinOp op, Expr a, Expr b) => new Binary(op, a, b, a.Width);
        static Expr Bit(Cond cond, Expr a, Expr b) => new Ir.Convert(ConvKind.ZeroExtend, new Compare(cond, a, b), 64);
        (string Name, Expr Address)[] lengths = [("长度", Moved(Argument(1), 0x18)), ("第 0 维", new Load(Moved(Argument(3), 0x10), 64)), ("第 1 维", Moved(new Load(Moved(Argument(3), 0x10), 64), 0x10))];
        (string Name, Expr Value, Func<ulong, ulong, ulong> Machine)[] uses =
        [
            ("!= n", Bit(Cond.Ne, whole, given), (l, n) => l != n ? 1u : 0),
            ("n == 它", Bit(Cond.Eq, given, whole), (l, n) => l == n ? 1u : 0),
            ("< n", Bit(Cond.Slt, whole, given), (l, n) => (long)l < (long)n ? 1u : 0),
            ("无符号 >= n", Bit(Cond.Uge, whole, given), (l, n) => l >= n ? 1u : 0),
            ("> 0x100000000", Bit(Cond.Sgt, whole, Expr.C(0x1_0000_0000, 64)), (_, _) => 0),
            ("== 3", Bit(Cond.Eq, whole, Expr.C(Length, 64)), (_, _) => 1),
            ("高半不为零", Bit(Cond.Ne, Of(BinOp.LShr, whole, Expr.C(32, 64)), Expr.C(0, 64)), (_, _) => 0),
            ("右移 1 位", Of(BinOp.LShr, whole, Expr.C(1, 64)), (l, _) => l >> 1),
            ("加 0x100000000", Of(BinOp.Add, whole, Expr.C(0x1_0000_0000, 64)), (l, _) => l + 0x1_0000_0000),
            ("乘 n", Of(BinOp.Mul, whole, given), (l, n) => l * n),
            ("n 减它", Of(BinOp.Sub, given, whole), (l, n) => n - l),
            ("取负", Of(BinOp.Sub, Expr.C(0, 64), whole), (l, _) => 0 - l),
            ("按条件与 n 取一个", new Select(new Compare(Cond.Eq, given, Expr.C(0, 64)), whole, given, 64), (l, n) => n == 0 ? l : n),
            ("低 32 位零扩展", new Ir.Convert(ConvKind.ZeroExtend, new Use(loaded, 32), 64), (l, _) => l),
            ("低 8 位", Of(BinOp.And, whole, Expr.C(0xff, 64)), (l, _) => l),
            ("本身", whole, (l, _) => l),
        ];
        var report = new List<string>();
        foreach (var (name, address) in lengths)
            foreach (var (use, value, machine) in uses)
            {
                var (lowered, holes) = LocationChecks.Lowered(f, caller, new Define(0x10, loaded, new Load(address, 64)), new Store(0x14, Argument(0), value));
                if (holes > 0) report.Add($"洞 {name} {use}");
                else
                    foreach (var n in new ulong[] { 0, 1, Length, 0x1_0000_0000, 0x1_0000_0003, 0xffff_ffff, ulong.MaxValue })
                        if (Execute(lowered, n) is var written && written != machine(Length, n)) report.Add($"错 {name} {use}，n = {n:x}：{written:x}，应为 {machine(Length, n):x}");
            }
        check.Equal("", string.Join("\n", report), "长度按 64 位读出之后的运算与机器一样宽，也不留洞");

        // 与放得进 int 的常量比较、只取低 32 位时，和按 32 位读出的写法一样，没有多余的转换。
        int Conversions(Expr value, int width = 64) => LocationChecks.Lowered(f, caller, new Define(0x10, loaded, new Load(lengths[0].Address, width)), new Store(0x14, Argument(0), value)).Statements
            .OfType<ManagedStore>().Sum(s => ManagedValues.Walk(s.Value).Count(v => v is ConversionValue or BinaryValue));
        check.True(Conversions(Bit(Cond.Ne, whole, Expr.C(0, 64))) == Conversions(Bit(Cond.Ne, new Use(loaded, 32), Expr.C(0, 32)), 32), "a.Length != 0 按 64 位比较时照旧写成 int 的比较");
        check.True(Conversions(Bit(Cond.Slt, new Use(loaded, 32), Argument(4, 32))) == Conversions(Bit(Cond.Slt, new Use(loaded, 32), Argument(4, 32)), 32), "按 64 位读出、只用低 32 位：就是那个 int");
    }

    /// <summary>各条路径上重读的长度合流，局部仍是 int；和 64 位的值合流时局部是 long。</summary>
    private static void Merges(Assertions check)
    {
        var f = Fixture(out var caller);
        Variable V(int version) => new(Storage.Gpr(9), version);
        Expr length = new Load(Moved(Argument(1), 0x18), 64);
        (TypeRef Local, Cond Cond, ManagedValue Left)? Merged(Expr left, Expr right)
        {
            var (top, a, b, bottom) = (new Block(0) { End = 0x10 }, new Block(0x10) { End = 0x20 }, new Block(0x20) { End = 0x30 }, new Block(0x30) { End = 0x40 });
            top.Statements.Add(new Branch(4, new Compare(Cond.Eq, Argument(4, 32), Expr.C(0, 32)), 0x10, 0x20));
            a.Statements.AddRange([new Define(0x10, V(1), left), new Jump(0x14, 0x30)]);
            b.Statements.AddRange([new Define(0x20, V(2), right), new Jump(0x24, 0x30)]);
            bottom.Statements.AddRange([new Phi(0x30, V(3), [V(1), V(2)]), new Store(0x34, Argument(0), new Ir.Convert(ConvKind.ZeroExtend, new Compare(Cond.Ult, new Use(V(3), 64), Argument(2)), 64)), new Return(0x38)]);
            MachineFunction.AddEdge(top, a);
            MachineFunction.AddEdge(top, b);
            MachineFunction.AddEdge(a, bottom);
            MachineFunction.AddEdge(b, bottom);
            var (blocks, holes) = LocationChecks.Lowered(f, caller, [top, a, b, bottom]);
            return holes == 0 && blocks.SelectMany(b => b.Statements).OfType<ManagedStore>().SelectMany(s => ManagedValues.Walk(s.Value)).OfType<ComparisonValue>().SingleOrDefault() is { } comparison
                && ManagedValues.Walk(comparison.Left).OfType<LocalValue>().SingleOrDefault() is { } local ? (local.Type, comparison.Condition, comparison.Left) : null;
        }
        check.True(Merged(length, length) is ({ } both, Cond.Ult, ConversionValue { Kind: ConvKind.SignExtend, Width: 64 }) && both.Equals(f.Int32), "两边都是长度：局部是 int，与 long 比较时扩展");
        check.True(Merged(length, Expr.C(0, 64)) is ({ } zero, _, ConversionValue) && zero.Equals(f.Int32), "长度与 0 合流：局部是 int");
        check.True(Merged(length, Expr.C(0x1_0000_0000, 64)) is ({ } large, _, LocalValue) && large.Equals(f.Int64), "反例：与放不进 int 的常量合流，局部是 long");
        check.True(Merged(length, Argument(2)) is ({ } mixed, _, LocalValue) && mixed.Equals(f.Int64), "反例：与 long 合流，局部是 long");
    }

    /// <summary>执行写出的语句，返回写入 result 的值；各长度都是 <see cref="Length"/>。</summary>
    private static ulong Execute(ManagedStatement[] lowered, ulong n)
    {
        var locals = new Dictionary<LocalValue, ulong>();
        ulong? result = null;
        static ulong Extended(ulong bits, int width) => (ulong)((long)(bits << 64 - width) >> 64 - width);
        ulong Read(ManagedValue value) => Expr.Mask(value.Width) & value switch
        {
            ConstantValue constant => constant.Bits,
            ArgumentValue { Index: 2 } => n,
            LocalValue local => locals[local],
            ArrayLengthValue { Array: ArgumentValue { Index: 1 }, Width: 32 } or ArrayBoundValue { Array: ArgumentValue { Index: 3 }, Lower: false } => Length,
            ConversionValue { Kind: ConvKind.SignExtend, Operand: var narrow } => Extended(Read(narrow), narrow.Width),
            ConversionValue { Kind: ConvKind.ZeroExtend or ConvKind.Truncate or ConvKind.Bitcast, Operand: var same } => Read(same),
            ChoiceValue choice => Read(Read(choice.Condition) != 0 ? choice.True : choice.False),
            UnaryValue { Op: UnOp.Neg, Operand: var operand } => 0 - Read(operand),
            NegatedValue negated => Read(negated.Operand) ^ 1,
            // 移位量按位宽取模，与写出的 IL 一致。
            BinaryValue { Op: var op, Left: var left, Right: var right } => op switch
            {
                BinOp.Add => Read(left) + Read(right),
                BinOp.Sub => Read(left) - Read(right),
                BinOp.Mul => Read(left) * Read(right),
                BinOp.And => Read(left) & Read(right),
                BinOp.LShr => Read(left) >> ((int)Read(right) & value.Width - 1),
                _ => throw new NotSupportedException(value.ToString()),
            },
            ComparisonValue { Left: var left, Right: var right, Condition: var cond } when left.Width == right.Width => (cond switch
            {
                Cond.Eq => Read(left) == Read(right),
                Cond.Ne => Read(left) != Read(right),
                Cond.Uge => Read(left) >= Read(right),
                Cond.Ule => Read(left) <= Read(right),
                Cond.Slt => (long)Extended(Read(left), left.Width) < (long)Extended(Read(right), right.Width),
                Cond.Sgt => (long)Extended(Read(left), left.Width) > (long)Extended(Read(right), right.Width),
                _ => throw new NotSupportedException(value.ToString()),
            }) ? 1u : 0,
            _ => throw new NotSupportedException(value.ToString()),
        };
        foreach (var statement in lowered)
            switch (statement)
            {
                case ManagedAssignment assignment: locals[assignment.Target] = Read(assignment.Value); break;
                case ManagedStore { Target: IndirectValue { Address: ArgumentValue { Index: 0 } }, Value: var value }: result = Read(value); break;
                case ManagedReturn: break;
                default: throw new NotSupportedException(statement.ToString());
            }
        return result!.Value;
    }
}

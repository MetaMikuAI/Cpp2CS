using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>浮点值的符号位：用掩码清掉最高位是绝对值，翻转最高位是相反数；只在按浮点使用的地方这样写。</summary>
internal static class FloatSignBitChecks
{
    public static void Run(Assertions check)
    {
        Operands(check);
        Values(check);
        MissingLibrary(check);
    }

    private static void Operands(Assertions check)
    {
        var syms = new SymTable();
        var merge = new Block(8);
        MachineFunction.AddEdge(new Block(0), merge);
        MachineFunction.AddEdge(new Block(4), merge);
        var limit = syms.Const(0x3f800000, 32);
        // 128 位寄存器里每道一份的掩码，常量按 64 位两段给出。
        Sym Lanes(ulong half) => syms.Concat(syms.Const(half, 64), syms.Const(half, 64));
        var clear = Lanes(0x7fffffff_7fffffff);
        var flip = Lanes(0x80000000_80000000);
        Sym Wide(Sym low) => syms.ZeroExtend(low, 128);
        Sym Masked(BinOp op, Sym value, Sym mask, int low = 0, int width = 32) => syms.Slice(syms.Binary(op, value, mask, 128), low, width);
        static bool Is(Sym sym, UnOp op, Sym operand) => sym is OpSym { Op: { Kind: OperatorKind.Unary } unary, Args: [var x] } && unary.Unary == op && ReferenceEquals(x, SymTable.Resolve(operand));
        static Sym Left(Sym sym) => ((OpSym)sym).Args[0];

        var x = syms.Arg(0, 32);
        var pair = syms.Arg(1, 64);
        var d = syms.Arg(2, 64);
        var phi = syms.Phi(merge, "lanes", 128);
        syms.SetSource(phi, 0, Wide(x));
        syms.SetSource(phi, 1, Wide(syms.Zero(32)));
        var absolute = Masked(BinOp.And, Wide(x), clear);
        check.True(Is(Left(syms.Compare(Cond.FUle, absolute, limit)), UnOp.FAbs, x), "浮点比较的操作数清掉最高位是绝对值");
        check.True(Is(((OpSym)syms.Compare(Cond.FGe, limit, absolute)).Args[1], UnOp.FAbs, x), "浮点比较的右操作数同样处理");
        check.True(Is(Left(syms.Compare(Cond.FEq, Masked(BinOp.And, phi, clear), limit)), UnOp.FAbs, syms.Slice(phi, 0, 32)), "合流的浮点值清掉最高位是合流值的绝对值");
        check.True(Is(Left(syms.Compare(Cond.FUne, Masked(BinOp.And, syms.ZeroExtend(syms.Slice(pair, 32, 32), 128), clear), limit)), UnOp.FAbs, syms.Slice(pair, 32, 32)),
            "打包成一个寄存器的两个分量，高位分量的绝对值");
        check.True(Is(Left(syms.Compare(Cond.FLt, syms.Binary(BinOp.And, d, syms.Const(long.MaxValue, 64), 64), syms.Zero(64))), UnOp.FAbs, d), "double 清掉最高位是绝对值");
        var negated = Masked(BinOp.Xor, Wide(x), flip);
        check.True(Is(Left(syms.Compare(Cond.FGt, negated, limit)), UnOp.FNeg, x), "翻转最高位是相反数");
        check.True(Is(Left(syms.Compare(Cond.FGt, syms.Binary(BinOp.Xor, d, syms.Const(1UL << 63, 64), 64), syms.Zero(64))), UnOp.FNeg, d), "double 翻转最高位是相反数");
        check.True(Is(Left(syms.Compare(Cond.FGt, Masked(BinOp.And, syms.Binary(BinOp.Xor, Wide(x), flip, 128), clear), limit)), UnOp.FAbs, x), "相反数的绝对值就是绝对值");
        var below = Left(syms.Compare(Cond.FLt, Masked(BinOp.Or, Wide(x), flip), limit));
        check.True(below is OpSym { Op: { Kind: OperatorKind.Unary, Unary: UnOp.FNeg }, Args: [var inner] } && Is(inner, UnOp.FAbs, x), "最高位置一是绝对值的相反数");
        foreach (var op in new[] { BinOp.FAdd, BinOp.FMaxNumber })
        {
            check.True(Is(Left(syms.Binary(op, absolute, limit, 32)), UnOp.FAbs, x), $"{op} 的左操作数");
            check.True(Is(((OpSym)syms.Binary(op, limit, negated, 32)).Args[1], UnOp.FNeg, x), $"{op} 的右操作数");
        }
        check.True(Is(Left(syms.Unary(UnOp.FNeg, absolute, 32)), UnOp.FAbs, x) && Is(Left(syms.Unary(UnOp.FSqrt, absolute, 32)), UnOp.FAbs, x), "单目浮点运算的操作数");
        foreach (var kind in new[] { ConvKind.FloatToSInt, ConvKind.FloatToUInt, ConvKind.FloatToFloat })
            check.True(Is(Left(syms.Convert(kind, absolute, 64)), UnOp.FAbs, x), $"{kind} 的操作数");

        // 当整数用的位保持位运算
        check.True(absolute is ConcatSym && negated is OpSym { Op.Kind: OperatorKind.Binary }, "没有使用处时不改写");
        check.True(ReferenceEquals(Left(syms.Compare(Cond.Slt, absolute, limit)), absolute) && ReferenceEquals(Left(syms.Compare(Cond.Eq, negated, limit)), negated), "整数比较的操作数不改写");
        check.True(ReferenceEquals(Left(syms.Binary(BinOp.Add, absolute, limit, 32)), absolute) && ReferenceEquals(Left(syms.Unary(UnOp.Neg, absolute, 32)), absolute)
            && ReferenceEquals(Left(syms.Convert(ConvKind.SIntToFloat, absolute, 32)), absolute), "整数运算和整数转浮点的操作数不改写");
        // 不是恰好一个最高位
        void Kept(string name, Sym value) => check.True(ReferenceEquals(syms.Floating(value, value.Width), SymTable.Resolve(value)), $"不是只改符号位：{name}");
        Kept("清掉两位", syms.Binary(BinOp.And, x, syms.Const(0x3fffffff, 32), 32));
        Kept("第 30 位置一", syms.Binary(BinOp.Or, x, syms.Const(0x40000000, 32), 32));
        Kept("清掉的是第 30 位", syms.Concat(syms.Slice(x, 0, 30), syms.Zero(1), syms.Slice(x, 31, 1)));
        Kept("右移一位，来源没有更高的一位", syms.Binary(BinOp.LShr, x, syms.Const(1, 32), 32));
        Kept("低 31 位来自两个值", syms.Concat(syms.Slice(x, 0, 16), syms.Slice(syms.Arg(3, 32), 0, 15), syms.Zero(1)));
        Kept("float 的绝对值零扩展后不是 double", syms.ZeroExtend(absolute, 64));
        Kept("翻转的是次高位", syms.Binary(BinOp.Xor, x, syms.Const(0x40000000, 32), 32));
        Kept("double 低一半的最高位", syms.Binary(BinOp.Xor, d, syms.Const(0x80000000, 64), 64));
        Kept("异或以外的运算", syms.Binary(BinOp.Add, x, syms.Const(0x80000000, 32), 32));
        Kept("异或的不是常量", syms.Binary(BinOp.Xor, x, syms.Arg(3, 32), 32));
        Kept("半精度宽度没有对应的运算", syms.Binary(BinOp.And, syms.Slice(x, 0, 16), syms.Const(0x7fff, 16), 16));
        var wide = syms.Binary(BinOp.And, d, syms.Const(long.MaxValue, 64), 64);
        check.True(ReferenceEquals(syms.Floating(wide, 32), wide), "按 float 使用 64 位的值，最高位不是它的符号位");
        // 各道的掩码不同时逐道判断。
        var mixed = syms.Binary(BinOp.And, syms.Concat(pair, pair), syms.Concat(syms.Const(0xffffffff_7fffffff, 64), syms.Const(0x3fffffff_7fffffff, 64)), 128);
        check.True(Is(syms.Floating(syms.Slice(mixed, 0, 32), 32), UnOp.FAbs, syms.Slice(pair, 0, 32)) && ReferenceEquals(syms.Floating(syms.Slice(mixed, 32, 32), 32), syms.Slice(pair, 32, 32))
            && syms.Floating(syms.Slice(mixed, 96, 32), 32) is ConcatSym, "各道掩码不同时只有清掉最高位的那一道是绝对值");
    }

    /// <summary>方法体只有一条返回语句时，按完整流程写出的返回值；<paramref name="math"/> 是核心库的 System.Math 里有的重载，为 null 时连这个类型都没有。</summary>
    private static (ManagedValue? Value, IReadOnlyList<string> Holes) Returned(string input, string output, Func<Expr, Expr> value, params (string Name, string Type)[]? math)
    {
        var f = new FoldedCallChecks.Fixture();
        TypeRef Named(string name) => name switch { "float" => f.Types.Single, "double" => f.Types.Double, "int" => f.Types.Int32, _ => f.Types.Int64 };
        var library = math is null ? null : f.AddType("mscorlib.dll", "Math", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, ns: "System");
        foreach (var (name, type) in math ?? []) f.AddMethod(library!, name, MethodAttributes.Public | MethodAttributes.Static, Named(type), 0x06000500u + (uint)f.Model.Methods.Count, f.Param("value", Named(type)));
        var method = new MethodRef(f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Sign", MethodAttributes.Public | MethodAttributes.Static, Named(output), 0x06000400, f.Param("value", Named(input))), [], []);
        var facts = f.BuildFacts([]);
        var signature = facts.Abi.Machine(method, out _)!;
        var argument = new Use(new Variable(facts.Abi.Classify(method, out _)!.Arguments.First().Pieces[0].Register, 0), f.Types.Bits(Named(input)));
        var function = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [new Block(0) { End = 8, Statements = [new Return(4) { Pieces = [new(0, value(argument))] }] }] };
        var environment = new MethodEnvironment(method, signature, new Cpp2CS.Recovery.Calls.CallShapes(facts, facts.Abi, (_, _) => false)) { Layout = new([]) };
        var analysis = new MethodAnalysis(method, 0, signature, function, new(), environment.Layout, ValueModel.Build(function, environment)) { Environment = environment };
        var lowered = MethodDecompiler.Lower(analysis, f.Types, facts, _ => null, _ => null);
        return (lowered.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedReturn>().Single().Value, [.. lowered.Holes.Select(h => h.Reason)]);
    }

    /// <summary>作为返回值：返回类型是浮点时写成绝对值、相反数，是整数时仍是位运算。</summary>
    private static void Values(Assertions check)
    {
        (string, string)[] all = [("Abs", "float"), ("Abs", "double"), ("Sqrt", "double")];
        foreach (var (name, input, output, op, mask, expected) in new (string, string, string, BinOp, ulong, UnOp?)[]
        {
            ("float 的绝对值", "float", "float", BinOp.And, 0x7fffffff, UnOp.FAbs),
            ("float 的相反数", "float", "float", BinOp.Xor, 0x80000000, UnOp.FNeg),
            ("double 的绝对值", "double", "double", BinOp.And, long.MaxValue, UnOp.FAbs),
            ("float 去掉符号位后的整数", "float", "int", BinOp.And, 0x7fffffff, null),
            ("double 翻转符号位后的整数", "double", "long", BinOp.Xor, 1UL << 63, null),
        })
        {
            var width = input == "float" ? 32 : 64;
            var (returned, holes) = Returned(input, output, x => new Binary(op, x, Expr.C(mask, width), width), all);
            check.True(expected is { } unary
                    ? returned is UnaryValue { Operand: ArgumentValue { Index: 0 } } result && result.Op == unary && result.Width == width
                    : returned is BinaryValue { Left: ConversionValue { Kind: ConvKind.Bitcast, Operand: ArgumentValue { Index: 0 } }, Right: ConstantValue constant } bits && bits.Op == op && constant.Bits == mask,
                $"返回{name}：{returned}{string.Join("；", holes)}");
        }
    }

    /// <summary>核心库按需剪裁，没人用到的数学方法不在里面：类型还在时补上公开的声明，类型也不在时写不出来。</summary>
    private static void MissingLibrary(Assertions check)
    {
        Expr Clear(Expr x) => new Binary(BinOp.And, x, Expr.C(Expr.Mask(x.Width) >> 1, x.Width), x.Width);
        Expr Set(Expr x) => new Binary(BinOp.Or, x, Expr.C(1UL << (x.Width - 1), x.Width), x.Width);
        static bool Rewritten(ManagedValue? value) => value is not null && ManagedValues.Walk(value).Any(v => v is UnaryValue);
        foreach (var (type, other) in new[] { ("float", "double"), ("double", "float") })
        {
            foreach (var (name, write) in new (string, Func<Expr, Expr>)[] { ("清", Clear), ("置", Set) })
            {
                check.True(Rewritten(Returned(type, type, write, ("Abs", type)).Value), $"有 Math.Abs({type}) 时{name}最高位写成绝对值");
                check.True(Rewritten(Returned(type, type, write, ("Abs", other)).Value), $"Math.Abs({type}) 被裁掉时{name}最高位照样写成绝对值");
                // 不改写时置最高位仍写成位运算；清最高位本来就写不出来，留洞的原因不是缺方法。
                var (plain, holes) = Returned(type, type, write, null);
                check.True(!Rewritten(plain) && (name == "置" ? holes.Count == 0 : !holes.Any(h => h.Contains("核心库"))), $"反例：核心库没有 Math 时{name} {type} 的最高位不改写：{plain}{string.Join("；", holes)}");
            }
            check.True(Rewritten(Returned(type, type, x => new Binary(BinOp.Xor, x, Expr.C(1UL << (x.Width - 1), x.Width), x.Width)).Value), "相反数有对应的 IL 指令，不需要核心库");
            check.True(Returned(type, type, x => new Unary(UnOp.FAbs, x, x.Width), ("Abs", other)) is { Holes.Count: 0, Value: UnaryValue { Op: UnOp.FAbs } }, $"Math.Abs({type}) 被裁掉时用补上的声明");
            var absolute = Returned(type, type, x => new Unary(UnOp.FAbs, x, x.Width), null);
            check.True(absolute.Holes.Count == 1 && !Rewritten(absolute.Value), $"反例：指令就是取绝对值、核心库没有 Math 时留洞：{absolute.Value}{string.Join("；", absolute.Holes)}");
            check.True(Returned(type, type, x => new Unary(UnOp.FSqrt, x, x.Width), ("Sqrt", "double")) is { Holes.Count: 0, Value: UnaryValue { Op: UnOp.FSqrt } }, $"{type} 的平方根用双精度的重载");
            var root = Returned(type, type, x => new Unary(UnOp.FSqrt, x, x.Width), null);
            check.True(root.Holes.Count == 1 && !Rewritten(root.Value), $"反例：核心库没有 Math 时平方根留洞：{root.Value}{string.Join("；", root.Holes)}");
            // 折回的模板带来的运算在写出前再查一次。
            bool Writable(string? overload)
            {
                var f = new FoldedCallChecks.Fixture();
                var library = overload is null ? null : f.AddType("mscorlib.dll", "Math", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, ns: "System");
                TypeRef named = type == "float" ? f.Types.Single : f.Types.Double;
                if (library is not null) f.AddMethod(library, "Abs", MethodAttributes.Public | MethodAttributes.Static, named, 0x06000500, f.Param("value", overload == "float" ? f.Types.Single : f.Types.Double));
                var caller = new MethodRef(f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Sign", MethodAttributes.Public | MethodAttributes.Static, named, 0x06000400, f.Param("value", named)), [], []);
                var width = f.Types.Bits(named);
                var body = new ManagedBody(caller, [new ManagedBlock(0, [new ManagedReturn(0, new UnaryValue(UnOp.FAbs, new ArgumentValue(0, named, width), named, width))])]);
                return new Cpp2CS.Output.BodyValidation(f.Types, Cpp2CS.Output.EmissionPolicy.Recovered, caller).Check(body, true) is null;
            }
            check.True(Writable(type) && Writable(other) && !Writable(null), $"反例：写出前发现核心库没有 Math（{type}）");
        }
    }
}

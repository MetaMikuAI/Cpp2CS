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

    /// <summary>作为返回值：返回类型是浮点时写成绝对值、相反数，是整数时仍是位运算。</summary>
    private static void Values(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var layouts = new FieldLayouts(fixture.Model);
        var types = new ManagedTypes(fixture.Model, layouts);
        foreach (var (name, input, output, op, mask, expected) in new (string, TypeRef, TypeRef, BinOp, ulong, UnOp?)[]
        {
            ("float 的绝对值", types.Single, types.Single, BinOp.And, 0x7fffffff, UnOp.FAbs),
            ("float 的相反数", types.Single, types.Single, BinOp.Xor, 0x80000000, UnOp.FNeg),
            ("double 的绝对值", types.Double, types.Double, BinOp.And, long.MaxValue, UnOp.FAbs),
            ("float 去掉符号位后的整数", types.Single, types.Int32, BinOp.And, 0x7fffffff, null),
            ("double 翻转符号位后的整数", types.Double, types.Int64, BinOp.Xor, 1UL << 63, null),
        })
        {
            var abi = new Win64ManagedAbi(layouts);
            var method = new MethodRef(new MethodDef
            {
                Index = 0, Owner = fixture.Callers["Store"].Owner, Name = "Sign", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1,
                ReturnType = output, Parameters = [new ParameterDef("value", input, 0, null, false)],
            }, [], []);
            var signature = abi.Machine(method, out _)!;
            var width = types.Bits(input);
            var value = new Binary(op, new Use(new Variable(abi.Classify(method, out _)!.Arguments.First().Pieces[0].Register, 0), width), Expr.C(mask, width), width);
            var function = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [new Block(0) { End = 8, Statements = [new Return(4) { Pieces = [new(0, value)] }] }] };
            var facts = new ProgramFacts(new BaseFacts
            {
                Model = fixture.Model, Layouts = layouts, Abi = abi, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Msvc), Helpers = HelperDirectory.Empty,
                Registrations = new Registrations
                {
                    CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(), Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(),
                    MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
                },
            });
            var environment = new MethodEnvironment(method, signature, new Cpp2CS.Recovery.Calls.CallShapes(facts, abi, (_, _) => false)) { Layout = new([]) };
            var analysis = new MethodAnalysis(method, 0, signature, function, new(), environment.Layout, ValueModel.Build(function, environment)) { Environment = environment };
            var lowered = MethodDecompiler.Lower(analysis, types, facts, _ => null, _ => null);
            var returned = lowered.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedReturn>().Single().Value;
            check.True(expected is { } unary
                    ? returned is UnaryValue { Operand: ArgumentValue { Index: 0 } } result && result.Op == unary && result.Type.Equals(output)
                    : returned is BinaryValue { Left: ConversionValue { Kind: ConvKind.Bitcast, Operand: ArgumentValue { Index: 0 } }, Right: ConstantValue constant } bits && bits.Op == op && constant.Bits == mask,
                $"返回{name}：{returned}{string.Join("；", lowered.Holes.Select(h => h.Reason))}");
        }
    }
}

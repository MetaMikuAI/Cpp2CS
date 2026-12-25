using Cpp2CS.Contracts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Arm64;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Model;

namespace Cpp2CS.Tests;

/// <summary>腰以上的 IR 与平台无关：同一件事，两个前端给出同一种写法、同一份合同。</summary>
internal static class WaistChecks
{
    public static void Run(Assertions check)
    {
        VectorLanes(check);
        Imports(check);
        Multiples(check);
        Constants(check);
        PartialWrites(check);
        UndefinedSpills(check);
        AlignedFrames(check);
        EmptyBranches(check);
        Violations(check);
    }

    /// <summary>核对器认得每一种不该出现的写法，合规的写法不报。它不调用归一的代码，归一漏掉的才看得见。</summary>
    private static void Violations(Assertions check)
    {
        Expr x = new Use(new(Storage.Gpr(1), 0), 64), w = new Use(new(Storage.Gpr(1), 0), 32);
        Variable flags = new(Storage.Flags, 1), wide = new(Storage.Vec(1), 1);
        static string Shapes(params Block[] blocks)
        {
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
            return string.Join("；", WaistCheck.Run(function).Select(v => $"{v.Invariant} {v.Shape}").Distinct());
        }
        static string Value(Expr value) => Shapes(new Block(0) { Statements = [new Return(0) { Value = value }] });
        foreach (var (expected, bad, good) in new (string, Expr, Expr)[]
        {
            ("3 乘 2 的幂没有写成左移", new Binary(BinOp.Mul, x, Expr.C(8, 64), 64), new Binary(BinOp.Mul, x, Expr.C(24, 64), 64)),
            ("3 倍数里面有常量", new Binary(BinOp.Shl, new Binary(BinOp.Add, x, Expr.C(4, 64), 64), Expr.C(3, 64), 64), new Binary(BinOp.Add, new Binary(BinOp.Shl, x, Expr.C(3, 64), 64), Expr.C(32, 64), 64)),
            ("3 减常量没有写成加", new Binary(BinOp.Sub, x, Expr.C(1, 64), 64), new Binary(BinOp.Add, x, Expr.C(ulong.MaxValue, 64), 64)),
            ("3 取负没有写成零减", new Unary(UnOp.Neg, x, 64), new Binary(BinOp.Sub, Expr.C(0, 64), x, 64)),
            ("3 条件写成了选择", new Select(new Compare(Cond.Eq, x, Expr.C(5, 64)), Expr.C(1, 32), Expr.C(0, 32), 32), new Select(new Compare(Cond.Eq, x, Expr.C(5, 64)), Expr.C(3, 32), Expr.C(0, 32), 32)),
            ("3 符号位的测试没有写成与零比较", new Compare(Cond.Ne, new Binary(BinOp.And, w, Expr.C(0x80000000, 32), 32), Expr.C(0, 32)), new Compare(Cond.Slt, w, Expr.C(0, 32))),
            ("3 低位掩码没有写成扩展", new Binary(BinOp.And, x, Expr.C(0xff, 64), 64), new Binary(BinOp.And, x, Expr.C(0x7f, 64), 64)),
            ("3 循环左移", new Binary(BinOp.Rol, w, Expr.C(5, 32), 32), new Binary(BinOp.Ror, w, Expr.C(27, 32), 32)),
            ("3 移位量带着多余的掩码", new Binary(BinOp.Shl, w, new Binary(BinOp.And, w, Expr.C(31, 32), 32), 32), new Binary(BinOp.Shl, w, new Binary(BinOp.And, w, Expr.C(15, 32), 32), 32)),
            ("3 8、16 位除法", new Binary(BinOp.UDiv, new Use(new(Storage.Gpr(1), 0), 16), new Use(new(Storage.Gpr(2), 0), 16), 16), new Binary(BinOp.UDiv, w, w, 32)),
            ("3 比较的常量在左", new Compare(Cond.Ult, Expr.C(3, 64), x), new Compare(Cond.Ugt, x, Expr.C(3, 64))),
            ("3 有符号的界带等号", new Compare(Cond.Sge, x, Expr.C(5, 64)), new Compare(Cond.Sgt, x, Expr.C(4, 64))),
            ("3 常量没有折到底", new Ir.Convert(ConvKind.SignExtend, Expr.C(3, 32), 64), Expr.C(3, 64)),
            ("3 宽零的另一种写法", new Ir.Convert(ConvKind.ZeroExtend, Expr.C(0, 64), 128), Expr.C(0, 128)),
            ("5 栈地址按位运算", new Binary(BinOp.Or, new FrameAddress(-16), Expr.C(8, 64), 64), new FrameAddress(-8)),
        })
        {
            check.Equal(expected, Value(bad), $"核对腰：{expected}");
            check.Equal("", Value(good), $"核对腰，合规的不报：{expected}");
        }
        Block Calls(Expr target) => new(0) { Statements = [new Call(0, CallKind.Indirect, target), new Return(4)] };
        // 移位、循环移位与窄除法，两个前端给出同一个式子。
        Same(check, "相等写成数值", "31c083ff050f94c0", [0x7100141f, 0x1a9f17e0], "ZeroExtend64((arg0.32 Eq 0x5))");
        Same(check, "按条件选常量", "31c085ff0f95c08d048503000000", [0x7100001f, 0x528000e8, 0x52800069, 0x1a880120], "ZeroExtend64(((arg0.32 Eq 0x0) ? 0x3 : 0x7))");
        Expr sign = new Binary(BinOp.And, w, Expr.C(0x80000000, 32), 32);
        check.Equal<Expr>(new Compare(Cond.Slt, w, Expr.C(0, 32)), CanonicalForm.Of(new Compare(Cond.Ne, sign, Expr.C(0, 32))), "测试最高位（arm64 按位分支）：就是小于零");
        check.Equal<Expr>(new Compare(Cond.Sge, w, Expr.C(0, 32)), CanonicalForm.Of(new Compare(Cond.Eq, sign, Expr.C(0, 32))), "最高位为零：就是不小于零");
        Same(check, "按变量左移", "89f189f8d3e0", [0x1ac12000], "ZeroExtend64((arg0.32 Shl arg1.32))");
        Same(check, "循环左移五位", "89f8c1c005", [0x13806c00], "ZeroExtend64((arg0.32 Ror 0x1b))");
        check.Equal("3 间接调用的目标不是变量", Shapes(Calls(new Load(new Binary(BinOp.Add, x, Expr.C(8, 64), 64), 64))), "核对腰：间接调用的目标不是变量");
        check.Equal("", Shapes(Calls(x)), "核对腰，合规的不报：间接调用的目标是变量");
        check.Equal("", Shapes(Calls(new Load(Expr.C(0x1000, 64), 64))), "核对腰，合规的不报：目标是导入槽");
        check.True(Lifted("488b07ff5020").Blocks[0].Statements.OfType<Call>().Single().Target is Use, "间接调用的目标（x64）：先读出来，再经变量调用");
        Block Partial(Expr use) => new(0) { Statements = [new Define(0, wide, new Insert(new Use(new(Storage.Vec(2), 0), 128), w, 0)), new Return(4) { Value = use }] };
        check.Equal("2 部分写带着没有人读的位", Shapes(Partial(new Use(wide, 32))), "核对腰：高位没有人读的部分写");
        check.Equal("", Shapes(Partial(new Use(wide, 128))), "核对腰，合规的不报：高位有人读的部分写");

        (Block, Block, Block) Branches(Expr condition, bool work)
        {
            var (head, side, end) = (new Block(0), new Block(4), new Block(8));
            head.Statements.AddRange([new Define(0, flags, new Flags(FlagKind.Sub, x, Expr.C(0, 64), 64)), new Branch(0, condition, 8, 4)]);
            if (work) side.Statements.Add(new Store(4, x, x));
            side.Statements.Add(new Jump(4, 8));
            end.Statements.Add(new Return(8));
            MachineFunction.AddEdge(head, end);
            MachineFunction.AddEdge(head, side);
            MachineFunction.AddEdge(side, end);
            return (head, side, end);
        }
        string Branched(Expr condition, bool work, bool reads = false)
        {
            var (head, side, end) = Branches(condition, work);
            if (reads) end.Statements[^1] = new Return(8) { Value = new TestFlags(new Use(flags, flags.Width), FlagCondition.Eq) };
            return Shapes(head, side, end);
        }
        Expr test = new Compare(Cond.Eq, x, Expr.C(0, 64));
        check.Equal("4 常量分支", Branched(Expr.C(1, 1), work: true), "核对腰：常量分支");
        check.Equal("4 两侧都空的分支", Branched(test, work: false), "核对腰：两侧都空的分支");
        check.Equal("", Branched(test, work: true), "核对腰，合规的不报：一侧有写入的分支");
        check.Equal("4 标志位跨块", Branched(test, work: true, reads: true), "核对腰：标志位跨块");
    }

    /// <summary>没有作用的条件分支：两侧只经过空块到同一块、φ 取同一个值时，条件不必求值。</summary>
    private static void EmptyBranches(Assertions check)
    {
        var (x, y, merged, passed) = (new Variable(Storage.Gpr(1), 0), new Variable(Storage.Gpr(2), 0), new Variable(Storage.Gpr(9), 1), new Variable(Storage.Gpr(9), 2));
        Expr condition = new Compare(Cond.Eq, new Use(new(Storage.Gpr(3), 0), 64), Expr.C(0, 64));
        Stmt work = new Store(0x11, new Use(new(Storage.Gpr(4), 0), 64), Expr.C(1, 64));
        // 0x0 分支到 0x10 与 0x20，都到 0x30；other 时 0x0 之前的另一条路直接进入 0x20。
        string Left(Expr? test = null, Variable? left = null, Variable? right = null, Stmt? inside = null, bool direct = false, bool other = false, bool guarded = false, bool inner = false)
        {
            var (entry, head, first, second, join) = (new Block(0), new Block(4), new Block(0x10), new Block(0x20), new Block(0x30));
            var end = new Block(0x40) { IsLandingPad = true, Statements = [new Return(0x40)] };
            entry.Statements.Add(other ? new Branch(0, new Compare(Cond.Eq, new Use(new(Storage.Gpr(5), 0), 64), Expr.C(0, 64)), 0x20, 4) : new Jump(0, 4));
            head.Statements.Add(new Branch(4, test ?? condition, 0x10, direct ? 0x30u : 0x20u));
            if (inside is not null) first.Statements.Add(inside);
            if (inner) first.Statements.Add(new Phi(0x10, passed, [left ?? x]));
            first.Statements.Add(new Jump(0x12, 0x30));
            second.Statements.Add(new Jump(0x20, 0x30));
            if (other) MachineFunction.AddEdge(entry, second);
            MachineFunction.AddEdge(entry, head);
            MachineFunction.AddEdge(head, first);
            MachineFunction.AddEdge(head, direct ? join : second);
            MachineFunction.AddEdge(first, join);
            if (!direct) MachineFunction.AddEdge(second, join);
            if (guarded) { first.Successors.Add(end); end.Predecessors.Add(first); first.Handler = end; }
            join.Statements.Add(new Phi(0x30, merged, [inner ? passed : left ?? x, right ?? x]));
            join.Statements.Add(new Return(0x34) { Value = new Use(merged, 64) });
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x44, CodeRegion.Managed, default), Blocks = [entry, head, first, second, join, .. guarded ? [end] : Array.Empty<Block>()] };
            var errors = Lowering.Cleanup(function);
            return errors.Count > 0 ? string.Join("；", errors) : head.Statements[^1] is Branch ? "分支" : $"到 0x{((Jump)head.Statements[^1]).Target:x}";
        }
        Expr Truth(ulong value) => Expr.C(value, 1);
        foreach (var (name, expected, actual) in new[]
        {
            ("两侧都空", "到 0x10", Left()), ("一侧直接到汇合", "到 0x10", Left(direct: true)), ("空块另有别的路进来", "到 0x10", Left(other: true)),
            ("空块里的 φ 传的是同一个值", "到 0x10", Left(inner: true)), ("条件恒真", "到 0x10", Left(test: Truth(1), right: y)), ("条件恒假", "到 0x20", Left(test: Truth(0), right: y)),
            ("反例：φ 从两侧取不同的值", "分支", Left(right: y)), ("反例：空块里的 φ 传的是另一个值", "分支", Left(inner: true, left: y)), ("反例：一侧有写入", "分支", Left(inside: work)),
            ("反例：条件读内存，可能抛出", "分支", Left(test: new Compare(Cond.Eq, new Load(new Use(x, 64), 64), Expr.C(0, 64)))), ("反例：一侧在保护区里", "分支", Left(guarded: true)),
        })
            check.Equal(expected, actual, $"没有作用的分支：{name}");
    }

    /// <summary>
    /// 编译器按对齐把栈地址的加法写成按位或，把向下对齐写成按位与。结果取决于入口 SP 除以 16 的余数：
    /// arm64 是 0，x64 的返回地址压在栈上，是 8。拿 arm64 的余数去算 x64 的地址会差 8 个字节。
    /// </summary>
    private static void AlignedFrames(Assertions check)
    {
        static string Written(MachineFunction function) => string.Join("；", function.Blocks[0].Statements.OfType<Store>().Select(w => w.Target));
        check.Equal("&frame_m10", Written(Lifted("4883ec184889e04883c80848c7c701000000488938")), "栈地址按位或（x64）：rsp 对齐到 16，或 8 就是加 8");
        check.Equal("&frame_m9", Written(Lifted("4883ec28488d4424184883c807c60000")), "栈地址按位或（x64）：低三位置一");
        check.Equal("&frame_m18", Written(Lifted("4883ec28488d4424174883e0f0c60000")), "栈地址按位与（x64）：向下对齐到 16");
        check.Equal("&frame_m8", Written(Lifted([0xd10083ff, 0x910043e8, 0xb27d0108, 0xf9000100])), "栈地址按位或（arm64）");
        check.Equal("&frame_m10", Written(Lifted([0xd10083ff, 0x91005fe8, 0x927ced08, 0x3900011f])), "栈地址按位与（arm64）");

        Expr Bits(BinOp op, long offset, ulong value) => new Binary(op, new FrameAddress(offset), Expr.C(value, 64), 64);
        check.Equal<Expr>(Expr.C(4, 64), CanonicalForm.Of(Bits(BinOp.And, -12, 7), 0), "栈地址只取低位：得到常量");
        var unknown = Bits(BinOp.Or, -16, 8);
        check.Equal(unknown, CanonicalForm.Of(unknown), "栈地址反例：不知道入口 SP 的余数时不算");
        check.Equal(unknown, Fold.Simplify(unknown), "栈地址反例：折叠不假设平台");
        var high = Bits(BinOp.Or, -64, 32);
        check.Equal(high, CanonicalForm.Of(high, 0), "栈地址反例：只知道 16 字节对齐，更高的位不算");
        var wider = Bits(BinOp.And, -64, unchecked((ulong)-32L));
        check.Equal(wider, CanonicalForm.Of(wider, 0), "栈地址反例：对齐到 32 字节不算");
    }

    /// <summary>压栈只为给局部腾地方：入口时没有定义的寄存器写进自己的帧不算写入，局部的写入与 arm64 移动栈指针之后的相同。</summary>
    private static void UndefinedSpills(Assertions check)
    {
        // push rax；mov byte [rsp+7], 0；读回来。
        static string Writes(MachineFunction function) => string.Join("；", function.Blocks[0].Statements.OfType<Store>().Select(w => $"{w.Target} {w.Value}"));
        check.Equal("&frame_m1 0x0", Writes(Lifted("50c644240700488d7c24078a4424070fb6c0")), "入口未定义的寄存器（x64）：压 rax 腾地方，只留局部的写入");
        check.Equal("&frame_m1 0x0", Writes(Lifted([0xd10043ff, 0x39003fff, 0x91003fe0, 0x39403fe0])), "入口未定义的寄存器（arm64）：移动栈指针，局部的写入相同");
        check.Equal("", Writes(Lifted([0xf81f0fe9])), "入口未定义的寄存器（arm64）：x9 不传实参，写进帧里不算写入");
        // 反例：要恢复的寄存器、实参、返回地址、结果缓冲区的地址都有定义；不在自己帧里的写入不动。
        foreach (var (name, code) in new[] { ("被调方保存的寄存器", "53"), ("实参", "57"), ("写到别处", "488907") })
            check.True(Lifted(code).Blocks[0].Statements.OfType<Store>().Count() == 1, $"入口未定义的寄存器反例（x64）：{name}");
        foreach (var (name, word) in new[] { ("被调方保存的寄存器", 0xf81f0ff3u), ("返回地址", 0xf81f0ffeu), ("结果缓冲区的地址", 0xf81f0fe8u), ("写到别处", 0xf9000009u) })
            check.True(Lifted([word]).Blocks[0].Statements.OfType<Store>().Count() == 1, $"入口未定义的寄存器反例（arm64）：{name}");
    }

    /// <summary>部分写：x64 的 8、16 位写与标量浮点写保留寄存器其余的位。其余的位没有人读时，与 arm64 的扩展读取是同一个式子。</summary>
    private static void PartialWrites(Assertions check)
    {
        Same(check, "读一个字节", "8a87300100000fb6c0", [0x3944c000], "ZeroExtend64([(arg0 Add 0x130)]:8)");
        Same(check, "读两个字节", "668b47020fb7c0", [0x79400400], "ZeroExtend64([(arg0 Add 0x2)]:16)");
        Same(check, "写进 ah 再取出", "8a270fb6c4", [0x39400000], "ZeroExtend64([arg0]:8)");
        Same(check, "只用读到的最低位", "8a0783e001", [0x39400008, 0x12000100], "ZeroExtend64((ZeroExtend32([arg0]:8) And 0x1))");
        Same(check, "装入一个字节的常量", "b0010fb6c0", [0x52800020], "0x1");
        Same(check, "整数转浮点", "f20f2ac766480f7ec0", [0x1e620000, 0x9e660000], "SIntToFloat64(arg0.32)");
        // 反例：其余的位有人读时，旧值必须留着，而且这不算不合规。
        var kept = Lifted("8a07");
        check.True(kept.Blocks[0].Statements.OfType<Define>().Single().Value is Insert { Low: 0, Value.Width: 8, Base: Use { Variable.Version: 0 } }, "部分写反例：整个寄存器都被读取时保留旧值");
        check.Equal("", string.Join("；", CanonicalForm.Violations(kept)), "部分写反例：保留旧值是合规的");

        // 哪些位被读取。
        var (whole, part) = (new Variable(Storage.Gpr(9), 1), new Variable(Storage.Gpr(9), 2));
        UInt128 Read(Expr reader)
        {
            var block = new Block(0) { Statements = [new Define(0, whole, new Load(new Use(new(Storage.Gpr(1), 0), 64), 64)), new Define(4, part, reader), new Return(8) { Value = new Use(part, 64) }] };
            return ObservedBits.Of(new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] }).Mask(whole);
        }
        Expr W = new Use(whole, 64);
        Expr K(ulong v) => Expr.C(v, 64);
        foreach (var (name, reader, expected) in new (string, Expr, ulong)[]
        {
            ("整个读取", W, ulong.MaxValue), ("掩码", new Binary(BinOp.And, W, K(0xf0), 64), 0xf0), ("左移", new Binary(BinOp.Shl, W, K(48), 64), 0xffff),
            ("右移", new Binary(BinOp.LShr, W, K(56), 64), 0xff00000000000000), ("截断后扩展", new Ir.Convert(ConvKind.ZeroExtend, new Use(whole, 16), 64), 0xffff),
            ("被换掉的位", new Insert(W, Expr.C(0, 32), 0), 0xffffffff00000000), ("进位只往高位传", new Binary(BinOp.And, new Binary(BinOp.Add, W, K(3), 64), K(0x10), 64), 0x1f),
            ("比较读取全部", new Ir.Convert(ConvKind.ZeroExtend, new Compare(Cond.Eq, W, K(0)), 64), ulong.MaxValue), ("右移的位数不明", new Binary(BinOp.LShr, W, new Use(new(Storage.Gpr(2), 0), 64), 64), ulong.MaxValue),
            ("符号扩展由最高位决定", new Ir.Convert(ConvKind.SignExtend, new Use(whole, 8), 64), 0xff),
        })
            check.Equal((UInt128)expected, Read(reader), $"被读取的位：{name}");
    }

    /// <summary>同一个值的倍数只写一次：比例寻址、移位、移位加、乘法与乘加，写成同一个式子。</summary>
    private static void Multiples(Assertions check)
    {
        Same(check, "八倍下标", "488b44f710", [0x8b010c08, 0xf9400900], "[((arg0 Add (arg1 Shl 0x3)) Add 0x10)]:64");
        Same(check, "乘八", "486bc708", [0xd37df000], "(arg0 Shl 0x3)");
        // 元素大小 24：x64 先乘三再乘八，arm64 用乘加，也可以先移位加再移位加。
        Same(check, "二十四倍下标", "488d0476488b44c720", [0x52800308, 0x9b080028, 0xf9401100], "[((arg0 Add (arg1 Mul 0x18)) Add 0x20)]:64");
        Same(check, "二十四倍下标，两次移位加", "488d0476488b44c720", [0x8b010428, 0x8b080c08, 0xf9401100], "[((arg0 Add (arg1 Mul 0x18)) Add 0x20)]:64");
        // int 的倍数：x64 在 64 位的取址指令里算完再截断，arm64 直接在 32 位上算。
        Same(check, "int 乘三", "8d047f", [0x0b000400], "ZeroExtend64((arg0.32 Mul 0x3))");
        Same(check, "int 乘五", "8d04bf", [0x0b000800], "ZeroExtend64((arg0.32 Mul 0x5))");
        Same(check, "int 乘九加一", "8d44ff01", [0x0b000c08, 0x11000500], "ZeroExtend64(((arg0.32 Mul 0x9) Add 0x1))");
        Same(check, "乘五", "488d04bf", [0x8b000800], "(arg0 Mul 0x5)");
        Same(check, "乘七写成移位减", "4889f848c1e0034829f8", [0xd37df008, 0xcb000100], "(arg0 Mul 0x7)");
        Same(check, "乘二十四", "486bc718", [0x8b000408, 0xd37df100], "(arg0 Mul 0x18)");

        var (x, y) = (new Use(new(Storage.Gpr(1), 0), 64), new Use(new(Storage.Gpr(2), 0), 64));
        Expr Op(BinOp op, Expr left, Expr right) => new Binary(op, left, right, 64);
        Expr K(ulong value) => Expr.C(value, 64);
        void Written(string name, Expr expected, Expr from) => check.Equal(expected, CanonicalForm.Of(from), $"倍数的写法：{name}");
        Written("常量在左边", Op(BinOp.Shl, x, K(4)), Op(BinOp.Mul, K(16), x));
        Written("乘与移位合成一次", Op(BinOp.Shl, x, K(5)), Op(BinOp.Shl, Op(BinOp.Mul, x, K(8)), K(2)));
        Written("自己加自己", Op(BinOp.Shl, x, K(1)), Op(BinOp.Add, x, x));
        Expr moved = Op(BinOp.Add, x, K(2));
        Written("自己加自己再乘八，合成一个倍数", Op(BinOp.Add, Op(BinOp.Shl, x, K(4)), K(32)), Op(BinOp.Mul, Op(BinOp.Add, moved, moved), K(8)));
        Written("自己加自己再左移，合成一个倍数", Op(BinOp.Add, Op(BinOp.Shl, x, K(4)), K(32)), Op(BinOp.Shl, Op(BinOp.Add, moved, moved), K(3)));
        Written("常量提到倍数之外", Op(BinOp.Add, Op(BinOp.Shl, x, K(3)), K(32)), Op(BinOp.Shl, Op(BinOp.Add, x, K(4)), K(3)));
        Written("常量放在最外层", Op(BinOp.Add, Op(BinOp.Add, x, y), K(24)), Op(BinOp.Add, Op(BinOp.Add, x, K(8)), Op(BinOp.Add, y, K(16))));
        Written("两次移位合成一次", Op(BinOp.Shl, x, K(5)), Op(BinOp.Shl, Op(BinOp.Shl, x, K(2)), K(3)));
        Written("相减抵消", K(0), Op(BinOp.Sub, Op(BinOp.Mul, x, K(2)), Op(BinOp.Shl, x, K(1))));
        Written("移出全部的位", K(0), Op(BinOp.Mul, Op(BinOp.Shl, x, K(63)), K(2)));
        var different = Op(BinOp.Add, x, Op(BinOp.Shl, y, K(1)));
        Written("反例：两个不同的值不合并", different, different);
        var load = new Load(x, 64);
        Written("反例：两次读取内存不当成同一个值", Op(BinOp.Add, load, Op(BinOp.Shl, load, K(1))), Op(BinOp.Add, load, Op(BinOp.Mul, load, K(2))));
        var narrow = Op(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Binary(BinOp.Mul, new Use(new(Storage.Gpr(1), 0), 32), Expr.C(3, 32), 32), 64), K(3));
        Written("反例：扩展前后的倍数不合并，窄的一边会溢出", narrow, narrow);
        Written("反例：移位的位数不是常量", Op(BinOp.Shl, x, y), Op(BinOp.Shl, x, y));
        var wide = new Binary(BinOp.Mul, new Use(new(Storage.Vec(1), 0), 128), Expr.C(2, 128), 128);
        Written("反例：向量不当作整数", wide, wide);
    }

    /// <summary>装入常量：写 32 位寄存器会清零高位，这个扩展当场算完。</summary>
    private static void Constants(Assertions check)
    {
        Same(check, "装入常量", "b806000000", [0x528000c0], "0x6");
        check.Equal(Expr.C(ulong.MaxValue, 64), CanonicalForm.Of(new Ir.Convert(ConvKind.SignExtend, Expr.C(0xffffffff, 32), 64)), "装入常量：符号扩展");
        var bits = new Ir.Convert(ConvKind.UIntToFloat, Expr.C(6, 32), 64);
        check.Equal<Expr>(bits, CanonicalForm.Of(bits), "装入常量反例：整数转浮点不是换写法");
    }

    // ---- 两个前端 ----

    /// <summary>同一件事的 x64 与 arm64 机器码，提升之后返回值的式子相同，并且都合规。</summary>
    private static void Same(Assertions check, string name, string x64, uint[] arm64, string expected)
    {
        var (left, right) = (Lifted(x64), Lifted(arm64));
        check.Equal(expected, Shape(left, X64Machine.CreateSysVConvention()), $"腰上的写法（x64）：{name}");
        check.Equal(expected, Shape(right, Arm64Machine.CreateConvention()), $"腰上的写法（arm64）：{name}");
        foreach (var (platform, function) in new[] { ("x64", left), ("arm64", right) })
            check.Equal("", string.Join("；", CanonicalForm.Violations(function)), $"腰上不变量（{platform}）：{name}");
    }

    private static MachineFunction Lifted(string code)
    {
        var bytes = System.Convert.FromHexString(code);
        var statements = new List<Stmt>();
        for (var at = 0; at < bytes.Length;) at += X64Lifter.Lift((ulong)at, bytes.AsSpan(at), statements);
        return Lowered(statements, X64Machine.CreateSysVConvention());
    }

    private static MachineFunction Lifted(uint[] words)
    {
        var statements = new List<Stmt>();
        for (var i = 0; i < words.Length; i++) Arm64Lifter.Lift((ulong)i * 4, words[i], statements);
        return Lowered(statements, Arm64Machine.CreateConvention());
    }

    /// <summary>窄化与同 0 比较的向量指令：两个整数拼成一个向量，做一条指令，取回一半。</summary>
    private static void VectorLanes(Assertions check)
    {
        const uint fromFirst = 0x9E670000, fromSecond = 0x4E181C20, lowHalf = 0x9E660020, highHalf = 0x4E183C20, itself = 0x9E660000; // fmov d0, x0; mov v0.d[1], x1; fmov x0, d1; mov x0, v1.d[1]; fmov x0, d0
        const ulong first = 0x8000000212345678, second = 0x00000000FFFFFFFF;
        foreach (var (name, word, half, expected) in new (string, uint, uint, ulong)[]
        {
            ("xtn v1.2s, v0.2d", 0x0EA12801, lowHalf, 0xFFFFFFFF12345678), ("xtn v1.4h, v0.4s", 0x0E612801, lowHalf, 0x0000FFFF00025678),
            ("xtn v1.8b, v0.8h", 0x0E212801, lowHalf, 0x0000FFFF00023478), ("xtn 清高半", 0x0EA12801, highHalf, 0), ("xtn2 v1.4s, v0.2d", 0x4EA12801, highHalf, 0xFFFFFFFF12345678),
            ("shrn v1.2s, v0.2d, #32", 0x0F208401, lowHalf, 0x80000002), ("shrn 清高半", 0x0F208401, highHalf, 0), ("shrn2 v1.4s, v0.2d, #32", 0x4F208401, highHalf, 0x80000002),
            ("shrn v1.2s, v0.2d, #8", 0x0F388401, lowHalf, 0x00FFFFFF02123456),
            ("shll v1.2d, v0.2s, #32", 0x2EA13801, lowHalf, 0x1234567800000000), ("shll 第二个元素", 0x2EA13801, highHalf, 0x8000000200000000), ("shll2 v1.2d, v0.4s, #32", 0x6EA13801, lowHalf, 0xFFFFFFFF00000000),
            ("usra v0.2s, v0.2s, #16", 0x2F301400, itself, 0x80008002123468AC), ("sri v0.2s, v0.2s, #16", 0x2F304400, itself, 0x8000800012341234),
            ("sli v0.2s, v0.2s, #16", 0x2F305400, itself, 0x0002000256785678),
            ("cmlt v1.4s, v0.4s, #0", 0x4EA0A801, lowHalf, 0xFFFFFFFF00000000), ("cmge v1.4s, v0.4s, #0", 0x6EA08801, lowHalf, 0x00000000FFFFFFFF),
            ("cmgt v1.4s, v0.4s, #0", 0x4EA08801, highHalf, 0), ("cmle v1.4s, v0.4s, #0", 0x6EA09801, highHalf, ulong.MaxValue), ("cmeq v1.4s, v0.4s, #0", 0x4EA09801, highHalf, 0xFFFFFFFF00000000),
        })
        {
            var function = Lifted([fromFirst, fromSecond, word, half]);
            var statements = function.Blocks[0].Statements;
            var definitions = statements.OfType<Define>().ToDictionary(d => d.Target);
            // 按定义算出 128 位的值；化简器不必认得嵌套的拼接与截取，所以这里不用它。
            UInt128 Mask(int width) => width == 128 ? UInt128.MaxValue : (UInt128.One << width) - 1;
            long Signed(Expr e) => unchecked((long)(ulong)Value(e) << 64 - e.Width >> 64 - e.Width);
            UInt128 Value(Expr e) => Mask(e.Width) & e switch
            {
                Const known => known.Value,
                Use use when definitions.TryGetValue(use.Variable, out var d) => Value(d.Value),
                Use use => use.Variable.Storage == Storage.Gpr(0) ? first : use.Variable.Storage == Storage.Gpr(1) ? second : 0, // 目标寄存器原来的内容
                Insert insert => Value(insert.Base) & ~(Mask(insert.Value.Width) << insert.Low) | Value(insert.Value) << insert.Low,
                Extract extract => Value(extract.Operand) >> extract.Low,
                Ir.Convert { Kind: ConvKind.Truncate or ConvKind.ZeroExtend or ConvKind.Bitcast } convert => Value(convert.Operand),
                Select select => Value(select.Condition) != 0 ? Value(select.True) : Value(select.False),
                Compare compare => Holds(compare.Cond, Signed(compare.Left), Signed(compare.Right)) ? 1u : 0u,
                Binary { Op: BinOp.Add } sum => Value(sum.Left) + Value(sum.Right),
                Binary { Op: BinOp.And } and => Value(and.Left) & Value(and.Right),
                Binary { Op: BinOp.Or } or => Value(or.Left) | Value(or.Right),
                Binary { Op: BinOp.Shl } left => Value(left.Left) << (int)Value(left.Right),
                Binary { Op: BinOp.LShr } right => Value(right.Left) >> (int)Value(right.Right),
                _ => throw new InvalidOperationException($"{e}"),
            };
            check.Equal($"0x{expected:x}", $"0x{Value(statements.OfType<Return>().Single().Value!):x}", name);
        }

        static bool Holds(Cond cond, long left, long right) => cond switch
        {
            Cond.Eq => left == right, Cond.Ne => left != right, Cond.Slt => left < right, Cond.Sle => left <= right, Cond.Sgt => left > right, Cond.Sge => left >= right,
            _ => throw new InvalidOperationException($"{cond}"),
        };
    }

    /// <summary>直线代码：接上返回，建成 SSA 并清理。返回值是整数结果寄存器。</summary>
    private static MachineFunction Lowered(List<Stmt> statements, CallingConvention convention)
    {
        var block = new Block(0) { Statements = [.. statements, new Return(0x100)] };
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x104, CodeRegion.Managed, default), Blocks = [block] };
        var errors = Lowering.Registers(function, convention, new ConservativeCallModel(convention), new Read(convention.IntegerResults[0], 64));
        return errors.Count == 0 ? function : throw new InvalidOperationException(string.Join("；", errors));
    }

    /// <summary>返回值的式子：代入各处定义，入口寄存器写成第几个实参。</summary>
    private static string Shape(MachineFunction function, CallingConvention convention)
    {
        var statements = function.Blocks[0].Statements;
        var definitions = statements.OfType<Define>().ToDictionary(d => d.Target);
        Expr Expand(Expr e) => ExprMap.Map(e, x => x is Use use && definitions.TryGetValue(use.Variable, out var d) ? Fold.Convert(ConvKind.Truncate, Expand(d.Value), use.Width) : null);
        var text = CanonicalForm.Of(Fold.Simplify(Expand(statements.OfType<Return>().Single().Value!))).ToString()!;
        for (var i = 0; i < convention.IntegerArguments.Length; i++) text = text.Replace($"in_{convention.IntegerArguments[i]}", $"arg{i}");
        return text;
    }

    /// <summary>有 C 原型的导入都有寄存器签名：结束 catch 不读也不写寄存器，否则它看起来有结果，清理时删不掉。</summary>
    private static void Imports(Assertions check)
    {
        var (imports, convention) = (SysVX64PlatformImports.Instance, X64Machine.CreateSysVConvention());
        foreach (var (name, reads, results) in new[] { ("__cxa_begin_catch", 1, 1), ("__cxa_end_catch", 0, 0), ("_Unwind_Resume", 1, 0) })
        {
            var signature = imports.ImportSignature(name, convention);
            check.True(signature is not null && signature.Reads.AsSpan().SequenceEqual(convention.IntegerArguments.AsSpan(0, reads))
                && signature.Results.AsSpan().SequenceEqual(convention.IntegerResults.AsSpan(0, results)), $"x64 导入合同：{name} 读 {reads} 个、写 {results} 个寄存器");
        }
        check.True(imports.ImportSignature("__cxa_unknown", convention) is null, "x64 导入合同反例：没有原型的导入仍按保守约定");
    }
}

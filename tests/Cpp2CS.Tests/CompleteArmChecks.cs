using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>初始化守卫只留完整臂：成立的几种写法，以及看起来像守卫而不是的写法。</summary>
internal static class CompleteArmChecks
{
    private static readonly Variable Early = new(Storage.Gpr(20), 1), Late = new(Storage.Gpr(21), 1), Joined = new(Storage.Gpr(22), 1), Other = new(Storage.Gpr(23), 1);
    private static readonly Expr Self = new Use(new Variable(Storage.Gpr(0), 0), 64);

    /// <summary>按各块末尾的跳转连边。</summary>
    private static MachineFunction Graph(params (ulong Start, Stmt[] Statements)[] parts)
    {
        var blocks = parts.Select(p => new Block(p.Start) { End = p.Start + 0x10, Statements = [.. p.Statements] }).ToList();
        Block At(ulong start) => blocks.Single(b => b.Start == start);
        foreach (var block in blocks)
            foreach (var target in block.Statements[^1] switch { Jump j => [j.Target], Branch b => [b.Target, b.Fallthrough], _ => Array.Empty<ulong>() })
                MachineFunction.AddEdge(block, At(target));
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        return function;
    }

    private static Variable T(int index) => new(Storage.Temp(700 + index), 1);
    private static Expr Field(Expr root, int offset) => new Binary(BinOp.Add, root, Expr.C((ulong)offset, 64), 64);
    private static Branch If(Expr flag, ulong ready, ulong otherwise) => new(1, new Compare(Cond.Ne, flag, Expr.C(0, flag.Width)), ready, otherwise);
    private static Return Give(Variable value) => new(0x30) { Value = new Use(value, 64) };

    public static void Run(Assertions check, ProgramFacts facts)
    {
        var (initialize, slot) = (facts.Helpers.Helpers.Values.First(h => h.Kind == HelperKind.InitMetadata && facts.Code.RegionOf(h.Address) != CodeRegion.Managed).Address,
            facts.Usages.Slots.Values.First(s => s.Usage.Kind == UsageKind.StringLiteral).Address);
        var data = facts.Model.Image.Sections.First(s => (s.Flags & 1) != 0 && !s.Executable && s.Name != ".got");
        var flag = Expr.C(data.Address + 1, 64);
        var classes = facts.Model.Types.Where(t => !t.IsValueType && t.GenericParameters.Count == 0).Take(2).Select(t => new DefinitionRef(t, [])).ToArray();
        var (type, unrelated) = (classes[0], classes[1]);
        var layout = facts.RuntimeLayout;

        IdiomState State(MachineFunction function, MethodRef? self = null) => new(new IdiomRewriter(facts), function) { self = self };
        Call Metadata(ulong address = 0x10) => new(address, CallKind.Direct, Expr.C(initialize, 64)) { Arguments = [Expr.C(slot, 64)], Sources = [Storage.Gpr(0)] };
        Store Set(ulong value = 1) => new(0x12, flag, Expr.C(value, 8));
        Load Ready(DefinitionRef of) => new(Field(new Symbol(SymbolKind.Class, of), layout.ClassCctorFinishedOrNoCctor), 32);
        Call Construct(DefinitionRef of, ulong address = 0x14) => new(address, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.RunClassConstructor, of), Arguments = [new Symbol(SymbolKind.Class, of)] };
        Define Read(Variable into, ulong address) => new(address, into, new Load(Field(Self, 0x18), 64));
        void Kept(string name, MachineFunction function, bool expected, MethodRef? self = null) =>
            check.Equal(expected, State(function, self).CompleteArms(), $"完整臂 {name}");

        // 后面的代码复制到两臂，快路径复用守卫之前读到的值。
        var copied = Graph((0, [Read(Early, 0), If(new Load(flag, 8), 0x20, 0x10)]), (0x10, [Metadata(), Set(), Read(Late, 0x14), Give(Late)]), (0x20, [Give(Early)]));
        var state = State(copied);
        check.True(state.CompleteArms(), "完整臂 两臂各自做完其余的事");
        var statements = copied.Blocks.Single(b => b.Start == 0x10).Statements;
        check.True(statements.Last() is Return { Value: Use { Variable: var returned } } && returned == Late && copied.Blocks[0].NormalSuccessors.Single().Start == 0x10, "留下的是初始化一臂重新读取的值");
        check.True(!statements.OfType<Call>().Any() && statements.OfType<Nop>().Any(n => n.Guard == flag.Value) && state.Result.GuardSlots[flag.Value].SequenceEqual([slot]),
            "元数据初始化删去，原位留下带标志地址的标记，并登记初始化的槽");

        // 两个守卫共用一段初始化。
        var shared = Graph((0, [new Branch(0, new Use(new Variable(Storage.Gpr(1), 0), 1), 0x40, 0x50)]), (0x40, [If(new Load(flag, 8), 0x20, 0x10)]), (0x50, [If(new Load(flag, 8), 0x20, 0x10)]),
            (0x10, [Metadata(), Set(), new Jump(0x16, 0x20)]), (0x20, [new Return(0x20)]));
        Kept("两个守卫共用一段初始化", shared, true);
        check.True(shared.Blocks.Where(b => b.Start is 0x40 or 0x50).All(b => b.Statements[^1] is Jump), "共用初始化的两个守卫都只留完整臂");

        // 前一个守卫初始化之后标志已知，后一个守卫的条件是两处标志值的合流。
        var (before, set, both) = (new Variable(Storage.Gpr(9), 1), new Variable(Storage.Gpr(9), 2), new Variable(Storage.Gpr(9), 3));
        var second = Graph((0, [new Define(0, before, new Ir.Convert(ConvKind.ZeroExtend, new Load(flag, 8), 64)), If(new Use(before, 8), 0x20, 0x10)]),
            (0x10, [Metadata(), new Define(0x11, set, Expr.C(1, 64)), Set(), new Jump(0x16, 0x20)]), (0x20, [new Phi(0x20, both, [before, set]), If(new Use(both, 8), 0x40, 0x30)]),
            (0x30, [Metadata(0x30), Set(), new Jump(0x36, 0x40)]), (0x40, [new Return(0x40)]));
        var again = State(second);
        again.Normalize();
        check.True(!second.Blocks.SelectMany(b => b.Statements).Any(s => s is Store or Call or Branch), "同一标志的后一个守卫条件成了常量时一并去掉");

        // 尾递归变成的循环：回边上标志已知为 1。
        var (entered, back, looped) = (new Variable(Storage.Gpr(12), 1), new Variable(Storage.Gpr(12), 2), new Variable(Storage.Gpr(12), 3));
        Kept("循环回边上标志已知", Graph((0, [new Define(0, entered, new Ir.Convert(ConvKind.ZeroExtend, new Load(flag, 8), 64)), new Jump(1, 0x20)]),
            (0x20, [new Phi(0x20, looped, [entered, back]), If(new Use(looped, 8), 0x40, 0x30)]), (0x30, [Metadata(0x30), Set(), new Jump(0x36, 0x40)]),
            (0x40, [new Define(0x40, back, Expr.C(1, 64)), new Branch(0x41, new Compare(Cond.Eq, Self, Expr.C(0, 64)), 0x50, 0x20)]), (0x50, [new Return(0x50)])), true);
        // 合流和分支之间隔着一个直通的块；中间那块还能从别处进来时，合流的值就不一定是标志了。
        MachineFunction Apart(bool aside) => Graph((0, [new Define(0, entered, new Ir.Convert(ConvKind.ZeroExtend, new Load(flag, 8), 64)), new Branch(1, new Compare(Cond.Eq, Self, Expr.C(0, 64)), 0x10, 0x18)]),
            (0x10, [new Define(0x10, back, Expr.C(1, 64)), new Jump(0x11, 0x20)]), (0x18, [aside ? new Branch(0x18, new Use(new Variable(Storage.Gpr(1), 0), 1), 0x28, 0x20) : new Jump(0x18, 0x20)]),
            (0x20, [new Phi(0x20, looped, [back, entered]), new Jump(0x21, 0x28)]), (0x28, [If(new Use(looped, 8), 0x40, 0x30)]), (0x30, [Metadata(0x30), Set(), new Jump(0x36, 0x40)]), (0x40, [new Return(0x40)]));
        Kept("合流与分支之间隔着直通的块", Apart(false), true);
        Kept("反例：中间的块还有别的入口", Apart(true), false);
        // 标志早早读进寄存器，用它的守卫在别的分支与合流之后：值没有变，照旧是那个标志。
        MachineFunction Beyond(Expr read) => Graph((0, [new Define(0, entered, new Ir.Convert(ConvKind.ZeroExtend, read, 64)), new Branch(1, new Compare(Cond.Eq, Self, Expr.C(0, 64)), 0x10, 0x18)]),
            (0x10, [new Define(0x10, back, Expr.C(1, 64)), new Jump(0x11, 0x20)]), (0x18, [new Jump(0x18, 0x20)]),
            (0x20, [new Phi(0x20, looped, [back, entered]), new Branch(0x21, new Use(new Variable(Storage.Gpr(1), 0), 1), 0x24, 0x26)]), (0x24, [new Jump(0x24, 0x28)]), (0x26, [new Jump(0x26, 0x28)]),
            (0x28, [If(new Use(looped, 8), 0x40, 0x30)]), (0x30, [Metadata(0x30), Set(), new Jump(0x36, 0x40)]), (0x40, [new Return(0x40)]));
        Kept("合流与分支之间隔着别的分支与合流", Beyond(new Load(flag, 8)), true);
        Kept("反例：隔着别的合流，读的不是标志", Beyond(new Load(Field(Self, 0x18), 8)), false);

        // 中间的块里有效果时照样留在原处；类构造的标志在一条入边上已知为 1 时，隔着块也要求之前做过。
        var between = Apart(false);
        var effect = new Store(0x20, Field(Self, 0x10), Expr.C(5, 32));
        between.Blocks.Single(b => b.Start == 0x20).Statements.Insert(1, effect);
        Kept("合流与分支之间的块里有写入", between, true);
        check.True(between.Blocks.SelectMany(b => b.Statements).Contains(effect) && between.Blocks.Single(b => b.Start == 0x20).Predecessors.Count == 2, "只删去快路径，中间那块的写入还在");
        MachineFunction Split(params Stmt[] earlier) => Graph((0, [new Branch(0, new Use(new Variable(Storage.Gpr(1), 0), 1), 0x10, 0x18)]), (0x10, [new Define(0x10, T(24), Ready(type)), new Jump(0x11, 0x20)]),
            (0x18, [.. earlier, new Define(0x19, T(25), Expr.C(1, 32)), new Jump(0x1a, 0x20)]), (0x20, [new Phi(0x20, T(26), [T(24), T(25)]), new Jump(0x21, 0x28)]), (0x28, [If(new Use(T(26), 32), 0x40, 0x30)]),
            (0x30, [Construct(type, 0x30), new Jump(0x34, 0x40)]), (0x40, [new Return(0x40)]));
        Kept("类构造隔着直通的块：标志已知的入边之前没有做过初始化", Split(), false);
        Kept("类构造隔着直通的块：标志已知的入边之前做过初始化", Split(Construct(type, 0x18)), true);

        // 较早的版本先看有没有静态构造函数，再看执行过没有。
        MachineFunction Nested(DefinitionRef of, int offset, int mask) => Graph(
            (0, [new Branch(0, new Compare(Cond.Ne, new Binary(BinOp.And, new Load(Field(new Symbol(SymbolKind.Class, of), offset), 8), Expr.C((ulong)mask, 8), 8), Expr.C(0, 8)), 0x8, 0x20)]),
            (0x8, [If(Ready(type), 0x20, 0x10)]), (0x10, [Construct(type), new Jump(0x18, 0x20)]), (0x20, [new Return(0x20)]));
        bool Settles(MachineFunction function, bool tests)
        {
            var early = new ProgramFacts(facts.Base with { RuntimeLayout = layout with { ClassInitTestsHasCctor = tests ? 1 : 0 } });
            var state = new IdiomState(new IdiomRewriter(early), function);
            while (state.CompleteArms()) { }
            return !function.Blocks.SelectMany(b => b.Statements).Any(s => s is Branch) && function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Count() == 1;
        }
        var (flagAt, flagBit) = (layout.ClassHasCctor, layout.ClassHasCctorMask);
        check.True(Settles(Nested(type, flagAt, flagBit), true), "先看有没有静态构造函数的两层检查合成一次初始化");
        check.True(!Settles(Nested(type, flagAt, flagBit), false), "只看完成标志的版本里，外面一层是普通判断");
        check.True(!Settles(Nested(type, flagAt, flagBit * 2), true), "测的是位域里别的位");
        check.True(!Settles(Nested(unrelated, flagAt, flagBit), true), "两层看的不是同一个类");

        // 另一条入边上是两次读取之差，不是已知的标志。
        Load Counter() => new(Field(Self, 0x18), 64);
        Kept("另一条入边上是两次读取之差", Graph((0, [new Branch(0, new Use(new Variable(Storage.Gpr(1), 0), 1), 0x10, 0x18)]),
            (0x10, [new Define(0x10, entered, new Ir.Convert(ConvKind.ZeroExtend, new Load(flag, 8), 64)), new Jump(0x11, 0x20)]),
            (0x18, [new Define(0x18, Early, Counter()), new Define(0x19, Late, Counter()), new Define(0x1a, back, new Binary(BinOp.Sub, new Use(Late, 64), new Use(Early, 64), 64)), new Jump(0x1b, 0x20)]),
            (0x20, [new Phi(0x20, looped, [entered, back]), If(new Use(looped, 8), 0x40, 0x30)]), (0x30, [Metadata(0x30), Set(), new Jump(0x36, 0x40)]), (0x40, [new Return(0x40)])), false);

        // il2cpp_rgctx_is_initialized 的守卫里先初始化元数据。
        var method = new Use(new Variable(Storage.Gpr(1), 0), 64);
        Kept("方法 RGCTX 的守卫里带元数据初始化", Graph((0, [If(new Load(Field(method, layout.MethodRgctxData), 64), 0x20, 0x10)]),
            (0x10, [Metadata(), new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.InitMethodRgctx, null), Arguments = [method] }, new Jump(0x16, 0x20)]), (0x20, [new Return(0x20)])), true);

        // 初始化调用所在的块顺次落入下一块，末尾没有跳转语句。
        var (start, call, onward, end) = (new Block(0) { Statements = [If(Ready(type), 0x20, 0x10)] }, new Block(0x10) { Statements = [Construct(type)] },
            new Block(0x18) { Statements = [Read(Late, 0x18)] }, new Block(0x20) { Statements = [new Return(0x20)] });
        var falling = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [start, call, onward, end] };
        MachineFunction.AddEdge(start, end);
        MachineFunction.AddEdge(start, call);
        MachineFunction.AddEdge(call, onward);
        MachineFunction.AddEdge(onward, end);
        falling.Renumber();
        Kept("初始化之后顺次落入下一块", falling, true);
        check.True(start.Statements is [Call { Op.Kind: OpKind.RunClassConstructor }, Define { Target: var kept }] && kept == Late, "并回守卫所在的块时初始化调用和后面的读取都在");

        MachineFunction Constructor(Stmt[] slow, DefinitionRef? flagOf = null) =>
            Graph((0, [Read(Early, 0), If(Ready(flagOf ?? type), 0x20, 0x10)]), (0x10, slow), (0x20, [new Phi(0x20, Joined, [Early, Late]), Give(Joined)]));
        Kept("类构造", Constructor([Construct(type), Read(Late, 0x16), new Jump(0x18, 0x20)]), true);
        Kept("在类自己的静态构造函数里", Constructor([Construct(type), Read(Late, 0x16), new Jump(0x18, 0x20)]), true,
            new MethodRef(new MethodDef { Index = -1, Owner = type.Definition, Name = ".cctor", Token = 0, Attributes = MethodAttributes.Static, ImplAttributes = 0, Slot = -1, ReturnType = type, Address = 0 }, [], []));

        // 反例
        var write = new Store(0x11, Expr.C(0x20, 64), Expr.C(1, 32));
        Kept("到达操作之前有写入", Constructor([write, Construct(type), Read(Late, 0x16), new Jump(0x18, 0x20)]), false);
        Kept("操作的主体与标志不是同一个类", Constructor([Construct(unrelated), Read(Late, 0x16), new Jump(0x18, 0x20)]), false);
        Kept("中途另有出口", Graph((0, [If(Ready(type), 0x20, 0x10)]), (0x10, [new Branch(0x10, new Compare(Cond.Eq, Self, Expr.C(0, 64)), 0x20, 0x30)]),
            (0x30, [Construct(type), new Jump(0x31, 0x20)]), (0x20, [new Return(0x20)])), false);
        Kept("普通字节写过别的值", Graph((0, [If(new Load(flag, 8), 0x20, 0x10)]), (0x10, [Metadata(), Set(), new Jump(0x16, 0x20)]), (0x20, [new Store(0x20, flag, Expr.C(2, 8)), new Return(0x21)])), false);
        Kept("初始化一臂汇合之前另有写入", Constructor([Construct(type), write, Read(Late, 0x16), new Jump(0x18, 0x20)]), false);
        Kept("两边合流成不同的常量", Graph((0, [new Define(0, Early, Expr.C(1, 64)), If(Ready(type), 0x20, 0x10)]), (0x10, [Construct(type), new Define(0x16, Late, Expr.C(2, 64)), new Jump(0x18, 0x20)]),
            (0x20, [new Phi(0x20, Joined, [Early, Late]), Give(Joined)])), false);
        Kept("没有准备操作的普通判断", Graph((0, [If(Ready(type), 0x20, 0x10)]), (0x10, [Read(Late, 0x10), new Jump(0x18, 0x20)]), (0x20, [new Return(0x20)])), false);

        // 同一字段隔着调用读两次，不是同一个值：相减、异或之后的判断两侧都走得到。
        foreach (var (name, joined) in new (string, Func<Expr, Expr, Expr>)[]
        {
            ("相减", (a, b) => new Compare(Cond.Sgt, new Binary(BinOp.Sub, a, b, 32), Expr.C(0, 32))),
            ("异或后取位", (a, b) => new Compare(Cond.Ne, new Binary(BinOp.And, new Binary(BinOp.Xor, a, b, 32), Expr.C(8, 32), 32), Expr.C(0, 32))),
            ("先存进变量再相减", (a, b) => new Compare(Cond.Ne, new Use(Joined, 32), Expr.C(0, 32))),
        })
        {
            Load Position() => new(Field(Self, 0x18), 32);
            var twice = Graph((0, [new Define(0, Early, new Ir.Convert(ConvKind.ZeroExtend, Position(), 64)), new Call(1, CallKind.Direct, Expr.C(0x9000, 64)) { Arguments = [Self], Sources = [Storage.Gpr(0)] },
                new Define(2, Late, new Ir.Convert(ConvKind.ZeroExtend, Position(), 64)), new Define(3, Joined, new Ir.Convert(ConvKind.ZeroExtend, new Binary(BinOp.Sub, new Use(Late, 32), new Use(Early, 32), 32), 64)),
                new Branch(4, joined(new Use(Late, 32), new Use(Early, 32)), 0x10, 0x20)]), (0x10, [new Return(0x10)]), (0x20, [new Return(0x20)]));
            Kept($"同一字段隔着调用读两次，{name}", twice, false);
            check.True(twice.Blocks[0].NormalSuccessors.Count() == 2, $"同一字段隔着调用读两次，{name}后的分支保留");
        }
        // 两条入边上都是两次读取之差：每条边单独看也不是 0，合流之后更不是。
        var (a1, b1, a2, b2, d1, d2, both0) = (T(1), T(2), T(3), T(4), T(5), T(6), T(7));
        Stmt[] Difference(ulong at, Variable a, Variable b, Variable d) => [new Define(at, a, new Load(Field(Self, 0x18), 64)), new Call(at + 1, CallKind.Direct, Expr.C(0x9000, 64)),
            new Define(at + 2, b, new Load(Field(Self, 0x18), 64)), new Define(at + 3, d, new Binary(BinOp.Sub, new Use(b, 64), new Use(a, 64), 64)), new Jump(at + 4, 0x30)];
        var merged = Graph((0, [new Branch(0, new Use(new Variable(Storage.Gpr(1), 0), 1), 0x10, 0x20)]), (0x10, Difference(0x10, a1, b1, d1)), (0x20, Difference(0x20, a2, b2, d2)),
            (0x30, [new Phi(0x30, both0, [d1, d2]), new Branch(0x31, new Compare(Cond.Sgt, new Use(both0, 64), Expr.C(0, 64)), 0x40, 0x50)]), (0x40, [new Return(0x40)]), (0x50, [new Return(0x50)]));
        Kept("两条入边都是两次读取之差的合流", merged, false);
        var probe = State(merged);
        check.True(probe.defs.Raw(both0) is null && probe.defs.Expand(new Use(both0, 64)) is Use, "各入边的读取互相抵消时，合流不记成常量");
        // 同一个合流值本来就是同一个纯表达式时照常合并。
        var (p1, p2, same) = (T(8), T(9), T(10));
        var plain = State(Graph((0, [new Branch(0, new Use(new Variable(Storage.Gpr(1), 0), 1), 0x10, 0x20)]), (0x10, [new Define(0x10, p1, new Binary(BinOp.Add, Self, Expr.C(8, 64), 64)), new Jump(0x11, 0x30)]),
            (0x20, [new Define(0x20, p2, new Binary(BinOp.Add, Self, Expr.C(8, 64), 64)), new Jump(0x21, 0x30)]), (0x30, [new Phi(0x30, same, [p1, p2]), Give(same)])));
        check.Equal((Expr)new Binary(BinOp.Add, Self, Expr.C(8, 64), 64), plain.defs.Expand(new Use(same, 64)), "各入边是同一个纯表达式时照常合并");

        // 标志的合流里混进别的读取之差。
        var (f1, f2, joinedFlag, w1, w2) = (T(11), T(12), T(13), T(14), T(15));
        MachineFunction Mixed(bool extra) => Graph((0, [new Define(0, w1, new Load(Field(Self, 0x18), 8)), new Define(1, w2, new Load(Field(Self, 0x18), 8)), new Branch(2, new Use(new Variable(Storage.Gpr(1), 0), 1), 0x10, 0x18)]),
            (0x10, [new Define(0x10, f1, new Load(flag, 8)), new Jump(0x11, 0x20)]), (0x18, [new Define(0x18, f2, new Load(flag, 8)), new Jump(0x19, 0x20)]),
            (0x20, [new Phi(0x20, joinedFlag, [f1, f2]), If(extra ? new Binary(BinOp.Or, new Use(joinedFlag, 8), new Binary(BinOp.Sub, new Use(w2, 8), new Use(w1, 8), 8), 8) : new Use(joinedFlag, 8), 0x40, 0x30)]),
            (0x30, [Metadata(0x30), Set(), new Jump(0x36, 0x40)]), (0x40, [new Return(0x40)]));
        Kept("各入边分别读标志", Mixed(false), true);
        Kept("标志的合流或上两次读取之差", Mixed(true), false);

        // 未知值与内建值来历相同也不是同一个值。
        foreach (var (name, unknown) in new (string, Func<int, Expr>)[] { ("未知值", _ => new Unknown("r1 被调用破坏", 64)), ("内建值", _ => new Intrinsic("eh_selector", [], 64)) })
        {
            var (u1, u2) = (T(16), T(17));
            Stmt[] Two(Expr condition) => [new Define(0, u1, unknown(0)), new Define(1, u2, unknown(1)), new Branch(2, condition, 0x20, 0x10)];
            var difference = new Binary(BinOp.Sub, new Use(u2, 64), new Use(u1, 64), 64);
            Kept($"两个来历相同的{name}之差", Graph((0, Two(new Compare(Cond.Ne, difference, Expr.C(0, 64)))), (0x10, [new Return(0x10)]), (0x20, [new Return(0x20)])), false);
            Kept($"标志或上两个{name}之差", Graph((0, Two(new Compare(Cond.Ne, new Binary(BinOp.Or, new Load(flag, 8), new Ir.Convert(ConvKind.Truncate, difference, 8), 8), Expr.C(0, 8)))),
                (0x10, [Metadata(), Set(), new Jump(0x16, 0x20)]), (0x20, [new Return(0x20)])), false);
        }

        // 只读写入的低位时是常量；读到其余的位就不是。
        foreach (var width in new[] { 8, 16 })
        {
            var partial = T(18);
            Kept($"读部分写的低 {width} 位", Graph((0, [new Define(0, partial, new Insert(new Unknown("r1 被调用破坏", 64), Expr.C(1, 8), 0)), new Branch(1, new Compare(Cond.Ne, new Use(partial, width), Expr.C(0, width)), 0x20, 0x10)]),
                (0x10, [new Return(0x10)]), (0x20, [new Return(0x20)])), width == 8);
        }

        // 定义链超过展开上限时停在变量上，不当成常量，也不当成标志。
        foreach (var steps in new[] { 4, 20 })
        {
            Stmt[] Chain(Expr seed, int width) => [new Define(0, T(30), seed), .. Enumerable.Range(1, steps).Select(k => new Define(0, T(30 + k), new Binary(BinOp.Xor, new Use(T(29 + k), width), Expr.C((ulong)(k == steps ? 0 : 0x40), width), width)))];
            Kept($"{steps} 步定义链算出的常量", Graph((0, [.. Chain(Expr.C(0, 64), 64), new Branch(1, new Compare(Cond.Ne, new Use(T(30 + steps), 64), Expr.C(0, 64)), 0x20, 0x10)]), (0x10, [new Return(0x10)]), (0x20, [new Return(0x20)])), steps == 4);
            Kept($"{steps} 步定义链之后的标志", Graph((0, [new Define(0, T(30), new Load(flag, 8)), .. Enumerable.Range(1, steps).Select(k => new Define(0, T(30 + k), new Ir.Convert(ConvKind.ZeroExtend, new Use(T(29 + k), 8), 64))),
                If(new Use(T(30 + steps), 8), 0x20, 0x10)]), (0x10, [Metadata(), Set(), new Jump(0x16, 0x20)]), (0x20, [new Return(0x20)])), steps == 4);
        }

        // 守卫认出来之前，初始化调用已按槽符号处理成标记。
        var noted = State(Graph((0, [If(new Load(flag, 8), 0x20, 0x10)]), (0x10, [new Nop(0x10, "InitMetadata") { Slots = [slot] }, Set(), new Jump(0x16, 0x20)]), (0x20, [new Return(0x20)])));
        check.True(noted.CompleteArms() && noted.Result.GuardSlots[flag.Value].SequenceEqual([slot]), "初始化调用已换成标记时仍是守卫，槽照常登记");

        // 继承检查的结果给后面同一个对象的重复比较用；字段隔着调用再读一次，可以是另一个对象。
        foreach (var reread in new[] { false, true })
        {
            Expr Class(Variable pointer, int offset) => Field(new Use(pointer, 64), offset);
            var symbol = new Symbol(SymbolKind.Class, type);
            var subject = reread ? T(10) : T(1);
            var graph = Graph((0, [new Define(0, T(1), new Load(Field(Self, 0x18), 64)), new Define(1, T(2), new Load(new Use(T(1), 64), 64)), new Define(2, T(3), new Load(Class(T(2), layout.ClassTypeHierarchyDepth), 8)),
                    new Branch(3, new Compare(Cond.Ult, new Use(T(3), 8), new Load(Field(symbol, layout.ClassTypeHierarchyDepth), 8)), 0x40, 0x10)]),
                (0x10, [new Define(0x10, T(4), new Load(Class(T(2), layout.ClassTypeHierarchy), 64)), new Define(0x11, T(5), new Load(Class(T(4), 0x10), 64)), new Branch(0x12, new Compare(Cond.Ne, new Use(T(5), 64), symbol), 0x40, 0x20)]),
                (0x20, [new Call(0x20, CallKind.Direct, Expr.C(0x9000, 64)) { Arguments = [Self], Sources = [Storage.Gpr(0)] }, new Define(0x21, T(10), new Load(Field(Self, 0x18), 64)),
                    new Define(0x22, T(6), new Load(new Use(subject, 64), 64)), new Define(0x23, T(7), new Load(Class(T(6), layout.ClassTypeHierarchy), 64)), new Define(0x24, T(8), new Load(Class(T(7), 0x10), 64)),
                    new Define(0x25, T(9), new Select(new Compare(Cond.Eq, new Use(T(8), 64), symbol), new Use(subject, 64), Expr.C(0, 64), 64)), Give(T(9))]),
                (0x40, [new Return(0x40)]));
            check.True(State(graph).TypeChecks(), "继承检查 认出两次比较");
            var picked = (Select)graph.Blocks.SelectMany(b => b.Statements).OfType<Define>().Single(d => d.Target == T(9)).Value;
            check.Equal(reread, picked.Condition is Compare { Left: Use { Variable: var tested } } && tested == T(8), reread ? "继承检查 重新读出的对象不用前一次的结果" : "继承检查 同一个对象用前一次的结果");
        }
        // 只写 1 的普通字节：没有元数据初始化。
        Kept("只写 1 的普通字节", Graph((0, [If(new Load(flag, 8), 0x20, 0x10)]), (0x10, [Set(), new Return(0x13) { Value = Expr.C(2, 64) }]), (0x20, [new Return(0x20) { Value = Expr.C(1, 64) }])), false);
        // 两个守卫条件里混进别的读取。
        Kept("条件里还有别的读取", Graph((0, [new Define(0, Early, new Load(Field(Self, 0x18), 8)), new Define(1, Late, new Load(Field(Self, 0x18), 8)),
            new Branch(2, new Compare(Cond.Ne, new Binary(BinOp.Or, new Load(flag, 8), new Binary(BinOp.Sub, new Use(Late, 8), new Use(Early, 8), 8), 8), Expr.C(0, 8)), 0x20, 0x10)]),
            (0x10, [Metadata(), Set(), new Jump(0x16, 0x20)]), (0x20, [new Return(0x20)])), false);
        // 元数据初始化的返回值留在寄存器里，被签名未知的调用带着。
        var leftover = new Variable(Storage.Gpr(0), 7);
        var carried = Graph((0, [If(new Load(flag, 8), 0x20, 0x10)]), (0x10, [Metadata() with { Results = [Storage.Gpr(0)], Defines = [leftover] }, Set(),
            new Call(0x14, CallKind.Indirect, new Load(Self, 64)) { Arguments = [new Use(leftover, 64)], Sources = [Storage.Gpr(0)] }, new Return(0x16)]),
            (0x20, [new Call(0x20, CallKind.Indirect, new Load(Self, 64)) { Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64)], Sources = [Storage.Gpr(0)] }, new Return(0x22)]));
        var carrying = State(carried);
        check.True(carrying.CompleteArms(), "完整臂 初始化的返回值只被签名未知的调用带着");
        carrying.Cleanup();
        check.Equal("", string.Join("；", carrying.Result.Errors), "删去初始化之后引用它的地方仍有定义");
        // 字段恰好在 MethodInfo.rgctx 的偏移处：普通判空不记拒绝。
        var ordinary = State(Graph((0, [If(new Load(Field(Self, layout.MethodRgctxData), 64), 0x20, 0x10)]), (0x10, [new Call(0x10, CallKind.Direct, Expr.C(0x9000, 64)), new Jump(0x11, 0x20)]), (0x20, [new Return(0x20)])));
        check.True(!ordinary.CompleteArms() && ordinary.Result.Rejections.Count == 0, "普通字段的判空不记完整臂的拒绝");

        // 类构造运行静态构造函数：标志已知为 1 的入边，之前必须做过同一个类的初始化。
        var (known, chosen, some) = (T(20), T(21), new Use(new Variable(Storage.Gpr(1), 0), 1));
        Block Block(MachineFunction function, ulong at) => function.Blocks.Single(b => b.Start == at);
        MachineFunction Entered(ulong constant, params Stmt[] earlier) => Graph((0, [new Branch(0, some, 0x10, 0x18)]), (0x10, [new Define(0x10, T(22), Ready(type)), new Jump(0x11, 0x20)]),
            (0x18, [.. earlier, new Define(0x19, known, Expr.C(constant, 32)), new Jump(0x1a, 0x20)]), (0x20, [new Phi(0x20, chosen, [T(22), known]), If(new Use(chosen, 32), 0x40, 0x30)]),
            (0x30, [Construct(type, 0x30), new Jump(0x34, 0x40)]), (0x40, [new Return(0x40)]));
        Kept("类构造：另一条入边标志已知，之前没有做过初始化", Entered(1), false);
        Kept("类构造：另一条入边标志已知，之前做过同一个类的初始化", Entered(1, Construct(type, 0x18)), true);
        Kept("类构造：另一条入边标志已知，之前做的是别的类的初始化", Entered(1, Construct(unrelated, 0x18)), false);
        Kept("类构造：另一条入边标志已知为 0，本来就要初始化", Entered(0), true);
        MachineFunction Again(bool thrown)
        {
            var graph = Graph((0, [new Define(0, T(22), Ready(type)), new Jump(1, 0x20)]), (0x20, [new Phi(0x20, chosen, [T(22), known]), If(new Use(chosen, 32), 0x40, 0x30)]),
                (0x30, [Construct(type, 0x30), new Jump(0x34, 0x40)]), (0x40, [new Branch(0x41, some, 0x50, 0x48)]),
                (0x48, [new Define(0x48, known, Expr.C(1, 32)), new Jump(0x49, 0x20)]), (0x50, [new Return(0x50)]));
            if (!thrown) return graph;
            // 只有初始化抛出时才绕回来。
            var (leaving, pad) = (Block(graph, 0x40), Block(graph, 0x48));
            pad.IsLandingPad = true;
            MachineFunction.AttachHandler(Block(graph, 0x30), pad);
            leaving.Statements[^1] = new Jump(0x41, 0x50);
            MachineFunction.RemoveEdge(leaving, pad);
            graph.Renumber();
            return graph;
        }
        Kept("类构造：循环的回边上标志已知，每次都先经过守卫", Again(false), true);
        Kept("类构造：初始化抛出之后绕回来，标志却当作已知", Again(true), false);

        // 汇合之前的效果只放过认识的无效果语句，对应的调用与返回也要对得上。
        foreach (var (name, extra) in new (string, Stmt)[]
        {
            ("带内存序的写入", new OrderedAccess(0x15, Field(Self, 0x18), 32, MemoryOrder.Release, Expr.C(1, 32), null)), ("屏障", new Fence(0x15, default, "dmb")),
            ("陷阱", new Trap(0x15, "brk")), ("不认识的指令", new Opaque(0x15, "?")),
        })
            Kept($"初始化一臂到汇合处之前多一处{name}", Graph((0, [If(Ready(type), 0x20, 0x10)]), (0x10, [Construct(type), extra, new Jump(0x18, 0x20)]), (0x20, [new Return(0x20)])), false);
        MachineFunction Twice(Expr fast, Expr complete, bool leaving) => Graph((0, [If(Ready(type), 0x20, 0x10)]),
            (0x10, [Construct(type), .. leaving ? [] : new Stmt[] { Passing(0x15, complete) }, leaving ? new Return(0x18) { Pieces = [new(0, complete)] } : new Return(0x18)]),
            (0x20, [.. leaving ? [] : new Stmt[] { Passing(0x20, fast) }, leaving ? new Return(0x28) { Pieces = [new(0, fast)] } : new Return(0x28)]));
        Call Passing(ulong at, Expr value) => new(at, CallKind.Indirect, new Load(Self, 64)) { Arguments = [value], Sources = [Storage.Gpr(0)] };
        var (one, other) = (new Use(new Variable(Storage.Gpr(2), 0), 64), new Use(new Variable(Storage.Gpr(3), 0), 64));
        foreach (var leaving in new[] { false, true })
        {
            var name = leaving ? "返回值" : "实参";
            Kept($"两臂各自走到函数结束，{name}相同", Twice(one, one, leaving), true);
            Kept($"两臂各自走到函数结束，{name}是不同的入参", Twice(one, other, leaving), false);
            Kept($"两臂各自走到函数结束，{name}是不同的常量", Twice(Expr.C(1, 64), Expr.C(2, 64), leaving), false);
            Kept($"两臂各自走到函数结束，{name}是同一个对象的不同字段", Twice(new Load(Field(one, 8), 64), new Load(Field(one, 16), 64), leaving), false);
            Kept($"两臂各自走到函数结束，初始化一臂的{name}说不准", Twice(one, new Unknown("被调用破坏", 64), leaving), true);
        }

        // this.b = this.a 之后接守卫，再用 this.b：快路径用刚写入的值，完整臂重新读。
        foreach (var added in new ulong[] { 0, 8 })
        {
            Expr Written() => added == 0 ? new Load(Field(one, 8), 64) : new Binary(BinOp.Add, new Load(Field(one, 8), 64), Expr.C(added, 64), 64);
            var stored = Twice(Written(), new Load(Field(one, 16), 64), false);
            stored.EntryBlock.Statements.Insert(0, new Store(0, Field(one, 16), Written()));
            Kept($"写入之后一臂用写入的值、另一臂重新读{(added == 0 ? "" : "，写入的值另加了常量")}", stored, true);
        }

        Kept("初始化是函数末尾的尾调用，另一臂直接返回", Graph((0, [If(Ready(type), 0x20, 0x10)]), (0x10, [Construct(type) with { Kind = CallKind.Tail }]), (0x20, [new Return(0x20)])), true);
    }

    /// <summary>if (o != null) 检查 o 的类型; 用到 o：合流处补一条转换。拆分每轮都会再来一次，不能一条接一条地补。</summary>
    internal static void MergedReferenceCast(Assertions check, ProgramFacts facts)
    {
        var type = new DefinitionRef(facts.Model.Types.First(t => !t.IsValueType && !t.IsInterface && (t.Attributes & TypeAttributes.Sealed) != 0 && t.GenericParameters.Count == 0), []);
        Call Take(ulong at) => new(at, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NullCheck, null), Arguments = [Self] };
        var function = Graph((0, [new Branch(0, new Compare(Cond.Eq, Self, Expr.C(0, 64)), 0x20, 0x10)]),
            (0x10, [new Define(0x10, Early, new Load(Self, 64)), new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.ThrowIf, "System.InvalidCastException"), Arguments = [new Compare(Cond.Ne, new Use(Early, 64), new Symbol(SymbolKind.Class, type))] }, new Jump(0x18, 0x20)]),
            (0x20, [Take(0x20), new Return(0x24)]));
        var join = function.Blocks.Single(b => b.Start == 0x20);
        for (var round = 0; round < 3; round++)
        {
            // 后几轮拆分复制出来的语句又用到原对象。
            if (round > 0) join.Statements.Insert(join.Statements.Count - 1, Take(0x22));
            new IdiomState(new IdiomRewriter(facts), function).CheckedReferenceValues();
            var casts = join.Statements.OfType<Call>().Where(c => c.Op?.Kind == OpKind.IsInst).ToArray();
            check.True(casts is [{ Arguments: [Use { Variable: var source }], Defines: [var cast] }] && source == ((Use)Self).Variable
                && join.Statements.OfType<Call>().Where(c => c.Op?.Kind == OpKind.NullCheck).All(c => c.Arguments is [Use { Variable: var used }] && used == cast),
                $"合流处只补一条转换，后来的使用也换过去（第 {round + 1} 轮）");
        }
    }
}

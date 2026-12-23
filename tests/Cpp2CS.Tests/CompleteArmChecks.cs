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
        // 只写 1 的普通字节：没有元数据初始化。
        Kept("只写 1 的普通字节", Graph((0, [If(new Load(flag, 8), 0x20, 0x10)]), (0x10, [Set(), new Return(0x13) { Value = Expr.C(2, 64) }]), (0x20, [new Return(0x20) { Value = Expr.C(1, 64) }])), false);
        // 两个守卫条件里混进别的读取。
        Kept("条件里还有别的读取", Graph((0, [new Define(0, Early, new Load(Field(Self, 0x18), 8)), new Define(1, Late, new Load(Field(Self, 0x18), 8)),
            new Branch(2, new Compare(Cond.Ne, new Binary(BinOp.Or, new Load(flag, 8), new Binary(BinOp.Sub, new Use(Late, 8), new Use(Early, 8), 8), 8), Expr.C(0, 8)), 0x20, 0x10)]),
            (0x10, [Metadata(), Set(), new Jump(0x16, 0x20)]), (0x20, [new Return(0x20)])), false);
        // 元数据初始化的返回值留在寄存器里，被签名未知的调用带着。
        var leftover = new Variable(Storage.Gpr(0), 7);
        var carried = Graph((0, [If(new Load(flag, 8), 0x20, 0x10)]), (0x10, [Metadata() with { Results = [Storage.Gpr(0)], Defines = [leftover] }, Set(),
            new Call(0x14, CallKind.Indirect, new Load(Self, 64)) { Arguments = [new Use(leftover, 64)], Sources = [Storage.Gpr(0)] }, new Return(0x16)]), (0x20, [new Return(0x20)]));
        var carrying = State(carried);
        check.True(carrying.CompleteArms(), "完整臂 初始化的返回值只被签名未知的调用带着");
        carrying.Cleanup();
        check.Equal("", string.Join("；", carrying.Result.Errors), "删去初始化之后引用它的地方仍有定义");
        // 字段恰好在 MethodInfo.rgctx 的偏移处：普通判空不记拒绝。
        var ordinary = State(Graph((0, [If(new Load(Field(Self, layout.MethodRgctxData), 64), 0x20, 0x10)]), (0x10, [new Call(0x10, CallKind.Direct, Expr.C(0x9000, 64)), new Jump(0x11, 0x20)]), (0x20, [new Return(0x20)])));
        check.True(!ordinary.CompleteArms() && ordinary.Result.Rejections.Count == 0, "普通字段的判空不记完整臂的拒绝");

        // 初始化抛出时没有完成：标志在正常返回之后已知，在异常处理里仍未知。
        var (seen, caught) = (new Variable(Storage.Gpr(10), 1), new Variable(Storage.Gpr(11), 1));
        var body = new Block(0) { End = 0x10, Statements = [Construct(type, 0), new Jump(1, 0x10)] };
        var after = new Block(0x10) { End = 0x20, Statements = [new Define(0x10, seen, Ready(type)), new Return(0x11) { Value = new Use(seen, 32) }] };
        var handler = new Block(0x20) { End = 0x30, IsLandingPad = true, Statements = [new Define(0x20, caught, Ready(type)), new Return(0x21) { Value = new Use(caught, 32) }] };
        var guarded = new MachineFunction { Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default), Blocks = [body, after, handler] };
        MachineFunction.AddEdge(body, after);
        MachineFunction.AttachHandler(body, handler);
        guarded.Renumber();
        ClassInitializationFacts.Run(guarded, layout);
        check.True(after.Statements[0] is Define { Value: Const { Value: 1 } } && handler.Statements[0] is Define { Value: Load }, "try 里的类构造只对正常返回之后成立");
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

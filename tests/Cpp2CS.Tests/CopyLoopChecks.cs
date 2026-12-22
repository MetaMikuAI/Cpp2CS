using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Tests;

/// <summary>定长复制循环的展开，与栈帧、结果缓冲区的定长清零。</summary>
internal static class CopyLoopChecks
{
    private static readonly Variable Source = new(Storage.Gpr(3), 0), Destination = new(Storage.Gpr(1), 0), Count = new(Storage.Gpr(8), 0);

    public static void Run(Assertions check)
    {
        var plain = Copied(new());
        check.True(plain is { Loops: false, Valid: true } && plain.Pieces.SequenceEqual([(0L, 0L), (16, 16), (32, 32), (48, 48), (64, 64), (80, 80)]),
            "次数为常量的复制循环逐轮展开，读写按原来的次序落在起点加常量上");
        check.True(plain.After == (96, 96), "循环之后的指针是最后一轮前进之后的值");
        check.True(Copied(new() { Rounds = Expr.C(1, 64) }) is { Loops: false, Pieces.Count: 2 }, "只执行一轮时展开一次");
        (string Name, Shape Shape)[] kept =
        [
            ("次数不是常量", new() { Rounds = new Use(Count, 64) }),
            ("次数超过上限", new() { Rounds = Expr.C(65, 64) }),
            ("展开后的字节超过上限", new() { Extra = 14, Rounds = Expr.C(40, 64) }),
            ("写入偏移与读取偏移不同", new() { ReadShift = 8 }),
            ("每轮写入的字节不连续", new() { SecondOffset = 24 }),
            ("目的指针前进的字节与每轮搬运的字节不同", new() { DestinationStep = 48 }),
            ("来源指针前进的字节与每轮搬运的字节不同", new() { SourceStep = 48 }),
            ("两次写入经过不同的指针", new() { OtherDestination = true }),
            ("两次读取经过不同的指针", new() { OtherSource = true }),
            ("循环体里另有读取", new() { ExtraLoad = true }),
            ("循环体是异常处理的入口", new() { Landing = true }),
            ("写入的不是读出的原值", new() { Changed = true }),
            ("循环体内有调用", new() { Calls = true }),
            ("循环在受保护区域内", new() { Protected = true }),
            ("循环的出口同时是它的异常处理块", new() { ExitHandles = true }),
        ];
        check.True(Copied(new() { Extra = 14 }) is { Loops: false, Pieces.Count: 48 }, "每轮搬运的块数不限，只限展开后的总字节");
        foreach (var (name, shape) in kept) check.True(Copied(shape) is { Loops: true }, $"反例：{name}时保留循环");

        int Cleared(Expr start, Storage? buffer)
        {
            var block = new Block(0) { Statements = [new Call(0, CallKind.Direct, Expr.C(0x40, 64)) { Op = new(OpKind.Import, "memset"), Arguments = [start, Expr.C(0, 32), Expr.C(24, 64)] }, new Return(4)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [block] };
            var id = 900;
            ConstantMemoryNormalizer.Run(function, () => new(Storage.Temp(id++), 1), buffer);
            return block.Statements.OfType<Store>().Count(s => s.Value is Const { Value: 0 });
        }
        check.Equal(3, Cleared(new Use(Destination, 64), Storage.Gpr(1)), "结果缓冲区的定长清零展开为写入");
        check.Equal(3, Cleared(new FrameAddress(-32), null), "栈帧的定长清零展开为写入");
        check.True(Cleared(new Use(Source, 64), Storage.Gpr(1)) == 0 && Cleared(new Use(Destination, 64), null) == 0, "反例：其他指针指向的内存不展开");
    }

    private sealed record Shape
    {
        public Expr Rounds { get; init; } = Expr.C(3, 64);
        public long ReadShift { get; init; }
        public long SecondOffset { get; init; } = 16;
        public ulong DestinationStep { get; init; } = 32;
        public ulong SourceStep { get; init; } = 32;
        /// <summary>每轮在前两块之后再搬运的 16 字节块数。</summary>
        public int Extra { get; init; }
        public bool OtherDestination { get; init; }
        public bool OtherSource { get; init; }
        public bool ExtraLoad { get; init; }
        public bool Landing { get; init; }
        public bool ExitHandles { get; init; }
        public bool Changed { get; init; }
        public bool Calls { get; init; }
        public bool Protected { get; init; }
    }

    private sealed record Outcome(bool Loops, bool Valid, List<(long To, long From)> Pieces, (long, long)? After);

    /// <summary>每轮用两次 16 字节读写搬运 32 字节，指针先前进再以负偏移访问，与编译器生成的形态相同；循环后各取一次两个指针。</summary>
    private static Outcome Copied(Shape shape)
    {
        static Variable V(int id, int width = 64) => new(Storage.Temp(id) with { StackWidth = width }, 1);
        static Expr Plus(Variable v, long offset) => new Binary(BinOp.Add, new Use(v, 64), Expr.C(unchecked((ulong)offset), 64), 64);
        var (to, from, left, to2, from2, left2, first, second) = (V(1), V(2), V(3), V(4), V(5), V(6), V(7, 128), V(8, 128));
        var (other, other2) = (V(9), V(10));
        var (moved, read) = (shape.DestinationStep + 16 * (ulong)shape.Extra, shape.SourceStep + 16 * (ulong)shape.Extra);
        var entry = new Block(0) { Statements = [new Define(0, V(0), shape.Rounds), new Jump(0, 16)] };
        var body = new Block(16) { Statements = [
            new Phi(16, to, [Destination, to2]), new Phi(16, from, [Source, from2]), new Phi(16, left, [V(0), left2]),
            new Define(17, to2, Plus(to, (long)moved)),
            new Define(18, first, new Load(Plus(from, shape.ReadShift), 128)),
            new Define(19, second, new Load(Plus(shape.OtherSource ? other : from, shape.SecondOffset), 128)),
            new Define(20, from2, Plus(from, (long)read)),
            new Store(21, Plus(to2, -(long)moved), shape.Changed ? new Binary(BinOp.Xor, new Use(first, 128), new Use(second, 128), 128) : new Use(first, 128)),
            new Store(22, shape.OtherDestination ? Plus(other, shape.SecondOffset) : Plus(to2, shape.SecondOffset - (long)moved), new Use(second, 128)),
            new Define(23, left2, new Binary(BinOp.Sub, new Use(left, 64), Expr.C(1, 64), 64)),
            new Branch(24, new Compare(Cond.Ne, new Use(left2, 64), Expr.C(0, 64)), 16, 32)] };
        for (var i = shape.Extra - 1; i >= 0; i--) body.Statements.Insert(9, new Store(22, Plus(to2, 32 + 16 * i - (long)moved), new Load(Plus(from, 32 + 16 * i), 128)));
        if (shape.ExtraLoad) body.Statements.Insert(9, new Define(22, V(11), new Load(Plus(from, 0), 64)));
        if (shape.OtherDestination || shape.OtherSource)
        {
            body.Statements.Insert(3, new Define(17, other2, Plus(other, 32)));
            body.Statements.Insert(0, new Phi(16, other, [Count, other2]));
        }
        if (shape.Calls) body.Statements.Insert(3, new Call(16, CallKind.Direct, Expr.C(0x40, 64)));
        var exit = new Block(32) { Statements = [new Store(32, new FrameAddress(-16), new Use(to2, 64)), new Store(33, new FrameAddress(-8), new Use(from2, 64)), new Return(34)] };
        var blocks = new List<Block> { entry, body, exit };
        MachineFunction.AddEdge(entry, body); MachineFunction.AddEdge(body, body); MachineFunction.AddEdge(body, exit);
        body.IsLandingPad = shape.Landing;
        if (shape.ExitHandles) MachineFunction.AttachHandler(body, exit);
        if (shape.Protected)
        {
            var handler = new Block(48) { IsLandingPad = true, Statements = [new Return(48)] };
            blocks.Add(handler); MachineFunction.AttachHandler(body, handler);
        }
        var function = new MachineFunction { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        var id = 100;
        CopyLoops.Run(function, width => V(id++, width));
        var valid = SsaCheck.Verify(function, Dominators.Compute(function)).Count == 0;
        var loops = body.Successors.Contains(body);
        if (loops) return new(true, valid, [], null);

        Lowering.Cleanup(function);
        var definitions = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        Expr Expand(Expr e) => Fold.Simplify(ExprMap.Map(e, x => x is Use u && definitions.TryGetValue(u.Variable, out var value) ? Expand(value) : null));
        long? Offset(Expr address, Variable origin) => Expand(address) switch
        {
            Use u when u.Variable == origin => 0,
            Binary { Op: BinOp.Add, Left: Use u, Right: Const c } when u.Variable == origin => c.Signed,
            _ => null,
        };
        var stores = function.Blocks.SelectMany(b => b.Statements).OfType<Store>().ToArray();
        var pieces = stores.Where(s => s.Target is not FrameAddress).Select(s => (Offset(s.Target, Destination) ?? -1, Expand(s.Value) is Load load ? Offset(load.Address, Source) ?? -1 : -1)).ToList();
        long After(long slot, Variable origin) => Offset(stores.Single(s => s.Target is FrameAddress f && f.Offset == slot).Value, origin) ?? -1;
        return new(false, valid, pieces, (After(-16, Destination), After(-8, Source)));
    }
}

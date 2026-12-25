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
        Joining(check);
        ConstantRounds(check);

        string Cleared(Expr start, Storage? buffer, Expr? filled = null, ulong size = 24)
        {
            var block = new Block(0) { Statements = [new Call(0, CallKind.Direct, Expr.C(0x40, 64)) { Op = new(OpKind.Import, "memset"), Arguments = [start, filled ?? Expr.C(0, 32), Expr.C(size, 64)] }, new Return(4)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [block] };
            var id = 900;
            ConstantMemoryNormalizer.Run(function, () => new(Storage.Temp(id++), 1), buffer);
            return string.Join(",", block.Statements.Select(s => s switch { Store { Value: Const { Value: 0 } zero } => $"零{zero.Width}", Call => "调用", Return => "返回", _ => "其他" }));
        }
        check.Equal("零64,零64,零64,返回", Cleared(new Use(Destination, 64), Storage.Gpr(1)), "结果缓冲区的定长清零按 8 字节展开为写入");
        check.Equal("零64,零64,零64,返回", Cleared(new FrameAddress(-32), null), "栈帧的定长清零按 8 字节展开为写入");
        check.Equal("零192,返回", Cleared(new Use(Source, 64), Storage.Gpr(1)), "其他指针指向的定长清零是一次整段写零");
        check.Equal("零192,返回", Cleared(new Use(Destination, 64), null), "不经缓冲区返回时，同一个寄存器也是其他指针");
        check.Equal("调用,返回", Cleared(new Use(Source, 64), null, Expr.C(1, 32)), "反例：填的不是零");
        check.Equal("调用,返回", Cleared(new Use(Source, 64), null, null, 8192), "反例：超过展开上限");
    }

    /// <summary>循环之后的尾段与展开的部分属于同一次复制：展开后和唯一的后继并成一块，后继的异常边与其他块的 φ 保持对应。</summary>
    private static void Joining(Assertions check)
    {
        static Variable V(int id) => new(Storage.Temp(id), 1);
        // 入口 → 循环 → 出口；出口末尾的调用在受保护区域内，另有一条路径直接进入出口之后的汇合块。
        (MachineFunction Function, Block Loop, Block Exit, Block Join, Block Pad, bool Valid) Run(bool shared = false, bool landing = false, bool throws = true, bool twice = false)
        {
            var (to, from, left, to2, from2, left2, piece) = (V(1), V(2), V(3), V(4), V(5), V(6), V(7));
            Expr Plus(Variable v, long offset) => new Binary(BinOp.Add, new Use(v, 64), Expr.C(unchecked((ulong)offset), 64), 64);
            Block Loop(ulong start, ulong exit, int id, Variable toStart, Variable fromStart, out Variable toEnd, out Variable fromEnd)
            {
                var (a, b, c, a2, b2, c2, data) = (V(id), V(id + 1), V(id + 2), V(id + 3), V(id + 4), V(id + 5), V(id + 6));
                (toEnd, fromEnd) = (a2, b2);
                return new Block(start) { Statements = [
                    new Phi(start, a, [toStart, a2]), new Phi(start, b, [fromStart, b2]), new Phi(start, c, [V(0), c2]),
                    new Define(start + 1, data, new Load(new Use(b, 64), 64)), new Store(start + 2, new Use(a, 64), new Use(data, 64)),
                    new Define(start + 3, a2, Plus(a, 8)), new Define(start + 4, b2, Plus(b, 8)),
                    new Define(start + 5, c2, new Binary(BinOp.Sub, new Use(c, 64), Expr.C(1, 64), 64)),
                    new Branch(start + 6, new Compare(Cond.Ne, new Use(c2, 64), Expr.C(0, 64)), start, exit)] };
            }
            var other = new Block(8) { Statements = [new Jump(8, shared ? 32UL : 48UL)] };
            var entry = new Block(0) { Statements = [new Define(0, V(0), Expr.C(2, 64)), new Branch(1, new Compare(Cond.Eq, new Use(Count, 64), Expr.C(0, 64)), 8, 16)] };
            var body = Loop(16, twice ? 24UL : 32UL, 10, Destination, Source, out var toAfter, out var fromAfter);
            Block? second = null;
            if (twice) second = Loop(24, 32, 20, toAfter, fromAfter, out toAfter, out fromAfter);
            var (tail, moved, joined, caught) = (V(30), V(31), V(32), V(33));
            // 出口开头的 φ：只有循环一个前驱时就是复制。
            var exit = new Block(32) { IsLandingPad = landing, Statements = [
                new Phi(32, moved, shared ? [toAfter, Destination] : [toAfter]),
                new Define(33, tail, new Load(shared ? new Use(Source, 64) : new Use(fromAfter, 64), 64)), new Store(34, new Use(moved, 64), new Use(tail, 64)),
                new Call(35, CallKind.Direct, Expr.C(0x40, 64)), new Jump(36, 48)] };
            var join = new Block(48) { Statements = [new Phi(48, joined, shared ? [moved] : [moved, Source]), new Store(49, new Use(joined, 64), Expr.C(0, 64)), new Return(50)] };
            var pad = new Block(56) { IsLandingPad = true, Statements = [new Phi(56, caught, [moved]), new Store(57, new Use(caught, 64), Expr.C(1, 64)), new Return(58)] };
            var blocks = new List<Block> { entry, body, exit, other, join };
            if (second is not null) blocks.Add(second);
            MachineFunction.AddEdge(entry, other); MachineFunction.AddEdge(entry, body);
            MachineFunction.AddEdge(body, body); MachineFunction.AddEdge(body, second ?? exit);
            if (second is not null) { MachineFunction.AddEdge(second, second); MachineFunction.AddEdge(second, exit); }
            MachineFunction.AddEdge(exit, join); MachineFunction.AddEdge(other, shared ? exit : join);
            if (throws) { blocks.Add(pad); MachineFunction.AttachHandler(exit, pad); }
            var function = new MachineFunction { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = blocks };
            function.Renumber();
            var id = 100;
            CopyLoops.Run(function, width => new(Storage.Temp(id++) with { StackWidth = width }, 1));
            function.Renumber();
            return (function, body, exit, join, pad, SsaCheck.Verify(function, Dominators.Compute(function)).Count == 0);
        }
        static int Stores(Block block) => block.Statements.OfType<Store>().Count();

        var merged = Run();
        check.True(merged.Valid && !merged.Function.Blocks.Contains(merged.Exit) && Stores(merged.Loop) == 3 && merged.Loop.Statements.OfType<Call>().Count() == 1,
            "展开后与唯一的后继并成一块，尾段的读写在同一块内");
        check.True(merged.Loop.Handler == merged.Pad && merged.Loop.Successors.SequenceEqual([merged.Join, merged.Pad]) && merged.Pad.Predecessors.SequenceEqual([merged.Loop]),
            "后继末尾调用的异常边交给合并后的块，仍排在最后");
        check.True(merged.Join.Predecessors.Contains(merged.Loop) && merged.Join.Predecessors.Count == 2, "汇合块的前驱原位替换，φ 的来源不变");
        check.True(Run(throws: false) is { Valid: true, Loop.Handler: null } plain && !plain.Function.Blocks.Contains(plain.Exit), "后继没有异常边时同样合并");
        var chained = Run(twice: true);
        check.True(chained.Valid && !chained.Function.Blocks.Contains(chained.Exit) && Stores(chained.Loop) == 5, "首尾相接的两个循环连同尾段并成一块");
        check.True(Run(shared: true) is { Valid: true } kept && kept.Function.Blocks.Contains(kept.Exit) && Stores(kept.Loop) == 2, "反例：后继还有别的前驱时不合并");
        {
            var (a, b, c, a2, b2, c2, data) = (V(50), V(51), V(52), V(53), V(54), V(55), V(56));
            // 循环直接回到方法入口：入口除了这条边还有进入方法的一条。
            var start = new Block(0) { Statements = [new Branch(0, new Compare(Cond.Eq, new Use(Count, 64), Expr.C(0, 64)), 48, 16)] };
            var body = new Block(16) { Statements = [
                new Phi(16, a, [Destination, a2]), new Phi(16, b, [Source, b2]), new Phi(16, c, [V(57), c2]),
                new Define(17, data, new Load(new Use(b, 64), 64)), new Store(18, new Use(a, 64), new Use(data, 64)),
                new Define(19, a2, new Binary(BinOp.Add, new Use(a, 64), Expr.C(8, 64), 64)), new Define(20, b2, new Binary(BinOp.Add, new Use(b, 64), Expr.C(8, 64), 64)),
                new Define(21, c2, new Binary(BinOp.Sub, new Use(c, 64), Expr.C(1, 64), 64)), new Branch(22, new Compare(Cond.Ne, new Use(c2, 64), Expr.C(0, 64)), 16, 0)] };
            var before = new Block(8) { Statements = [new Define(8, V(57), Expr.C(2, 64)), new Jump(9, 16)] };
            var done = new Block(48) { Statements = [new Return(48)] };
            start.Statements[0] = new Branch(0, new Compare(Cond.Eq, new Use(Count, 64), Expr.C(0, 64)), 48, 8);
            MachineFunction.AddEdge(start, done); MachineFunction.AddEdge(start, before); MachineFunction.AddEdge(before, body); MachineFunction.AddEdge(body, body); MachineFunction.AddEdge(body, start);
            var function = new MachineFunction { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [start, before, body, done] };
            function.Renumber();
            var id = 100;
            CopyLoops.Run(function, width => new(Storage.Temp(id++) with { StackWidth = width }, 1));
            check.True(!body.Successors.Contains(body) && body.Successors.SequenceEqual([start]) && function.EntryBlock == start, "反例：后继是方法入口时不合并，入口还有进入方法的边");
        }
        check.True(Run(landing: true) is var apart && apart.Function.Blocks.Contains(apart.Exit), "反例：后继是落地块时异常上下文不同，不合并");
    }

    /// <summary>计数的起始值来自合流。</summary>
    private static void ConstantRounds(Assertions check)
    {
        static Variable V(int id) => new(Storage.Temp(id), 1);
        bool Unrolled(Variable? otherSource, Expr left, Expr right, bool carried = false)
        {
            var (a, b, start) = (V(40), V(41), V(42));
            var first = new Block(0) { Statements = [new Define(0, a, left), new Define(1, b, right), new Branch(2, new Compare(Cond.Eq, new Use(Count, 64), Expr.C(0, 64)), 4, 8)] };
            var one = new Block(4) { Statements = [new Jump(4, 12)] };
            var two = new Block(8) { Statements = [new Jump(8, 12)] };
            // carried：合流处自己是外层循环的头，沿回边来的仍是它自己。
            var join = new Block(12) { Statements = [new Phi(12, start, carried ? [a, otherSource ?? b, start] : [a, otherSource ?? b]), new Jump(13, 16)] };
            var (to, from, left1, to2, from2, left2, piece) = (V(1), V(2), V(3), V(4), V(5), V(6), V(7));
            Expr Plus(Variable v, long offset) => new Binary(BinOp.Add, new Use(v, 64), Expr.C(unchecked((ulong)offset), 64), 64);
            var body = new Block(16) { Statements = [
                new Phi(16, to, [Destination, to2]), new Phi(16, from, [Source, from2]), new Phi(16, left1, [start, left2]),
                new Define(17, piece, new Load(new Use(from, 64), 64)), new Store(18, new Use(to, 64), new Use(piece, 64)),
                new Define(19, to2, Plus(to, 8)), new Define(20, from2, Plus(from, 8)), new Define(21, left2, new Binary(BinOp.Sub, new Use(left1, 64), Expr.C(1, 64), 64)),
                new Branch(22, new Compare(Cond.Ne, new Use(left2, 64), Expr.C(0, 64)), 16, 32)] };
            var exit = new Block(32) { Statements = [carried ? new Branch(32, new Compare(Cond.Ne, new Use(Count, 64), Expr.C(5, 64)), 12, 40) : new Return(32)] };
            var blocks = new List<Block> { first, one, two, join, body, exit };
            MachineFunction.AddEdge(first, one); MachineFunction.AddEdge(first, two); MachineFunction.AddEdge(one, join); MachineFunction.AddEdge(two, join);
            MachineFunction.AddEdge(join, body); MachineFunction.AddEdge(body, body); MachineFunction.AddEdge(body, exit);
            if (carried)
            {
                var done = new Block(40) { Statements = [new Return(40)] };
                blocks.Add(done); MachineFunction.AddEdge(exit, join); MachineFunction.AddEdge(exit, done);
            }
            var function = new MachineFunction { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = blocks };
            function.Renumber();
            var id = 100;
            CopyLoops.Run(function, width => new(Storage.Temp(id++) with { StackWidth = width }, 1));
            return !body.Successors.Contains(body);
        }
        check.True(Unrolled(null, Expr.C(3, 64), Expr.C(3, 64)), "各来源都是同一个常量的合流可以作计数的起始值");
        check.True(!Unrolled(null, Expr.C(3, 64), Expr.C(2, 64)), "反例：来源的常量不同时次数不确定");
        check.True(!Unrolled(Count, Expr.C(3, 64), Expr.C(3, 64)), "反例：有一个来源不是常量时次数不确定");
        check.True(!Unrolled(null, Expr.C(3, 64), Expr.C(3, 64), carried: true), "沿回边回到自身的来源按未知处理，求值不会无限展开");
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

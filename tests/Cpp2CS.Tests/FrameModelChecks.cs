using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Machine.Storage;

namespace Cpp2CS.Tests;

/// <summary>帧内存的可见范围：谁能读到存进栈槽的地址，大小未知的访问最远到哪里；以及共用地址的调用签名。</summary>
internal static class FrameModelChecks
{
    internal sealed class Effects(Func<Call, ArgumentUse> argument, int? stackRead) : IFrameCallEffects
    {
        public ArgumentUse Argument(Call call, int index) => argument(call);
        public bool WritesEscaped(Call call) => true;
        public int? StackRead(Call call) => stackRead;
    }

    public static void Run(Assertions check)
    {
        Observers(check);
        Ceilings(check);
        WideCopies(check);
        Indexed(check);
        Shifted(check);
        Signs(check);
        Counted(check);
        Lifetimes(check);
        Reclaimed(check);
        MergedWithOutside(check);
        Signatures(check);
    }

    /// <summary>
    /// 合流的指针一边指向栈上的结构体、另一边指向别处（对象的字段）：只有一个可能的帧偏移，不等于一定指向它。
    /// 读取不能换成栈上那一份的值；写入既不能当作覆盖了栈槽，也不能当作只写栈而删去；存进去的帧地址可能就此留在别处。
    /// </summary>
    private static void MergedWithOutside(Assertions check)
    {
        var self = new Variable(Storage.Gpr(19), 0);
        var (left, right, merged) = (new Variable(Storage.Gpr(8), 1), new Variable(Storage.Gpr(8), 2), new Variable(Storage.Gpr(8), 3));
        var (value, wide) = (new Variable(Storage.Gpr(9), 1), new Variable(Storage.Vec(0), 1));
        var outside = new Binary(BinOp.Add, new Use(self, 64), Expr.C(0x38, 64), 64);
        Expr At(Variable pointer, long offset) => new Binary(BinOp.Add, new Use(pointer, 64), Expr.C((ulong)offset, 64), 64);
        // 入口清零栈上的结构体，两条路径各取一个地址，合流后执行 body。onlyFirst 只在第一条路径上执行。
        MachineFunction Merge(Expr first, Expr second, params Stmt[] body) => Join(first, second, null, body);
        MachineFunction Join(Expr first, Expr second, Stmt? onlyFirst, params Stmt[] body)
        {
            var entry = new Block(0) { Statements = [new Store(0, new FrameAddress(-64), Expr.C(0, 64)), new Store(1, new FrameAddress(-56), Expr.C(0, 64)), new Branch(2, new Use(new(Storage.Gpr(1), 0), 64), 8, 16)] };
            var one = new Block(8) { Statements = [new Define(8, left, first), .. onlyFirst is null ? Array.Empty<Stmt>() : [onlyFirst], new Jump(9, 24)] };
            var two = new Block(16) { Statements = [new Define(16, right, second), new Jump(17, 24)] };
            var join = new Block(24) { Statements = [new Phi(24, merged, [left, right]), .. body, new Return(60)] };
            foreach (var (from, to) in new[] { (entry, one), (entry, two), (one, join), (two, join) }) { from.Successors.Add(to); to.Predecessors.Add(from); }
            return new() { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [entry, one, two, join] };
        }
        var effects = new Effects(_ => ArgumentUse.None, 0);
        Expr Forwarded(Expr first, Expr second)
        {
            var function = Merge(first, second, new Define(28, value, new Load(At(merged, 8), 64)), new Return(32) { Pieces = [new(0, new Use(value, 64))] });
            FrameForwarding.Run(function, effects);
            return function.Blocks[3].Statements.OfType<Define>().Single().Value;
        }
        var frame = new FrameAddress(-64);
        check.True(Forwarded(frame, outside) is Load, "指针的另一边不在帧上：读取保留");
        check.True(Forwarded(outside, frame) is Load, "与两边的次序无关");
        check.True(Forwarded(frame, new Load(new Use(self, 64), 64)) is Load, "另一边是内存里取出的指针：读取保留");
        check.True(Forwarded(frame, new FrameAddress(-64)) is Const { Value: 0 }, "反例：两边是同一个帧地址，读取换成写入的值");
        check.True(Forwarded(frame, new Binary(BinOp.Add, new FrameAddress(-80), Expr.C(16, 64), 64)) is Const { Value: 0 }, "反例：两边写法不同而偏移相同");
        check.True(new FrameModel(Merge(frame, outside), effects).Slot(new Use(merged, 64)) is null, "可能的偏移只有一个，仍不是确定的槽");
        check.True(new FrameModel(Merge(frame, new Binary(BinOp.Add, frame, new Use(self, 64), 64)), effects).Slot(new Use(merged, 64)) is null, "另一边带变量下标，也不是确定的槽");
        check.Equal(-64L, new FrameModel(Merge(frame, new FrameAddress(-64)), effects).Slot(new Use(merged, 64)), "反例：两边相同时是确定的槽");
        // 选择与合流同理。
        var select = new Select(new Compare(Cond.Ne, new Use(self, 64), Expr.C(0, 64)), frame, outside, 64);
        check.True(new FrameModel(Merge(frame, frame), effects).Slot(select) is null, "按条件选出的地址有一边不在帧上");

        // 经这个指针的写入：之后读栈槽，可能读到旧值，也可能读到新值。
        var written = Merge(frame, outside, new Store(28, new Use(merged, 64), Expr.C(7, 64)), new Define(32, value, new Load(frame, 64)), new Return(36) { Pieces = [new(0, new Use(value, 64))] });
        FrameForwarding.Run(written, effects);
        check.True(written.Blocks[3].Statements.OfType<Define>().Single().Value is Load, "写入不一定落在栈槽上，不能用它的值代替读取");
        check.True(written.Blocks[3].Statements.OfType<Store>().Any(), "写入可能落在别处，不能因为栈槽没人读就删去");
        var unread = Merge(frame, outside, new Store(28, new Use(merged, 64), Expr.C(7, 64)));
        FrameForwarding.Run(unread, effects);
        check.True(unread.Blocks[3].Statements.OfType<Store>().Any(), "栈槽之后没有读取时，写入仍保留");
        var dead = Merge(frame, new FrameAddress(-64), new Store(28, new Use(merged, 64), Expr.C(7, 64)));
        FrameForwarding.Run(dead, effects);
        check.True(!dead.Blocks[3].Statements.OfType<Store>().Any(), "反例：只写栈槽而没人读的写入删去");

        // 存进去的帧地址随指针可能落在堆上。
        bool Escapes(Expr second) => new FrameModel(Merge(frame, second, new Store(28, new Use(merged, 64), new FrameAddress(-128))), effects).Escaped(-128, 8);
        check.True(Escapes(outside), "帧地址存进可能不在帧上的位置：地址逃逸");
        check.True(!Escapes(new FrameAddress(-64)), "反例：只存进帧槽时不逃逸");

        // 别处的指针可能就是先前交出去的帧地址：写入之后，已经逃逸的槽不再是原来的值。
        Expr AfterWrite(Expr second)
        {
            var function = Merge(frame, second, Passing(28, -128), new Store(32, new FrameAddress(-128), Expr.C(5, 64)), new Store(36, new Use(merged, 64), Expr.C(7, 64)),
                new Define(40, value, new Load(new FrameAddress(-128), 64)), new Return(44) { Pieces = [new(0, new Use(value, 64))] });
            FrameForwarding.Run(function, new Effects(_ => new(8, MemoryAccess.ReadWrite, true), 0));
            return function.Blocks[3].Statements.OfType<Define>().Single().Value;
        }
        check.True(AfterWrite(outside) is Load, "经可能在别处的指针写入：已逃逸的槽可能被改写");
        check.True(AfterWrite(new FrameAddress(-64)) is Const { Value: 5 }, "反例：确定写在另一个槽上时不影响它");

        // 指针先存进栈槽再读回来：每条路径都存过帧地址才确定。
        long? Reloaded(Expr second, Stmt? onlyFirst, params Stmt[] before) => new FrameModel(Join(frame, second, onlyFirst, [.. before, new Define(40, value, new Load(new FrameAddress(-96), 64))]), effects)
            .Slot(new Use(value, 64));
        var saved = new Store(28, new FrameAddress(-96), new Use(merged, 64));
        check.True(Reloaded(outside, null, saved) is null, "存进去的指针可能在别处，读回来仍然不确定");
        check.True(Reloaded(frame, new Store(8, new FrameAddress(-96), frame)) is null, "只有一条路径存过帧地址，另一条路径上的内容不知道");
        check.Equal(-64L, Reloaded(frame, null, saved), "反例：存进去的是确定的帧地址，读回来也是");

        // 地址经 128 位成对搬运时按分道区分。
        FrameModel Paired(Expr high) => new(Merge(frame, frame, new Define(28, wide, new Insert(new Insert(Expr.C(0, 128), frame, 0), high, 64))), effects);
        Expr Lane(int low) => new Extract(new Use(wide, 128), low, 64);
        check.Equal(-64L, Paired(outside).Slot(Lane(0)), "帧地址所在的分道仍是确定的槽");
        check.True(Paired(outside).Slot(Lane(64)) is null, "另一个分道不是帧地址");
    }

    /// <summary>
    /// 目标未定的调用可能取走传出区的任何一个槽。调用之后不经改写又取回，或到达调用之前每条路径都取回过，那是本函数自己的保存；
    /// 同一个槽在别的生存期里取回过，不说明这一次写入不是实参。
    /// </summary>
    private static void Reclaimed(Assertions check)
    {
        const long outgoing = -80, slot = -72, local = -16;
        var effects = new Effects(_ => ArgumentUse.None, null);
        Store Put() => new(1, new FrameAddress(slot), new FrameAddress(local));
        Store Reuse(int width = 64) => new(2, new FrameAddress(slot), Fold.Extract(new Entry(Storage.Gpr(1)), 0, width));
        Define Back(int width = 64) => new(3, Temp(40, width), new Load(new FrameAddress(slot), width));
        Call Unsettled() => new(4, CallKind.Indirect, new Entry(Storage.Gpr(2))) { StackPointer = new FrameAddress(outgoing) };
        Call Inner() => new(5, CallKind.Direct, Expr.C(0x40, 64));
        MachineFunction Function(Action<Block[]> link, params Stmt[][] blocks)
        {
            var built = blocks.Select((b, i) => new Block((ulong)i * 16) { Statements = [.. b] }).ToArray();
            link(built);
            return new() { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [.. built] };
        }
        void Fork(Block[] b) { MachineFunction.AddEdge(b[0], b[1]); MachineFunction.AddEdge(b[0], b[2]); }
        bool Taken(Action<Block[]> link, params Stmt[][] blocks) => new FrameModel(Function(link, blocks), effects).Escaped(local, 8);

        check.True(Taken(Fork, [Put(), Unsettled()], [Reuse(), Back(), new Return(60)], [new Return(60)]), "槽改作别用之后才取回：调用拿到的仍可能是先前的地址");
        check.True(Taken(Fork, [Put(), Unsettled()], [Reuse(32), Back(32), new Return(60)], [new Return(60)]) && !Taken(Fork, [Put(), Unsettled()], [Reuse(32), Back(), new Return(60)], [new Return(60)]),
            "只改写、只取回低半也一样；反例：取回的比改写的宽，高半仍是调用之前的");
        check.True(!Taken(Fork, [Put(), Unsettled()], [Back(), new Return(60)], [new Return(60)]), "反例：调用之后不经改写就取回，是本函数的保存");
        check.True(!Taken(Fork, [Put(), Inner(), Unsettled()], [Reuse(), Back(), new Return(60)], [new Return(60)]) && !Taken(Fork, [Put(), Inner()], [Unsettled(), Reuse(), Back(), new Return(60)], [new Return(60)])
            && Taken(Fork, [Put()], [Inner(), Reuse(), Back(), new Return(60)], [Unsettled(), new Return(60)]), "反例：写入与调用之间隔着别的调用，不是它的实参；隔着的调用要在这条路径上");
        check.True(!Taken(Fork, [Put(), Back(), Unsettled()], [new Return(60)], [new Return(60)]), "反例：到达调用之前已经取回");
        check.True(Taken(Fork, [Put()], [Back(), new Return(60)], [Unsettled(), new Return(60)]), "只在另一条分支上取回，到达调用的这一条没有");
        check.True(!Taken(b => { Fork(b); MachineFunction.AddEdge(b[1], b[1]); }, [], [Back(), Put(), Unsettled()], [new Return(60)]), "反例：下一轮循环里取回");
        check.True(!Taken(b => MachineFunction.AttachHandler(b[0], b[1]), [Put(), Unsettled()], [Back(), new Return(60)]), "反例：调用抛出之后在处理块里取回");
        check.True(Taken(b => MachineFunction.AttachHandler(b[0], b[1]), [Put(), Inner(), Back()], [Unsettled(), new Return(60)]), "取回之前就可能抛出：处理块里的调用仍可能拿到");

        // 局部先清零，地址经传出槽交给目标未定的调用写回；同一个槽随后装别的实参，由内联进来的方法体取走。
        MachineFunction Written(params Stmt[] before) => Function(Fork,
            [new Store(0, new FrameAddress(local), Expr.C(0, 32)), Put(), .. before, Unsettled()],
            [new Define(20, Temp(41, 32), new Load(new FrameAddress(local), 32)), new Return(24) { Value = new Use(Temp(41, 32), 32) }],
            [Reuse(), Back(), new Return(60) { Value = new Use(Temp(40), 64) }]);
        var written = Written();
        FrameForwarding.Run(written, effects);
        check.True(written.Blocks[1].Statements.OfType<Define>().Single().Value is Load && written.Blocks[0].Statements.OfType<Store>().Any(s => s.Value is FrameAddress), "调用写回的局部不换成初值，存进传出槽的地址不删");
        check.True(written.Blocks[2].Statements.OfType<Define>().Single().Value is Entry, "反例：内联的方法体取到的是后一次写入");
        var known = Written(Back() with { Target = Temp(42) }, Reuse());
        FrameForwarding.Run(known, effects);
        check.True(known.Blocks[1].Statements.OfType<Define>().Single().Value is Const { Value: 0 }, "反例：地址取回过、槽也改写过，调用碰不到这个局部");
    }

    private static Call Passing(ulong address, long offset, long? stack = null) => new(address, CallKind.Direct, Expr.C(0x40, 64))
    {
        Arguments = [new FrameAddress(offset)], Sources = [Storage.Gpr(0)], StackPointer = stack is { } sp ? new FrameAddress(sp) : null,
    };

    private static FrameModel Model(IFrameCallEffects effects, params Stmt[] statements) => new(new()
    {
        Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [new(0) { Statements = [.. statements, new Return(60)] }],
    }, effects);

    /// <summary>存放局部变量地址的栈位又作结果缓冲区交给调用写入：只写的调用读不到这个地址。</summary>
    private static void Observers(Assertions check)
    {
        bool Escaped(MemoryAccess access) => Model(new Effects(_ => new(16, access, false), 0),
            new Store(0, new FrameAddress(-40), new FrameAddress(-80)), Passing(4, -48)).Escaped(-80, 8);
        check.True(!Escaped(MemoryAccess.Write), "槽只被调用写入：其中的地址不逃逸");
        check.True(Escaped(MemoryAccess.Read) && Escaped(MemoryAccess.ReadWrite), "反例：调用读取这个槽时，其中的地址逃逸");
    }

    /// <summary>入口 SP 以下是本函数的帧，以上是返回地址、实参回存区与调用方的内存，局部对象不跨过它。</summary>
    private static void Ceilings(Assertions check)
    {
        var local = Model(new Effects(_ => ArgumentUse.Unknown, 0), Passing(0, -48));
        check.True(local.Escaped(-48, 8) && local.Escaped(-8, 8), "逃逸的局部地址可访问其上方直到入口 SP 的帧");
        check.True(!local.Escaped(8, 8) && !local.Escaped(0, 8) && !local.Escaped(-56, 8), "逃逸的局部地址不能访问入口 SP 以上的回存区，也不能访问它下方的帧");
        var home = Model(new Effects(_ => ArgumentUse.Unknown, 0), Passing(0, 8));
        check.True(home.Escaped(16, 8) && !home.Escaped(-8, 8), "反例：逃逸的回存区地址仍覆盖其上方");

        // 读取范围未知的调用能看到它的栈实参区以上、入口 SP 以下的槽。
        FrameModel Saved(long slot, long stack) => Model(new Effects(_ => ArgumentUse.None, null),
            new Store(0, new FrameAddress(slot), new Use(new(Storage.Gpr(3), 0), 64)), Passing(4, -200, stack));
        check.True(Saved(8, -64).Unobserved(8, 8), "栈读取范围未知的调用读不到回存区里的保存");
        check.True(!Saved(-16, -64).Unobserved(-16, 8) && !Saved(16, 8).Unobserved(16, 8), "反例：同一帧内的槽、尾调用的传入实参区仍可能被读取");
        check.True(Saved(-72, -64).Unobserved(-72, 8), "栈实参区以下的槽不会被读取");
    }

    private static Variable Temp(int id, int width = 64) => new(width == 128 ? Storage.Vec(id) : new(Bank.Temp, 700 + id, width), 1);

    /// <summary>闭包先在一处建好，再按 128 位成对拷到另一处传给调用：其中的地址不能在途中丢失。</summary>
    private static void WideCopies(Assertions check)
    {
        var wide = Temp(1, 128);
        FrameModel Closure(int lane, bool copied, bool passed) => Model(new Effects(_ => passed ? ArgumentUse.Unknown : ArgumentUse.None, 0),
            new Store(0, new FrameAddress(-64 + lane), new FrameAddress(8)),
            new Define(4, wide, new Load(new FrameAddress(-64), 128)),
            new Store(8, new FrameAddress(copied ? -32 : -96), new Use(wide, 128)),
            Passing(12, -32));
        check.True(Closure(0, true, true).Escaped(8, 8) && Closure(8, true, true).Escaped(8, 8), "经 128 位搬运的两个分道里的地址都随副本逃逸");
        check.True(!Closure(0, true, false).Escaped(8, 8), "反例：副本没有传出时不逃逸");
        check.True(!Closure(0, false, true).Escaped(8, 8), "反例：搬到传出对象之下的副本不逃逸");
        // 同一段栈先作结果缓冲区被整体拷走，之后才存放地址：拷走的内容里没有这个地址。
        FrameModel Reused(bool before) => Model(new Effects(c => c.Address == 0 ? new(16, MemoryAccess.Write, false) : ArgumentUse.Unknown, 0), before
            ? [new Store(2, new FrameAddress(-64), new FrameAddress(8)), Passing(0, -64), new Define(4, wide, new Load(new FrameAddress(-64), 128)), new Store(8, new FrameAddress(-32), new Use(wide, 128)), Passing(12, -32)]
            : [Passing(0, -64), new Define(4, wide, new Load(new FrameAddress(-64), 128)), new Store(8, new FrameAddress(-32), new Use(wide, 128)), new Store(10, new FrameAddress(-64), new FrameAddress(8)), Passing(12, -32)]);
        check.True(!Reused(before: false).Escaped(8, 8) && !Reused(before: true).Escaped(8, 8), "地址在拷走之后才存入、或存入后又被结果缓冲区覆盖：副本里没有它");
        // 取出一个分道再作地址用：写入落在它指向的槽。
        var slot = Temp(2);
        FrameModel Through(int low) => Model(new Effects(_ => ArgumentUse.None, 0),
            new Store(0, new FrameAddress(-56), new FrameAddress(-16)), new Define(4, wide, new Load(new FrameAddress(-64), 128)),
            new Define(8, slot, new Extract(new Use(wide, 128), low, 64)));
        check.True(Through(64).Slot(new Use(slot, 64)) == -16 && Through(0).Slot(new Use(slot, 64)) is null, "从高分道取出的地址仍指向原来的槽，低分道没有地址");
    }

    /// <summary>帧地址加变量下标、再加常量位移：访问从移动后的位置开始，可以落在入口 SP 以上。</summary>
    private static void Indexed(Assertions check)
    {
        var index = new Use(Temp(3), 64);
        Expr At(long root, long moved) => new Binary(BinOp.Add, new Binary(BinOp.Add, new FrameAddress(root), index, 64), Expr.C((ulong)moved, 64), 64);
        FrameModel Read(Expr address) => Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(8), new Use(Temp(4), 64)), new Define(4, Temp(5, 8), new Load(address, 8)));
        check.True(!Read(At(-40, 48)).Unobserved(8, 8), "[rsp+下标+位移] 读到回存区：那里的保存仍被观察");
        // 不会是负数的下标，从移动后的起点往上；说不清正负的，起点以下也可能碰到。
        var count = new Ir.Convert(ConvKind.ZeroExtend, new Use(Temp(3, 32), 32), 64);
        Expr Up(long root, long moved) => new Binary(BinOp.Add, new Binary(BinOp.Add, new FrameAddress(root), count, 64), Expr.C((ulong)moved, 64), 64);
        check.True(!Read(At(-40, 64)).Unobserved(8, 8) && Read(Up(-40, 64)).Unobserved(8, 8), "移动后的起点在它上方：说不清正负的下标仍可能读到它，不会是负数的读不到");
        check.True(!Read(At(-40, 32)).Unobserved(8, 8), "起点在入口 SP 以下的下标访问也可能到达回存区：下标的偏置会并进基址");
        // 写入同理：循环逐字节写入之后整体读取，不能取循环之前的值。
        var write = new Block(0) { Statements = [new Store(0, new FrameAddress(8), Expr.C(0, 64)), new Store(4, At(-40, 48), new Use(Temp(6, 8), 8)), new Return(60)] };
        FrameModel written = new(new() { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [write] }, new Effects(_ => ArgumentUse.None, 0));
        check.True(!written.Reach(write, 2, 8, 8).Complete, "[rsp+下标+位移] 可能改写回存区里的值");
        // 下标地址经合流传递。
        var (first, second, merged) = (Temp(7), Temp(8), Temp(9));
        var phi = Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-24), new Use(Temp(4), 64)),
            new Define(4, first, new Binary(BinOp.Add, new FrameAddress(-32), index, 64)), new Define(4, second, new Binary(BinOp.Add, new FrameAddress(-32), index, 64)),
            new Phi(8, merged, [first, second]), new Define(12, Temp(10), new Load(new Use(merged, 64), 64)));
        check.True(!phi.Unobserved(-24, 8), "带下标的帧地址经 φ 之后的读取仍被看到");
        // 带下标的帧地址存进内存、参与更大的算式后不再追踪；它不一定是对象的起点，可以落在入口 SP 以上。
        var stored = Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new Use(Temp(11), 64), new Binary(BinOp.Add, new FrameAddress(-32), count, 64)));
        check.True(stored.Escaped(-24, 8) && stored.Escaped(8, 8) && !stored.Escaped(-40, 8), "带下标的帧地址存入内存：基址以上都可能被访问");
        check.True(Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new Use(Temp(11), 64), new Binary(BinOp.Add, new FrameAddress(-32), index, 64))) is var spread && spread.Escaped(-40, 8) && spread.Escaped(8, 8), "说不清正负的下标：基址以下也可能被访问");
        var kept = Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-64), new Binary(BinOp.Add, new FrameAddress(-32), index, 64)));
        check.True(kept.Escaped(-24, 8), "带下标的帧地址存进私有槽后，从槽里读回时不知道它的基址：同样按逃逸处理");
        var masked = Model(new Effects(_ => ArgumentUse.None, 0), new Define(0, Temp(12), new Binary(BinOp.And, new FrameAddress(-32), index, 64)));
        check.True(masked.Escaped(8, 8), "参与算式的帧地址不是完整地址，不按入口 SP 限定");
        // 帧地址减去变量：往下走，基址以下的槽都可能碰到；带下标的地址再加减变量同理。
        var other = new Use(Temp(14), 64);
        Expr Below(long root) => new Binary(BinOp.Sub, new FrameAddress(root), index, 64);
        bool Rewritten(params Stmt[] writes)
        {
            var block = new Block(0) { Statements = [new Store(0, new FrameAddress(-32), new Use(Temp(4), 64)), .. writes, new Return(60)] };
            FrameModel model = new(new() { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [block] }, new Effects(_ => ArgumentUse.None, 0));
            return !model.Reach(block, 1 + writes.Length, -32, 8).Complete;
        }
        Stmt Byte(Expr address) => new Store(4, address, new Use(Temp(6, 8), 8));
        check.True(Rewritten(Byte(Below(-8))), "帧地址减变量：可能改写基址下方的槽");
        check.True(Rewritten(new Define(4, Temp(15), Below(-8)), new Store(8, new Binary(BinOp.Add, new Use(Temp(15), 64), Expr.C(4, 64), 64), new Use(Temp(6, 8), 8))), "帧地址减变量：经变量传递、再加常量");
        check.True(Rewritten(Byte(new Binary(BinOp.Sub, new Binary(BinOp.Add, new FrameAddress(-8), index, 64), other, 64))), "帧地址加变量再减变量：可能在基址的任何一侧");
        check.True(Rewritten(Byte(new Binary(BinOp.Add, new Binary(BinOp.Add, new FrameAddress(-64), index, 64), other, 64))), "帧地址加两个变量：仍从基址往上");
        check.True(!Rewritten(Byte(new Binary(BinOp.Add, new Binary(BinOp.Add, new FrameAddress(-16), count, 64), count, 64))), "反例：帧地址加两个不会是负数的变量，基址以下的槽碰不到");
        check.True(Rewritten(Byte(new Binary(BinOp.Add, new Binary(BinOp.Add, new FrameAddress(-16), count, 64), other, 64))), "其中一个说不清正负：基址以下的槽也可能碰到");
        check.True(Rewritten(Byte(new Binary(BinOp.Add, new FrameAddress(-64), new Load(new FrameAddress(-72), 64), 64))), "下标取自数组下方的槽：那个槽说明不了数组止于哪里，上方的槽照样可能碰到");
        check.True(!Read(Below(16)).Unobserved(8, 8), "帧地址减变量：可能读到基址下方的槽");
        check.True(Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new Use(Temp(11), 64), Below(-8))).Escaped(-32, 8), "帧地址减变量存进内存：基址下方的槽也逃逸");
        check.True(!Rewritten(new Store(4, other, new Binary(BinOp.Sub, new FrameAddress(-8), new FrameAddress(-16), 64))), "反例：两个帧地址相减是距离，不是地址");
        Expr Backwards(long root) => new Binary(BinOp.Add, new FrameAddress(root), new Binary(BinOp.Shl, new Binary(BinOp.Sub, Expr.C(0, 64), index, 64), Expr.C(3, 64), 64), 64);
        check.True(Rewritten(Byte(Backwards(-8))), "帧地址加负下标：可能改写基址下方的槽");
        // 从位置不定的地址读出 64 位：可能取走槽里存着的帧地址，之后经它写入看不到。
        FrameModel Fetched(Expr address) => Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-32), new FrameAddress(-64)), new Define(4, Temp(16), new Load(address, 64)));
        check.True(Fetched(Below(-8)).Escaped(-64, 8), "帧地址减变量：读出的值可能是槽里存着的帧地址，那里从此逃逸");
        check.True(!Fetched(new FrameAddress(-16)).Escaped(-64, 8), "反例：从别的固定槽读出，存着的帧地址不逃逸");
        // SP 以帧地址为基址而位置不定：调用要取的栈实参可能就在固定槽里。输入已经列全的调用不再带着 SP。
        FrameModel Called(Expr? pointer, int? read = null) => Model(new Effects(_ => ArgumentUse.None, read), new Define(0, Temp(17), Below(-32)), new Store(4, new FrameAddress(-32), other), new Call(8, CallKind.Direct, Expr.C(0x1000, 64)) { StackPointer = pointer });
        check.True(!Called(new Use(Temp(17), 64)).Unobserved(-32, 8), "位置不定的 SP：调用可能从固定槽里取走实参");
        check.True(Called(null).Unobserved(-32, 8), "反例：输入已经列全的调用不再从栈上取实参");
        check.True(Called(new Use(Temp(17), 64), 0).Unobserved(-32, 8), "反例：知道不经栈取实参的调用，SP 在哪里都不要紧");
        Expr Either(Expr left, Expr right) => new Select(new Compare(Cond.Eq, other, Expr.C(0, 64)), left, right, 64);
        check.True(!Called(Either(new FrameAddress(-32), new FrameAddress(-64))).Unobserved(-32, 8) && !Called(Either(new FrameAddress(-64), new Binary(BinOp.Add, new FrameAddress(-48), index, 64))).Unobserved(-32, 8),
            "SP 是几个固定偏移的合流，或固定偏移与带下标地址的合流：同样位置不定");
        // 一边是固定槽、一边是另一数组带下标的地址：两边都要登记。
        Expr joined = new Use(Temp(18), 64);
        Stmt[] Merge(Expr second) => [new Define(0, Temp(19), new FrameAddress(-16)), new Define(0, Temp(30), second), new Phi(1, Temp(18), [Temp(19), Temp(30)])];
        Expr array = new Binary(BinOp.Add, new FrameAddress(-64), index, 64);
        FrameModel Passed(ArgumentUse use, Expr second) => Model(new Effects(_ => use, 0), [.. Merge(second), new Store(2, new FrameAddress(-32), other), new Call(8, CallKind.Direct, Expr.C(0x1000, 64)) { Arguments = [joined] }]);
        check.True(Passed(ArgumentUse.Unknown, array).Escaped(-32, 8) && !Passed(ArgumentUse.Unknown, new FrameAddress(-24)).Escaped(-32, 8), "实参是固定槽与带下标地址的合流：数组那一边也逃逸；都是固定槽时，它们之下的槽不受影响");
        check.True(!Passed(new(8, MemoryAccess.Read, false), array).Unobserved(-32, 8) && !Passed(new(8, MemoryAccess.Read, false), array).Escaped(-32, 8), "被调方只在调用期间读：数组那一边从基址往上都可能被读到，但不逃逸");
        check.True(Passed(new(8, MemoryAccess.Read, false), new FrameAddress(-96)).Unobserved(-32, 8), "反例：两边都是固定槽，碰不到别的槽");
        FrameModel Loaded(Expr second) => Model(new Effects(_ => ArgumentUse.None, 0), [.. Merge(second), new Store(2, new FrameAddress(-32), new FrameAddress(-256)), new Define(4, Temp(16), new Load(joined, 64))]);
        check.True(Loaded(array).Escaped(-256, 8), "从这种合流读出的值可能是数组那一边存着的帧地址");
        check.True(!Loaded(new FrameAddress(-96)).Escaped(-256, 8), "反例：两边都是固定槽，取不到别的槽里的帧地址");
        // 沿回路移动、候选偏移太多而变成位置不定的地址：存到那里的帧地址从此逃逸。
        FrameModel Spread(ulong step, Expr value) => Model(new Effects(_ => ArgumentUse.None, 0), new Define(0, Temp(19), new FrameAddress(-1024)), new Phi(1, Temp(18), [Temp(19), Temp(30)]),
            new Store(2, joined, value), new Define(4, Temp(30), new Binary(BinOp.Add, joined, Expr.C(step, 64), 64)));
        check.True(Spread(8, new FrameAddress(-32)).Escaped(-32, 8), "存到候选过多、位置不定的地址：帧地址就此逃逸");
        check.True(!Spread(0, new FrameAddress(-32)).Escaped(-32, 8), "反例：始终指向同一个槽时仍可追踪");
        // 路径拆开之后，两条路径上各有一条内容相同的写入：来源是两条，不是一条。
        var (top, left, right, bottom) = (new Block(0), new Block(0x10), new Block(0x20), new Block(0x30));
        var twin = new Store(0x40, new FrameAddress(-32), other);
        top.Statements.Add(new Branch(4, new Compare(Cond.Eq, other, Expr.C(0, 64)), 0x10, 0x20));
        left.Statements.AddRange([twin, new Jump(0x14, 0x30)]);
        right.Statements.AddRange([twin with { }, new Jump(0x24, 0x30)]);
        bottom.Statements.Add(new Return(0x34));
        MachineFunction.AddEdge(top, left);
        MachineFunction.AddEdge(top, right);
        MachineFunction.AddEdge(left, bottom);
        MachineFunction.AddEdge(right, bottom);
        var twins = new MachineFunction { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [top, left, right, bottom] };
        twins.Renumber();
        var sources = new FrameModel(twins, new Effects(_ => ArgumentUse.None, 0)).Reach(bottom, 0, -32, 8);
        check.True(sources is { Complete: true, Stores.Count: 2 } && !ReferenceEquals(sources.Stores[0], sources.Stores[1]), "两条路径上内容相同的写入是两个来源");
        // 带下标或窄的读取会把槽里的地址读走，之后不再追踪。
        FrameModel Taken(Expr address, int width) => Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-32), new FrameAddress(8)), new Define(4, Temp(13, width), new Load(address, width)));
        check.True(Taken(new Binary(BinOp.Add, new FrameAddress(-48), index, 64), 64).Escaped(8, 8) && Taken(new FrameAddress(-32), 32).Escaped(8, 8), "带下标的读取、窄读取读到存有地址的槽：地址逃逸");
        check.True(!Taken(new FrameAddress(-32), 64).Escaped(8, 8), "反例：按 64 位取出的地址仍可追踪");
    }

    /// <summary>
    /// 插入排序的收尾：int i = 起点; while (…) i--; a[i + 1] = x。编译器把 + 1 并进基址，写成 [a + 8 + i * 8]，i 是 -1 时写的是 a[0]，在这个基址之下。
    /// </summary>
    private static void Shifted(Assertions check)
    {
        // a 在 -32；先写 a[0]，循环里每次给下标加 step，最后写 [-24 + 下标 * 8]，再读 a[0]。wide 时下标是 64 位的，否则是 32 位的、用时再扩展。
        Expr? First(long start, long step, bool wide)
        {
            var width = wide ? 64 : 32;
            var (initial, current, next) = (Temp(40, width), Temp(41, width), Temp(42, width));
            Expr position = wide ? new Use(current, 64) : new Ir.Convert(ConvKind.SignExtend, new Use(current, 32), 64);
            var (entry, body, exit) = (new Block(0), new Block(0x10), new Block(0x20));
            entry.Statements.AddRange([new Store(0, new FrameAddress(-32), Expr.C(7, 64)), new Define(4, initial, Expr.C(unchecked((ulong)start) & Expr.Mask(width), width)), new Jump(8, 0x10)]);
            body.Statements.AddRange([new Phi(0x10, current, [initial, next]), new Define(0x14, next, new Binary(BinOp.Add, new Use(current, width), Expr.C(unchecked((ulong)step) & Expr.Mask(width), width), width)),
                new Branch(0x18, new Compare(Cond.Eq, new Use(Temp(43), 64), Expr.C(0, 64)), 0x10, 0x20)]);
            exit.Statements.AddRange([new Store(0x20, new Binary(BinOp.Add, new FrameAddress(-24), new Binary(BinOp.Shl, position, Expr.C(3, 64), 64), 64), new Use(Temp(44), 64)),
                new Define(0x24, Temp(45), new Load(new FrameAddress(-32), 64)), new Store(0x28, new Use(Temp(46), 64), new Use(Temp(45), 64)), new Return(0x2c)]);
            MachineFunction.AddEdge(entry, body);
            MachineFunction.AddEdge(body, body);
            MachineFunction.AddEdge(body, exit);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default), Blocks = [entry, body, exit] };
            function.Renumber();
            FrameForwarding.Run(function, new Effects(_ => ArgumentUse.None, 0));
            // 写入还在时给出 a[0] 读到的值；写入被删去就是错的。
            return entry.Statements.OfType<Store>().Any() ? exit.Statements.OfType<Define>().Single().Value : null;
        }
        foreach (var wide in new[] { true, false })
        {
            check.True(First(3, -1, wide) is Load, "a[i + 1] = x 可能写到 a[0]：a[0] 的旧值不能往后用，先前的写入也要留着");
            check.True(First(0, 1, wide) is null, "反例：从 0 起往上数的下标碰不到 a[0]，旧值照常转发");
        }
    }

    /// <summary>下标会不会是负数。</summary>
    private static void Signs(Assertions check)
    {
        var (entry, narrow) = (Temp(50), new Use(Temp(51, 32), 32));
        Expr C(long value, int width = 64) => Expr.C(unchecked((ulong)value) & Expr.Mask(width), width);
        Expr Of(BinOp op, Expr left, Expr right) => new Binary(op, left, right, left.Width);
        Expr Wide(Expr value, ConvKind kind = ConvKind.SignExtend) => new Ir.Convert(kind, value, 64);
        // 回路里的变量：从 start 起，每圈换成 step(它自己)。
        bool Loops(Expr start, Func<Expr, Expr> step, Func<Expr, Expr>? used = null)
        {
            var (first, current, next) = (Temp(52, start.Width), Temp(53, start.Width), Temp(54, start.Width));
            var self = new Use(current, start.Width);
            return new IndexSign(new Dictionary<Variable, Expr> { [first] = start, [next] = step(self) }, new Dictionary<Variable, Phi> { [current] = new(0, current, [first, next]) }).NonNegative((used ?? (e => e.Width == 32 ? Wide(e) : e))(self));
        }
        bool Sign(Expr index) => new IndexSign(new Dictionary<Variable, Expr>(), new Dictionary<Variable, Phi>()).NonNegative(index);
        check.True(Sign(Wide(narrow, ConvKind.ZeroExtend)) && Sign(Of(BinOp.Shl, Wide(narrow, ConvKind.ZeroExtend), C(3))) && Sign(Wide(Of(BinOp.And, narrow, C(15, 32)))) && Sign(Wide(Of(BinOp.LShr, narrow, C(1, 32))))
            && Sign(Wide(Of(BinOp.URem, narrow, C(10, 32)))) && Sign(new Select(new Compare(Cond.Eq, narrow, C(0, 32)), C(1), C(2), 64)), "零扩展、取低几位、右移、无符号取余：不会是负数");
        check.True(!Sign(new Use(entry, 64)) && !Sign(Wide(narrow)) && !Sign(Of(BinOp.Shl, Wide(narrow), C(3))) && !Sign(Of(BinOp.Sub, C(0), Wide(narrow, ConvKind.ZeroExtend))) && !Sign(C(-1))
            && !Sign(Wide(Of(BinOp.SRem, narrow, C(10, 32)))) && !Sign(Wide(Of(BinOp.Add, narrow, C(1, 32)))) && !Sign(new Select(new Compare(Cond.Eq, narrow, C(0, 32)), C(1), C(-1), 64)), "反例：来历不明的值、符号扩展、相减、有符号取余：可能是负数");
        check.True(!Sign(Wide(new Ir.Convert(ConvKind.Truncate, Wide(narrow, ConvKind.ZeroExtend), 32))), "反例：零扩展之后又截回 32 位再符号扩展，等于直接符号扩展");
        foreach (var width in new[] { 32, 64 })
        {
            check.True(Loops(C(0, width), e => Of(BinOp.Add, e, C(1, width))) && Loops(C(3, width), e => Of(BinOp.Add, e, C(2, width))), "从非负数起往上数：不会是负数");
            check.True(!Loops(C(3, width), e => Of(BinOp.Add, e, C(-1, width))) && !Loops(C(-4, width), e => Of(BinOp.Add, e, C(1, width))), "反例：往下数，或从负数起");
            check.True(!Loops(C(1, width), e => Of(BinOp.Mul, e, C(31, width))) && !Loops(C(1, width), e => Of(BinOp.Shl, e, C(1, width))), "反例：每圈乘一个数，迟早占满符号位");
        }
        // 32 位的计数放在 64 位寄存器里，每圈零扩展；用时取低 32 位再符号扩展。
        Expr Low(Expr e) => new Use(((Use)e).Variable, 32);
        check.True(Loops(C(0), e => Wide(Of(BinOp.Add, Low(e), C(1, 32)), ConvKind.ZeroExtend), e => Wide(Low(e))), "按 32 位往上数、存在 64 位寄存器里：不会是负数");
        check.True(!Loops(C(0), e => Of(BinOp.Add, e, C(1)), e => Wide(Low(e))), "反例：按 64 位数、只取低 32 位再符号扩展时可能是负数");
        // 归结到的变量互相引用时，先问哪一个不影响结果。
        var (a, b) = (Temp(55), Temp(56));
        var pair = new Dictionary<Variable, Phi> { [a] = new(0, a, [b, Temp(57)]), [b] = new(0, b, [a, Temp(58)]) };
        var seeds = new Dictionary<Variable, Expr> { [Temp(57)] = C(1), [Temp(58)] = C(-1) };
        check.True(new[] { a, b }.All(v => !new IndexSign(seeds, pair).NonNegative(new Use(v, 64))), "两个合流互相引用，其中一个的来源是负数：两个都可能是负数");
    }

    /// <summary>异常栈之类的小数组紧跟着自己的计数：按“计数减一”读栈顶时读不到计数之后的槽，那里存着的帧地址不会被它取走。</summary>
    private static void Counted(Assertions check)
    {
        // 数组在 -64，计数在 count，-48 处的闭包里存着回存区的地址。
        FrameModel Top(long count = -56, int element = 64, int counter = 32, long pointer = -48, bool own = true, int stride = 0, long shift = 0, int bias = -1, bool pushed = true, Stmt? step = null, Expr? held = null, params Stmt[] others)
        {
            var (depth, taken) = (Temp(20, counter), Temp(21, element));
            Expr index = new Ir.Convert(ConvKind.SignExtend, new Binary(BinOp.Add, held ?? (own ? new Use(depth, 32) : new Use(Temp(22, 32), 32)), Expr.C(unchecked((uint)bias), 32), 32), 64);
            return Model(new Effects(_ => ArgumentUse.None, 0),
                [.. others, .. pushed ? [new Store(1, new FrameAddress(-64), new Use(Temp(24), 64))] : Array.Empty<Stmt>(), step ?? new Store(2, new FrameAddress(count), Expr.C(1, 32)), new Store(4, new FrameAddress(pointer), new FrameAddress(8)),
                 new Define(8, depth, new Load(new FrameAddress(count), counter)),
                 new Define(12, taken, new Load(new Binary(BinOp.Add, new FrameAddress(-64 + shift), CanonicalForm.Of(new Binary(BinOp.Mul, index, Expr.C((ulong)(stride == 0 ? element / 8 : stride), 64), 64)), 64), element))]);
        }
        check.True(!Top().Escaped(8, 8) && Top().Unobserved(-48, 8), "下标取自紧跟在数组之后的计数时，读取止于计数，读不到上方的闭包");
        check.True(Top().UnobservedOutside([], -48, 8) && !Top(own: false).UnobservedOutside([], -48, 8), "按区域判断有没有别处读取时用同一个上界");
        check.True(Top().Unobserved(-80, 8) && !Top(own: false).Unobserved(-80, 8), "计数不会是负数，数组下方的槽读不到；不是计数时说不清正负，也可能读到");
        check.True(!Top(others: new Store(0, new FrameAddress(-64), Expr.C(0, 128))).Escaped(8, 8), "把数组和计数一起清零不妨碍认出计数");
        check.True(Top(pointer: -64).Escaped(8, 8), "反例：地址存在数组里时会被取走");
        check.True(Top(own: false).Escaped(8, 8), "反例：下标不是取自计数时，数组到哪里为止不知道");
        check.True(Top(others: new Store(0, new FrameAddress(-56), new Use(Temp(23), 64))).Escaped(8, 8), "反例：那个槽按 64 位写过，它可能是数组的元素，下标取自数组自身");
        check.True(Top(counter: 64).Escaped(8, 8) && Top(element: 32).Escaped(8, 8) && Top(element: 32, stride: 8).Escaped(8, 8), "反例：计数与元素一样宽时，它可能就是数组的元素");
        check.True(Top(count: -60).Escaped(8, 8) && Top(count: -52, pointer: -40).Escaped(8, 8), "反例：计数不在整元素的边界上时不是数组的结尾");
        check.True(Top(count: -72).Escaped(8, 8), "反例：计数在数组之下时不说明上界");

        // 压栈是计数加一，写入的位置由计数给出。
        var before = Temp(25, 32);
        Expr Counted(long at, int width = 32) => new Load(new FrameAddress(at), width);
        Stmt Step(Expr value) => new Store(2, new FrameAddress(-56), value);
        Expr Slot(Expr depth, long start = -64) => new Binary(BinOp.Add, new FrameAddress(start), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, depth, 64), Expr.C(3, 64), 64), 64);
        Stmt[] pushes = [new Store(0, new FrameAddress(-56), Expr.C(0, 32)), new Define(0, before, Counted(-56)), new Store(1, Slot(new Use(before, 32)), new Use(Temp(24), 64))];
        check.True(!Top(pushed: false, step: Step(new Binary(BinOp.Add, new Use(before, 32), Expr.C(1, 32), 32)), others: pushes).Escaped(8, 8), "按计数压栈、计数加一时同样认得");
        check.True(!Top(shift: -8, bias: 0).Escaped(8, 8), "减一并进基址时同样认得");
        Stmt[] twice = [.. pushes, new Store(1, Slot(new Binary(BinOp.Add, new Use(before, 32), Expr.C(3, 32), 32)), new Use(Temp(24), 64))];
        Expr raised = new Binary(BinOp.Add, new Use(before, 32), Expr.C(1, 32), 32);
        bool Unreloaded(params Stmt[] extra) => Top(count: -48, pointer: -40, pushed: false, step: new Store(2, new FrameAddress(-48), new Binary(BinOp.Add, new Use(Temp(30, 32), 32), Expr.C(1, 32), 32)), held: new Binary(BinOp.Add, new Use(Temp(30, 32), 32), Expr.C(1, 32), 32),
            others: [.. extra, new Define(0, Temp(30, 32), Counted(-48)), new Store(1, Slot(new Use(Temp(30, 32), 32)), new Use(Temp(24), 64))]).Escaped(8, 8);
        check.True(!Unreloaded(), "压栈之后没有重读计数时，读的是压栈前的计数那一格");
        check.True(Unreloaded(new Store(0, new FrameAddress(-60), new Use(Temp(27, 32), 32))), "反例：数组从压栈写入的地方开始，第一个元素里按 32 位写过时那个计数可能是元素的一个字段");
        check.True(Top(pushed: false, step: Step(raised), others: twice).Escaped(8, 8), "反例：几处压栈给出的数组起点不一致");
        check.True(Top(bias: 1, pushed: false, step: Step(raised), others: pushes).Escaped(8, 8), "反例：读的不是最后压进去的那一个");
        // 出栈与重新写回：计数原样写回、加一再减一、经 64 位寄存器减一。
        Expr less = new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Use(before, 32), 64), Expr.C(ulong.MaxValue, 64), 64);
        Expr[] rewritten = [new Use(before, 32), new Binary(BinOp.Add, new Binary(BinOp.Add, new Use(before, 32), Expr.C(1, 32), 32), Expr.C(uint.MaxValue, 32), 32), new Ir.Convert(ConvKind.Truncate, less, 32)];
        foreach (var popped in rewritten) check.True(!Top(step: Step(popped), others: pushes).Escaped(8, 8), "计数由自己加减常量得到时，途中的扩展与截断不影响");
        check.True(Top(step: Step(new Use(Temp(26, 32), 32))).Escaped(8, 8) && Top(step: Step(Expr.C(2, 32))).Escaped(8, 8), "反例：计数写过来历不明的值，或超过数组容量的常量");
        // 元素是两个 32 位整数的结构体、下标取自其中一个元素的字段。
        check.True(Top(others: new Store(0, new FrameAddress(-60), new Use(Temp(27, 32), 32))).Escaped(8, 8) && Top(others: new Define(0, Temp(27, 32), Counted(-64))).Escaped(8, 8), "反例：数组里按 32 位读写过，那个计数可能是元素的一个字段");
        check.True(Top(count: -48, pointer: -40, stride: 16).Escaped(8, 8), "反例：步长不是元素的宽度时，计数可能在元素中间");
        // 用别的下标把数组填满时，写入的范围说不准，可能盖过那个槽。
        check.True(Top(others: new Store(0, Slot(new Use(Temp(28, 32), 32)), new Use(Temp(29), 64))).Escaped(8, 8), "反例：别的下标写入可能盖过那个槽时，它可能是数组的元素");
        // 负偏置并进基址，计数槽落在基址与数组之间：数组从 -48 开始，计数在 -56，读的是 a[计数 - 3]。
        check.True(Top(pushed: false, shift: -8, bias: 0, step: Step(new Binary(BinOp.Add, Counted(-56), Expr.C(1, 32), 32)), others: new Store(1, new FrameAddress(-48), new Use(Temp(24), 64))).Escaped(8, 8), "反例：算出的数组起点没有写过，计数槽可能在基址与真正的数组之间");
    }

    /// <summary>同一个槽在不同生存期先后存放不同的内容：每个观察点只看得到能到达它的写入。</summary>
    private static void Lifetimes(Assertions check)
    {
        // 地址 0 的调用读取槽 [-64, -56)，地址 1 的调用按 size 写入从 at 起的结果缓冲区。
        Effects Known(int size = 8) => new(c => c.Address == 1 ? new(size, MemoryAccess.Write, false) : new(8, MemoryAccess.Read, false), 0);
        Store Keep() => new(2, new FrameAddress(-64), new FrameAddress(-16));
        bool Leaks(IFrameCallEffects effects, params Stmt[] statements) => Model(effects, statements).Escaped(-16, 8);
        check.True(Leaks(Known(), Keep(), Passing(0, -64)), "地址存入之后调用读取这个槽：地址逃逸");
        check.True(!Leaks(Known(), Passing(0, -64), Keep()), "调用读取在先、地址存入在后：不逃逸");
        check.True(!Leaks(Known(), Keep(), new Store(3, new FrameAddress(-64), Expr.C(0, 64)), Passing(0, -64)), "地址已被覆盖：之后的读取看不到它");
        check.True(Leaks(Known(), Keep(), new Store(3, new FrameAddress(-64), Expr.C(0, 32)), Passing(0, -64)), "反例：只覆盖一部分时仍按读到旧地址处理");
        check.True(!Leaks(Known(16), Keep(), Passing(1, -72), Passing(0, -64)), "整个落在结果缓冲区里的旧地址被截断");
        check.True(Leaks(Known(8), Keep(), Passing(1, -60), Passing(0, -64)) && Leaks(Known(12), Keep(), Passing(1, -72), Passing(0, -64)), "反例：结果缓冲区只覆盖槽的前一半或后一半");
        var narrow = new Define(0, Temp(20, 32), new Load(new FrameAddress(-64), 32));
        check.True(!Leaks(Known(), narrow, Keep()) && Leaks(Known(), Keep(), narrow), "窄读取同样只看得到先前的写入");
        // 槽自身的地址逃逸：逃逸时的内容与之后存入的内容随时可能被读取，之前已经失效的内容不会。
        // 逃逸的地址覆盖它上方的整段帧，存进去的地址取在它下方，才能分清是内容泄漏还是被直接覆盖。
        Effects Exposed() => new(_ => ArgumentUse.Unknown, 0);
        Store Low(long slot = -64) => new(2, new FrameAddress(slot), new FrameAddress(-96));
        bool Sinks(IFrameCallEffects effects, params Stmt[] statements) => Model(effects, statements).Escaped(-96, 8);
        check.True(Sinks(Exposed(), Passing(0, -64), Low()) && Sinks(Exposed(), Low(), Passing(0, -64)), "反例：槽的地址已经逃逸，逃逸时的内容与之后存入的地址都可能被读取");
        check.True(!Sinks(Exposed(), Low(), new Store(3, new FrameAddress(-64), Expr.C(0, 64)), Passing(0, -64)), "槽的地址逃逸之前，存过的地址已被覆盖：不逃逸");
        // 槽 -64 存放槽 -48 的地址，槽 -48 存放 -96：沿着地址逐层追。
        Store Outer() => new(1, new FrameAddress(-64), new FrameAddress(-48));
        check.True(Sinks(Known(), Low(-48), Outer(), Passing(0, -64)) && Sinks(Known(), Outer(), Passing(0, -64), Low(-48)), "经槽中地址间接指到的内容同样逃逸，包括之后才存入的");
        check.True(Sinks(Known(), Low(-80), new Store(2, new FrameAddress(-48), new FrameAddress(-80)), Outer(), Passing(0, -64)), "地址套着地址时一直追到底");
        check.True(!Sinks(Known(), Low(-48), Outer(), new Store(3, new FrameAddress(-48), Expr.C(0, 64)), Passing(0, -64)), "间接指到的内容在逃逸之前已被覆盖：不逃逸");

        FrameModel Graph(IFrameCallEffects effects, Action<Block[]> link, params Stmt[][] blocks)
        {
            var built = blocks.Select((b, i) => new Block((ulong)i * 16) { Statements = [.. b] }).ToArray();
            link(built);
            return new(new() { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [.. built] }, effects);
        }
        bool Loop(bool back) => Graph(Known(), b =>
        {
            MachineFunction.AddEdge(b[0], b[1]);
            if (back) MachineFunction.AddEdge(b[1], b[1]);
            MachineFunction.AddEdge(b[1], b[2]);
        }, [], [Passing(0, -64), Keep()], [new Return(60)]).Escaped(-16, 8);
        check.True(Loop(back: true) && !Loop(back: false), "经回边到达的写入算，没有回边时不算");
        bool Branches(bool joined) => Graph(Exposed(), b =>
        {
            MachineFunction.AddEdge(b[0], b[1]);
            MachineFunction.AddEdge(b[0], b[2]);
            if (joined) MachineFunction.AddEdge(b[1], b[2]);
        }, [], [Passing(0, -64)], [Low(), new Return(60)]).Escaped(-96, 8);
        check.True(Branches(joined: true) && !Branches(joined: false), "逃逸与存入在互不到达的分支上：不逃逸");
        // 从写入起向后检查旧值：逃逸点在写入之前或在后面的路径上才算观察。
        bool Hidden(params Stmt[] statements)
        {
            var block = new Block(0) { Statements = [.. statements, new Return(60)] };
            return new FrameModel(new() { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [block] }, Exposed())
                .UnobservedAfter(block, block.Statements.FindIndex(s => s.Address == 2), -64, 8);
        }
        Store Clear() => new(3, new FrameAddress(-64), Expr.C(0, 64));
        check.True(Hidden(Keep(), Clear(), Passing(4, -64)), "写入的内容在槽逃逸之前已被覆盖：没有观察者");
        check.True(!Hidden(Keep(), Passing(4, -64), Clear()) && !Hidden(Passing(0, -64), Keep(), Clear()), "反例：槽在写入之前已经逃逸，或在覆盖之前逃逸");
        // 逐字节看：几次较窄的写入合起来盖住它，或者后来读的只是重新写过的那几个字节。
        Store Part(long offset) => new(3, new FrameAddress(offset), Expr.C(0, 32));
        Define Half(long offset) => new(5, Temp(40, 32), new Load(new FrameAddress(offset), 32));
        check.True(Hidden(Keep(), Part(-64), Part(-60), Passing(4, -64)) && Hidden(Keep(), Part(-60), Half(-60)), "分两次盖住，或只读重新写过的一半：旧值没有观察者");
        check.True(!Hidden(Keep(), Part(-64), Passing(4, -64)) && !Hidden(Keep(), Part(-60), Half(-64)), "反例：还有一半没有盖住就读到它");
        bool Handled(bool exceptional) => Graph(Known(), b =>
        {
            if (exceptional) MachineFunction.AttachHandler(b[0], b[1]);
            else MachineFunction.AddEdge(b[0], b[1]);
        }, [Keep(), new Call(8, CallKind.Direct, Expr.C(0x40, 64)), new Store(9, new FrameAddress(-64), Expr.C(0, 64))], [Passing(0, -64), new Return(60)]).Escaped(-16, 8);
        check.True(Handled(exceptional: true) && !Handled(exceptional: false), "异常可能在覆盖之前离开：处理块仍看得到旧地址");

        check.True(Graph(Known(), b =>
        {
            MachineFunction.AddEdge(b[0], b[1]);
            MachineFunction.AttachHandler(b[1], b[2]);
        }, [Keep()], [new Call(8, CallKind.Direct, Expr.C(0x40, 64)), new Store(9, new FrameAddress(-64), Expr.C(0, 64))], [Passing(0, -64), new Return(60)]).Escaped(-16, 8),
            "异常离开的块之前存入的地址，处理块同样看得到");
        // 同一个槽先后存放两个地址，各读一次：求指向关系的途中陆续发现写入，后一次读取取到后一个地址。
        Define Taken(int into) => new(4, Temp(into), new Load(new FrameAddress(-64), 64));
        var reused = Model(new Effects(_ => ArgumentUse.Unknown, 0), Keep(), Taken(30), Low(), Taken(31), new Call(5, CallKind.Direct, Expr.C(0x40, 64)) { Arguments = [new Use(Temp(31), 64)] });
        check.True(reused.Escaped(-96, 8) && reused.Targets(new Use(Temp(30), 64)).SequenceEqual([-16L]) && reused.Targets(new Use(Temp(31), 64)).SequenceEqual([-96L]),
            "同一个槽先后存放的两个地址，各次读取取到各自的那一个");

        // 签名已知的调用确实读取它的栈实参，与槽在别处有没有被直接读取无关。
        var elsewhere = new Define(5, Temp(21), new Load(new FrameAddress(-64), 64));
        bool OnStack(int? stack) => Leaks(new Effects(_ => ArgumentUse.None, stack), Keep(), Passing(0, -200, -64), elsewhere);
        check.True(OnStack(8) && !OnStack(null), "已知的栈实参读取不因槽在别处被直接读取而忽略；读取长度未知时，被直接读取过的槽是私有保存");
        Stmt[] padding = [.. Enumerable.Range(0, 9000).Select(i => new Define(0, Temp(1000 + i), Expr.C(0, 64)))];
        check.True(!Leaks(Known(), [.. padding, Passing(0, -64), Keep()]) && Leaks(Known(), [Keep(), .. padding, Passing(0, -64)]), "函数再长也按实际次序判断");

        // 路径复制出的两条写入内容相同、位置不同，各算各的。
        bool Copied(bool kept) => Graph(Known(), b =>
        {
            MachineFunction.AddEdge(b[0], b[1]);
            MachineFunction.AddEdge(b[0], b[2]);
        }, [], [Keep(), new Return(60)], kept ? [Keep(), Passing(0, -64), new Return(60)] : [Passing(0, -64), Keep(), new Return(60)]).Escaped(-16, 8);
        check.True(Copied(kept: true) && !Copied(kept: false), "内容相同的写入出现在两条路径上时，每一条都按自己的位置判断");
        bool CopiedLater() => Graph(Exposed(), b =>
        {
            MachineFunction.AddEdge(b[0], b[1]);
            MachineFunction.AddEdge(b[0], b[2]);
        }, [], [Low(), new Return(60)], [Passing(0, -64), Low(), new Return(60)]).Escaped(-96, 8);
        check.True(CopiedLater(), "槽逃逸之后的写入有内容相同的另一份在别的路径上时，仍算可被读取");

        // 逃逸处看不到已被覆盖的地址；只有回到前面再次存入时才可能被读取。
        bool Around(bool back, bool apart)
        {
            Stmt[] store = [Low()], expose = [Clear(), Passing(4, -64)];
            return Graph(Exposed(), b =>
            {
                for (var i = 0; i + 1 < b.Length; i++) MachineFunction.AddEdge(b[i], b[i + 1]);
                if (back) MachineFunction.AddEdge(b[^2], b[1]);
            }, apart ? [[], store, expose, [new Return(60)]] : [[], [.. store, .. expose], [new Return(60)]]).Escaped(-96, 8);
        }
        foreach (var apart in new[] { false, true })
            check.True(Around(back: true, apart) && !Around(back: false, apart), $"覆盖之后逃逸：回到写入处才可能被读取（{(apart ? "两块" : "一块")}的回路）");
        // 位集跨过 64 位：上百个块的长链，以及同一个槽的上百条写入。
        bool Chain(bool after)
        {
            var blocks = Enumerable.Range(0, 150).Select(_ => Array.Empty<Stmt>()).ToArray();
            blocks[after ? 5 : 140] = [Passing(0, -64)];
            blocks[after ? 140 : 5] = [Low(), Clear()];
            return Graph(Exposed(), b => { for (var i = 0; i + 1 < b.Length; i++) MachineFunction.AddEdge(b[i], b[i + 1]); }, blocks).Escaped(-96, 8);
        }
        check.True(Chain(after: true) && !Chain(after: false), "隔着上百个块仍分得清先后");
        var joined = Graph(Known(), b =>
        {
            for (var i = 1; i + 1 < b.Length; i++)
            {
                MachineFunction.AddEdge(b[0], b[i]);
                MachineFunction.AddEdge(b[i], b[^1]);
            }
        }, [[], .. Enumerable.Range(0, 100).Select(i => new Stmt[] { new Store(2, new FrameAddress(-64), new FrameAddress(-96 - 8 * i)) }), [Passing(0, -64)]]);
        check.True(joined.Escaped(-96 - 8 * 99, 8) && !joined.Escaped(-96 - 8 * 100, 8), "同一个槽有上百条写入时，每一条都能到达合流之后的读取");
        // 入口 SP 以上与以下的地址各有各的上界，记住其中一个不能代替另一个；更低的地址后到时仍要记下。
        Store Into(long slot, long value) => new(2, new FrameAddress(slot), new FrameAddress(value));
        var several = Model(new Effects(_ => new(40, MemoryAccess.Read, false), 0), Into(-64, 24), Into(-56, -16), Into(-48, 8), Into(-40, -96), Into(-32, -24), Passing(0, -64));
        check.True(several.Escaped(8, 8) && several.Escaped(-96, 8) && !several.Escaped(0, 8) && !several.Escaped(-104, 8), "同一处逃逸的多个地址合并后，覆盖的范围不变");
    }

    /// <summary>机器码相同的方法共用地址：读取与写出取并集，隐藏 MethodInfo 的位置不一致时不指定。</summary>
    private static void Signatures(Assertions check)
    {
        var (a, b, c, f) = (Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2), Storage.Vec(0));
        CallSignature Form(CallInput[] reads, Storage[] results, Storage? hidden) =>
            new(reads, results, "metadata") { MethodInfo = hidden, MethodInfos = hidden is { } register ? [register] : [] };
        var empty = Form([a, b], [], b);
        var returning = Form([a, b, c], [a], c);
        check.True(FactCallSignatures.Merge([]) is null && ReferenceEquals(FactCallSignatures.Merge([empty]), empty), "没有登记的方法时没有签名，只有一种签名时原样使用");
        var merged = FactCallSignatures.Merge([empty, returning, Form([a, b], [f], b)])!;
        check.True(merged.Reads.SequenceEqual([a, b, c]) && merged.Results.SequenceEqual([a, f]), "无返回值的方法与有返回值的方法共用地址时保留返回位置与全部实参");
        check.True(merged.MethodInfo is null && merged.MethodInfos.SequenceEqual([b, c]), "隐藏 MethodInfo 的位置不一致时不指定，只列出可能的位置");
        check.True(FactCallSignatures.Merge([empty, Form([a, b], [a], b)])!.MethodInfo == b, "位置一致时仍然指定");
        var (fifth, sixth) = (Storage.Slot(32), Storage.Slot(40));
        var longer = FactCallSignatures.Merge([Form([a, b, fifth], [], null), Form([a, b, c, fifth, sixth], [], null)])!;
        check.True(longer.Reads.SequenceEqual([a, b, fifth, c]) && !longer.Complete && merged.Complete, "栈上只列各方法共有的实参，其余的等目标确定；寄存器仍取并集");
    }
}

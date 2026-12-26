using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;

namespace Cpp2CS.Tests;

/// <summary>
/// 活动异常栈在帧上：数组后面紧跟 32 位长度，再往上、往下都是别的局部。栈顶沿路径求得出时，带下标的读取在提升之前就换成值，
/// 它够得着的局部照常提升；数组止于长度，长度之后的局部在正常路径上写过与数组无关。
/// </summary>
internal static class ExceptionTopChecks
{
    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = ContractChecks.GuardFacts(fixture);
        var (abi, model) = (facts.Abi, new Cpp2CS.Machine.Lifting.FactsCallModel(facts, facts.Abi.Convention));
        const long array = -0x40, length = -0x38, above = -0x30, below = -0x48;
        Variable T(int id) => new(Storage.Temp(id), 1);
        Expr V(int id, int width = 64) => new Use(T(id), width);
        var (condition, pointer) = (new Entry(abi.Convention.IntegerArguments[2]), new Entry(abi.Convention.IntegerArguments[0]));

        // 正常路径写两个局部，带着空栈（下标 -1）到合流；处理块压入异常，下标为 0。返回：读取换成了值，上下两个局部都提升。
        (bool Replaced, bool Above, bool Below) Promoted(bool counted, bool handler = true, long local = above, bool caught = false)
        {
            Block[] blocks = [.. Enumerable.Range(0, 3).Select(i => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40 })];
            blocks[1].IsLandingPad = handler;
            Store Low(ulong at, long offset) => new(at, new FrameAddress(offset), Expr.C(7, 32));
            blocks[0].Statements.AddRange([new Define(0, T(1), Expr.C(ulong.MaxValue, 64)), new Define(1, T(5), new Load(pointer, 64)),
                new Store(2, new FrameAddress(local), V(5)), Low(3, local), Low(4, below), new Branch(8, new Compare(Cond.Ne, condition, Expr.C(0, 64)), 0x40, 0x80)]);
            if (caught) blocks[1].Statements.Add(new Call(0x40, CallKind.Direct, Expr.C(0x9000, 64)) { Op = new(OpKind.BeginCatch, null), Arguments = [pointer], Defines = [T(7)] });
            blocks[1].Statements.AddRange([new Define(0x40, T(2), Expr.C(0, 64)), new Define(0x41, T(6), new Load(caught ? V(7) : pointer, 64)), new Store(0x44, new FrameAddress(array), V(6)), new Jump(0x48, 0x80)]);
            var top = new Define(0x84, T(4), new Load(new Binary(BinOp.Add, new FrameAddress(array), new Binary(BinOp.Shl, V(3), Expr.C(3, 64), 64), 64), 64));
            blocks[2].Statements.AddRange([new Phi(0x80, T(3), [T(1), T(2)]), top]);
            if (counted) blocks[2].Statements.Add(new Store(0x88, new FrameAddress(length), V(3, 32)));
            blocks[2].Statements.AddRange([new Store(0x90, pointer, V(4)), new Store(0x94, pointer, new Load(new FrameAddress(local), 64)), new Store(0x98, pointer, new Load(new FrameAddress(below), 64)), new Return(0x9c)]);
            MachineFunction.AddEdge(blocks[0], blocks[2]);
            MachineFunction.AddEdge(blocks[0], blocks[1]);
            MachineFunction.AddEdge(blocks[1], blocks[2]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0xa0, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            var result = MemoryPromotion.Run(function, new([], null, null, 0), c => new(c, [], null), abi, model, abi.Convention.StackPointer);
            bool Kept(long offset) => result.TryGet(out var layout, out _) && layout.Find(LocalSpace.Frame, offset, 8) is { Promoted: true };
            return (!function.Blocks.SelectMany(b => b.Statements).SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>().Any(l => l.Address is Binary { Right: not Const }), Kept(local), Kept(below));
        }
        check.True(Promoted(counted: true) is (true, true, true), "数组后面有长度：栈顶换成各路径上的值，上方与下方的局部都提升，空栈的下标 -1 不碰下方的局部");
        check.True(Promoted(counted: false) is (false, false, _), "反例：找不到长度时，上方在正常路径上写过的位置可能就是数组的元素，读取保留，那里不提升");
        check.True(Promoted(counted: false, caught: true) is (true, true, true), "找不到长度，但压进去的是刚捕获的异常：它只能是异常栈，止于正常路径上写过的位置");
        check.True(Promoted(counted: true, handler: false) is (false, _, _), "反例：内容不是在异常路径上写入的，是普通数组，读取保留");

        // 长度一直留在栈槽里：正常路径写 0，处理块压入异常后写 1，合流之后读出来，栈顶在长度减一的位置。返回读取换成的合流的来源，保留时为空。
        Variable?[] Stored(bool cleared = true, Action<Block, Define>? change = null)
        {
            Block[] blocks = [.. Enumerable.Range(0, 3).Select(i => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40 })];
            blocks[1].IsLandingPad = true;
            Store Length(ulong at, ulong value) => new(at, new FrameAddress(length), Expr.C(value, 32));
            if (cleared) blocks[0].Statements.Add(Length(4, 0));
            blocks[0].Statements.Add(new Branch(8, new Compare(Cond.Ne, condition, Expr.C(0, 64)), 0x40, 0x80));
            blocks[1].Statements.AddRange([new Define(0x40, T(6), new Load(pointer, 64)), new Store(0x44, new FrameAddress(array), V(6)), Length(0x46, 1), new Jump(0x48, 0x80)]);
            var index = new Binary(BinOp.Add, new Use(T(3), 64), Expr.C(ulong.MaxValue, 64), 64);
            var top = new Define(0x84, T(4), new Load(new Binary(BinOp.Add, new FrameAddress(array), new Binary(BinOp.Shl, index, Expr.C(3, 64), 64), 64), 64));
            blocks[2].Statements.AddRange([new Define(0x80, T(3), new Ir.Convert(ConvKind.SignExtend, new Load(new FrameAddress(length), 32), 64)), top, new Store(0x90, pointer, V(4)), new Return(0x9c)]);
            change?.Invoke(blocks[2], top);
            MachineFunction.AddEdge(blocks[0], blocks[2]);
            MachineFunction.AddEdge(blocks[0], blocks[1]);
            MachineFunction.AddEdge(blocks[1], blocks[2]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0xa0, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            var next = 900;
            ExceptionStackValues.TopValues(function, new CallMemoryEffects(c => new(c, [], null), abi, settled: true), () => new(Storage.Temp(next++), 1));
            return blocks[2].Statements.OfType<Define>().Single(d => d.Target == T(4)).Value is Use chosen && blocks[2].Statements.OfType<Phi>().SingleOrDefault(p => p.Target == chosen.Variable) is { } phi ? phi.Sources : [];
        }
        check.True(Stored() is [{ } empty, { } thrown] && thrown == T(6) && empty != T(6), "长度留在栈槽里、几条路径各写各的：栈顶在它们合流的地方选，空栈那条取 0");
        check.True(Stored(cleared: false) is [], "反例：有一条路径没有写过长度");
        Store Pushed(ulong at) => new(at, new FrameAddress(array), Expr.C(7, 64));
        check.True(Stored(change: (b, top) => b.Statements.Insert(b.Statements.IndexOf(top), Pushed(0x82))) is [], "反例：读出长度之后又写了数组，那时的栈顶不是这里的");
        check.True(Stored(change: (b, _) => b.Statements.Insert(0, Pushed(0x7f))) is [], "反例：合流之后、读出长度之前又写了数组");
        // 处理块压入异常，之后只有一条路径写了长度。
        bool Partly(bool always)
        {
            Block[] blocks = [.. Enumerable.Range(0, 4).Select(i => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40, IsLandingPad = i == 1 })];
            Store Length(ulong at) => new(at, new FrameAddress(length), Expr.C(1, 32));
            blocks[0].Statements.Add(new Jump(0, 0x40));
            blocks[1].Statements.AddRange([new Define(0x40, T(6), new Load(pointer, 64)), new Store(0x44, new FrameAddress(array), V(6)), .. always ? new[] { Length(0x46) } : [], new Branch(0x48, new Compare(Cond.Ne, condition, Expr.C(0, 64)), 0x80, 0xc0)]);
            blocks[2].Statements.AddRange([Length(0x80), new Jump(0x84, 0xc0)]);
            var top = new Define(0xc4, T(4), new Load(new Binary(BinOp.Add, new FrameAddress(array), new Binary(BinOp.Shl, new Binary(BinOp.Add, V(3), Expr.C(ulong.MaxValue, 64), 64), Expr.C(3, 64), 64), 64), 64));
            blocks[3].Statements.AddRange([new Define(0xc0, T(3), new Ir.Convert(ConvKind.SignExtend, new Load(new FrameAddress(length), 32), 64)), top, new Store(0xc8, pointer, V(4)), new Return(0xcc)]);
            foreach (var (from, to) in new[] { (0, 1), (1, 2), (1, 3), (2, 3) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            var next = 900;
            ExceptionStackValues.TopValues(function, new CallMemoryEffects(c => new(c, [], null), abi, settled: true), () => new(Storage.Temp(next++), 1));
            return blocks[3].Statements.OfType<Define>().Single(d => d.Target == T(4)).Value is not Load;
        }
        check.True(Partly(always: true) && !Partly(always: false), "处理块之后长度每条路径都写过才用得上；反例：压入之后有一条路径没有写长度，它是多少说不清");

        // 普通数组 p[4]，元素是两个 32 位整数：下标 i 存进 p[1] 的一半，看上去像紧跟着 p[0] 的长度。两次读 p[i] 之间 p[2] 换过内容，i 是 2 或 3。
        // 三个写入的值由 stored 给出；caught 时在此之前还有一个处理块写过 p[0]；pushed 时内容都在处理块里写入。返回第二次读取是否保留。
        bool Kept(Func<Expr, Expr> stored, bool half = true, bool caught = false, bool pushed = false, Expr? replaced = null)
        {
            Block[] blocks = [.. Enumerable.Range(0, 6).Select(i => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40 })];
            Store Element(ulong at, int k, Expr value) => new(at, new FrameAddress(array + 8 * k), value);
            Define Indexed(ulong at, int into) => new(at, T(into), new Load(new Binary(BinOp.Add, new FrameAddress(array), new Binary(BinOp.Shl, V(3), Expr.C(3, 64), 64), 64), 64));
            blocks[0].Statements.AddRange([.. Enumerable.Range(0, 4).Select(k => new Define(0, T(10 + k), new Load(new Binary(BinOp.Add, pointer, Expr.C((ulong)k * 8, 64), 64), 64))),
                new Define(1, T(5), stored(V(11))), new Define(2, T(6), stored(V(12))), new Define(3, T(7), stored(V(13))), Element(4, 0, Expr.C(0, 64)), new Branch(8, new Compare(Cond.Ne, condition, Expr.C(1, 64)), 0x140, 0x40)]);
            blocks[1].Statements.AddRange([Element(0x40, 2, V(5)), Element(0x41, 3, V(6)), new Branch(0x44, new Compare(Cond.Ne, condition, Expr.C(0, 64)), 0x80, 0xc0)]);
            blocks[2].Statements.AddRange([new Define(0x80, T(1), Expr.C(2, 64)), new Jump(0x84, 0x100)]);
            blocks[3].Statements.AddRange([new Define(0xc0, T(2), Expr.C(3, 64)), new Jump(0xc4, 0x100)]);
            blocks[4].Statements.AddRange([new Phi(0x100, T(3), [T(1), T(2)]), Indexed(0x108, 8), Element(0x10c, 2, replaced ?? V(7)), Indexed(0x110, 9),
                new Store(0x114, pointer, V(8)), new Store(0x118, pointer, V(9)), new Return(0x11c)]);
            if (half) blocks[4].Statements.Insert(1, new Store(0x104, new FrameAddress(length), V(3, 32)));
            if (caught) blocks[5].Statements.Add(Element(0x140, 0, V(10)));
            blocks[5].Statements.Add(new Jump(0x144, 0x40));
            (blocks[5].IsLandingPad, blocks[1].IsLandingPad) = (caught, pushed);
            foreach (var (from, to) in new[] { (0, 1), (0, 5), (5, 1), (1, 2), (1, 3), (2, 4), (3, 4) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x180, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            var next = 950;
            ExceptionStackValues.TopValues(function, new CallMemoryEffects(c => new(c, [], null), abi, settled: true), () => new(Storage.Temp(next++), 1));
            return blocks[4].Statements.OfType<Define>().Single(d => d.Target == T(9)).Value is Load;
        }
        check.True(Kept(v => v), "反例：没有在异常路径上压过栈的是普通数组，它的元素里存着下标也不当作长度，两次读取都保留");
        check.True(Kept(v => v, caught: true), "反例：处理块里也写过第一个元素时，下标越过了那个槽，它不是长度");
        check.True(Kept(v => new Binary(BinOp.Add, v, Expr.C(1, 64), 64), half: false), "反例：元素是 64 位的和时同样是数组的内容，不当作长度略过");
        check.True(Kept(v => v, half: false, pushed: true, replaced: Expr.C(7, 64)), "反例：两次读取之间写入的是常量，内容同样换过");
        LeaveTargets(check);
    }

    /// <summary>
    /// 较早版本的 finally 用帧上的小栈记离开之后跳到哪：元素是 32 位常量，后面紧跟栈深。正常路径压入一项，处理块带着空栈到合流，finally 之后读栈顶。
    /// </summary>
    private static void LeaveTargets(Assertions check)
    {
        const long array = -0x40, depth = -0x3c;
        var pointer = new Entry(Storage.Gpr(0));
        Variable T(int id) => new(Storage.Temp(id), 1);
        // 返回读取换成了什么：常量，或合流的各个来源；没有换时为空。second：另一条正常路径压入的值。
        ulong[] Top(ulong? second = null, bool stored = false, Stmt? body = null, Stmt? before = null, Expr? pushed = null, bool saved = false, ulong? guard = null)
        {
            Block[] blocks = [.. Enumerable.Range(0, guard is null ? 5 : 7).Select(i => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40 })];
            blocks[2].IsLandingPad = true;
            Branch Either(ulong at, ulong value, ulong one, ulong other) => new(at, new Compare(Cond.Eq, new Entry(Storage.Gpr(1)), Expr.C(value, 64)), one, other);
            void Push(Block block, Expr value) => block.Statements.AddRange([new Store(block.Start + 1, new FrameAddress(array), value), new Store(block.Start + 2, new FrameAddress(depth), Expr.C(1, 32))]);
            blocks[0].Statements.AddRange([new Define(0, T(1), Expr.C(1, 64)), Either(8, 0, 0x40, 0xc0)]);
            // 常量成对写入：元素与栈深合成一个 64 位常量。
            if (pushed is null) blocks[1].Statements.Add(new Store(0x41, new FrameAddress(array), Expr.C(1UL << 32 | 0x14, 64))); else Push(blocks[1], pushed);
            if (before is not null) blocks[1].Statements.Add(before);
            blocks[1].Statements.Add(Either(0x48, 1, 0x80, 0x100));
            blocks[2].Statements.AddRange([new Define(0x80, T(2), Expr.C(0, 64)), new Store(0x84, new FrameAddress(depth), Expr.C(0, 32)), new Jump(0x88, 0x100)]);
            Push(blocks[3], Expr.C(second ?? 0x14, 32));
            blocks[3].Statements.Add(new Jump(0xc8, 0x100));
            Expr count = stored ? new Load(new FrameAddress(depth), 32) : new Use(T(3), 64);
            if (!stored) blocks[4].Statements.Add(new Phi(0x100, T(3), [T(1), T(2), T(1)]));
            else { blocks[4].Statements.Add(new Define(0x100, T(5), new Ir.Convert(ConvKind.ZeroExtend, count, 64))); count = new Use(T(5), 64); }
            if (body is not null) blocks[4].Statements.Add(body);
            var top = new Load(new Binary(BinOp.Add, new FrameAddress(array), new Binary(BinOp.Shl, new Binary(BinOp.Sub, count, Expr.C(1, 64), 64), Expr.C(2, 64), 64), 64), 32);
            // 数组下面紧挨着保存的寄存器；读取之前可以先判栈不空。
            if (saved) blocks[0].Statements.Insert(0, new Store(0, new FrameAddress(array - 8), new Entry(Storage.Gpr(21))));
            var reader = guard is null ? blocks[4] : blocks[5];
            reader.Statements.AddRange([new Define(0x110, T(4), top), new Store(0x114, pointer, new Use(T(4), 32)), new Return(0x118)]);
            if (guard is { } tested)
            {
                blocks[4].Statements.Add(new Branch(0x10c, new Compare(Cond.Eq, new Ir.Convert(ConvKind.Truncate, count, 32), Expr.C(tested, 32)), 0x180, 0x140));
                blocks[6].Statements.Add(new Return(0x180));
                MachineFunction.AddEdge(blocks[4], blocks[6]);
                MachineFunction.AddEdge(blocks[4], blocks[5]);
            }
            foreach (var (from, to) in new[] { (0, 1), (0, 3), (1, 4), (1, 2), (2, 4), (3, 4) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x1c0, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            var next = 900;
            PathConstantElements.Run(function, new CallMemoryEffects(c => new(c, [], null), ContractChecks.GuardFacts(RuleCheckModel.Build(false)).Abi, settled: true), () => T(next++));
            check.Equal(0, Cpp2CS.Machine.Ssa.SsaCheck.Verify(function, Dominators.Compute(function)).Count, "换掉之后仍然先定义后使用");
            return function.Blocks.SelectMany(b => b.Statements).OfType<Define>().Single(d => d.Target == T(4)).Value switch
            {
                Const constant => [constant.Value],
                Use use => [.. blocks[4].Statements.OfType<Phi>().Single(p => p.Target == use.Variable).Sources.Select(v => ((Const)function.Blocks.SelectMany(b => b.Statements).OfType<Define>().Single(d => d.Target == v).Value).Value)],
                _ => [],
            };
        }
        check.True(Top() is [0x14], "只有一个离开目标：空栈那条路径读到的内容未定义，栈顶就是它");
        check.True(Top(second: 0x20) is [0x14, 0, 0x20], "两个离开目标：按路径合流");
        check.True(Top(stored: true) is [0x14], "栈深留在帧槽里");
        check.True(Top(second: 0x20, stored: true) is [0x14, 0, 0x20], "栈深留在帧槽里，两个离开目标");
        check.True(Top(saved: true, guard: 0) is [0x14] && Top(saved: true, guard: 0, stored: true) is [0x14], "判过栈不空：空栈那条路径走不到读取，下面是什么都无关");
        check.True(Top(saved: true) is [] && Top(saved: true, guard: 2) is [], "反例：没有判过栈不空，读到的可能是下面保存的寄存器");
        check.True(Top(body: new Store(0x104, new FrameAddress(array), Expr.C(0x30, 32))) is [], "反例：合流之后又写了这个元素");
        check.True(Top(body: new Store(0x104, new FrameAddress(array - 8), Expr.C(0x30, 32))) is [0x14], "合流之后写的是别处");
        check.True(Top(pushed: new Use(T(1), 32)) is [], "反例：写入的不是常量");
        check.True(Top(before: new Store(0x44, pointer, new FrameAddress(array))) is [], "反例：数组的地址存到了别处");
        check.True(Top(before: new Store(0x44, new FrameAddress(array + 1), Expr.C(1, 8))) is [], "反例：一条路径上又改写了元素的一部分");
    }
}

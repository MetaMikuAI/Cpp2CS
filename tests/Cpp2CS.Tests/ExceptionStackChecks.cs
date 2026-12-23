using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;

namespace Cpp2CS.Tests;

/// <summary>活动异常栈的下标寻址：左移三位与乘八在三处识别中等价，其他元素大小不是异常栈。</summary>
internal static class ExceptionStackChecks
{
    private sealed class NoEffects : IFrameCallEffects
    {
        public ArgumentUse Argument(Call call, int index) => default;
        public bool WritesEscaped(Call call) => false;
        public int? StackRead(Call call) => 0;
    }

    public static void Run(Assertions check)
    {
        (string Name, bool Element, Func<Expr, Expr> Scale)[] forms =
        [
            ("左移三位", true, i => new Binary(BinOp.Shl, i, Expr.C(3, 64), 64)),
            ("乘八", true, i => new Binary(BinOp.Mul, i, Expr.C(8, 64), 64)),
            ("左移两位", false, i => new Binary(BinOp.Shl, i, Expr.C(2, 64), 64)),
            ("乘四", false, i => new Binary(BinOp.Mul, i, Expr.C(4, 64), 64)),
        ];
        foreach (var (name, element, scale) in forms)
        {
            check.Equal(element, Peek(scale), $"{name}：push 之后读同一下标，读取换成写入的值");
            check.Equal(element, Selected(scale), $"{name}：下标是常量的合流，读取按入边取到达的写入");
            check.Equal(element, Top(scale), $"{name}：栈深是合流，栈顶按入边取到达的写入");
        }
        Fixed(check);
        FoldedTop(check);
        Arrays(check, forms.Where(f => f.Element).Select(f => (f.Name, f.Scale)));
    }

    /// <summary>普通的栈上数组不是异常栈：正常路径上的下标写入不删，中间有别的写入时下标读取不取之前写入的值。</summary>
    private static void Arrays(Assertions check, IEnumerable<(string Name, Func<Expr, Expr> Scale)> forms)
    {
        foreach (var (name, scale) in forms)
        {
            var element = new Block(4) { Statements = [new Store(4, Slot(-32, scale(new Use(V(0), 64))), Expr.C(5, 64)),
                new Define(8, V(2), new Load(new FrameAddress(-16), 64)), new Return(12)] };
            Execute(element);
            check.True(element.Statements.OfType<Store>().Count() == 1, $"{name}：a[i]=5; return a[2] 的下标写入保留");
            foreach (var (between, kept) in new (Stmt, string)[] {
                (new Store(6, new FrameAddress(-16), Expr.C(7, 64)), "固定偏移写入"),
                (new Store(6, new Binary(BinOp.Add, Slot(-32, scale(new Use(V(3), 64))), Expr.C(8, 64), 64), new Use(V(4), 64)), "带位移的下标写入") })
            {
                var blocked = new Block(4) { IsLandingPad = true, Statements = [new Store(4, Slot(-32, scale(new Use(V(0), 64))), new Use(V(1), 64)), between,
                    new Define(8, V(2), new Load(Slot(-32, scale(new Use(V(0), 64))), 64)), new Return(12)] };
                Execute(blocked);
                check.True(blocked.Statements.OfType<Define>().Single(d => d.Target == V(2)).Value is Load, $"{name}：两次访问之间的{kept}可能改写同一元素，读取保留");
            }
        }

        // i = φ(i0, …); a[i] = x; a[2] = i0; 读 a[i]：写入 a[2] 的是合流的一个来源，a[2] 不是长度槽，它可能就是 a[i]。
        foreach (var (name, scale) in forms)
        {
            var merged = new Block(4) { Statements = [new Phi(4, V(0), [V(5)]), new Store(4, Slot(-32, scale(new Use(V(0), 64))), new Use(V(1), 64)),
                new Store(6, new FrameAddress(-16), new Use(V(5), 64)), new Define(8, V(2), new Load(Slot(-32, scale(new Use(V(0), 64))), 64)), new Return(12)] };
            Execute(merged);
            check.True(merged.Statements.OfType<Define>().Single(d => d.Target == V(2)).Value is Load, $"{name}：下标的合流来源写入另一个元素之后，读取保留");
        }

        // 只写常量的数组、正常路径上写过内容的数组都不是异常栈。
        Func<Expr, Expr> shifted = i => new Binary(BinOp.Shl, i, Expr.C(3, 64), 64);
        var constants = new Block(4) { IsLandingPad = true, Statements = [new Store(4, Slot(-32, shifted(new Use(V(0), 64))), Expr.C(5, 64)), new Return(12)] };
        Execute(constants);
        check.True(constants.Statements.OfType<Store>().Any(), "没有写入过异常对象的数组不当作异常栈");
        Promoted(check, shifted);
        foreach (var top in new[] { false, true })
        {
            check.True(Empty(inHandler: true, top) && !Empty(inHandler: false, top), $"{(top ? "TopValues" : "SelectedSlots")}：空栈取 0 只对内容写在 catch 路径上的异常栈成立");
        }

        // 栈深在一条入边上是 -1（空栈）：异常栈取 0；普通数组的这条入边读的是数组之下的内容，不能换成 0。
        static bool Empty(bool inHandler, bool top)
        {
            var entry = new Block(0) { Statements = [new Define(0, V(2), Expr.C(ulong.MaxValue, 64)), new Branch(0, Expr.C(1, 1), 4, 12)] };
            var push = new Block(4) { IsLandingPad = inHandler, Statements = [new Define(4, V(3), Expr.C(0, 64)), new Define(4, V(1), new Load(new Use(V(7), 64), 64)),
                new Store(4, new FrameAddress(-32), new Use(V(1), 64)), new Jump(4, 12)] };
            var load = new Define(16, V(5), new Load(Slot(-32, new Binary(BinOp.Shl, new Use(V(4), 64), Expr.C(3, 64), 64)), 64));
            var merge = new Block(12) { Statements = [new Phi(12, V(4), [V(2), V(3)]), load, new Return(20)] };
            MachineFunction.AddEdge(entry, merge);
            MachineFunction.AddEdge(entry, push);
            MachineFunction.AddEdge(push, merge);
            var function = new MachineFunction { Entry = 0, Range = new(0, 24, CodeRegion.Managed, default), Blocks = [entry, push, merge] };
            function.Renumber();
            var fresh = 950;
            if (top) ExceptionStackValues.TopValues(function, new NoEffects(), () => new(Storage.Temp(fresh++), 1));
            else ExceptionStackValues.SelectedSlots(function, new NoEffects(), () => new(Storage.Temp(fresh++), 1));
            return !merge.Statements.OfType<Define>().Any(d => d.Target == V(5) && d.Value is Load);
        }

        static void Execute(Block body)
        {
            var entry = new Block(0) { Statements = [new Jump(0, 4)] };
            MachineFunction.AddEdge(entry, body);
            ExceptionStackValues.Run(new() { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [entry, body] });
        }
    }

    /// <summary>内存提升之后栈槽已是 SSA 值，不再以帧地址出现：数组仍止于它上方最近的单元，带下标的写入要求这个单元是长度槽。</summary>
    private static void Promoted(Assertions check, Func<Expr, Expr> scale)
    {
        // 数组在 -32，单元 0 是长度槽，在 -16；read 时还读取 -8 处的另一个局部。
        var (length, next) = (new Variable(Storage.Local(0, 32), 1), new Variable(Storage.Local(0, 32), 2));
        bool Removed(Stmt before, Expr index, bool read, params Cell[] cells)
        {
            var pad = new Block(4) { IsLandingPad = true, Statements = [before, new Store(5, Slot(-32, scale(index)), new Use(V(1), 64)), new Return(12)] };
            if (read) pad.Statements.Insert(2, new Define(8, V(2), new Load(new FrameAddress(-8), 64)));
            var entry = new Block(0) { Statements = [new Phi(0, length, [length]), new Jump(0, 4)] };
            MachineFunction.AddEdge(entry, pad);
            ExceptionStackValues.Run(new() { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [entry, pad] }, new(cells));
            return !pad.Statements.OfType<Store>().Any();
        }
        Expr held = new Ir.Convert(ConvKind.SignExtend, new Use(next, 32), 64);
        Stmt advanced = new Define(4, next, new Binary(BinOp.Add, new Use(length, 32), Expr.C(1, 32), 32)), merged = new Phi(4, next, [length]);
        Cell depth = new(0, LocalSpace.Frame, -16, 4, null), memory = depth with { Escape = "地址运算" };
        check.True(Removed(advanced, held, true, depth) && Removed(merged, held, true, depth), "长度单元已提升：数组止于它，没有人读的 push 删去");
        check.True(!Removed(advanced, held, true, memory), "反例：长度单元没有提升时仍按帧上的读写判断，上方被读的位置不是长度槽");
        check.True(!Removed(advanced, held, true, depth with { Start = -4 }), "反例：长度单元在被读位置之上，被读的位置可能是数组的元素");
        check.True(!Removed(advanced, held, true, depth, new Cell(1, LocalSpace.Frame, -24, 8, null)), "反例：数组之上最近的已提升单元不是长度，它可能是数组的元素");
        check.True(!Removed(advanced, held, true, depth with { Space = LocalSpace.Result }), "反例：单元在另一个空间");
        check.True(Removed(advanced, held, false, memory, new Cell(1, LocalSpace.Frame, 8, 8, null)), "入口 SP 之上的单元是传入的内容，不是数组的边界");
        check.True(!Removed(advanced, held, false, memory, new Cell(1, LocalSpace.Frame, -24, 8, null)), "反例：入口 SP 之下的已提升单元可能是数组的元素，没有别的读取时同样保留");

        check.True(Removed(advanced, held, true, depth, new Cell(1, LocalSpace.Frame, -40, 8, null)), "数组之下的单元不是边界");
        check.True(Removed(advanced, held, true, depth, new Cell(1, LocalSpace.Result, -24, 8, null)), "另一个空间的单元不是边界");
        check.True(!Removed(advanced, held, true, depth with { Space = LocalSpace.Result }, new Cell(1, LocalSpace.Frame, -16, 4, null)), "反例：下标读自另一个空间的单元，不说明帧上同一偏移是长度槽");

        // 下标在寄存器里合流，来源是长度单元的一个版本。
        check.True(Removed(new Phi(4, V(6), [length]), new Use(V(6), 64), true, depth), "下标经合流读自已提升的长度单元");
        check.True(!Removed(new Phi(4, V(6), [V(5)]), new Use(V(6), 64), true, depth), "反例：合流的来源与长度单元无关");

        // 栈深是常量时 push 写固定槽，没有下标可供辨认长度槽，长度槽本身也可能整个消去。
        check.True(Constant(new Cell(0, LocalSpace.Frame, -16, 8, null)), "固定槽的 push 只到上方最近的单元为止，不要求那是长度槽");
        check.True(!Constant(new Cell(0, LocalSpace.Frame, -24, 8, null), wide: true), "反例：正常路径上的宽写入跨过上方的单元，不只是这个数组的内容");

        // 栈空时跳过 push，否则在固定槽 push 一次；合流后读栈顶。返回 push 是否删去。
        static bool Constant(Cell cell, bool wide = false)
        {
            var entry = new Block(0) { Statements = [new Define(0, V(2), Expr.C(ulong.MaxValue, 64)), new Branch(0, Expr.C(1, 1), 4, 12)] };
            if (wide) entry.Statements.Insert(0, new Store(0, new FrameAddress(-32), Expr.C(0, 128)));
            var push = new Block(4) { IsLandingPad = true, Statements = [new Define(4, V(3), Expr.C(0, 64)), new Define(4, V(1), new Load(new Use(V(7), 64), 64)),
                new Store(4, new FrameAddress(-32), new Use(V(1), 64)), new Jump(4, 12)] };
            var merge = new Block(12) { Statements = [new Phi(12, V(4), [V(2), V(3)]),
                new Define(16, V(5), new Load(Slot(-32, new Binary(BinOp.Shl, new Use(V(4), 64), Expr.C(3, 64), 64)), 64)), new Return(20)] };
            MachineFunction.AddEdge(entry, merge);
            MachineFunction.AddEdge(entry, push);
            MachineFunction.AddEdge(push, merge);
            var function = new MachineFunction { Entry = 0, Range = new(0, 24, CodeRegion.Managed, default), Blocks = [entry, push, merge] };
            function.Renumber();
            var fresh = 950;
            ExceptionStackValues.TopValues(function, new NoEffects(), () => new(Storage.Temp(fresh++), 1), new([cell]));
            return !push.Statements.OfType<Store>().Any();
        }
    }

    /// <summary>栈深已是常量：push 写固定槽，合流后 top() 读同一槽。单元覆盖这个槽、地址传给会保留它的调用时都不动。</summary>
    private static void Fixed(Assertions check)
    {
        Cell[] none = [], other = [new(0, LocalSpace.Frame, -64, 8, null)], covered = [new(0, LocalSpace.Frame, -32, 8, "地址运算")];
        check.Equal((true, 0), FixedSlots(none, null), "常量栈深：读取换成写入的值，写入随之删除");
        check.Equal((true, 0), FixedSlots(other, null), "常量栈深：单元在别处，仍然转发");
        check.Equal((false, 1), FixedSlots(covered, null), "常量栈深：写入属于已有单元，由提升决定，不在这里转发");
        check.Equal((false, 1), FixedSlots(none, -32), "常量栈深：槽的地址被调用保留，读写都留下");
        check.Equal((true, 0), FixedSlots(none, -8), "常量栈深：调用保留的是更高处的地址，不妨碍转发");
        check.Equal((false, 1), FixedSlots([new(0, LocalSpace.Frame, -28, 8, null)], null), "常量栈深：槽与已提升的单元重叠，那里的写入已是 SSA 值，不转发");
    }

    private static (bool Forwarded, int Stores) FixedSlots(Cell[] cells, long? passed)
    {
        var push = new Block(0) { Statements = [new Store(0, new FrameAddress(-32), new Use(V(1), 64)), new Jump(4, 8)] };
        if (passed is { } offset)
            push.Statements.Insert(1, new Call(2, CallKind.Direct, Expr.C(0x40, 64)) { Arguments = [new FrameAddress(offset)] });
        var top = new Block(8) { Statements = [new Define(8, V(2), new Load(new FrameAddress(-32), 64)), new Return(12)] };
        MachineFunction.AddEdge(push, top);
        var function = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [push, top] };
        ExceptionStackValues.FixedSlots(function, new(cells), new Retaining(), null);
        return (top.Statements.OfType<Define>().Single().Value is Use value && value.Variable == V(1), push.Statements.OfType<Store>().Count());
    }

    /// <summary>
    /// 两个处理块共用一个异常栈：第一个里栈深是常量，push 与 top() 都折叠成固定偏移；第二个里栈深是合流，push 带下标。
    /// 带下标的 push 说明这里是数组，固定偏移的读取按栈顶取值，读完之后两处 push 都没有人读。
    /// </summary>
    private static void FoldedTop(Assertions check)
    {
        check.Equal((true, 0), Folded(), "折叠的栈顶：固定偏移的读取换成写入的值，两处 push 随之删除");
        check.Equal((false, 1), Folded(indexed: false), "折叠的栈顶反例：没有带下标的 push，不当作异常栈");
        check.Equal((false, 2), Folded(read: -28), "折叠的栈顶反例：读取不在元素的边界上");
        check.Equal((false, 2), Folded(read: -40), "折叠的栈顶反例：读的是数组之下的位置");
        check.Equal((false, 3), Folded(between: new Store(6, Element(new Use(V(6), 64)), new Use(V(7), 64))), "折叠的栈顶反例：push 与读取之间另有带下标的写入，可能改写同一元素");
        check.Equal((false, 2), Folded(between: new Call(6, CallKind.Direct, Expr.C(0x40, 64)) { Arguments = [new FrameAddress(-32)] }), "折叠的栈顶反例：数组的地址传给了调用");
        check.Equal((false, 3), Folded(normal: new Store(1, new FrameAddress(-24), new Use(V(7), 64))), "折叠的栈顶反例：正常路径上写过内容，是普通数组");
        check.Equal((false, 2), Folded(bypass: true), "折叠的栈顶反例：有一条路径没有 push 就到达读取");
        check.Equal((true, 2), Folded(other: new Define(21, V(9), new Load(Element(new Use(V(6), 64)), 64))), "折叠的栈顶：别处还按另一个下标读数组，读取仍可转发，push 保留");

        static Expr Element(Expr index) => new Binary(BinOp.Add, new Binary(BinOp.Add, new FrameAddress(-48), new Binary(BinOp.Mul, index, Expr.C(8, 64), 64), 64), Expr.C(16, 64), 64);

        // 返回固定偏移的读取是否换成第一个处理块写入的值，以及剩下的写入个数。
        static (bool Forwarded, int Stores) Folded(bool indexed = true, long read = -32, Stmt? between = null, Stmt? normal = null, Stmt? other = null, bool bypass = false)
        {
            var entry = new Block(0) { Statements = [new Define(0, V(6), new Load(new Use(V(8), 64), 64)), new Branch(1, Expr.C(1, 1), 8, 12)] };
            if (normal is not null) entry.Statements.Insert(1, normal);
            var first = new Block(4) { IsLandingPad = true, Statements = [new Define(4, V(1), new Load(new Use(V(7), 64), 64)), new Store(5, new FrameAddress(-32), new Use(V(1), 64)), new Jump(7, 8)] };
            if (between is not null) first.Statements.Insert(2, between);
            var top = new Block(8) { Statements = [new Define(8, V(2), new Load(new FrameAddress(read), 64)), new Return(9)] };
            var second = new Block(12) { IsLandingPad = true, Statements = [new Define(20, V(5), new Load(new Use(V(7), 64), 64)), new Return(24)] };
            if (indexed) second.Statements.Insert(1, new Store(22, Element(new Use(V(6), 64)), new Use(V(5), 64)));
            if (other is not null) second.Statements.Insert(1, other);
            var end = new Block(28) { Statements = [new Return(28)] };
            MachineFunction.AddEdge(entry, bypass ? top : end);
            MachineFunction.AddEdge(entry, first);
            MachineFunction.AddEdge(entry, second);
            MachineFunction.AddEdge(first, top);
            var function = new MachineFunction { Entry = 0, Range = new(0, 32, CodeRegion.Managed, default), Blocks = [entry, first, top, second, end] };
            function.Renumber();
            var fresh = 950;
            ExceptionStackValues.TopValues(function, new NoEffects(), () => new(Storage.Temp(fresh++), 1));
            return (top.Statements.OfType<Define>().Single(d => d.Target == V(2)).Value is Use value && value.Variable == V(1), function.Blocks.SelectMany(b => b.Statements).OfType<Store>().Count());
        }
    }

    /// <summary>目标未知的调用：保留每个实参的地址，并可能经已逃逸的地址写入。</summary>
    private sealed class Retaining : IFrameCallEffects
    {
        public ArgumentUse Argument(Call call, int index) => ArgumentUse.Unknown;
        public bool WritesEscaped(Call call) => true;
        public int? StackRead(Call call) => 0;
    }

    private static Variable V(int id) => new(Storage.Temp(900 + id), 1);
    private static Expr Slot(long buffer, Expr offset) => new Binary(BinOp.Add, new FrameAddress(buffer), offset, 64);

    private static bool Peek(Func<Expr, Expr> scale)
    {
        var body = new Block(4) { IsLandingPad = true, Statements = [
            new Store(4, Slot(-32, scale(new Use(V(0), 64))), new Use(V(1), 64)),
            new Define(8, V(2), new Load(Slot(-32, scale(new Use(V(0), 64))), 64)), new Return(12)] };
        var entry = new Block(0) { Statements = [new Jump(0, 4)] };
        MachineFunction.AddEdge(entry, body);
        ExceptionStackValues.Run(new() { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [entry, body] });
        return body.Statements.OfType<Define>().Single().Value is Use value && value.Variable == V(1);
    }

    private static bool Selected(Func<Expr, Expr> scale)
    {
        var index = V(4);
        var load = new Define(16, V(5), new Load(Slot(-32, scale(new Use(index, 64))), 64));
        var merge = Merge([new Phi(12, index, [V(2), V(3)]), load, new Return(20)], out var function);
        var fresh = 950;
        ExceptionStackValues.SelectedSlots(function, new NoEffects(), () => new(Storage.Temp(fresh++), 1));
        return merge.Statements.OfType<Define>().Single(d => d.Target == V(5)).Value is not Load;
    }

    private static bool Top(Func<Expr, Expr> scale)
    {
        var next = new Binary(BinOp.Add, new Use(V(4), 64), Expr.C(1, 64), 64);
        var load = new Define(16, V(5), new Load(Slot(-32, scale(next)), 64));
        var merge = Merge([new Phi(12, V(4), [V(2), V(3)]), load, new Return(20)], out var function, slot: -24);
        var fresh = 950;
        ExceptionStackValues.TopValues(function, new NoEffects(), () => new(Storage.Temp(fresh++), 1));
        return merge.Statements.OfType<Define>().Single(d => d.Target == V(5)).Value is not Load;
    }

    /// <summary>两条入边各定义栈深（V2、V3）并把自己的值写入栈上同一位置，然后合流。</summary>
    private static Block Merge(List<Stmt> statements, out MachineFunction function, long slot = -32)
    {
        Block Side(ulong at, Variable depth, Variable stored, ulong bits) => new(at) { Statements = [
            new Define(at, depth, Expr.C(0, 64)), new Define(at, stored, Expr.C(bits, 64)), new Store(at, new FrameAddress(slot), new Use(stored, 64)), new Jump(at, 12)] };
        var entry = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
        var (left, right) = (Side(4, V(2), V(0), 0x11), Side(8, V(3), V(1), 0x22));
        var merge = new Block(12) { Statements = statements };
        MachineFunction.AddEdge(entry, left);
        MachineFunction.AddEdge(entry, right);
        MachineFunction.AddEdge(left, merge);
        MachineFunction.AddEdge(right, merge);
        function = new() { Entry = 0, Range = new(0, 24, CodeRegion.Managed, default), Blocks = [entry, left, right, merge] };
        function.Renumber();
        return merge;
    }
}

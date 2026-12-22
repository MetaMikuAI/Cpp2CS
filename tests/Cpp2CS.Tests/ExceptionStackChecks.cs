using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;

namespace Cpp2CS.Tests;

/// <summary>活动异常栈的识别与转发：压入的值读自 __cxa_begin_catch 给出的包装；左移三位与乘八在三处识别中等价，其他元素大小不是异常栈。</summary>
internal static class ExceptionStackChecks
{
    /// <summary>每个实参都按 use 使用；保留地址的调用还可能经已逃逸的地址写入。不给出时调用不访问内存。</summary>
    private sealed class Effects(ArgumentUse use = default) : IFrameCallEffects
    {
        public ArgumentUse Argument(Call call, int index) => use;
        public bool WritesEscaped(Call call) => use.Retained;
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
        Arrays(check, forms.Where(f => f.Element).Select(f => (f.Name, f.Scale)));
        Origins(check);
        Peeks(check);
        Unread(check);
        Promoted(check);
        Joins(check);
        Selections(check);
        Lifted(check);
    }

    /// <summary>普通的栈上数组放不下对象引用，写进去的值不是捕获到的异常：不论在哪条路径上，读写都原样保留。</summary>
    private static void Arrays(Assertions check, IEnumerable<(string Name, Func<Expr, Expr> Scale)> forms)
    {
        // V0 是下标，V9 是来历不明的值。
        Stmt indexed = new Store(4, Element(-32, V(0)), new Use(V(9), 64)), reads = new Define(8, V(2), new Load(Element(-32, V(0)), 64));
        Stmt stored = new Store(6, new FrameAddress(-24), new Use(V(0), 64)), read = new Define(8, V(2), new Load(new FrameAddress(-24), 64));
        check.True(Untouched(stored, indexed, read), "a[1]=i; a[i]=v; 读 a[1]：放着下标的元素不是长度，下标写入保留");
        check.True(Untouched(indexed, stored, reads), "a[i]=v; a[1]=i; 读 a[i]：中间写入的可能就是这个元素，读取保留");
        check.True(Untouched(indexed, Passing(-40), reads), "结构体里的缓冲区：结构体的地址传给调用，下标写入和之后的读取都保留");
        check.True(Untouched(new Store(4, Element(-24, V(0)), new Use(V(9), 64)), new Define(8, V(2), new Load(new FrameAddress(-32), 128))),
            "从数组下方开始的宽读取盖住数组，下标写入保留");
        check.True(Untouched(new Store(4, Element(-32, V(0)), Expr.C(5, 64))), "只写常量的数组没有压入过异常，不当作异常栈");
        Stmt cleared = new Store(6, new Binary(BinOp.Add, Element(-16, V(3)), Expr.C(ulong.MaxValue - 15, 64), 64), Expr.C(0, 64));
        check.True(Untouched([.. Catch(V(1)), new Store(4, Element(-32, V(0)), new Use(V(1), 64)), cleared]),
            "b[i-2]=0：上方数组的位移并进基址之后与异常栈同址，按下标写常量不是清零，两处写入都保留");
        check.True(Untouched([.. Catch(V(1)), new Store(4, Element(-32, V(3)), new Use(V(1), 64)), indexed]), "同一个数组还按下标写入别的值时，不当作异常栈");

        foreach (var (name, scale) in forms)
        {
            var element = new Block(4) { Statements = [.. Catch(V(1)), new Store(4, Slot(-32, scale(new Use(V(0), 64))), Expr.C(5, 64)),
                new Define(8, V(2), new Load(new FrameAddress(-16), 64)), new Return(12)] };
            var entry = new Block(0) { Statements = [new Jump(0, 4)] };
            MachineFunction.AddEdge(entry, element);
            ExceptionStackValues.Run(Function(entry, element), new Effects());
            check.True(element.Statements.OfType<Store>().Count() == 1, $"{name}：a[i]=5; return a[2] 的下标写入保留");
            foreach (var (between, kept) in new (Stmt, string)[] {
                (new Store(6, new FrameAddress(-16), Expr.C(7, 64)), "固定偏移写入"),
                (new Store(6, new Binary(BinOp.Add, Slot(-32, scale(new Use(V(3), 64))), Expr.C(8, 64), 64), new Use(V(4), 64)), "带位移的下标写入") })
            {
                var blocked = Handler(null, [.. Catch(V(1)), .. Catch(V(4)), new Store(4, Slot(-32, scale(new Use(V(0), 64))), new Use(V(1), 64)), between,
                    new Define(8, V(2), new Load(Slot(-32, scale(new Use(V(0), 64))), 64))]);
                check.True(Reads(blocked, V(2)), $"{name}：两次访问之间的{kept}可能改写同一元素，读取保留");
            }
            // i = φ(i0, …); a[i] = x; a[2] = i0; 读 a[i]：写入 a[2] 的是合流的一个来源，它可能就是 a[i]。
            var merged = Handler(null, [.. Catch(V(1)), new Phi(4, V(0), [V(5)]), new Store(4, Slot(-32, scale(new Use(V(0), 64))), new Use(V(1), 64)),
                new Store(6, new FrameAddress(-16), new Use(V(5), 64)), new Define(8, V(2), new Load(Slot(-32, scale(new Use(V(0), 64))), 64))]);
            check.True(Reads(merged, V(2)), $"{name}：下标的合流来源写入另一个元素之后，读取保留");
        }

        foreach (var top in new[] { false, true })
            check.True(Empty(caught: true, top) && !Empty(caught: false, top), $"{(top ? "TopValues" : "SelectedSlots")}：空栈取 0 只对压入捕获到的异常的数组成立");

        // 函数里另有一处捕获到的异常，没有压入这些数组。
        static bool Untouched(params Stmt[] statements)
        {
            Stmt[] all = [.. Catch(V(8)), .. statements];
            return Handler(null, all).Statements.Take(all.Length).SequenceEqual(all);
        }

        // 栈深在一条入边上是 -1（空栈）：异常栈取 0；普通数组的这条入边读的是数组之下的内容，不能换成 0。
        static bool Empty(bool caught, bool top)
        {
            Stmt[] pushed = caught ? Catch(V(1)) : [.. Catch(V(6)), new Define(4, V(1), new Load(new Use(V(7), 64), 64))];
            var entry = new Block(0) { Statements = [new Define(0, V(2), Expr.C(ulong.MaxValue, 64)), new Branch(0, Expr.C(1, 1), 4, 12)] };
            var push = new Block(4) { IsLandingPad = true, Statements = [new Define(4, V(3), Expr.C(0, 64)), .. pushed,
                new Store(4, new FrameAddress(-32), new Use(V(1), 64)), new Jump(4, 12)] };
            var merge = new Block(12) { Statements = [new Phi(12, V(4), [V(2), V(3)]), new Define(16, V(5), new Load(Element(-32, V(4)), 64)), new Return(20)] };
            MachineFunction.AddEdge(entry, merge);
            MachineFunction.AddEdge(entry, push);
            MachineFunction.AddEdge(push, merge);
            var function = Function(entry, push, merge);
            function.Renumber();
            if (top) ExceptionStackValues.TopValues(function, new Effects(), Fresh());
            else ExceptionStackValues.SelectedSlots(function, new Effects(), Fresh());
            return !Reads(merge, V(5));
        }
    }

    /// <summary>压入的值 V1 的来历：沿复制、合流、栈槽和类型判断，每个来源都到达 __cxa_begin_catch 时才是捕获到的异常。</summary>
    private static void Origins(Assertions check)
    {
        Stmt other = new Define(8, V(4), new Load(new Use(V(9), 64), 64));
        Stmt Spill(Expr value) => new Store(9, new FrameAddress(-64), value);
        Expr Read(Variable pointer) => new Load(new Use(pointer, 64), 64);
        Stmt reload = new Define(12, V(1), new Load(new FrameAddress(-64), 64));

        check.True(Pushed(Catch(V(3)), Catch(V(4)), new Phi(12, V(1), [V(3), V(4)])), "两个落地块各自取得的异常合流后压入");
        check.True(!Pushed(Catch(V(3)), [other], new Phi(12, V(1), [V(3), V(4)])), "反例：合流的一个来源不是捕获到的异常");
        check.True(Pushed([Begin(V(3))], [Begin(V(4))], new Phi(12, V(5), [V(3), V(4)]), new Define(12, V(1), Read(V(5)))), "包装指针先合流，再读出异常");
        check.True(Pushed(Catch(V(3)), Catch(V(4)), new Phi(12, V(5), [V(3), V(6)]), new Phi(12, V(6), [V(5), V(4)]), new Define(12, V(1), new Use(V(6), 64))),
            "来源成环时，环外的来源都是捕获到的异常");
        check.True(!Pushed(Catch(V(3)), [other], new Phi(12, V(5), [V(3), V(6)]), new Phi(12, V(6), [V(5), V(4)]), new Define(12, V(1), new Use(V(5), 64))),
            "反例：环外有一个来源不是");

        check.True(Pushed([.. Catch(V(3)), Spill(new Use(V(3), 64))], [.. Catch(V(4)), Spill(new Use(V(4), 64))], reload), "异常经栈槽合流");
        check.True(Pushed([Begin(V(3)), Spill(new Use(V(3), 64))], [Begin(V(4)), Spill(new Use(V(4), 64))],
            new Define(12, V(5), new Load(new FrameAddress(-64), 64)), new Define(12, V(1), Read(V(5)))), "包装指针经栈槽合流");
        check.True(Pushed([Begin(V(3)), Spill(Read(V(3)))], [Begin(V(4)), Spill(Read(V(4)))], reload), "落地块直接把读出的异常存进栈槽");
        check.True(!Pushed([.. Catch(V(3)), Spill(new Use(V(3), 64))], [Spill(new Use(V(9), 64))], reload), "反例：到达读取的一条写入不是捕获到的异常");
        check.True(!Pushed([.. Catch(V(3)), Spill(new Use(V(3), 64))], [], reload), "反例：有一条路径没有写过这个栈槽");

        Stmt Tested(OpKind kind, int result = 1) => new Call(12, CallKind.Direct, Expr.C(0, 64)) { Op = new(kind, null), Arguments = [new Use(V(3), 64), Expr.C(0x40, 64)], Defines = [V(result)] };
        check.True(Pushed([], [], [.. Catch(V(3)), Tested(OpKind.IsInst)]), "类型判断成立之后改读判断的结果，仍是同一个异常");
        check.True(!Pushed([], [], [.. Catch(V(3)), Tested(OpKind.NewObject)]), "反例：别的运行时操作的结果是新的值");
        check.True(!Pushed([], [], Begin(V(1))), "反例：压入的是包装指针本身");
        check.True(!Pushed([], [], [.. Catch(V(3)), new Define(12, V(1), Read(V(3)))]), "反例：压入的是从异常对象里读出的内容");
        check.True(!Pushed([], [], [.. Catch(V(3)), Tested(OpKind.IsInst, 5), new Define(12, V(1), Read(V(5)))]), "反例：压入的是从类型判断的结果里读出的内容");
        check.True(Pushed([new Store(4, new FrameAddress(-32), new Use(V(9), 64))], [], Catch(V(1))), "同一段栈在别处存过别的值，不妨碍按下标压入的异常");
        Stmt[] twice = [.. Catch(V(3)), new Phi(4, V(5), [V(4)]), new Store(6, Element(-96, V(0)), new Use(V(4), 64)), new Store(7, Element(-32, V(0)), new Use(V(5), 64))];
        check.True(Stores(Handler(null, twice)) == 2, "反例：查明不是异常的值又经合流写入后一个数组，后一个数组同样不是");

        // 两个前驱之后的块里执行 merge，再把 V1 按下标 V0 压入。识别为异常栈时，没有人读的 push 删去。
        static bool Pushed(Stmt[] left, Stmt[] right, params Stmt[] merge)
        {
            var entry = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
            var first = new Block(4) { Statements = [.. left, new Jump(4, 12)] };
            var second = new Block(8) { Statements = [.. right, new Jump(8, 12)] };
            var last = new Block(12) { Statements = [.. merge, new Store(12, Element(-32, V(0)), new Use(V(1), 64)), new Return(16)] };
            MachineFunction.AddEdge(entry, first);
            MachineFunction.AddEdge(entry, second);
            MachineFunction.AddEdge(first, last);
            MachineFunction.AddEdge(second, last);
            ExceptionStackValues.Run(Function(entry, first, second, last), new Effects());
            return !last.Statements.OfType<Store>().Any();
        }
    }

    /// <summary>压入与按同一下标读取之间的语句：只有可能改到同一个元素的才挡住转发。V1 按下标 V0 压入从 -32 开始的数组。</summary>
    private static void Peeks(Assertions check)
    {
        Stmt[] push = [.. Catch(V(1)), .. Catch(V(4)), new Store(4, Element(-32, V(0)), new Use(V(1), 64))];
        Stmt read = new Define(8, V(2), new Load(Element(-32, V(0)), 64)), length = new Store(6, new FrameAddress(-24), Expr.C(1, 32));
        bool Forwarded(params Stmt[] between) => Between(null, between);
        bool Between(Cell[]? cells, params Stmt[] between) => !Reads(Handler(cells, [.. push, .. between, read]), V(2));
        check.True(Forwarded(length, new Store(6, new FrameAddress(-16), new Use(V(9), 64))), "数组止于 32 位的长度：长度和它上方的写入都改不到元素");
        check.True(Forwarded(new Store(6, new FrameAddress(-40), new Use(V(9), 64))), "数组下方的写入改不到元素");
        check.True(!Forwarded(new Store(6, new FrameAddress(-40), Expr.C(0, 128))), "反例：从数组下方开始的宽写入盖住数组");
        check.True(Forwarded(new Store(6, Element(-64, V(3)), new Use(V(9), 64))), "写入下方的另一个数组");
        check.True(!Forwarded(new Store(6, Element(-40, V(3)), new Use(V(4), 64))), "反例：基址低一格的下标写入可能是同一个数组的 push");

        // 同一个变量加上不同的常量，是不同的元素。
        Expr Moved(BinOp op, ulong count) => new Binary(op, new Use(V(0), 64), Expr.C(count, 64), 64);
        Stmt Another(long root, Expr index) => new Store(6, Slot(root, Shifted(index)), new Use(V(4), 64));
        check.True(Forwarded(Another(-32, Moved(BinOp.Add, 1))) && Forwarded(Another(-32, Moved(BinOp.Sub, 1))), "中间压入的下标差一个常量，写的是另一个元素");
        check.True(Forwarded(Another(-40, new Use(V(0), 64))) && !Forwarded(Another(-40, Moved(BinOp.Add, 1))), "基址低一格时下标要少算一个：同一个变量是另一个元素，加一才是同一个");
        check.True(!Forwarded(new Store(6, Slot(-40, Shifted(new Use(V(0), 64))), Expr.C(0, 128))), "反例：宽写入从低一格的元素开始，盖住这个元素");
        check.True(!Forwarded(Another(-36, Moved(BinOp.Add, 1))), "反例：基址错开半格，与相邻的两个元素都重叠");
        check.True(!Forwarded(Another(-32, new Ir.Convert(ConvKind.ZeroExtend, new Ir.Convert(ConvKind.Truncate, Moved(BinOp.Add, 256), 8), 64))),
            "反例：下标截到 8 位，加上 256 之后仍可能相等");

        check.True(!Forwarded(Passing(-32)) && !Forwarded(Passing(-24)), "反例：数组起点或第二个元素的地址传给调用，调用可能压入或弹出");
        check.True(Forwarded(length, Passing(-24)), "传出的是长度的地址，到不了它下方的元素");
        check.True(!Forwarded(new Define(6, V(7), new FrameAddress(-32)), new Phi(6, V(8), [V(7)])), "反例：数组的地址进入合流，之后的写入看不出是不是它");
        check.True(!Forwarded(new Store(6, new FrameAddress(-64), new FrameAddress(-32)), Passing(-64)), "反例：数组的地址存进内存，再由调用取用");

        // 结构体里的几个引用字段按下标写入，与异常栈是同一种写法：从下方传出的地址看它能访问到哪里。
        bool Passed(ArgumentUse use) => !Reads(Handle(Catching([.. push, Passing(-40), read]), new Effects(use)), V(2));
        check.True(Passed(new(8, MemoryAccess.ReadWrite, false)), "从下方传出的地址只访问到数组之前，转发");
        check.True(!Passed(new(32, MemoryAccess.ReadWrite, false)), "反例：从下方传出的地址盖住数组，调用可能改写元素");
        check.True(Passed(new(32, MemoryAccess.Read, false)), "调用只读取数组时不改写元素");
        check.True(!Passed(ArgumentUse.Unknown), "反例：从下方传出的地址能访问多远不知道，按直到入口 SP 计");

        // 目标不是帧地址算式的写入。
        Stmt[] pointer = [new Define(5, V(7), new FrameAddress(-40)), new Phi(5, V(8), [V(7)])];
        Stmt Through(ulong displacement) => new Store(6, new Binary(BinOp.Add, new Use(V(8), 64), Expr.C(displacement, 64), 64), new Use(V(9), 64));
        check.True(Forwarded([.. pointer, Through(0)]) && !Forwarded([.. pointer, Through(8)]), "经合流的指针写入，按它指向的位置判断是不是数组的元素");
        check.True(Forwarded(new Store(6, new Use(V(9), 64), new Use(V(9), 64))), "写入堆上的内容与数组无关");
        check.True(!Forwarded(new Opaque(6, "unknown")), "反例：没有提升成功的指令写到哪里不知道");
        Stmt release = new OrderedAccess(6, new Use(V(9), 64), 64, MemoryOrder.Release, new Use(V(9), 64), null);
        bool Ordered(ArgumentUse use) => !Reads(Handle(Catching([Passing(-40), .. push, release, read]), new Effects(use)), V(2));
        check.True(Ordered(default) && !Ordered(ArgumentUse.Unknown), "有序写入堆上的内容与数组无关；已有地址从下方逃逸时，它可能写到数组");

        // 已提升的单元里的写入是 SSA 值，语句里看不见；没有人用的定义删去之后，只知道原来在哪个块。
        Cell element = new(0, LocalSpace.Frame, -24, 8, null), depth = new(1, LocalSpace.Frame, -16, 4, null);
        var held = new Variable(Storage.Local(0, 64), 1);
        var stored = new Define(6, held, new Use(V(4), 64));
        check.True(Between([element, depth]) && !Between([element, depth], stored), "数组有一个元素已提升：在这里写过它才挡住转发");
        check.True(!Between([element, depth], Passing(-64) with { Defines = [held] }), "反例：调用写出已提升的元素");
        check.True(Dropped(0) && !Dropped(1), "已提升元素的写入没有人用而删去：原来在别的块时不挡，在这个块时先后不可知");
        check.True(Between([depth with { Id = 0, Start = -24 }, element with { Id = 1, Start = -16 }], new Define(6, new(Storage.Local(1, 64), 1), new Use(V(4), 64))),
            "长度单元之上的已提升单元不是元素");
        bool Dropped(int block)
        {
            var function = Catching([.. push, read]);
            function.Dead.Add((function.Blocks[block], stored));
            return !Reads(Handle(function, new Effects(), [element, depth]), V(2));
        }

        // 地址的写法：单独定义，或者位移加在最外层。
        var place = new Define(4, V(7), Element(-32, V(0)));
        var named = Handler(null, [.. Catch(V(1)), place, new Store(4, new Use(V(7), 64), new Use(V(1), 64)), new Define(8, V(2), new Load(new Use(V(7), 64), 64))]);
        check.True(!Reads(named, V(2)) && Stores(named) == 0, "元素的地址单独定义时同样转发，push 随之删去");
        Expr shifted = new Binary(BinOp.Add, Element(-64, V(0)), Expr.C(32, 64), 64);
        var displaced = Handler(null, [.. Catch(V(1)), new Store(4, shifted, new Use(V(1), 64)), length, new Define(8, V(2), new Load(shifted, 64))]);
        check.True(!Reads(displaced, V(2)) && !displaced.Statements.OfType<Store>().Any(s => s.Target == shifted), "位移加在最外层时基址是移动之后的位置");

        foreach (var term in new Func<Variable, Expr>[] { v => Shifted(new Use(v, 64)), v => new Use(v, 64) })
        {
            Expr At(Variable extra) => new Binary(BinOp.Add, Element(-32, V(0)), term(extra), 64);
            var mixed = Handler(null, [.. Catch(V(1)), new Store(4, At(V(3)), new Use(V(1), 64)), new Define(8, V(2), new Load(At(V(7)), 64))]);
            check.True(Reads(mixed, V(2)), "反例：地址里还有别的变量，只看其中一个下标不能说明是同一个元素");
        }

        // 长度留在栈槽里，每次使用都重新读取。
        Stmt Length(Variable target) => new Define(3, target, new Ir.Convert(ConvKind.SignExtend, new Load(new FrameAddress(-24), 32), 64));
        bool Reloaded(ArgumentUse use, Stmt[] before, params Stmt[] after) => !Reads(Handle(Catching([.. Catch(V(1)), Length(V(7)), .. before,
            new Store(4, Element(-32, V(7)), new Use(V(1), 64)), .. after, Length(V(8)), new Define(8, V(2), new Load(Element(-32, V(8)), 64))]), new Effects(use)), V(2));
        check.True(Reloaded(default, []) && !Reloaded(default, [], length), "下标两次读自同一个长度槽：两次读取之间没有写它才是同一个下标");
        check.True(!Reloaded(default, [length]), "反例：x[n++]=e 之后读 x[n]：长度在压入之前就改写了");
        check.True(!Reloaded(ArgumentUse.Unknown, [], Passing(-24)), "反例：x[n]=e 之后调用经地址改写 n，再读 x[n]");
        // 下标里直接写着长度的读取，没有单独定义。
        Expr counted = Slot(-32, Shifted(new Ir.Convert(ConvKind.SignExtend, new Load(new FrameAddress(-24), 32), 64)));
        bool Inline(params Stmt[] between) => !Reads(Handler(null, [.. Catch(V(1)), new Store(4, counted, new Use(V(1), 64)), .. between, new Define(8, V(2), new Load(counted, 64))]), V(2));
        check.True(Inline() && !Inline(length), "写法相同的两个下标都读长度槽：中间没有写它才是同一个下标");
    }

    /// <summary>没有人读的 push 删去；内容还可能被读到、数组的范围不确定时保留。V1 按下标 V0 压入从 -32 开始的数组。</summary>
    private static void Unread(Assertions check)
    {
        Stmt[] push = [.. Catch(V(1)), new Store(4, Element(-32, V(0)), new Use(V(1), 64))];
        bool Removed(params Stmt[] rest) => Stores(Handler(null, [.. push, .. rest])) == 0;
        bool Kept(params Stmt[] rest) => Handler(null, [.. push, .. rest]).Statements.Contains(push[^1]);
        Stmt Loaded(Expr address, int width) => new Define(8, V(2), new Load(address, width));
        check.True(Removed() && Removed(Loaded(new FrameAddress(-40), 64)), "没有人读的 push 删去，下方的读取与它无关");
        check.True(!Removed(Loaded(new FrameAddress(-32), 64)) && !Removed(Loaded(new FrameAddress(-40), 128)), "反例：读取盖住数组的起点");
        check.True(!Removed(Loaded(Element(-40, V(3)), 64)) && !Removed(Loaded(Element(-48, V(3)), 64)), "反例：top() 的下标减去的常量折叠进了基址");
        check.True(!Removed(Loaded(Element(-24, V(3)), 64)), "反例：带下标的读取从上方一格开始，可能是同一个数组");
        check.True(Removed(Loaded(Element(-64, V(3)), 64)), "带下标的读取从更低的位置开始，是下方的另一个数组");
        check.True(Removed(Loaded(new FrameAddress(-24), 32), Loaded(Element(-16, V(3)), 64)), "长度之上另一个数组的读取与它无关");
        check.True(Kept(Passing(-32)) && Kept(Passing(-24)) && Kept(new Store(6, new FrameAddress(-64), new FrameAddress(-32)), Passing(-64)), "数组起点或元素的地址传给调用，或者存进内存再由调用取用时保留");
        check.True(Removed(new Call(6, CallKind.Direct, Expr.C(0x40, 64)) { StackPointer = new FrameAddress(-32) }), "数组就在 SP 处：调用时的 SP 不是传出去的地址");
        bool Passed(ArgumentUse use) => Handle(Catching([.. push, Passing(-40)]), new Effects(use)).Statements.Contains(push[^1]);
        check.True(!Passed(new(8, MemoryAccess.ReadWrite, false)) && !Passed(new(32, MemoryAccess.Write, false)), "从下方传出的地址到不了数组，或者调用只写不读，push 删去");
        check.True(Passed(new(32, MemoryAccess.Read, false)) && Passed(ArgumentUse.Unknown), "反例：从下方传出的地址盖住数组，或者能访问多远不知道，调用可能读到它");
        Stmt[] pointer = [new Define(5, V(7), new FrameAddress(-40)), new Phi(5, V(8), [V(7)])];
        Stmt Through(ulong displacement) => Loaded(new Binary(BinOp.Add, new Use(V(8), 64), Expr.C(displacement, 64), 64), 64);
        check.True(Removed([.. pointer, Through(0)]) && Kept([.. pointer, Through(8)]), "经合流的指针读取，按它指向的位置判断读的是不是数组");
        check.True(Removed(new Store(3, new FrameAddress(-32), Expr.C(0, 128))), "固定槽清零不是压入，不妨碍识别，随 push 一起删去");
        check.True(Removed(Loaded(new FrameAddress(-24), 32)), "数组止于它上方的 32 位长度");
        check.True(!Removed(Loaded(new FrameAddress(-24), 64)), "反例：上方按 8 字节读取的位置可能是数组的元素");
        check.True(Stores(Handler(null, [.. push, new Store(3, new FrameAddress(-24), Expr.C(0, 32)), Loaded(new FrameAddress(-24), 64)])) == 2,
            "反例：上方的位置在别处按 4 字节写过，这里按 8 字节读取，仍可能是元素");
        check.True(Removed(new Define(8, V(3), new Load(new FrameAddress(-24), 64)), new Define(9, V(0), new Use(V(3), 64))), "下标读自上方的位置：那里放的是长度，不论读取多宽");
        check.True(Stores(Handler(null, [new Phi(3, V(0), [V(6)]), .. push, new Define(9, V(6), new Binary(BinOp.Add, new Use(V(0), 64), Expr.C(1, 64), 64))])) == 0,
            "下标在循环里递增，来源成环，仍能追完");

        // 按下标的窄读写，基址可能是折叠出来的，不说明那个位置不是元素。
        Expr narrow = Slot(-24, new Binary(BinOp.Shl, new Use(V(3), 64), Expr.C(2, 64), 64));
        check.True(Stores(Handler([new(0, LocalSpace.Frame, -24, 8, null)], [.. push, new Store(6, narrow, Expr.C(1, 32))])) == 2, "反例：上方的 8 字节单元可能是元素，按下标的窄写入不能说明它不是");
        check.True(Stores(Handler([new(0, LocalSpace.Frame, -24, 8, null)], [.. push, new Define(6, V(6), new Load(narrow, 32))])) == 1, "反例：按下标的窄读取同样不能说明");

        // 上方另一个局部的地址传了出去：它的内容可能被读取，数组止于长度，不受影响。
        var field = new Store(6, new FrameAddress(-16), new Use(V(9), 64));
        bool Field(Stmt use)
        {
            Store[] expected = use is Store also ? [field, also] : [field];
            return Handler(null, [.. push, new Store(3, new FrameAddress(-24), Expr.C(1, 32)), field, use]).Statements.OfType<Store>().SequenceEqual(expected);
        }
        check.True(Field(Passing(-16)), "push 和不再使用的长度删去，地址传给调用的局部保留");
        check.True(Field(new OrderedAccess(7, new FrameAddress(-16), 64, MemoryOrder.AcquireRCsc, null, null)), "push 删去，由有序访存读取的局部保留");
        check.True(Field(new Store(7, new Binary(BinOp.Sub, new Binary(BinOp.Add, new FrameAddress(-16), new Use(V(3), 64), 64), new Use(V(4), 64), 64), new Use(V(9), 64))),
            "push 删去，地址参与了认不出的算式的局部保留");

        // 入口 SP 之上的数组没有入口 SP 作上界，那里的固定写入可能是尾调用的栈实参。
        Stmt[] home = [.. Catch(V(1)), new Store(4, Element(8, V(0)), new Use(V(1), 64))];
        check.True(Stores(Handler([new(0, LocalSpace.Frame, 16, 8, null)], home)) == 1, "反例：归位空间里的数组，上方已提升的单元可能是它的元素");
        check.True(Stores(Handler([new(0, LocalSpace.Frame, 16, 4, null)], home)) == 0, "归位空间里的数组同样止于它上方的长度");
        check.True(Stores(Handler(null, [.. home, new Store(6, new FrameAddress(24), new Use(V(9), 64))])) == 1, "归位空间里只删 push，不删上方的固定写入");
    }

    /// <summary>内存提升之后栈槽已是 SSA 值，不再以帧地址出现：数组仍止于它上方最近的单元，带下标的写入要求这个单元不会是数组的元素。</summary>
    private static void Promoted(Assertions check)
    {
        // 数组在 -32，单元 0 是长度槽，在 -16；read 时还读取 -8 处的另一个局部。
        var (length, next) = (new Variable(Storage.Local(0, 32), 1), new Variable(Storage.Local(0, 32), 2));
        bool Removed(Stmt before, Expr index, bool read, params Cell[] cells) => Stores(Handler(cells, [.. Catch(V(1)), before,
            new Store(5, Slot(-32, Shifted(index)), new Use(V(1), 64)), .. read ? new Stmt[] { new Define(8, V(2), new Load(new FrameAddress(-8), 64)) } : []])) == 0;
        Expr held = new Ir.Convert(ConvKind.SignExtend, new Use(next, 32), 64);
        Stmt advanced = new Define(4, next, new Binary(BinOp.Add, new Use(length, 32), Expr.C(1, 32), 32)), merged = new Phi(4, next, [length]);
        Cell depth = new(0, LocalSpace.Frame, -16, 4, null), memory = depth with { Escape = "地址运算" };
        check.True(Removed(advanced, held, true, depth) && Removed(merged, held, true, depth), "长度单元已提升：数组止于它，没有人读的 push 删去");
        check.True(!Removed(advanced, held, true, depth with { Start = -4 }), "反例：长度单元在被读位置之上，被读的位置可能是数组的元素");
        check.True(!Removed(advanced, held, true, depth, new Cell(1, LocalSpace.Frame, -24, 8, null)), "反例：数组之上最近的已提升单元不是长度，它可能是数组的元素");
        check.True(!Removed(advanced, held, true, depth with { Space = LocalSpace.Result }), "反例：单元在另一个空间");
        check.True(Removed(advanced, held, true, depth, new Cell(1, LocalSpace.Frame, -40, 8, null)), "数组之下的单元不是边界");
        check.True(Removed(advanced, held, true, depth, new Cell(1, LocalSpace.Result, -24, 8, null)), "另一个空间的单元不是边界");

        // 下标只在寄存器里流动，长度单元的各个版本都已不再使用：4 字节的单元放不下异常对象。
        Stmt unrelated = new Phi(4, V(6), [V(5)]);
        Expr register = new Use(V(6), 64);
        check.True(Removed(unrelated, register, true, depth), "长度单元没有版本可查时，按大小也能确定它不是元素");
        check.True(!Removed(unrelated, register, true, memory), "反例：长度单元没有提升时仍按帧上的读写判断，上方被读的位置可能是元素");
        check.True(Removed(unrelated, register, false, new Cell(0, LocalSpace.Frame, 8, 8, null), new Cell(1, LocalSpace.Frame, 16, 4, null)), "入口 SP 之上的单元是传入的内容，不是数组的边界");
        check.True(!Removed(unrelated, register, false, new Cell(0, LocalSpace.Frame, -24, 8, null)), "反例：入口 SP 之下的已提升单元可能是数组的元素，没有别的读取时同样保留");

        // 长度与别的生存期里的 8 字节内容重叠时，两者合成一个 8 字节的单元，要从下标的来源辨认。
        var (whole, updated) = (new Variable(Storage.Local(0, 64), 1), new Variable(Storage.Local(0, 64), 2));
        var shared = depth with { Size = 8 };
        Stmt counted = new Define(4, updated, new Binary(BinOp.Add, new Use(whole, 64), Expr.C(1, 64), 64));
        check.True(Removed(counted, new Ir.Convert(ConvKind.SignExtend, new Extract(new Use(updated, 64), 0, 32), 64), true, shared), "下标读自 8 字节的单元：那里放的是长度");
        check.True(Removed(new Phi(4, V(6), [whole]), register, true, shared), "下标经合流读自已提升的长度单元");
        check.True(Removed(new Define(4, V(6), new Binary(BinOp.Add, new Use(whole, 64), Expr.C(1, 64), 64)), register, true, shared), "下标由长度单元加减得到");
        check.True(!Removed(unrelated, register, true, shared), "反例：合流的来源与长度单元无关");
        check.True(!Removed(new Define(4, V(6), new Select(new Compare(Cond.Eq, new Use(whole, 64), Expr.C(0, 64)), Expr.C(0, 64), Expr.C(1, 64), 64)), register, true, shared),
            "反例：单元只出现在选择下标的条件里，它可能是判空的元素");
        check.True(!Removed(new Phi(4, V(6), [whole]), register, true, shared with { Space = LocalSpace.Result }, new Cell(1, LocalSpace.Frame, -16, 8, null)),
            "反例：下标读自另一个空间的单元，不说明帧上同一偏移是长度槽");

        // 栈深是常量时 push 写固定槽，没有下标可供辨认长度槽，长度槽本身也可能整个消去。
        check.True(Constant(new Cell(0, LocalSpace.Frame, -16, 8, null)), "固定槽的 push 只到上方最近的单元为止，不要求那是长度槽");
        check.True(!Constant(new Cell(0, LocalSpace.Frame, -24, 8, null), wide: true), "反例：正常路径上的宽写入跨过上方的单元，不只是这个数组的内容");

        // 栈空时跳过 push，否则在固定槽 push 一次；合流后读栈顶。返回 push 是否删去。
        static bool Constant(Cell cell, bool wide = false)
        {
            var entry = new Block(0) { Statements = [new Define(0, V(2), Expr.C(ulong.MaxValue, 64)), new Branch(0, Expr.C(1, 1), 4, 12)] };
            if (wide) entry.Statements.Insert(0, new Store(0, new FrameAddress(-32), Expr.C(0, 128)));
            var push = new Block(4) { IsLandingPad = true, Statements = [new Define(4, V(3), Expr.C(0, 64)), .. Catch(V(1)),
                new Store(4, new FrameAddress(-32), new Use(V(1), 64)), new Jump(4, 12)] };
            var merge = new Block(12) { Statements = [new Phi(12, V(4), [V(2), V(3)]), new Define(16, V(5), new Load(Element(-32, V(4)), 64)), new Return(20)] };
            MachineFunction.AddEdge(entry, merge);
            MachineFunction.AddEdge(entry, push);
            MachineFunction.AddEdge(push, merge);
            var function = Function(entry, push, merge);
            function.Renumber();
            ExceptionStackValues.TopValues(function, new Effects(), Fresh(), new([cell]));
            return Stores(push) == 0;
        }
    }

    /// <summary>栈深是合流时按入边求栈顶：每条入边上最近一次写入数组的必须就是压入栈顶的那一次。</summary>
    private static void Joins(Assertions check)
    {
        Stmt length = new Store(5, new FrameAddress(-24), Expr.C(1, 32));
        check.True(Counted(null) && Counted(null, length), "入边上先按长度压入、长度再加一，栈顶是这次压入的值");
        check.True(!Counted(null, new Store(5, Element(-32, V(7)), new Use(V(6), 64))), "反例：之后又按别的下标压入，两个下标可能相等");
        check.True(Counted(null, new Store(5, Slot(-32, Shifted(Next(V(0)))), new Use(V(6), 64))), "之后按下标加一压入的是更深一格，栈顶所在的元素没有变");
        check.True(!Counted(null, new Store(5, new FrameAddress(-24), new Use(V(6), 64))), "反例：之后又写了固定偏移的元素");
        check.True(Counted(null, Passing(-40)) && !Counted(null, Passing(-32)) && !Counted(null, Passing(-24)), "数组或长度的地址传给调用时不求栈顶，下方另一个局部的地址传出去不影响");
        Cell element = new(0, LocalSpace.Frame, -24, 8, null), depth = new(1, LocalSpace.Frame, -16, 4, null);
        var stored = new Define(5, new(Storage.Local(0, 64), 1), new Use(V(6), 64));
        check.True(Counted([element, depth]) && !Counted([element, depth], stored), "数组有一个元素已提升：之后写过它，才可能改掉栈顶");
        check.True(!Merged([element, depth], stored), "反例：合流之后写过已提升的元素");
        check.True(Deep() && !Deep(element), "栈顶所在的元素已提升时，剩下的写入可能是过期的");

        // 长度还在栈槽里，压入之后改写过，再读出来加一。
        Expr held = new Ir.Convert(ConvKind.SignExtend, new Load(new FrameAddress(-24), 32), 64);
        check.True(!Joined(null, [.. Catch(V(1)), new Store(4, Slot(-32, Shifted(held)), new Use(V(1), 64)), length, new Define(4, V(2), new Binary(BinOp.Add, held, Expr.C(1, 64), 64))],
            [.. Catch(V(5)), new Store(8, new FrameAddress(-32), new Use(V(5), 64)), new Define(8, V(3), Expr.C(1, 64))], new Use(V(4), 64), root: -40), "反例：写法相同的长度读取，在压入前后不是同一个值");

        // 读长度减一处：减一折叠进基址，或者留在下标里。
        var below = new Store(5, new FrameAddress(-40), new Use(V(9), 64));
        check.True(Sized(true, false) && Sized(true, true), "基址低一格时，变量减一才是下标；长度为 0 的入边上栈是空的，取 0");
        check.True(Sized(true, false, below) && Sized(true, false, Passing(-40)), "数组下面一格是写过或传出地址的另一个局部，不影响求栈顶");
        check.True(!Sized(true, true, below), "反例：空栈读的那一格有写入，它也可能是下标带偏移的数组的第一个元素，不能取 0");
        check.True(Sized(false, true, below), "减一留在下标里时，基址就是数组的起点，下面一格的写入与它无关");

        // 调用经下方传出的地址改写数组。
        check.True(Called(new(8, MemoryAccess.ReadWrite, false), false) && Called(new(8, MemoryAccess.ReadWrite, false), true), "从下方传出的地址只访问到数组之前，照常求栈顶");
        foreach (var use in new[] { new ArgumentUse(32, MemoryAccess.ReadWrite, false), ArgumentUse.Unknown })
            check.True(!Called(use, false) && !Called(use, true), $"反例：压入之后或合流之后，调用经下方传出的地址可能改写数组，访问 {use.Size} 字节");

        // b[j-2]：b 在 -16，位移并进基址之后与异常栈同址；两条入边上 j 是 2 和 3。
        check.True(Upper(false), "没有长度的痕迹时，元素之间没有别的写入，照实取到达的写入");
        check.True(!Upper(true), "反例：元素越过长度，读的是上方另一个数组，谁能改写它没有查过");
        check.True(!Upper(false, Passing(-16)), "反例：上方数组的地址在合流之后传给调用");
        check.True(!Upper(false, new Store(13, Element(-16, V(9)), new Use(V(9), 64))), "反例：上方数组在合流之后按下标改写");

        check.True(Looped(false, false), "读取之后的压入不影响这次读取");
        check.True(!Looped(true, false) && !Looped(true, true), "反例：读取在循环里，上一趟在读取之后压入过，不论压入与读取是否同块");

        static Expr Next(Variable depth) => new Binary(BinOp.Add, new Use(depth, 64), Expr.C(1, 64), 64);

        // 一条入边按下标 V0 压入 V1 再加一，另一条在空栈上压入 V5；合流后读长度减一处。返回读取是否换成值。
        static bool Counted(Cell[]? cells, params Stmt[] after) => Pushes(cells, after, []);
        static bool Merged(Cell[]? cells, params Stmt[] merged) => Pushes(cells, [], merged);
        static bool Pushes(Cell[]? cells, Stmt[] after, Stmt[] merged) => Joined(cells,
            [.. Catch(V(1)), .. Catch(V(6)), new Store(4, Element(-32, V(0)), new Use(V(1), 64)), .. after, new Define(4, V(2), Next(V(0)))],
            [.. Catch(V(5)), new Store(8, new FrameAddress(-32), new Use(V(5), 64)), new Define(8, V(3), Expr.C(1, 64))],
            new Binary(BinOp.Add, new Use(V(4), 64), Expr.C(ulong.MaxValue, 64), 64), merged: merged);

        // 两条入边上栈顶分别在第二个和第一个元素。
        static bool Deep(params Cell[] cells) => Joined(cells,
            [.. Catch(V(1)), new Store(4, new FrameAddress(-24), new Use(V(1), 64)), new Define(4, V(2), Expr.C(1, 64))],
            [.. Catch(V(5)), new Store(8, new FrameAddress(-32), new Use(V(5), 64)), new Define(8, V(3), Expr.C(0, 64))],
            new Use(V(4), 64));

        // V4 是长度；empty 时另一条入边上没有压入过。
        static bool Sized(bool folded, bool empty, params Stmt[] after) => Joined(null,
            [.. Catch(V(1)), new Store(4, Element(-32, V(0)), new Use(V(1), 64)), .. after, new Define(4, V(2), Next(V(0)))],
            empty ? [new Define(8, V(3), Expr.C(0, 64))] : [.. Catch(V(5)), new Store(8, new FrameAddress(-32), new Use(V(5), 64)), new Define(8, V(3), Expr.C(1, 64))],
            folded ? new Use(V(4), 64) : new Binary(BinOp.Add, new Use(V(4), 64), Expr.C(ulong.MaxValue, 64), 64), root: folded ? -40 : -32);

        // 两条入边都压入第一个元素；调用在一条入边的压入之后，或者在合流之后。
        static bool Called(ArgumentUse use, bool merged) => Joined(null,
            [.. Catch(V(1)), new Store(4, new FrameAddress(-32), new Use(V(1), 64)), .. merged ? [] : new Stmt[] { Passing(-40) }, new Define(4, V(2), Expr.C(0, 64))],
            [.. Catch(V(5)), new Store(8, new FrameAddress(-32), new Use(V(5), 64)), new Define(8, V(3), Expr.C(0, 64))],
            new Use(V(4), 64), merged: merged ? [Passing(-40)] : [], use: use);

        static bool Upper(bool length, params Stmt[] merged) => Joined(null,
            [.. Catch(V(1)), new Store(4, Element(-32, V(0)), new Use(V(1), 64)), .. length ? new Stmt[] { new Store(4, new FrameAddress(-24), Expr.C(1, 32)) } : [],
                new Define(4, V(6), new Load(new Use(V(9), 64), 64)), new Store(4, new FrameAddress(-16), new Use(V(6), 64)), new Define(4, V(2), Expr.C(2, 64))],
            [new Define(8, V(7), new Load(new Use(V(9), 64), 64)), new Store(8, new FrameAddress(-8), new Use(V(7), 64)), new Define(8, V(3), Expr.C(3, 64))],
            new Use(V(4), 64), merged: merged);

        static bool Joined(Cell[]? cells, Stmt[] left, Stmt[] right, Expr index, long root = -32, Stmt[]? merged = null, ArgumentUse use = default)
        {
            var entry = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
            var first = new Block(4) { Statements = [.. left, new Jump(4, 12)] };
            var second = new Block(8) { Statements = [.. right, new Jump(8, 12)] };
            var merge = new Block(12) { Statements = [new Phi(12, V(4), [V(2), V(3)]), .. merged ?? [], new Define(16, V(8), new Load(Slot(root, Shifted(index)), 64)), new Return(20)] };
            MachineFunction.AddEdge(entry, first);
            MachineFunction.AddEdge(entry, second);
            MachineFunction.AddEdge(first, merge);
            MachineFunction.AddEdge(second, merge);
            var function = Function(entry, first, second, merge);
            function.Renumber();
            ExceptionStackValues.TopValues(function, new Effects(use), Fresh(), cells is null ? null : new MemoryLayout(cells));
            return !Reads(merge, V(8));
        }

        // 合流之后的块里先读栈顶，再按别的下标压入。loop 时读取所在的块回到自己；body 时压入另在循环体的块里。
        static bool Looped(bool loop, bool body)
        {
            Stmt[] pushed = [.. Catch(V(6)), new Store(20, Element(-32, V(7)), new Use(V(6), 64))];
            var entry = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
            var first = new Block(4) { Statements = [.. Catch(V(1)), new Store(4, new FrameAddress(-32), new Use(V(1), 64)), new Define(4, V(2), Expr.C(0, 64)), new Jump(4, 12)] };
            var second = new Block(8) { Statements = [.. Catch(V(5)), new Store(8, new FrameAddress(-24), new Use(V(5), 64)), new Define(8, V(3), Expr.C(1, 64)), new Jump(8, 12)] };
            var merge = new Block(12) { Statements = [new Phi(12, V(4), [V(2), V(3)]), new Jump(12, 16)] };
            var top = new Block(16) { Statements = [new Define(16, V(8), new Load(Element(-32, V(4)), 64)), .. body ? [] : pushed] };
            var rest = new Block(24) { Statements = [.. pushed, new Jump(24, 16)] };
            var exit = new Block(28) { Statements = [new Return(28)] };
            top.Statements.Add(loop ? new Branch(20, Expr.C(1, 1), body ? 24UL : 16UL, 28) : new Jump(20, 28));
            MachineFunction.AddEdge(entry, first);
            MachineFunction.AddEdge(entry, second);
            MachineFunction.AddEdge(first, merge);
            MachineFunction.AddEdge(second, merge);
            MachineFunction.AddEdge(merge, top);
            if (loop) MachineFunction.AddEdge(top, body ? rest : top);
            if (body) MachineFunction.AddEdge(rest, top);
            MachineFunction.AddEdge(top, exit);
            var function = body ? Function(entry, first, second, merge, top, rest, exit) : Function(entry, first, second, merge, top, exit);
            function.Renumber();
            ExceptionStackValues.TopValues(function, new Effects(), Fresh());
            return !Reads(top, V(8));
        }
    }

    /// <summary>下标是常量的合流：从合流到读取之间不能改变内存，减一折叠进基址时按同样的规则认出空栈。</summary>
    private static void Selections(Assertions check)
    {
        Stmt read = new Define(16, V(5), new Load(Element(-32, V(4)), 64));
        bool Kept(params Stmt[] rest)
        {
            var merge = Merge([new Phi(12, V(4), [V(2), V(3)]), .. rest, new Return(20)], out var function);
            ExceptionStackValues.SelectedSlots(function, new Effects(), Fresh());
            return Reads(merge, V(5));
        }
        check.True(!Kept(read) && !Kept(new Define(14, V(7), Element(-32, V(4))), new Define(16, V(5), new Load(new Use(V(7), 64), 64))), "元素的地址单独定义时同样按入边取值");
        check.True(Kept(new OrderedAccess(14, new FrameAddress(-32), 64, MemoryOrder.Release, new Use(V(9), 64), null), read), "反例：读取之前有序写入了数组");
        check.True(Kept(new Fence(14, FenceKind.FullMemory, "barrier"), read) && Kept(new Opaque(14, "unknown"), read), "反例：读取之前有屏障，或没有提升成功的指令");

        // 减一加在地址的最外层，变量是长度；数组在 -32，下面一格是另一个局部。
        var vacant = Sources(false, 0, out var function);
        check.True(vacant is [var undefined, var top] && top == V(1) && function.EntryBlock.Statements.OfType<Define>().Single(d => d.Target == undefined).Value is Const { Value: 0 },
            "长度为 0 的入边上栈是空的，取 0");
        check.True(Sources(true, 0, out _) is [var stored, var pushed] && stored == V(6) && pushed == V(1), "空栈读的那一格有写入，分不出是不是空栈，照实取到达的写入");
        check.True(Sources(false, ulong.MaxValue, out _) is null, "反例：比空栈还低一格的下标");

        // 返回读取换成的合流的来源；没有换掉时为 null。
        static Variable[]? Sources(bool below, ulong depth, out MachineFunction function)
        {
            var entry = new Block(0) { Statements = [new Define(0, V(6), new Load(new Use(V(9), 64), 64)), .. below ? new Stmt[] { new Store(0, new FrameAddress(-40), new Use(V(6), 64)) } : [],
                new Define(0, V(2), Expr.C(depth, 64)), new Branch(0, Expr.C(1, 1), 4, 12)] };
            var push = new Block(4) { IsLandingPad = true, Statements = [.. Catch(V(1)), new Store(4, new FrameAddress(-32), new Use(V(1), 64)), new Define(4, V(3), Expr.C(1, 64)), new Jump(4, 12)] };
            var merge = new Block(12) { Statements = [new Phi(12, V(4), [V(2), V(3)]),
                new Define(16, V(5), new Load(new Binary(BinOp.Add, Element(-32, V(4)), Expr.C(ulong.MaxValue - 7, 64), 64), 64)), new Return(20)] };
            MachineFunction.AddEdge(entry, merge);
            MachineFunction.AddEdge(entry, push);
            MachineFunction.AddEdge(push, merge);
            function = Function(entry, push, merge);
            function.Renumber();
            ExceptionStackValues.SelectedSlots(function, new Effects(), Fresh());
            return merge.Statements.OfType<Define>().Single(d => d.Target == V(5)).Value is Use use ? merge.Statements.OfType<Phi>().Single(p => p.Target == use.Variable).Sources : null;
        }
    }

    /// <summary>
    /// 从内存提升走到读取全部换掉。长度在 -24，数组在 -48：外层 catch 进入时栈深是 0 或 1，压入之后又经过一个嵌套的 catch，再读栈顶。
    /// 栈顶始终是外层 catch 捕获到的异常，读取换成它之后，三处压入都没有人读。
    /// </summary>
    private static void Lifted(Assertions check)
    {
        var length = new FrameAddress(-24);
        Expr Depth() => new Ir.Convert(ConvKind.SignExtend, new Load(length, 32), 64);
        Stmt Count(uint change) => new Store(1, length, new Binary(BinOp.Add, new Load(length, 32), Expr.C(change, 32), 32));
        Stmt[] Push(Variable exception, Variable depth) => [.. Catch(exception), new Define(1, depth, Depth()), new Store(1, Element(-48, depth), new Use(exception, 64)), Count(1)];
        Call Invoke(ulong address) => new(address, CallKind.Direct, Expr.C(0x40, 64));

        var entry = new Block(0) { Statements = [new Store(0, length, Expr.C(0, 32)), new Jump(0, 4)] };
        var first = new Block(4) { Statements = [Invoke(4), new Jump(4, 8)] };
        var second = new Block(8) { Statements = [Invoke(8), new Jump(8, 60)] };
        var inner = new Block(20) { IsLandingPad = true, Statements = [.. Push(V(1), V(2)), Invoke(20), new Jump(20, 60)] };
        var outer = new Block(28) { IsLandingPad = true, Statements = [.. Push(V(3), V(4)), new Jump(28, 32)] };
        var retry = new Block(32) { Statements = [Invoke(32), new Jump(32, 44)] };
        var nested = new Block(36) { IsLandingPad = true, Statements = [.. Push(V(5), V(6)), Count(uint.MaxValue), new Jump(36, 44)] };
        var rethrow = new Block(44) { Statements = [new Define(44, V(7), Depth()), new Define(44, V(8), new Load(Element(-56, V(7)), 64)), new Return(44) { Value = new Use(V(8), 64) }] };
        var exit = new Block(60) { Statements = [new Return(60)] };
        MachineFunction.AddEdge(entry, first);
        MachineFunction.AddEdge(first, second);
        MachineFunction.AddEdge(second, exit);
        MachineFunction.AddEdge(inner, exit);
        MachineFunction.AddEdge(outer, retry);
        MachineFunction.AddEdge(retry, rethrow);
        MachineFunction.AddEdge(nested, rethrow);
        MachineFunction.AttachHandler(first, inner);
        MachineFunction.AttachHandler(second, outer);
        MachineFunction.AttachHandler(inner, outer);
        MachineFunction.AttachHandler(retry, nested);
        var function = Function(entry, first, second, inner, outer, retry, nested, rethrow, exit);
        function.Renumber();

        var abi = new ManagedAbi(RuleCheckModel.Build(false).Types.Layouts, RuntimeLayoutTable.Get(TargetAbi.Itanium));
        CallShape Shape(Call call) => new(call, [], null);
        var promoted = MemoryPromotion.Run(function, new MachineSignature([], null, null, 0), Shape, abi, new ConservativeCallModel(abi.Convention), abi.Convention.StackPointer);
        check.True(promoted.TryGet(out var layout, out _) && layout.Find(LocalSpace.Frame, -24, 4) is { Promoted: true }, "长度槽已提升，数组因带下标的读写留在内存里");
        var (effects, fresh, errors) = (new CallMemoryEffects(Shape, abi, settled: true), Fresh(), new List<string>());
        while (errors.Count == 0 && (ExceptionStackValues.TopValues(function, effects, fresh, layout) | ExceptionStackValues.Run(function, effects, layout)))
            errors = Lowering.Cleanup(function);
        check.True(errors.Count == 0 && rethrow.Statements.OfType<Return>().Single().Value == new Use(V(3), 64), "嵌套的 catch 压入的是更深一格，重新抛出的是外层 catch 捕获到的异常");
        check.True(!function.Blocks.SelectMany(b => b.Statements).Any(s => s is Store), "读取换掉之后，三处压入和长度都不再有人读");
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
        ExceptionStackValues.FixedSlots(function, new(cells), new Effects(ArgumentUse.Unknown), null);
        return (top.Statements.OfType<Define>().Single().Value is Use value && value.Variable == V(1), push.Statements.OfType<Store>().Count());
    }

    private static Variable V(int id) => new(Storage.Temp(900 + id), 1);
    private static Expr Slot(long buffer, Expr offset) => new Binary(BinOp.Add, new FrameAddress(buffer), offset, 64);
    private static Expr Shifted(Expr index) => new Binary(BinOp.Shl, index, Expr.C(3, 64), 64);
    private static Expr Element(long buffer, Variable index) => Slot(buffer, Shifted(new Use(index, 64)));
    private static Call Passing(long offset) => new(6, CallKind.Direct, Expr.C(0x40, 64)) { Arguments = [new FrameAddress(offset)] };

    /// <summary>catch 的入口：取得异常包装，读出其中的异常对象。</summary>
    private static Stmt[] Catch(Variable exception)
    {
        var wrapper = new Variable(Storage.Temp(exception.Storage.Index + 200), 1);
        return [Begin(wrapper), new Define(1, exception, new Load(new Use(wrapper, 64), 64))];
    }

    private static Call Begin(Variable wrapper) => new(1, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.BeginCatch, null), Defines = [wrapper] };

    private static Func<Variable> Fresh()
    {
        var next = 950;
        return () => new(Storage.Temp(next++), 1);
    }

    private static MachineFunction Function(params Block[] blocks) => new() { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [.. blocks] };
    private static bool Reads(Block block, Variable value) => block.Statements.OfType<Define>().Single(d => d.Target == value).Value is Load;
    private static int Stores(Block block) => block.Statements.OfType<Store>().Count();

    /// <summary>入口之后直接进入处理块，在其中执行给定的语句。</summary>
    private static MachineFunction Catching(params Stmt[] statements)
    {
        var entry = new Block(0) { Statements = [new Jump(0, 4)] };
        var body = new Block(4) { IsLandingPad = true, Statements = [.. statements, new Return(60)] };
        MachineFunction.AddEdge(entry, body);
        return Function(entry, body);
    }

    /// <summary>转发之后的处理块。</summary>
    private static Block Handle(MachineFunction function, IFrameCallEffects effects, Cell[]? cells = null)
    {
        ExceptionStackValues.Run(function, effects, cells is null ? null : new MemoryLayout(cells));
        return function.Blocks[1];
    }

    private static Block Handler(Cell[]? cells, params Stmt[] statements) => Handle(Catching(statements), new Effects(), cells);

    private static bool Peek(Func<Expr, Expr> scale)
    {
        var body = Handler(null, [.. Catch(V(1)), new Store(4, Slot(-32, scale(new Use(V(0), 64))), new Use(V(1), 64)),
            new Define(8, V(2), new Load(Slot(-32, scale(new Use(V(0), 64))), 64))]);
        return body.Statements.OfType<Define>().Single(d => d.Target == V(2)).Value is Use value && value.Variable == V(1);
    }

    private static bool Selected(Func<Expr, Expr> scale)
    {
        var index = V(4);
        var load = new Define(16, V(5), new Load(Slot(-32, scale(new Use(index, 64))), 64));
        var merge = Merge([new Phi(12, index, [V(2), V(3)]), load, new Return(20)], out var function);
        ExceptionStackValues.SelectedSlots(function, new Effects(), Fresh());
        return !Reads(merge, V(5));
    }

    private static bool Top(Func<Expr, Expr> scale)
    {
        var next = new Binary(BinOp.Add, new Use(V(4), 64), Expr.C(1, 64), 64);
        var load = new Define(16, V(5), new Load(Slot(-32, scale(next)), 64));
        var merge = Merge([new Phi(12, V(4), [V(2), V(3)]), load, new Return(20)], out var function, slot: -24);
        ExceptionStackValues.TopValues(function, new Effects(), Fresh());
        return !Reads(merge, V(5));
    }

    /// <summary>两条入边各定义栈深（V2、V3）并把自己捕获到的异常写入栈上同一位置，然后合流。</summary>
    private static Block Merge(List<Stmt> statements, out MachineFunction function, long slot = -32)
    {
        Block Side(ulong at, Variable depth, Variable stored) => new(at) { Statements = [
            new Define(at, depth, Expr.C(0, 64)), .. Catch(stored), new Store(at, new FrameAddress(slot), new Use(stored, 64)), new Jump(at, 12)] };
        var entry = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
        var (left, right) = (Side(4, V(2), V(0)), Side(8, V(3), V(1)));
        var merge = new Block(12) { Statements = statements };
        MachineFunction.AddEdge(entry, left);
        MachineFunction.AddEdge(entry, right);
        MachineFunction.AddEdge(left, merge);
        MachineFunction.AddEdge(right, merge);
        function = Function(entry, left, right, merge);
        function.Renumber();
        return merge;
    }
}

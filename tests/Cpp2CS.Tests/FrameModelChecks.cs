using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;

namespace Cpp2CS.Tests;

/// <summary>帧内存的可见范围：谁能读到存进栈槽的地址，大小未知的访问最远到哪里；以及共用地址的调用签名。</summary>
internal static class FrameModelChecks
{
    private sealed class Effects(Func<Call, ArgumentUse> argument, int? stackRead) : IFrameCallEffects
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
        Lifetimes(check);
        Signatures(check);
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
        check.True(Read(At(-40, 64)).Unobserved(8, 8), "反例：移动后的起点在它上方时不读它");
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
        var stored = Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new Use(Temp(11), 64), new Binary(BinOp.Add, new FrameAddress(-32), index, 64)));
        check.True(stored.Escaped(-24, 8) && stored.Escaped(8, 8) && !stored.Escaped(-40, 8), "带下标的帧地址存入内存：基址以上都可能被访问");
        var kept = Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-64), new Binary(BinOp.Add, new FrameAddress(-32), index, 64)));
        check.True(kept.Escaped(-24, 8), "带下标的帧地址存进私有槽后，从槽里读回时不知道它的基址：同样按逃逸处理");
        var masked = Model(new Effects(_ => ArgumentUse.None, 0), new Define(0, Temp(12), new Binary(BinOp.And, new FrameAddress(-32), index, 64)));
        check.True(masked.Escaped(8, 8), "参与算式的帧地址不是完整地址，不按入口 SP 限定");
        // 带下标或窄的读取会把槽里的地址读走，之后不再追踪。
        FrameModel Taken(Expr address, int width) => Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-32), new FrameAddress(8)), new Define(4, Temp(13, width), new Load(address, width)));
        check.True(Taken(new Binary(BinOp.Add, new FrameAddress(-48), index, 64), 64).Escaped(8, 8) && Taken(new FrameAddress(-32), 32).Escaped(8, 8), "带下标的读取、窄读取读到存有地址的槽：地址逃逸");
        check.True(!Taken(new FrameAddress(-32), 64).Escaped(8, 8), "反例：按 64 位取出的地址仍可追踪");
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
                .UnobservedAfter(block, block.Statements.FindIndex(s => s.Address == 2), -64, 8, _ => false);
        }
        Store Clear() => new(3, new FrameAddress(-64), Expr.C(0, 64));
        check.True(Hidden(Keep(), Clear(), Passing(4, -64)), "写入的内容在槽逃逸之前已被覆盖：没有观察者");
        check.True(!Hidden(Keep(), Passing(4, -64), Clear()) && !Hidden(Passing(0, -64), Keep(), Clear()), "反例：槽在写入之前已经逃逸，或在覆盖之前逃逸");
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
        CallSignature Form(Storage[] reads, Storage[] results, Storage? hidden) =>
            new(reads, results, "metadata") { MethodInfo = hidden, MethodInfos = hidden is { } register ? [register] : [] };
        var empty = Form([a, b], [], b);
        var returning = Form([a, b, c], [a], c);
        check.True(FactCallSignatures.Merge([]) is null && ReferenceEquals(FactCallSignatures.Merge([empty]), empty), "没有登记的方法时没有签名，只有一种签名时原样使用");
        var merged = FactCallSignatures.Merge([empty, returning, Form([a, b], [f], b)])!;
        check.True(merged.Reads.SequenceEqual([a, b, c]) && merged.Results.SequenceEqual([a, f]), "无返回值的方法与有返回值的方法共用地址时保留返回位置与全部实参");
        check.True(merged.MethodInfo is null && merged.MethodInfos.SequenceEqual([b, c]), "隐藏 MethodInfo 的位置不一致时不指定，只列出可能的寄存器");
        check.True(FactCallSignatures.Merge([empty, Form([a, b], [a], b)])!.MethodInfo == b, "位置一致时仍然指定");
    }
}

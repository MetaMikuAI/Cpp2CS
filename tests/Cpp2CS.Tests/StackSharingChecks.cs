using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;

namespace Cpp2CS.Tests;

/// <summary>
/// 一段栈不止属于一个局部：不同时段先后装过几个局部，或相邻的几个被一次宽读写连在一起。分开的依据要成立，分不清时必须合在一起。
/// </summary>
internal static class StackSharingChecks
{
    private const MemoryAccess Read = MemoryAccess.Read, Write = MemoryAccess.Write, Both = MemoryAccess.ReadWrite;

    public static void Run(Assertions check)
    {
        Lifetimes(check);
        Layouts(check);
        Observers(check);
        PromotionEquivalence.Run(check, 1, 600);
    }

    /// <summary>写入有没有人看：经处理块、经隐藏的实参、经交出去的地址看到的都要算。</summary>
    private static void Observers(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = ContractChecks.GuardFacts(fixture);
        var abi = facts.Abi;
        var (pointer, second, result) = (abi.Convention.IntegerArguments[0], abi.Convention.IntegerArguments[1], abi.Convention.IntegerResults[0]);
        var place = new FrameAddress(-32);
        Expr Input(int index) => new Entry(abi.Convention.IntegerArguments[index]);
        MachineValue Lent(MemoryAccess access, int size) => new(0, new ByRefRef(fixture.Types.Int64), Transfer.Reference, [new(pointer, 64, 0)], size, access);
        MachineFunction Promoted(Func<Call, MachineSignature?> signatures, IReadOnlyCollection<long>? homes, out MemoryLayout? layout, params Block[] blocks)
        {
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x200, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            layout = MemoryPromotion.Run(function, new([], null, null, 0), c => new(c, [], signatures(c)), abi, new ConservativeCallModel(abi.Convention), abi.Convention.StackPointer, homes).TryGet(out var found, out _) ? found : null;
            return function;
        }
        Call Calling(ulong at, params (Storage Source, Expr Value)[] arguments) => new(at, CallKind.Direct, Expr.C(0x1000, 64)) { Sources = [.. arguments.Select(a => a.Source)], Arguments = [.. arguments.Select(a => a.Value)] };
        Stmt Shown(ulong at) => new Store(at, Input(2), new Load(place, 64));

        // try { F(out x); } catch { 用 x; }：被调方赋值之前就抛出时，x 还是原来的内容。
        bool Kept(MemoryAccess access, bool buffer = false, bool joined = false, bool shown = true)
        {
            var signature = buffer ? new MachineSignature([], new(MachineSignature.ReturnIndex, fixture.Types.Int64, Transfer.ResultBuffer, [new(pointer, 64, 0)], 8, access), null, 0) : new([Lent(access, 8)], null, null, 0);
            Block body = new(0) { End = 0x40, Statements = [new Store(0, place, Input(1)), Calling(8, (pointer, place))] }, leave = new(0x40) { End = 0x80, Statements = [new Return(0x44)] },
                pad = new(0x80) { End = 0xc0, IsLandingPad = true, Statements = [.. shown ? new[] { Shown(0x84) } : [], new Return(0x88)] }, again = new(0xc0) { End = 0x100, Statements = [new Store(0xc0, place, Input(3)), Calling(0xc8)] };
            MachineFunction.AddEdge(body, joined ? again : leave);
            MachineFunction.AttachHandler(body, pad);
            if (joined)
            {
                MachineFunction.AddEdge(again, leave);
                MachineFunction.AttachHandler(again, pad);
            }
            Promoted(c => c.Arguments.Length == 0 ? new([], null, null, 0) : signature, null, out var layout, joined ? [body, again, leave, pad] : [body, leave, pad]);
            return layout!.Cells.Single(c => c.Start == -32) is { Promoted: false };
        }
        check.True(Kept(MemoryAccess.Write) && Kept(MemoryAccess.Write, joined: true), "out 实参：抛出时里面可能还是调用之前的内容，处理块读得到，留在内存里");
        check.True(Kept(MemoryAccess.Write, buffer: true) && Kept(MemoryAccess.Write, buffer: true, joined: true), "结果缓冲区一样");
        check.True(!Kept(MemoryAccess.Write, shown: false) && !Kept(MemoryAccess.ReadWrite), "反例：处理块不读；又读又写的调用拿到了之前的内容，处理块读的就是那个局部");

        // 隐藏的 MethodInfo 经同一个栈槽先后传给两次调用，之后那里又放了一个地址交了出去的局部。
        var hidden = new AbiPiece(Storage.Slot(0), 64, 0);
        MachineSignature Named(Call call) => call.Arguments.Length == 1 ? new([], null, hidden, 0) : new([Lent(MemoryAccess.ReadWrite, 16)], new(MachineSignature.ReturnIndex, new ByRefRef(fixture.Types.Int64), Transfer.Value, [new(result, 64, 0)], 8, MemoryAccess.None), null, 0);
        var passing = Promoted(Named, null, out _, new Block(0) { End = 0x100, Statements = [new Store(0, place, new Load(Input(1), 64)), Calling(4, (hidden.Register, new Load(place, 64))), new Store(8, place, new Load(Input(2), 64)), Calling(12, (hidden.Register, new Load(place, 64))),
            new Store(16, place, new Entry(abi.Convention.FloatArguments[0])), Calling(20, (pointer, place), (second, Expr.C(0, 64))), new Return(24)] });
        var kept = passing.Blocks[0].Statements.OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        check.True(passing.Blocks[0].Statements.OfType<Call>().Take(2).Select(c => c.Arguments[0] is Use { Variable: var from } ? kept.GetValueOrDefault(from) : null).SequenceEqual([new Load(Input(1), 64), new Load(Input(2), 64)]), $"经栈传递的隐藏实参跟着写进去的那一次走（{string.Join("；", passing.Blocks[0].Statements)}）");

        // 同一条语句里别的实参被转发，换掉的还是那次调用：它仍看得到交给它的局部。
        var forwarded = Promoted(c => new([Lent(MemoryAccess.ReadWrite, 8), new(1, fixture.Types.Int64, Transfer.Value, [new(second, 64, 0)], 8, MemoryAccess.None)], new(MachineSignature.ReturnIndex, new ByRefRef(fixture.Types.Int64), Transfer.Value, [new(result, 64, 0)], 8, MemoryAccess.None), null, 0), null, out _,
            new Block(0) { End = 0x40, Statements = [new Store(0, new FrameAddress(-48), Input(3)), new Store(4, place, Input(1)), Calling(8, (pointer, place), (second, new Load(new FrameAddress(-48), 64))), new Return(12)] });
        check.True(forwarded.Blocks[0].Statements.OfType<Store>().Any(s => s.Target == place), $"交给调用的局部在调用之前写的内容留着（{string.Join("；", forwarded.Blocks[0].Statements)}）");

        // 存隐藏 MethodInfo 的槽认定没有与别的局部共用；目标定下来之后看到有调用从更低的地方写到了这里，就分不清取回的是哪一个。
        bool Exclusive(int size)
        {
            Promoted(c => new([Lent(MemoryAccess.Write, size)], null, null, 0), [-24], out var layout, new Block(0) { End = 0x40, Statements = [new Store(0, new FrameAddress(-24), Input(1)), Calling(4, (pointer, place)), new Return(8)] });
            return layout is not null;
        }
        check.True(Exclusive(8) && !Exclusive(16), "调用只写到槽之前：照旧；反例：写到了槽里，留洞");
    }

    /// <summary>按写入能不能到达读取，把同一段栈上的访问分组。</summary>
    private static void Lifetimes(Assertions check)
    {
        // 每个块里按顺序列出访问（起点、终点、读写、地址是否交出去）；edges 是正常后继，handled 是被最后一块保护的块。
        string Moved((long Start, long End, MemoryAccess Kind, bool Leaks)[][] blocks, (int From, int To)[] edges, int[]? handled = null, long start = -32, long end = -16, int clears = 0)
        {
            // 开头 clears 次访问是清零，其余的语句是什么不要紧。
            var built = blocks.Select((uses, i) => new Block((ulong)i * 0x40) { Statements = [.. uses.Select((u, k) => i == 0 && k < clears ? new Store((ulong)k * 4, new FrameAddress(u.Start), Expr.C(0, 64)) : (Stmt)new Nop((ulong)(i * 0x40 + k * 4), "访问"))] }).ToArray();
            foreach (var (from, to) in edges) MachineFunction.AddEdge(built[from], built[to]);
            foreach (var from in handled ?? []) MachineFunction.AttachHandler(built[from], built[^1]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x400, CodeRegion.Managed, default), Blocks = [.. built] };
            function.Renumber();
            var all = blocks.SelectMany((uses, i) => uses.Select((u, k) => new Recovery.Memory.Lifetimes.Use(built[i].Statements[k], u.Start, u.End, u.Kind, u.Leaks))).ToArray();
            return string.Join(" ", Recovery.Memory.Lifetimes.Split(function, all, start, end).Select(web => string.Join(",", web.Order())).Order());
        }
        (long, long, MemoryAccess, bool) W(long start = -32, long end = -16) => (start, end, Write, false);
        (long, long, MemoryAccess, bool) R(long start = -32, long end = -16) => (start, end, Read, false);
        (long, long, MemoryAccess, bool) Lend(bool leaks) => (-32, -16, Both, leaks);

        check.Equal("2,3", Moved([[W(), R(), W(), R()]], []), "整个重写之后再读：前后是两个局部");
        check.Equal("", Moved([[W(), R(), W(-32, -24), R()]], []), "反例：只重写了一半，后一次读还看得到前一次写的另一半");
        check.Equal("3,4,5", Moved([[W(), W(-32, -24), R(), W(-32, -24), W(-24, -16), R()]], []), "分两次写满也算整个重写");
        check.Equal("2,3", Moved([[W(), Lend(false), W(), Lend(false)]], []), "按 ref 传给调用，调用返回后不再访问：同样分得开");
        check.Equal("0,1", Moved([[W(), R(), W(), Lend(true), W(), R()]], []), "地址交出去之前的照样分开，之后的都可能经它访问");
        check.Equal("", Moved([[Lend(true), W(), R(), W(), R()]], []), "反例：地址一开始就交了出去");
        check.Equal("", Moved([[W(), R()], [R(), W()], []], [(0, 1), (1, 1), (1, 2)]), "反例：循环里后写的内容，下一圈先读到");
        check.Equal("2,3", Moved([[W(), R()], [W(), R()], []], [(0, 1), (1, 1), (1, 2)]), "循环里每圈先写后读：与循环之前的分得开");
        check.Equal("3,4", Moved([[W(), R()], [R()], [W(), R()]], [(0, 1), (0, 2), (1, 2)]), "一条路径上多读一次前面的内容，合流之后重新写过：合流后的分开");
        check.Equal("", Moved([[W()], [Lend(false), W(), R()], [R()]], [(0, 1)], [1]), "反例：处理块读得到被保护的块里任何一次写之前和之后的内容");
        check.Equal("", Moved([[W(), R()], [W(), R()], [R()]], [(0, 1)], [1]), "反例：被保护的块还没有写就抛出时，处理块读到的是更早的内容");
        check.Equal("1,2", Moved([[R(8, 24), W(8, 24), R(8, 24)]], [], null, 8, 24), "调用方传来的内容留在原处，之后重新写过的分开");
        check.Equal("4,5", Moved([[W(-32, -24), W(-24, -16), W(-32, -24), R(), W(), R()]], [], clears: 2), "连着的两次清零是对整个局部的赋值：前一半随后被盖住，仍与后一半一起");
        check.Equal("1,2,3 4,5", Moved([[W(-32, -24), W(-24, -16), W(-32, -24), R(), W(), R()]], []), "反例：不是清零时，没有人读到的那次写自成一组");
        check.Equal("1 2,3", Moved([[R(), W(), W(-32, -24), R(-32, -24)]], []), "没有哪一组必须留在原处时，留下第一组");
    }

    /// <summary>经内存提升之后各单元的划分：偏移、大小，以及有没有留在内存里。</summary>
    private static void Layouts(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = ContractChecks.GuardFacts(fixture);
        var abi = facts.Abi;
        var model = new Cpp2CS.Machine.Lifting.FactsCallModel(facts, abi.Convention);
        var pointer = abi.Convention.IntegerArguments[0];
        var calls = 0;
        // 目标地址的低位是被调方访问的字节数；返回 ref 的调用可能把收到的地址带出去，那个局部只能留在内存里。
        CallShape Of(Call call) => new(call, [], new([new(0, new ByRefRef(fixture.Types.Int64), Transfer.Reference, [new(pointer, 64, 0)], (int)((Const)call.Target).Value & 0xff, MemoryAccess.ReadWrite)],
            ((Const)call.Target).Value >= 0x2000 ? new(MachineSignature.ReturnIndex, new ByRefRef(fixture.Types.Int64), Transfer.Value, [new(abi.Convention.IntegerResults[0], 64, 0)], 8, MemoryAccess.None) : null, null, 0));
        Call Pass(Expr place, int size, bool kept) => new(0x10 + (ulong)calls * 4, CallKind.Direct, Expr.C((kept ? 0x2000u : 0x1000u) + (ulong)size, 64)) { Sources = [pointer], Arguments = [place],
            Results = [abi.Convention.IntegerResults[0]], Defines = [new(abi.Convention.IntegerResults[0], ++calls)] };
        FrameAddress At(long offset) => new(offset);
        Stmt Out(long offset, int width) => new Store(0x80, new Entry(abi.Convention.IntegerArguments[2]), new Load(At(offset), width));
        MachineFunction Function(params Block[] blocks)
        {
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            return function;
        }
        // 每个单元写成“起点:大小”，留在内存里的加叹号；搬到专用位置的写它原来的起点，前面加 ~。
        string Shape(params Stmt[] statements) => MemoryPromotion.Run(Function(new Block(0) { End = 0x100, Statements = [.. statements, new Return(0xf0)] }), new([], null, null, 0), Of, abi, model, abi.Convention.StackPointer).TryGet(out var layout, out var error)
            ? string.Join(" ", layout.Cells.Where(c => c.Space == LocalSpace.Frame).OrderBy(c => c.Start).Select(c => $"{(FrameModel.Region(c.Start) > 0 ? "~" : "")}{c.Start - FrameModel.Region(c.Start) * FrameModel.Separated}:{c.Size}{(c.Promoted ? "" : "!")}")) : error.ToString();
        var wide = new Entry(abi.Convention.FloatArguments[0]);

        check.Equal("~-32:8 -32:16!", Shape(new Store(0, At(-32), Expr.C(7, 32)), Out(-32, 64), new Store(8, At(-32), wide), Pass(At(-32), 16, kept: true)), "同一段栈先装一个整数，后装一个地址交了出去的结构体：整数搬到专用的位置，照常提升");
        check.Equal("-32:16!", Shape(Pass(At(-32), 16, kept: true), new Store(0, At(-32), Expr.C(7, 32)), Out(-32, 64)), "反例：地址先交了出去，之后的读写可能就是经它看到的那一处");

        // 被调方把结果缓冲区的地址交还给调用方，经它读的是哪一处要跟着那次访问所在的组走，不跟着那次调用走。0x3000 的调用把第一个实参当结果缓冲区，0x2000 的会把地址带出去。
        var windows = new Front.X64.Win64ManagedAbi(new FoldedCallChecks.TestLayouts());
        var (first, result) = (windows.Convention.IntegerArguments[0], windows.Convention.IntegerResults[0]);
        CallShape Buffered(Call call) => new(call, [], call.Target == Expr.C(0x3000, 64) ? new([], new(MachineSignature.ReturnIndex, fixture.Types.Int64, Transfer.ResultBuffer, [new(first, 64, 0)], 16, MemoryAccess.None), null, 0)
            : new([new(0, new ByRefRef(fixture.Types.Int64), Transfer.Reference, [new(first, 64, 0)], 16, MemoryAccess.ReadWrite)], new(MachineSignature.ReturnIndex, new ByRefRef(fixture.Types.Int64), Transfer.Value, [new(result, 64, 0)], 8, MemoryAccess.None), null, 0));
        Call Lend(ulong at, ulong target, int version) => new(at, CallKind.Direct, Expr.C(target, 64)) { Sources = [first], Arguments = [At(-32)], Results = [result], Defines = [new(result, version)] };
        Stmt Back(ulong at) => new Store(at, new Entry(windows.Convention.IntegerArguments[2]), new Load(new Use(new(result, 1), 64), 128));
        var following = new Block(0) { End = 0x100, Statements = [Lend(4, 0x3000, 1), Back(8), new Store(12, At(-32), wide), Back(16), Lend(20, 0x2000, 2), new Return(0xf0)] };
        MemoryPromotion.Run(Function(following), new([], null, null, 0), Buffered, windows, new ConservativeCallModel(windows.Convention), windows.Convention.StackPointer);
        check.True(following.Statements.OfType<Store>().Where(s => s.Target is not FrameAddress).Select(s => s.Value).ToArray() is [Use, Load { Address: FrameAddress { Offset: -32 } }],
            $"经调用返回的地址读：前一次读到那次调用的结果，后一次读到之后写在原处的内容（{string.Join("；", following.Statements)}）");

        check.Equal("-32:8! -24:8", Shape(new Store(0, At(-32), wide), Pass(At(-32), 8, kept: true), Out(-24, 64)), "一次宽写入连着两个局部，只有前一个的地址交了出去：从交出去的边界拆开，后一个照常提升");
        check.Equal("-32:16!", Shape(new Store(0, At(-32), wide), Pass(At(-32), 12, kept: true), Pass(At(-24), 8, kept: true), Out(-24, 64)), "反例：交出去的两段互相跨过边界，是同一个局部");

        // 签名已知的调用不读多出来的寄存器，里面是经栈槽取回来的旧地址：不算交了出去。
        Call Leftover(Storage extra) => new(12, CallKind.Direct, Expr.C(0x1008, 64)) { Sources = [pointer, extra], Arguments = [At(-48), new Use(new(Storage.Temp(5), 1), 64)] };
        string Stale(Storage extra) => Shape(new Store(0, At(-64), At(-32)), new Define(4, new(Storage.Temp(5), 1), new Load(At(-64), 64)), new Store(8, At(-32), Expr.C(7, 32)), Leftover(extra), Out(-32, 64));
        check.True(Stale(abi.Convention.IntegerArguments[1]).EndsWith(" -32:8"), $"残留在实参寄存器里的局部地址不算交了出去，经栈槽存取过的也一样（{Stale(abi.Convention.IntegerArguments[1])}）");

        // 结果缓冲区的后一半由被保护的调用按 ref 写入，处理块照样返回它：那一半留在内存里，返回值从内存里读。
        var buffer = abi.Convention.IntegerArguments[3];
        var part = new Binary(BinOp.Add, new Entry(buffer), Expr.C(8, 64), 64);
        var (body, again, pad) = (new Block(0) { End = 0x40, Statements = [new Store(0, new Entry(buffer), Expr.C(1, 64)), new Store(4, part, Expr.C(2, 64)), Pass(part, 8, kept: false)] },
            new Block(0xc0) { End = 0x100, Statements = [Pass(part, 8, kept: false)] }, new Block(0x40) { End = 0x80, IsLandingPad = true, Statements = [new Return(0x44)] });
        var leave = new Block(0x80) { End = 0xc0, Statements = [new Return(0x84)] };
        MachineFunction.AddEdge(body, again);
        MachineFunction.AddEdge(again, leave);
        MachineFunction.AttachHandler(body, pad);
        MachineFunction.AttachHandler(again, pad);
        var returning = MemoryPromotion.Run(Function(body, again, pad, leave), new([], new(MachineSignature.ReturnIndex, fixture.Types.Int64, Transfer.ResultBuffer, [new(buffer, 64, 0)], 16, MemoryAccess.None), null, 0), Of, abi, model, abi.Convention.StackPointer);
        check.True(returning.TryGet(out var split, out _) && split.Cells.Where(c => c.Space == LocalSpace.Result).Select(c => (c.Start, c.Promoted)).SequenceEqual([(0, true), (8, false)])
            && ((Return)leave.Statements[^1]).Pieces is [{ Value: not Load }, { Offset: 8, Value: Load { Width: 64, Address: Binary { Op: BinOp.Add, Left: Use { Variable: { Version: 0, Storage: var held } }, Right: Const { Value: 8 } } } }] && held == buffer,
            $"留在内存里的那一半，返回时从结果缓冲区读（{string.Join(" ", split.Cells)}；{leave.Statements[^1]}）");
    }
}

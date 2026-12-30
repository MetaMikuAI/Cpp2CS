using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;

namespace Cpp2CS.Tests;

/// <summary>
/// 局部地址经合流、选择或变量下标之后再被访问：可能指向的每一处都不能提升成变量，否则别处的直接读写与这次访问各看各的。
/// </summary>
internal static class FrameReachChecks
{
    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = ContractChecks.GuardFacts(fixture);
        var abi = facts.Abi;
        var model = new Cpp2CS.Machine.Lifting.FactsCallModel(facts, abi.Convention);
        var pointer = abi.Convention.IntegerArguments[0];
        Expr given = new Ir.Convert(ConvKind.Truncate, new Entry(abi.Convention.IntegerArguments[1]), 32);
        Expr index = new Ir.Convert(ConvKind.ZeroExtend, given, 64), signed = new Ir.Convert(ConvKind.SignExtend, given, 64), condition = new Compare(Cond.Ne, new Entry(abi.Convention.IntegerArguments[2]), Expr.C(0, 64));
        FrameAddress At(long offset) => new(offset);
        Expr Plus(Expr left, Expr right) => new Binary(BinOp.Add, left, right, 64);
        Expr Minus(Expr left, Expr right) => new Binary(BinOp.Sub, left, right, 64);
        Expr Scaled(Expr value) => new Binary(BinOp.Shl, value, Expr.C(3, 64), 64);
        Variable T(int id) => new(Storage.Temp(id), 1);
        Expr V(int id) => new Use(T(id), 64);

        var why = "";
        // 每个 8 字节的探针先写低半、最后读整个（读取不能直接转发），其余语句放在中间。返回各探针的单元是否提升。
        bool[] Promoted(long[] probes, Func<Call, CallShape>? shapes, Action<Block[]>? link, params Stmt[][] blocks)
        {
            var built = blocks.Select((statements, i) => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40, Statements = [.. statements] }).ToArray();
            link?.Invoke(built);
            built[0].Statements.InsertRange(0, probes.Select(p => new Store(0, At(p), Expr.C(7, 32))));
            built[^1].Statements.AddRange(probes.Select(p => new Store(0x100, new Entry(abi.Convention.IntegerArguments[3]), new Load(At(p), 64))));
            built[^1].Statements.Add(new Return(0x104));
            var function = new MachineFunction { Entry = 0, Range = new(0, (ulong)built.Length * 0x40, CodeRegion.Managed, default), Blocks = [.. built] };
            function.Renumber();
            var result = MemoryPromotion.Run(function, new([], null, null, 0), shapes ?? (c => new(c, [], null)), abi, model, abi.Convention.StackPointer);
            why = result.TryGet(out var shown, out var error) ? string.Join(" ", shown.Cells) : error.ToString();
            return result.TryGet(out var layout, out _) ? [.. probes.Select(p => layout.Find(LocalSpace.Frame, p, 8) is { Promoted: true })] : [];
        }
        bool[] Straight(long[] probes, params Stmt[] statements) => Promoted(probes, null, null, statements);
        // 两路各给出一个地址，合流后访问。
        bool[] Joined(long[] probes, Func<Call, CallShape>? shapes, Expr left, Expr right, params Stmt[] use) => Promoted(probes, shapes, b =>
        {
            MachineFunction.AddEdge(b[0], b[1]);
            MachineFunction.AddEdge(b[0], b[2]);
            MachineFunction.AddEdge(b[1], b[3]);
            MachineFunction.AddEdge(b[2], b[3]);
        }, [new Branch(4, condition, 0x40, 0x80)], [new Define(0x40, T(1), left)], [new Define(0x80, T(2), right)], [new Phi(0xc0, T(3), [T(1), T(2)]), .. use]);

        // 带下标：从移动后的位置起，上面的各处都可能被访问；下标不会是负数时，下面的不受影响。
        check.True(Straight([-72, -56, -24], new Store(4, Plus(At(-64), Scaled(index)), Expr.C(1, 64))) is [true, false, false], "带下标的写入上方的单元不提升，下方的照常提升");
        check.True(Straight([-64, -24], new Store(4, Plus(Plus(At(-64), Scaled(index)), Expr.C(40, 64)), Expr.C(1, 64))) is [true, false]
            && Straight([-64, -32, -24], new Define(2, T(1), Plus(At(-64), Scaled(index))), new Store(4, Plus(V(1), Expr.C(40, 64)), Expr.C(1, 64))) is [true, true, false],
            "被访问的是加上位移之后的位置，最内层的地址只是算式的一部分");
        check.True(Straight([-72, -56], new Store(4, new Entry(pointer), new Load(Plus(At(-64), Scaled(index)), 64))) is [true, false], "带下标的读取同样");
        check.True(Straight([-72, -56, -24], new Store(4, Plus(At(-64), Scaled(signed)), Expr.C(1, 64))) is [false, false, false]
            && Straight([-72, -56], new Store(4, new Entry(pointer), new Load(Plus(At(-64), Scaled(signed)), 64))) is [false, false]
            && Straight([-56, -40, -24], new Store(4, Minus(At(-32), Scaled(signed)), Expr.C(1, 64))) is [false, false, false], "说不清正负的下标：位移并进了基址，基址可能在数组中间，两侧都登记；减去它也一样");
        check.True(Straight([-56, -40, -24], new Store(4, Minus(At(-32), Scaled(index)), Expr.C(1, 64))) is [false, false, true]
            && Straight([-56, -40, -24], new Store(4, Plus(At(-32), Scaled(Minus(Expr.C(0, 64), index))), Expr.C(1, 64))) is [false, false, false], "下标取负值时，下方的各处也可能被访问");

        // 数组 [-64, -48) 后面紧跟着自己的 32 位计数，计数的值在运行时才知道。
        Stmt Counter(long slot) => new Store(2, At(slot), new Ir.Convert(ConvKind.Truncate, index, 32));
        check.True(Straight([-56, -40, -24], Counter(-48), new Store(4, Plus(At(-64), Scaled(new Load(At(-48), 64))), Expr.C(1, 64))) is [false, true, true], "下标取自数组之后的计数槽时，登记到计数槽为止");
        check.True(Straight([-56, -40, -24], Counter(-72), new Store(4, Plus(At(-64), Scaled(new Load(At(-72), 64))), Expr.C(1, 64))) is [false, false, false], "反例：计数槽在数组下方时不能说明数组止于哪里");

        // 循环里按计数压栈，计数在 -48，按 32 位读出再符号扩展。
        bool[] Pushing(Expr start) => Promoted([-72, -40], null, b =>
        {
            MachineFunction.AddEdge(b[0], b[1]);
            MachineFunction.AddEdge(b[1], b[1]);
            MachineFunction.AddEdge(b[1], b[2]);
        }, [new Store(2, At(-48), start)], [new Define(0x40, T(10), new Ir.Convert(ConvKind.SignExtend, new Load(At(-48), 32), 64)), new Store(0x44, Plus(At(-64), Scaled(V(10))), new Entry(pointer)),
            new Store(0x48, At(-48), new Binary(BinOp.Add, new Use(T(10), 32), Expr.C(1, 32), 32)), new Branch(0x4c, condition, 0x40, 0x80)], []);
        check.True(Pushing(Expr.C(0, 32)) is [true, true], "下标是帧上的计数：从零加起，数组下方的照常提升");
        check.True(Pushing(given) is [false, true], "反例：计数的起点来历不明，可能是负数，数组下方的也登记");

        // 合流与选择：每个来源登记同样大小。
        check.True(Joined([-64, -56, -48, -32, -24, -16], null, At(-64), At(-32), new Store(0xc4, V(3), Expr.C(1, 64)), new Store(0xc8, Plus(V(3), Expr.C(8, 64)), Expr.C(1, 64)))
            is [false, false, true, false, false, true], "经合流的地址写入：两个来源都登记写到的每个字节");
        check.True(Joined([-56, -24], null, At(-64), At(-32), new Store(0xc4, V(3), Expr.C(1, 64))) is [true, true], "反例：没有写到的字节照常提升");
        check.True(Straight([-56, -24, -16], new Store(4, Plus(new Select(condition, At(-64), At(-32), 64), Expr.C(8, 64)), Expr.C(1, 64))) is [false, false, true], "条件选择的地址与合流相同");
        check.True(Joined([-64], null, At(-64), At(-64), new Store(0xc4, V(3), Expr.C(1, 32))) is [true], "各入边都是同一个地址：合流的就是那个地址，与直接写它一样" + why);
        check.True(Joined([-72, -56, -24], null, At(-64), new Entry(pointer), new Store(0xc4, Plus(V(3), Scaled(index)), Expr.C(1, 64))) is [true, false, false], "合流之后再加下标：从局部的那个来源起整段登记");

        // SP 由帧地址减变量得到：签名未知的调用可能从任何地方取实参；签名已知、只用寄存器的调用碰不到栈。
        bool[] Stacked(MachineSignature? callee) => Promoted([-56, -24], c => new(c, [], callee), null, [new Define(2, T(8), Minus(At(-32), index)), new Call(4, CallKind.Direct, Expr.C(0x1000, 64)) { StackPointer = V(8) }]);
        check.True(Stacked(new([], null, null, 0)) is [true, true], "只用寄存器的被调方碰不到栈：不能转发的写入照常提升");
        check.True(Stacked(null) is [false, false], "反例：签名未知的调用可能从栈上取走它们");

        // 按 ref 传给调用的局部：返回值是 ref 时它可能指回这个局部，之后经它写入，变量看不到。
        MachineSignature Lending(TypeRef result) => new([new(0, new ByRefRef(fixture.Types.Int64), Transfer.Reference, [new(pointer, 64, 0)], 8, MemoryAccess.ReadWrite)],
            new(MachineSignature.ReturnIndex, result, Transfer.Value, [new(abi.Convention.IntegerResults[0], 64, 0)], 8, MemoryAccess.None), null, 0);
        bool[] Lent(TypeRef result) => Promoted([-24, -40], c => new(c, [], Lending(result)), null,
            [new Call(4, CallKind.Direct, Expr.C(0x1000, 64)) { Sources = [pointer], Arguments = [At(-24)], Results = [abi.Convention.IntegerResults[0]], Defines = [T(9)] }, new Store(8, V(9), Expr.C(1, 64))]);
        check.True(Lent(new ByRefRef(fixture.Types.Int64)) is [false, true], "调用返回 ref：收到的局部留在内存里，经返回的 ref 写入才看得到");
        check.True(Lent(fixture.Types.Int64) is [true, true], "反例：返回整数的调用只在调用期间访问它，照常提升");

        // 回路里移动的指针。
        bool[] Loop(long step) => Promoted([-72, -40, -24], null, b =>
        {
            MachineFunction.AddEdge(b[0], b[1]);
            MachineFunction.AddEdge(b[1], b[1]);
            MachineFunction.AddEdge(b[1], b[2]);
        }, [new Define(4, T(1), At(-48))], [new Phi(0x40, T(3), [T(1), T(4)]), new Store(0x44, V(3), Expr.C(0, 64)), new Define(0x48, T(4), Plus(V(3), Expr.C((ulong)step, 64))), new Branch(0x4c, condition, 0x40, 0x80)], []);
        check.True(Loop(8) is [true, false, false] && Loop(-8) is [false, true, true], "每转一圈都移动的指针，沿移动的方向整段登记");

        // 经合流的地址作 ref 实参。
        CallShape Taking(Call call, int size) => new(call, [], new([new(0, fixture.Types.Int32, Transfer.Reference, [new(pointer, 64, 0)], size, MemoryAccess.ReadWrite)], null, null, 0));
        Call Passing(Expr value) => new(0xc4, CallKind.Direct, Expr.C(0x1000, 64)) { Sources = [pointer], Arguments = [value] };
        check.True(Joined([-56, -48, -24, -16], c => Taking(c, 16), At(-64), At(-32), Passing(V(3))) is [false, true, false, true]
            && Joined([-56, -24], c => Taking(c, 8), At(-64), At(-32), Passing(V(3))) is [true, true], "经合流的地址作 ref 实参时，两个来源都登记被调方访问的大小");

        // 两个地址之差是长度，不是地址。
        check.True(Straight([-56, -24], new Define(2, T(1), Minus(At(-32), At(-64))), new Store(4, new Entry(pointer), V(1))) is [true, true], "反例：两个地址相减得到的长度存入内存时，不登记它们上方的内容");
    }
}

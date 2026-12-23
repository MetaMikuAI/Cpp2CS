using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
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
        (bool Replaced, bool Above, bool Below) Promoted(bool counted, bool handler = true, long local = above)
        {
            Block[] blocks = [.. Enumerable.Range(0, 3).Select(i => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40 })];
            blocks[1].IsLandingPad = handler;
            Store Low(ulong at, long offset) => new(at, new FrameAddress(offset), Expr.C(7, 32));
            blocks[0].Statements.AddRange([new Define(0, T(1), Expr.C(ulong.MaxValue, 64)), new Define(1, T(5), new Load(pointer, 64)),
                new Store(2, new FrameAddress(local), V(5)), Low(3, local), Low(4, below), new Branch(8, new Compare(Cond.Ne, condition, Expr.C(0, 64)), 0x40, 0x80)]);
            blocks[1].Statements.AddRange([new Define(0x40, T(2), Expr.C(0, 64)), new Define(0x41, T(6), new Load(pointer, 64)), new Store(0x44, new FrameAddress(array), V(6)), new Jump(0x48, 0x80)]);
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
        check.True(Promoted(counted: true, handler: false) is (false, _, _), "反例：内容不是在异常路径上写入的，是普通数组，读取保留");

        // 普通数组 p[4]，元素是两个 32 位整数：下标 i 存进 p[1] 的一半，看上去像紧跟着 p[0] 的长度。两次读 p[i] 之间 p[2] 换过内容。
        Block[] plain = [.. Enumerable.Range(0, 4).Select(i => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40 })];
        Store Element(ulong at, int k, Expr value) => new(at, new FrameAddress(array + 8 * k), value);
        Define Indexed(ulong at, int into) => new(at, T(into), new Load(new Binary(BinOp.Add, new FrameAddress(array), new Binary(BinOp.Shl, V(3), Expr.C(3, 64), 64), 64), 64));
        plain[0].Statements.AddRange([new Define(0, T(5), new Load(pointer, 64)), new Define(1, T(6), new Load(pointer, 64)), new Define(2, T(7), new Load(pointer, 64)),
            Element(3, 0, Expr.C(0, 64)), Element(4, 2, V(5)), Element(5, 3, V(6)), new Branch(8, new Compare(Cond.Ne, condition, Expr.C(0, 64)), 0x40, 0x80)]);
        plain[1].Statements.AddRange([new Define(0x40, T(1), Expr.C(2, 64)), new Jump(0x44, 0xc0)]);
        plain[2].Statements.AddRange([new Define(0x80, T(2), Expr.C(3, 64)), new Jump(0x84, 0xc0)]);
        plain[3].Statements.AddRange([new Phi(0xc0, T(3), [T(1), T(2)]), new Store(0xc4, new FrameAddress(length), V(3, 32)), Indexed(0xc8, 8), Element(0xcc, 2, V(7)), Indexed(0xd0, 9),
            new Store(0xd4, pointer, V(8)), new Store(0xd8, pointer, V(9)), new Return(0xdc)]);
        foreach (var (from, to) in new[] { (0, 1), (0, 2), (1, 3), (2, 3) }) MachineFunction.AddEdge(plain[from], plain[to]);
        var ordinary = new MachineFunction { Entry = 0, Range = new(0, 0xe0, CodeRegion.Managed, default), Blocks = [.. plain] };
        ordinary.Renumber();
        var next = 950;
        ExceptionStackValues.TopValues(ordinary, new CallMemoryEffects(c => new(c, [], null), abi, settled: true), () => new(Storage.Temp(next++), 1));
        check.True(plain[3].Statements.OfType<Define>().Count(d => d.Value is Load) == 2, "反例：没有在异常路径上压过栈的是普通数组，它的元素里存着下标也不当作长度，两次读取都保留");
    }
}

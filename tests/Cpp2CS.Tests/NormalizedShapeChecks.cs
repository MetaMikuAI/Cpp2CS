using Cpp2CS.Ir;
using Cpp2CS.Kernel.Callees;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>同一份源码的两份编译结果归一后形状相同；行为上的任何差别都要保留在形状里。</summary>
internal static class NormalizedShapeChecks
{
    private static readonly Storage[] Arguments = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2), Storage.Gpr(8), Storage.Vec(0)];

    private sealed record Body
    {
        public ulong Base { get; init; }
        public int Register { get; init; } = 19;
        public long[] Saves { get; init; } = [-16];
        public Expr MethodInfo { get; init; } = Expr.C(0, 64);
        public ulong Target { get; init; } = 0x5000;
        public ulong Constant { get; init; } = 5;
        public long Field { get; init; } = 0x10;
        public string Text { get; init; } = "a1_2";
        public bool Swapped { get; init; }
        public bool Restores { get; init; }
        public bool RestoresHigh { get; init; }
        public bool SavesArgument { get; init; }
        public Expr? Returned { get; init; }
        public bool SavesLink { get; init; }
    }

    public static void Run(Assertions check)
    {
        var original = Shape(new());
        var copy = Shape(new() { Base = 0x9000, Register = 21, Saves = [-32, -24, -8], MethodInfo = new Use(new(Storage.Gpr(2), 0), 64) });
        check.Equal(original, copy, "寄存器分配、保存寄存器的栈布局、代码地址与转传的 MethodInfo 不同，形状相同");
        check.Equal(original, Shape(new() { SavesLink = true }), "返回地址的保存没有人读，不影响形状");
        // 共享泛型的目标地址相同，实例只由 MethodInfo 区分。
        var generic = new MethodDef { Name = "Get", Token = 0, Index = 1, Owner = new() { Name = "Owner", Namespace = "Tests", Assembly = "Tests.dll", Token = 0, Index = 1, Attributes = 0, IsValueType = false, IsEnum = false }, Attributes = 0, ImplAttributes = 0, Address = 0, Slot = -1 };
        Expr Instance(string name) => new Symbol(SymbolKind.Method, new MethodRef(generic, [], [new GenericParameterRef(name, true, 0)]));
        check.True(Shape(new() { MethodInfo = Instance("A") }) != Shape(new() { MethodInfo = Instance("B") }) && Shape(new() { MethodInfo = Instance("A") }) != original,
            "反例：调用共享泛型的不同实例，形状不同");
        check.Equal(original, Shape(new() { MethodInfo = new Symbol(SymbolKind.Method, new MethodRef(generic, [], [])) }), "非泛型方法自己的 MethodInfo 不带信息");
        var result = new Use(new(Storage.Gpr(19), 1), 64);
        check.True(Shape(new() { Returned = new Compare(Cond.Eq, result, Expr.C(0, 64)) }) != Shape(new() { Returned = new Compare(Cond.Ne, result, Expr.C(0, 64)) }), "反例：只差返回值（相等与不等），形状不同");
        check.True(Shape(new() { RestoresHigh = true }) != Shape(new() { RestoresHigh = true, Saves = [-32] }), "反例：保存的寄存器有一部分又被读出来，保存在别处时形状不同");
        (string Name, Body Body)[] different =
        [
            ("调用目标", new() { Target = 0x6000 }), ("常量", new() { Constant = 6 }), ("字段偏移", new() { Field = 0x18 }),
            ("看起来像变量名的字符串", new() { Text = "a1_3" }), ("两个分支的方向", new() { Swapped = true }),
            ("保存之后又被读取的槽", new() { Restores = true }), ("存进栈帧的实参", new() { SavesArgument = true }),
        ];
        check.True(Shape(new() { Restores = true }) != Shape(new() { Restores = true, Saves = [-24, -16] }), "反例：保存之后又被读取的槽里是不同的寄存器，形状不同");
        foreach (var (name, body) in different) check.True(Shape(body) != original, $"反例：{name}不同，形状不同");
    }

    private static string Shape(Body b)
    {
        Variable V(int version) => new(Storage.Gpr(b.Register), version);
        ulong At(ulong offset) => b.Base + offset;
        var self = new Use(new Variable(Storage.Gpr(0), 0), 64);
        var entry = new Block(At(0));
        foreach (var (slot, i) in b.Saves.Select((s, i) => (s, i))) entry.Statements.Add(new Store(At(0), new FrameAddress(slot), new Use(new(Storage.Gpr(19 + i), 0), 64)));
        if (b.SavesLink) entry.Statements.Add(new Store(At(1), new FrameAddress(-48), new Use(new(Storage.Gpr(30), 0), 64)));
        if (b.SavesArgument) entry.Statements.Add(new Store(At(1), new FrameAddress(-40), new Use(new(Storage.Gpr(1), 0), 64)));
        entry.Statements.Add(new Call(At(4), CallKind.Direct, Expr.C(b.Target, 64))
        {
            Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)], Arguments = [self, Expr.C(b.Constant, 64), b.MethodInfo], Results = [Storage.Gpr(0)], Defines = [V(1)],
        });
        entry.Statements.Add(new Branch(At(8), new Compare(Cond.Eq, new Use(V(1), 64), Expr.C(0, 64)), At(b.Swapped ? 12u : 16u), At(b.Swapped ? 16u : 12u)));
        var write = new Block(At(12)) { Statements = [new Store(At(12), new Binary(BinOp.Add, self, Expr.C((ulong)b.Field, 64), 64), new Use(V(1), 64)), new Jump(At(13), At(16))] };
        var end = new Block(At(16)) { Statements = [new Store(At(16), self, new Symbol(SymbolKind.String, b.Text))] };
        if (b.RestoresHigh) end.Statements.Add(new Store(At(17), new Binary(BinOp.Add, self, Expr.C(0x20, 64), 64), new Load(new FrameAddress(-12), 32)));
        if (b.Restores) end.Statements.Add(new Store(At(17), new Binary(BinOp.Add, self, Expr.C(0x20, 64), 64), new Load(new FrameAddress(-16), 64)));
        end.Statements.Add(new Return(At(18)) { Pieces = b.Returned is { } value ? [new(0, value)] : [] });
        var function = new MachineFunction { Entry = At(0), Range = new(At(0), At(20), CodeRegion.Managed, default), Blocks = [entry, write, end] };
        MachineFunction.AddEdge(entry, b.Swapped ? write : end); MachineFunction.AddEdge(entry, b.Swapped ? end : write); MachineFunction.AddEdge(write, end);
        return NormalizedShapes.Render(function, Arguments, target => target == b.Target ? Storage.Gpr(2) : null);
    }
}

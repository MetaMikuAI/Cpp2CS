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

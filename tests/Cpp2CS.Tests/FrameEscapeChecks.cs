using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;

namespace Cpp2CS.Tests;

/// <summary>帧地址从逃逸的地方开始才能被别的代码访问：在那之前的写入与调用改不了它。寄存器少的平台把实参溢出到栈上，溢出槽常在后面才逃逸的局部之上。</summary>
internal static class FrameEscapeChecks
{
    /// <summary>调用保留每个实参的地址，并可能经已逃逸的地址写入。</summary>
    private sealed class Retaining : IFrameCallEffects
    {
        public ArgumentUse Argument(Call call, int index) => ArgumentUse.Unknown;
        public bool WritesEscaped(Call call) => true;
        public int? StackRead(Call call) => 0;
    }

    public static void Run(Assertions check)
    {
        Variable Entry(int register) => new(Storage.Gpr(register), 0);
        Expr heap = new Use(Entry(1), 64);
        Stmt Outside(ulong at) => new Store(at, heap, new Use(Entry(2), 64));
        Stmt Calls(ulong at, params Expr[] arguments) => new Call(at, CallKind.Direct, Expr.C(0x40, 64)) { Arguments = arguments };
        Stmt Escapes(ulong at) => Calls(at, new FrameAddress(-16));

        // 溢出槽在 -8，写入之后依次执行 before，读取，再执行 after。loop 时读取之后回到 before 之前。
        bool Kept(Stmt[] before, Stmt[] after, bool loop = false)
        {
            var (entry, body, end) = (new Block(0), new Block(0x10), new Block(0x40));
            entry.Statements.AddRange([new Store(0, new FrameAddress(-8), new Use(Entry(3), 64)), new Jump(4, 0x10)]);
            body.Statements.AddRange([.. before, new Define(0x20, new(Storage.Gpr(9), 1), new Load(new FrameAddress(-8), 64)), .. after]);
            body.Statements.Add(loop ? new Branch(0x30, new Compare(Cond.Eq, new Use(Entry(4), 64), Expr.C(0, 64)), 0x10, 0x40) : new Jump(0x30, 0x40));
            end.Statements.Add(new Return(0x40));
            MachineFunction.AddEdge(entry, body);
            if (loop) MachineFunction.AddEdge(body, body);
            MachineFunction.AddEdge(body, end);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x44, CodeRegion.Managed, default), Blocks = [entry, body, end] };
            function.Renumber();
            return new FrameModel(function, new Retaining()).Reach(body, before.Length, -8, 8).Complete;
        }
        check.True(Kept([Outside(0x10)], [Escapes(0x24)]), "逃逸在读取之后：之前写到别处改不了溢出槽");
        check.True(Kept([Calls(0x10)], [Escapes(0x24)]), "逃逸在读取之后：之前的调用改不了溢出槽");
        check.True(Kept([Calls(0x10), Outside(0x14)], [new Store(0x24, heap, new FrameAddress(-16))]), "把地址存进内存也是从那里开始逃逸");
        check.True(!Kept([Escapes(0x10), Outside(0x14)], []), "反例：先逃逸，之后写到别处可能就是溢出槽");
        check.True(!Kept([Escapes(0x10), Calls(0x14)], []), "反例：先逃逸，之后的调用可能写它");
        check.True(!Kept([Escapes(0x10)], []), "反例：让它逃逸的那次调用自己就可能写它");
        check.True(!Kept([Outside(0x10)], [Escapes(0x24)], loop: true), "反例：循环里逃逸，下一轮的写入可能写它");
        check.True(!Kept([new Store(0x10, new FrameAddress(-24), new FrameAddress(-16)), Calls(0x14, new FrameAddress(-24)), Outside(0x18)], []), "反例：经另一个槽转手逃逸");

        // 入口按条件走到 left 或 right，两边都到 end。thrown 时 left 到 right 是异常边：left 抛出之后由 right 处理。溢出槽在 right 里读取。
        bool Branched(Stmt[] taken, Stmt[] before, bool thrown)
        {
            var (entry, left, right, end) = (new Block(0), new Block(0x10), new Block(0x20), new Block(0x40));
            entry.Statements.AddRange([new Store(0, new FrameAddress(-8), new Use(Entry(3), 64)), new Branch(4, new Compare(Cond.Eq, new Use(Entry(4), 64), Expr.C(0, 64)), 0x10, 0x20)]);
            left.Statements.AddRange([.. taken, new Jump(0x1c, 0x40)]);
            right.Statements.AddRange([.. before, new Define(0x30, new(Storage.Gpr(9), 1), new Load(new FrameAddress(-8), 64)), new Jump(0x34, 0x40)]);
            end.Statements.Add(new Return(0x40));
            MachineFunction.AddEdge(entry, left);
            MachineFunction.AddEdge(entry, right);
            if (thrown) MachineFunction.AddEdge(left, right);
            MachineFunction.AddEdge(left, end);
            MachineFunction.AddEdge(right, end);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x44, CodeRegion.Managed, default), Blocks = [entry, left, right, end] };
            function.Renumber();
            return new FrameModel(function, new Retaining()).Reach(right, before.Length, -8, 8).Complete;
        }
        check.True(Branched([Escapes(0x10)], [Outside(0x20), Calls(0x24)], thrown: false), "逃逸在另一条分支里：这条分支上的写入与调用改不了溢出槽");
        check.True(!Branched([Escapes(0x10)], [Outside(0x20)], thrown: true), "反例：逃逸之后经异常边到达处理块，那里的写入可能写它");
        check.True(!Branched([Escapes(0x10)], [], thrown: true), "反例：让它逃逸的调用写了它再抛出，处理块读到的可能是新值");
    }
}

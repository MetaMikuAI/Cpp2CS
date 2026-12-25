using System.Reflection;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Model;

namespace Cpp2CS.Tests;

/// <summary>几条路径各分配一个同类型的对象、合流后共用：分配移到合流处，条件是途中没有分配看得到的操作。</summary>
internal static class MergedAllocationChecks
{
    public static void Run(Assertions check)
    {
        const ulong entry = 0x5000;
        var f = new FoldedCallChecks.Fixture();
        var owner = f.AddType("Types.dll", "Node", TypeAttributes.Public);
        f.AddMethod(owner, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000001, f.Param("kind", f.Int32));
        var type = new DefinitionRef(owner, []);
        var (left, right, merged) = (new Variable(Storage.Gpr(0), 1), new Variable(Storage.Gpr(0), 2), new Variable(Storage.Gpr(0), 3));
        var argument = new Variable(Storage.Gpr(1), 0);

        Call Allocate(ulong address, Variable into, DefinitionRef? of = null) => new(address, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NewObject, of ?? type), Arguments = [new Symbol(SymbolKind.Class, of ?? type)], Results = [into.Storage], Defines = [into] };
        bool Moved(Stmt between, bool handled = false, Stmt? before = null)
        {
            Block[] blocks =
            [
                new(0) { End = 0x10, Statements = [new Branch(0, new Compare(Cond.Ne, new Use(argument, 64), Expr.C(0, 64)), 0x10, 0x20)] },
                new(0x10) { End = 0x20, Statements = [Allocate(0x10, left), between, new Jump(0x14, 0x30)] },
                new(0x20) { End = 0x30, Statements = [Allocate(0x20, right)] },
                new(0x30) { End = 0x40, Statements = [new Phi(0x30, merged, [left, right]), new Call(0x38, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(merged, 64), new Use(argument, 64)] }, new Return(0x3c)] },
                new(0x40) { End = 0x44, IsLandingPad = true, Statements = [new Return(0x40)] },
            ];
            if (before is not null) blocks[0].Statements.Insert(0, before);
            foreach (var (from, to) in new[] { (0, 1), (0, 2), (1, 3), (2, 3) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            if (handled) foreach (var block in blocks[1..4]) MachineFunction.AttachHandler(block, blocks[4]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x44, CodeRegion.Managed, default), Blocks = [.. blocks] };
            return MergedAllocationNormalizer.Run(function) && blocks[3].Statements.OfType<Call>().Select(c => c.Op?.Kind).SequenceEqual([OpKind.NewObject, null]) && !blocks[1].Statements.Concat(blocks[2].Statements).Any(s => s is Call { Op.Kind: OpKind.NewObject });
        }
        // 途中显式初始化一个类型：没有静态构造时什么也不做。
        Stmt Initialize(TypeRef target) => new Call(0x34, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.RunClassConstructor, target), Arguments = [new Symbol(SymbolKind.Class, target)], Sources = [Storage.Gpr(0)] };
        var (plain, initialized) = (f.AddType("Types.dll", "Plain", TypeAttributes.Public), f.AddType("Types.dll", "Initialized", TypeAttributes.Public));
        f.AddMethod(initialized, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000002);
        check.True(Moved(Initialize(new DefinitionRef(plain, []))) && !Moved(Initialize(new DefinitionRef(initialized, []))) && !Moved(Initialize(new GenericParameterRef("T", false, 0))), "越过没有静态构造的类型的显式初始化；有静态构造的、开放泛型参数的越不过");
        var stored = new Store(0x34, new FrameAddress(-0x60), Expr.C(0, 64));
        check.True(Moved(stored), "构造之前写传出实参槽，分配看不到它，照常移到构造处");
        check.True(!Moved(stored, handled: true), "反例：有处理块时，分配抛出异常之后处理块可能读到那个槽");
        // 取舍：槽的地址先前已经交出去时也照常移动。要看到这次写入，得在分配期间执行别的托管代码并经那个地址读它；
        // 分配只初始化内存，类初始化另有自己的操作挡在中间，指向栈的引用也存不进堆。只有把裸指针存进静态字段、再由终结器或别的线程读它的不安全代码能分辨先后。
        var exposed = new Call(0, CallKind.Direct, Expr.C(0x6000, 64)) { Sources = [Storage.Gpr(0)], Arguments = [new FrameAddress(-0x60)] };
        check.True(Moved(stored, before: exposed) && !Moved(stored, handled: true, before: exposed), "槽的地址已经逃逸时，没有处理块仍然移动，有处理块仍然不移动");
        check.True(!Moved(new Store(0x34, new Use(argument, 64), Expr.C(0, 64))) && !Moved(new Store(0x34, new FrameAddress(-0x60), new Load(new Use(argument, 64), 64))), "反例：写别处的内存、或写入的值读自内存时，不能越过它移动分配");

        // 处理块读一个寄存器：分配抛出时它还是旧值，构造抛出时已经是途中赋的新值。移到合流块之后两处抛出走同一条异常边，只剩后一个值。
        bool Seen(bool assigned = false, bool late = false, bool stored = false)
        {
            var (old, fresh, joined, last, caught) = (new Variable(Storage.Gpr(5), 0), new Variable(Storage.Gpr(5), 1), new Variable(Storage.Gpr(5), 2), new Variable(Storage.Gpr(5), 3), new Variable(Storage.Gpr(5), 4));
            Block[] blocks =
            [
                new(0) { End = 0x10, Statements = [new Branch(0, new Compare(Cond.Ne, new Use(argument, 64), Expr.C(0, 64)), 0x10, 0x20)] },
                new(0x10) { End = 0x14, Statements = [Allocate(0x10, left)] },
                new(0x14) { End = 0x20, Statements = [.. assigned ? [new Define(0x14, fresh, Expr.C(7, 64))] : Array.Empty<Stmt>(), new Jump(0x18, 0x30)] },
                new(0x20) { End = 0x30, Statements = [Allocate(0x20, right)] },
                new(0x30) { End = 0x40, Statements = [new Phi(0x30, merged, [left, right]), new Phi(0x30, joined, [assigned ? fresh : old, old]), .. late ? [new Define(0x34, last, Expr.C(9, 64))] : Array.Empty<Stmt>(), .. stored ? [new Store(0x34, new FrameAddress(-0x60), Expr.C(1, 64))] : Array.Empty<Stmt>(),
                    new Call(0x38, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(merged, 64), new Use(argument, 64)] }] },
                new(0x40) { End = 0x44, Statements = [new Return(0x40)] },
                new(0x44) { End = 0x48, IsLandingPad = true, Statements = [new Phi(0x44, caught, [old, old, late ? last : joined]), new Return(0x44) { Value = new Use(caught, 64) }] },
            ];
            foreach (var (from, to) in new[] { (0, 1), (0, 3), (1, 2), (2, 4), (3, 4), (4, 5) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            foreach (var block in new[] { blocks[1], blocks[3], blocks[4] }) MachineFunction.AttachHandler(block, blocks[6]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x48, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            check.Equal(0, SsaCheck.Verify(function, Dominators.Compute(function)).Count, "处理块读寄存器的样例本身合法");
            return MergedAllocationNormalizer.Run(function);
        }
        check.True(Seen(), "处理块读到的值两处相同，照常移动");
        check.True(!Seen(assigned: true), "反例：分配之后、合流之前给处理块要读的寄存器赋了值");
        check.True(!Seen(late: true), "反例：合流块里构造之前给处理块要读的寄存器赋了值");
        check.True(!Seen(stored: true), "反例：合流块里构造之前写过本帧的槽，处理块可能读它");

        // 几处抛出合用一个尾巴：里层两条路径先合，外层再与第三条合，构造在外层合流之后的另一个块里。
        int Remaining(DefinitionRef third, bool leaked = false, bool? selfTested = null)
        {
            var (a, b, c, inner, outer) = (new Variable(Storage.Gpr(4), 1), new Variable(Storage.Gpr(4), 2), new Variable(Storage.Gpr(4), 3), new Variable(Storage.Gpr(4), 4), new Variable(Storage.Gpr(4), 5));
            Expr Test(ulong value) => new Compare(Cond.Eq, new Use(argument, 64), Expr.C(value, 64));
            Block[] blocks =
            [
                new(0) { End = 0x10, Statements = [new Branch(0, Test(1), 0x40, 0x10)] },
                new(0x10) { End = 0x20, Statements = [new Branch(0x10, Test(2), 0x30, 0x20)] },
                new(0x20) { End = 0x28, Statements = [Allocate(0x20, a), new Jump(0x24, 0x28)] },
                new(0x30) { End = 0x40, Statements = [Allocate(0x30, b), new Jump(0x34, 0x50)] },
                new(0x40) { End = 0x50, Statements = [Allocate(0x40, c, third), .. leaked ? [new Store(0x44, new Use(argument, 64), new Use(c, 64))] : Array.Empty<Stmt>(), new Jump(0x48, 0x60)] },
                new(0x50) { End = 0x60, Statements = [new Phi(0x50, inner, [a, b]), new Jump(0x54, 0x60)] },
                new(0x60) { End = 0x70, Statements = [new Phi(0x60, outer, [c, inner]), new Jump(0x64, 0x70)] },
                // 分配与合流之间隔着一个直通的块。
                new(0x28) { End = 0x30, Statements = [new Nop(0x28, "InitMetadata"), .. selfTested is not { } self ? Array.Empty<Stmt>() : [new Call(0x2a, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NullCheck, null), Arguments = [new Use(self ? a : argument, 64)] }], new Jump(0x2c, 0x50)] },
                new(0x70) { End = 0x80, Statements = [new Call(0x70, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(4), Storage.Gpr(1)], Arguments = [new Use(outer, 64), new Use(argument, 64)] }, new Return(0x74)] },
            ];
            foreach (var (from, to) in new[] { (0, 4), (0, 1), (1, 3), (1, 2), (2, 7), (7, 5), (3, 5), (4, 6), (5, 6), (6, 8) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x80, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            while (MergedAllocationNormalizer.Run(function)) { }
            check.Equal(0, SsaCheck.Verify(function, Dominators.Compute(function)).Count, "下沉之后每个变量仍然先定义后使用");
            return function.Blocks.SelectMany(b => b.Statements).Count(s => s is Call { Op.Kind: OpKind.NewObject });
        }
        check.Equal(1, Remaining(type), "两层合流、构造在后面的块里：只剩一次分配");
        check.Equal(2, Remaining(new DefinitionRef(plain, [])), "反例：外层那条路径分配的是别的类型，只合里层");
        check.Equal(2, Remaining(type, leaked: true), "反例：对象在合流之前已经存到别处，外层不合");
        check.Equal(1, Remaining(type, selfTested: true), "刚分配的对象在合流之前判过空，照样合并");
        check.Equal(3, Remaining(type, selfTested: false), "反例：分配与合流之间判的是别的对象，可能先抛出");
    }
}

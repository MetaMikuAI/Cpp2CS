using System.Reflection;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;

namespace Cpp2CS.Tests;

/// <summary>两条路径各分配一个对象、合流后共用一次构造：分配移到构造处，条件是途中没有分配看得到的操作。</summary>
internal static class MergedAllocationChecks
{
    public static void Run(Assertions check)
    {
        const ulong entry = 0x5000;
        var f = new FoldedCallChecks.Fixture();
        var owner = f.AddType("Types.dll", "Node", TypeAttributes.Public);
        var constructor = f.AddMethod(owner, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000001, f.Param("kind", f.Int32));
        var facts = f.BuildFacts(new() { [entry] = [new(constructor, [], [])] });
        var type = new DefinitionRef(owner, []);
        var (left, right, merged) = (new Variable(Storage.Gpr(0), 1), new Variable(Storage.Gpr(0), 2), new Variable(Storage.Gpr(0), 3));
        var argument = new Variable(Storage.Gpr(1), 0);

        bool Moved(Stmt between, bool handled = false, Stmt? before = null)
        {
            Call Allocate(ulong address, Variable into) => new(address, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NewObject, type), Arguments = [new Symbol(SymbolKind.Class, type)], Results = [into.Storage], Defines = [into] };
            Block[] blocks =
            [
                new(0) { End = 0x10, Statements = [new Branch(0, new Compare(Cond.Ne, new Use(argument, 64), Expr.C(0, 64)), 0x10, 0x20)] },
                new(0x10) { End = 0x20, Statements = [Allocate(0x10, left), new Jump(0x14, 0x30)] },
                new(0x20) { End = 0x30, Statements = [Allocate(0x20, right)] },
                new(0x30) { End = 0x40, Statements = [new Phi(0x30, merged, [left, right]), between, new Call(0x38, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(merged, 64), new Use(argument, 64)] }, new Return(0x3c)] },
                new(0x40) { End = 0x44, IsLandingPad = true, Statements = [new Return(0x40)] },
            ];
            if (before is not null) blocks[0].Statements.Insert(0, before);
            foreach (var (from, to) in new[] { (0, 1), (0, 2), (1, 3), (2, 3) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            if (handled) foreach (var block in blocks[1..4]) MachineFunction.AttachHandler(block, blocks[4]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x44, CodeRegion.Managed, default), Blocks = [.. blocks] };
            return MergedAllocationNormalizer.Run(function, facts) && blocks[3].Statements.OfType<Call>().Select(c => c.Op?.Kind).Where(k => k is not OpKind.RunClassConstructor).SequenceEqual([OpKind.NewObject, null]);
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
    }
}

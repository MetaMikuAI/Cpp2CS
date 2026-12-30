using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>以指针传给调用的栈槽：指针不带大小，单元可能只是一块缓冲区的开头。</summary>
internal static class EscapedBufferChecks
{
    internal static void Run(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        var f = new FoldedCallChecks.Fixture();
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var caller = f.AddMethod(host, "Caller", shared, f.Void, 0x06000720);
        uint token = 0x06000721;
        var callees = new Dictionary<TypeRef, MethodDef>();
        // 帧上从 -0x40 起的 size 个字节清零后以 pointed* 传出去，others 是同一帧里的其他单元；返回给它定的类型。referenced 表示另外还以 ref 传过。
        TypeRef? Typed(TypeRef pointed, params Cell[] others) => Sized(8, pointed, false, others);
        TypeRef? Sized(int size, TypeRef pointed, bool referenced, params Cell[] others)
        {
            Call Passing(ulong at, TypeRef type)
            {
                if (!callees.TryGetValue(type, out var callee)) callees[type] = callee = f.AddMethod(host, $"Fill{token}", shared, f.Void, token++, f.Param("buffer", type));
                return new(at, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(callee, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new FrameAddress(-0x40), Expr.C(0, 64)] };
            }
            var cell = new Cell(0, LocalSpace.Frame, -0x40, size, "调用实参");
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default),
                Blocks = [new Block(0) { End = 0x100, Statements = [new Store(0x10, new FrameAddress(-0x40), Expr.C(0, size * 8)), .. referenced ? new[] { Passing(0x12, new ByRefRef(pointed)) } : [], Passing(0x14, new PointerRef(pointed)), new Return(0xf0)] }] };
            function.Renumber();
            var facts = f.BuildFacts([]);
            var method = new MethodRef(caller, [], []);
            var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
            return new TypeOracle(f.Types, facts, method, environment.Shape, ValueModel.Build(function, environment), new([cell, .. others])).CellType(cell);
        }
        var next = new Cell(1, LocalSpace.Frame, -0x38, 8, null);
        check.True(Typed(f.Byte, next) is null, "指针的元素比单元小，后面紧挨着还有写入：可能是同一块缓冲区，不定成标量");
        check.True(Typed(f.Byte) is not null && Typed(f.Byte, new Cell(1, LocalSpace.Frame, -0x48, 8, null), new Cell(2, LocalSpace.Frame, -0x30, 8, null)) is not null, "后面没有紧挨着的单元时照旧");
        check.True(Typed(f.Int64, next) is null, "指针的元素恰好占满单元也一样：long* 可以指着两个 long，后一个归了别的单元就丢了写入");
        check.True(Sized(4, f.Int32, false) is not null && Sized(4, f.Int32, false, next) is null, "后面隔着对齐留出的空隙还有单元：指针指的可以是整个结构体，不定成标量");
        check.True(Sized(4, f.Int64, false) is null, "指针的元素比单元大：单元只是它的开头一段");
        check.True(Sized(8, f.Int64, true) is not null && Sized(8, f.Int64, true, next) is null, "以 ref 传过、又以指针传过：同样要看后面紧挨着的单元");
        check.True(Typed(f.Byte, next with { Saves = true }) is not null, "紧挨着的是寄存器保存区时不会是同一块缓冲区，照旧");

        Views(check, f, host, caller);
        Clears(check, f, caller);
        Unread(check, f, host, caller);
        Shared(check, f, host, caller);

        // 保存区：只写过一次，写的是不传实参的寄存器的入口值。
        // 每次写入之后都把同一帧里的一个地址传给别人，写入才不会当作没人读或被覆盖而删去。
        bool[] Saved(params Expr[] values)
        {
            static Call Leak(ulong at) => new(at, CallKind.Direct, Expr.C(0x5000, 64)) { Sources = [Storage.Gpr(0)], Arguments = [new FrameAddress(-0x40)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default),
                Blocks = [new Block(0) { End = 0x100, Statements = [.. values.SelectMany((v, i) => new Stmt[] { new Store(0x10 + (ulong)i * 8, new FrameAddress(-0x20), v), Leak(0x14 + (ulong)i * 8) }), new Return(0xf0)] }] };
            function.Renumber();
            var facts = f.BuildFacts([]);
            var method = new MethodRef(caller, [], []);
            var layout = MemoryPromotion.Run(function, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false).Of, facts.Abi, new Cpp2CS.Machine.Ssa.ConservativeCallModel(facts.Abi.Convention), facts.Abi.Convention.StackPointer);
            return layout.TryGet(out var cells, out _) ? [.. cells.Cells.Where(c => c.Start == -0x20).Select(c => c.Saves)] : [];
        }
        Expr Entry(Storage storage) => new Use(new Variable(storage, 0), 64);
        var preserved = f.BuildFacts([]).Abi.Convention.PreservedIntegers[0];
        check.True(Saved(Entry(preserved)) is [true], "被调方保存寄存器的入口值写进的那一格是保存区");
        check.True(Saved(Entry(Storage.Gpr(30))) is [true], "返回地址也存在保存区里");
        check.True(Saved(Entry(Storage.Gpr(0))) is [false] && Saved(Entry(preserved), Expr.C(0, 64)) is [false], "反例：写的是形参，或者还写过别的值，不是保存区");
    }

    /// <summary>几个方法共用一个入口时，选哪一个要靠局部的类型，选出来的签名不能反过来推翻确切的调用给出的类型。</summary>
    private static void Shared(Assertions check, FoldedCallChecks.Fixture f, TypeDef host, MethodDef caller)
    {
        var token = 0x06000780u;
        DefinitionRef Structure(string name)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
            type.Size = 8;
            type.Fields = [new() { Index = 0, Owner = type, Name = "value", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = 0 }];
            return new(type, []);
        }
        MethodRef Taking(TypeRef type) => new(f.AddMethod(host, $"Take{token}", MethodAttributes.Public | MethodAttributes.Static, f.Void, token++, f.Param("item", new ByRefRef(type))), [], []);
        var (first, second) = (Structure("First"), Structure("Second"));
        var (exact, folded, other) = (Taking(first), Taking(second), Taking(first));
        var facts = f.BuildFacts(new() { [0x5000] = [exact], [0x5100] = [folded, other], [0x5200] = [folded] });
        var cell = new Cell(0, LocalSpace.Frame, -0x40, 8, "调用实参");
        TypeRef? Typed(params (ulong Entry, MethodRef Callee)[] calls) => Oracle(f, facts, caller, new([cell]), out _, [new Store(0x10, new FrameAddress(-0x40), Expr.C(0, 64)),
            .. calls.Select((c, i) => new Call(0x14 + (ulong)i * 4, CallKind.Direct, Expr.C(c.Entry, 64)) { Resolved = c.Callee, Sources = [Storage.Gpr(0)], Arguments = [new FrameAddress(-0x40)] })]).CellType(cell);
        check.True(Typed((0x5000, exact), (0x5100, folded)) == first && Typed((0x5100, folded), (0x5000, exact)) == first, "确切的调用说得清局部的类型：共用入口选出的签名不作数，与先后无关");
        check.True(Typed((0x5100, folded)) == second, "反例：只有共用入口的调用时，照它选出的签名");
        check.True(Typed((0x5000, exact), (0x5200, folded)) is null, "反例：两个确切的调用说法不一，不定类型");
    }

    /// <summary>局部的地址装在 Span 里传出去：只有一个元素时，那个局部就是一个 T。</summary>
    private static void Views(Assertions check, FoldedCallChecks.Fixture f, TypeDef host, MethodDef caller)
    {
        FieldDef Field(TypeDef owner, int index, string name, TypeRef type, int offset) => new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = FieldAttributes.Public, Offset = offset };
        TypeDef Generic(string space, string name, int size, Func<TypeDef, TypeRef, FieldDef[]> fields)
        {
            var type = f.AddType("mscorlib.dll", name, TypeAttributes.Public, valueType: true, ns: space);
            type.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
            type.Size = size;
            type.BaseType = null;
            type.Fields = fields(type, new GenericParameterRef("T", false, 0) { Parameter = type.GenericParameters[0] });
            return type;
        }
        var reference = Generic("System", "ByReference`1", 8, (t, _) => [Field(t, 0, "_value", new DefinitionRef(f.Model.Types.First(x => x.Name == "IntPtr"), []), 0)]);
        TypeDef View(string space, string name) => Generic(space, name, 16, (t, item) => [Field(t, 0, "_pointer", new DefinitionRef(reference, [item]), 0), Field(t, 1, "_length", f.Int32, 8)]);
        var token = 0x06000740u;
        TypeRef? Typed(TypeDef view, Expr count, params Cell[] others)
        {
            var callee = f.AddMethod(host, $"Take{token}", MethodAttributes.Public | MethodAttributes.Static, f.Void, token++, f.Param("items", new DefinitionRef(view, [f.Int32])));
            var cell = new Cell(0, LocalSpace.Frame, -0x40, 4, "调用实参");
            var call = new Call(0x14, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(callee, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)], Arguments = [new FrameAddress(-0x40), count, Expr.C(0, 64)] };
            return Oracle(f, f.BuildFacts([]), caller, new([cell, .. others]), out _, new Store(0x10, new FrameAddress(-0x40), Expr.C(0, 32)), call).CellType(cell);
        }
        var (span, readable, foreign) = (View("System", "Span`1"), View("System", "ReadOnlySpan`1"), View("Tests", "Span`1"));
        var next = new Cell(1, LocalSpace.Frame, -0x3c, 4, null);
        check.True(Typed(span, Expr.C(1, 64)) == f.Int32 && Typed(readable, Expr.C(1, 64), next) == f.Int32, "只有一个元素的 Span：所指的局部就是那个元素，紧挨着别的局部也一样");
        check.True(Typed(span, Expr.C(2, 64)) is null && Typed(span, Expr.C(2, 64), next) is null, "反例：两个元素，这个单元只是缓冲区的开头");
        check.True(Typed(span, new Use(new Variable(Storage.Gpr(5), 0), 64)) is null, "反例：元素个数说不清");
        check.True(Typed(foreign, Expr.C(1, 64)) is null, "反例：别的类型里那个整数不一定是元素个数");
    }

    private static TypeOracle Oracle(FoldedCallChecks.Fixture f, ProgramFacts facts, MethodDef caller, MemoryLayout layout, out ValueModel values, params Stmt[] statements)
    {
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [new Block(0) { End = 0x100, Statements = [.. statements, new Return(0xf0)] }] };
        function.Renumber();
        var method = new MethodRef(caller, [], []);
        var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false)) { Layout = layout };
        values = ValueModel.Build(function, environment);
        return new TypeOracle(f.Types, facts, method, environment.Shape, values, layout);
    }

    /// <summary>相邻几个局部的初值合成一次较宽的清零，之后各自的地址交了出去。</summary>
    private static void Clears(Assertions check, FoldedCallChecks.Fixture f, MethodDef caller)
    {
        // 帧上 -0x40 起清零 64 位，把 lent 里的地址传给来历不明的调用，再按 reads 读；返回单元划分，写入分成几次记在 stores。
        var stores = 0;
        (long Start, int Size)[] Cells(long[] lent, params (long At, int Width)[] reads)
        {
            var integers = f.BuildFacts([]).Abi.Convention.IntegerArguments;
            var call = new Call(0x14, CallKind.Direct, Expr.C(0x5000, 64)) { Sources = [.. integers.Take(lent.Length)], Arguments = [.. lent.Select(a => new FrameAddress(a))] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default),
                Blocks = [new Block(0) { End = 0x100, Statements = [new Store(0x10, new FrameAddress(-0x40), Expr.C(0, 64)), call,
                    .. reads.Select((r, i) => new Store(0x20 + (ulong)i * 4, new Use(new Variable(Storage.Gpr(9), 0), 64), new Load(new FrameAddress(r.At), r.Width))), new Return(0xf0)] }] };
            function.Renumber();
            var facts = f.BuildFacts([]);
            var method = new MethodRef(caller, [], []);
            var layout = MemoryPromotion.Run(function, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false).Of, facts.Abi, new Cpp2CS.Machine.Ssa.ConservativeCallModel(facts.Abi.Convention), facts.Abi.Convention.StackPointer);
            stores = function.Blocks[0].Statements.OfType<Store>().Count(s => s.Target is not Use);
            return layout.TryGet(out var cells, out _) ? [.. cells.Cells.OrderBy(c => c.Start).Select(c => (c.Start, c.Size))] : [];
        }
        check.True(Cells([-0x40, -0x3c], (-0x40, 32), (-0x3c, 32)) is [(-0x40, 4), (-0x3c, 4)], "一次清零跨过两个各自交出地址的局部：拆成两个单元");
        check.True(Cells([-0x3c], (-0x3c, 32)) is [(-0x40, 4), (-0x3c, 4)], "只有后一个的地址交了出去：同样从它的起点拆开");
        check.True(Cells([-0x40, -0x3c], (-0x40, 64)) is [(-0x40, 8)] && stores == 1, "反例：有一次读取跨过两者，它们是同一个局部");
        check.True(Cells([-0x40], (-0x40, 32)) is [(-0x40, 8)], "反例：没有别的局部从中间开始，不拆");
    }

    /// <summary>被调方不读取的 ref 实参：寄存器里的残值不是地址时，给什么都一样。</summary>
    private static void Unread(Assertions check, FoldedCallChecks.Fixture f, TypeDef host, MethodDef caller)
    {
        const ulong entry = 0x5e00;
        var callee = f.AddMethod(host, "Lookup", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000760, f.Param("place", new ByRefRef(f.Int32)));
        ArgumentSupply Supplied(Expr content, bool unread = true, CallKind kind = CallKind.Direct)
        {
            var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]> { [entry] = [new(callee, [], [])] });
            var register = facts.Abi.Convention.IntegerArguments[0];
            var call = new Call(0x14, kind, Expr.C(entry, 64)) { Resolved = kind == CallKind.Direct ? null : new(callee, [], []), Sources = [register], Arguments = [content] };
            var oracle = Oracle(f, facts, caller, new([new Cell(0, LocalSpace.Frame, -0x40, 4, "调用实参")]), out var values, call);
            var shape = new CallShapes(facts, facts.Abi, (_, r) => unread && r == register).Of(call);
            return oracle.Supply(shape, shape.Signature!.Arguments[0], new ByRefRef(f.Int32), values.Operands(call)[1]);
        }
        var stale = new Unknown("被调用破坏", 64, UnknownKind.Clobbered);
        check.True(Supplied(stale) == ArgumentSupply.Default && Supplied(new Symbol(SymbolKind.Class, new DefinitionRef(host, []))) == ArgumentSupply.Default, "被调方不读取的 ref 实参：寄存器里不是地址时给一个新局部");
        check.True(Supplied(stale, unread: false) == ArgumentSupply.Default, "被前一次调用破坏之后没有再写过：编译器省掉了这个实参，说明被调方不读");
        check.True(Supplied(new Unknown("入口", 64, UnknownKind.Entry), unread: false) == ArgumentSupply.Content && Supplied(stale, unread: false, CallKind.Indirect) == ArgumentSupply.Content,
            "反例：入口留下的残值、间接调用（编译器不知道叫的是谁）都说明不了被调方读不读，来历不明就是洞");
        check.True(Supplied(new FrameAddress(-0x40)) == ArgumentSupply.Content, "反例：寄存器里是局部的地址，照样传它");
    }
}

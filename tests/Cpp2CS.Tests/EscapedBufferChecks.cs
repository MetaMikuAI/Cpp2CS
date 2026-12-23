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
}

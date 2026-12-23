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
        // 帧上 [-0x40, -0x38) 清零后以 pointed* 传出去，others 是同一帧里的其他单元；返回给它定的类型。
        TypeRef? Typed(TypeRef pointed, params Cell[] others)
        {
            if (!callees.TryGetValue(pointed, out var callee)) callees[pointed] = callee = f.AddMethod(host, $"Fill{token}", shared, f.Void, token++, f.Param("buffer", new PointerRef(pointed)));
            var cell = new Cell(0, LocalSpace.Frame, -0x40, 8, "调用实参");
            var call = new Call(0x14, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(callee, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new FrameAddress(-0x40), Expr.C(0, 64)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default),
                Blocks = [new Block(0) { End = 0x100, Statements = [new Store(0x10, new FrameAddress(-0x40), Expr.C(0, 64)), call, new Return(0xf0)] }] };
            function.Renumber();
            var facts = f.BuildFacts([]);
            var method = new MethodRef(caller, [], []);
            var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
            return new TypeOracle(f.Types, facts, method, environment.Shape, ValueModel.Build(function, environment), new([cell, .. others])).CellType(cell);
        }
        var next = new Cell(1, LocalSpace.Frame, -0x38, 8, null);
        check.True(Typed(f.Byte, next) is null, "指针的元素比单元小，后面紧挨着还有写入：可能是同一块缓冲区，不定成标量");
        check.True(Typed(f.Byte) is not null && Typed(f.Byte, new Cell(1, LocalSpace.Frame, -0x48, 8, null), new Cell(2, LocalSpace.Frame, -0x30, 8, null)) is not null, "后面没有紧挨着的单元时照旧");
        check.True(Typed(f.Int64, next) is not null, "指针的元素恰好占满单元时，旁边是别的局部，照旧");
    }
}

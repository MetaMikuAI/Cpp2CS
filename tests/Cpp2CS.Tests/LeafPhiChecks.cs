using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>结构体局部拆在几个寄存器里各自合流：每条边都是同一个结构体的对应位段时还原成一个结构体。</summary>
internal static class LeafPhiChecks
{
    private enum Edge { First, Mixed, Zero }

    internal static void Run(Assertions check)
    {
        check.Equal("Awaiter:0 Awaiter:32", Joined(), "一边是调用结果的高低两段，一边从字段逐个读出");
        check.Equal("Awaiter:0 Awaiter:32", Joined(wide: true), "调用结果是更宽的结构体，两段都在它的第一个字段里");
        check.Equal("Awaiter:0 Awaiter:32", Joined(other: Edge.Zero), "一边全是零：default");
        check.Equal("", Joined(other: Edge.Mixed), "反例：两段读自两个不同的字段");
        check.Equal("", Joined(masked: false), "反例：窄字段所在寄存器的高位不是零");
        check.Equal("", Joined(swapped: true), "反例：两边的字段对调了位置");
        check.Equal("", Joined(open: true), "字段都能访问时按字段写，不改");
        check.Equal("", Joined(gap: true), "反例：两段之间的距离与结构体里的不同");
    }

    /// <summary>
    /// Awaiter { Task { int source; short token } }。0x20：r0 = Get()，取 [0:32] 与 [32:16]；0x40：读 this.first 的两段。0x60 处两个寄存器各自合流。
    /// 返回两个合流各是哪个结构体合流的第几位；没有还原时为空。
    /// </summary>
    private static string Joined(bool wide = false, Edge other = Edge.First, bool masked = true, bool swapped = false, bool open = false, bool gap = false)
    {
        var f = new FoldedCallChecks.Fixture();
        ((DefinitionRef)f.Object).Definition.Size = 8;
        var small = new DefinitionRef(f.AddType("mscorlib.dll", "Int16", TypeAttributes.Public, valueType: true, ns: "System"), []);
        TypeDef Struct(string name, int size, params (TypeRef Type, int Offset)[] members)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
            type.Size = size;
            type.Fields = Members(type, open ? FieldAttributes.Public : FieldAttributes.Private, members);
            return type;
        }
        var awaiter = new DefinitionRef(Struct("Awaiter", 8, (new DefinitionRef(Struct("Task", 8, (f.Int32, 0), (small, 4)), []), 0)), []);
        TypeRef returned = wide ? new DefinitionRef(Struct("Wide", 16, (awaiter, 0), (f.Int64, 8)), []) : awaiter;
        var node = f.AddType("Tests.dll", "Node", TypeAttributes.Public);
        node.Size = 32;
        node.Fields = Members(node, FieldAttributes.Public, (awaiter, 0), (awaiter, 8));
        var get = f.AddMethod(f.AddType("Tests.dll", "Source", TypeAttributes.Public), "Get", MethodAttributes.Public | MethodAttributes.Static, returned, 0x06000960);
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000961,
            f.Param("node", new DefinitionRef(node, [])), f.Param("x", f.Int64));

        static Variable In(int register) => new(Storage.Gpr(register), 2);
        static Expr Extended(Expr value) => new Ir.Convert(ConvKind.ZeroExtend, value, 64);
        Expr Read(int offset, int width) => Extended(new Load(new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C((ulong)(TypeLayout.ObjectHeaderSize + offset), 64), 64), width));
        var (low, high, result, a, b, c, d) = (In(19), In(20), new Variable(Storage.Gpr(0), 1), In(21), In(22), In(23), In(24));
        var upper = new Binary(BinOp.LShr, new Use(result, 64), Expr.C(gap ? 40UL : 32UL, 64), 64);
        var call = new Call(0x20, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(get, [], []), Results = [Storage.Gpr(0), Storage.Gpr(1)], Defines = [result, new Variable(Storage.Gpr(1), 1)] };
        var reads = other switch
        {
            Edge.Zero => (Expr.C(0, 64), Expr.C(0, 64)),
            _ when swapped => (Read(4, 16), Read(0, 32)),
            _ => (Read(0, 32), Read(other == Edge.Mixed ? 12 : 4, 16)),
        };
        Block[] blocks =
        [
            new(0) { End = 0x20, Statements = [new Branch(0x10, new Compare(Cond.Eq, new Use(new Variable(Storage.Gpr(1), 0), 64), Expr.C(0, 64)), 0x20, 0x40)] },
            new(0x20) { End = 0x40, Statements = [call, new Define(0x24, a, Extended(new Use(result, 32))), new Define(0x28, b, masked ? new Binary(BinOp.And, upper, Expr.C(0xffff, 64), 64) : upper), new Jump(0x2c, 0x60)] },
            new(0x40) { End = 0x60, Statements = [new Define(0x44, c, reads.Item1), new Define(0x48, d, reads.Item2), new Jump(0x4c, 0x60)] },
            new(0x60) { End = 0x80, Statements = [new Phi(0x60, low, [a, c]), new Phi(0x60, high, [b, d]), new Return(0x70)] },
        ];
        foreach (var (from, to) in new[] { (0, 1), (0, 2), (1, 3), (2, 3) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Renumber();
        var facts = f.BuildFacts([]);
        var method = new MethodRef(caller, [], []);
        var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
        var values = ValueModel.Build(function, environment);
        var oracle = new TypeOracle(f.Types, facts, method, environment.Shape, values);
        var phis = new[] { low, high }.Select(v => values.Of(v)).ToArray();
        if (!oracle.JoinLeafPhis(phis.OfType<PhiSym>())) return "";
        return string.Join(" ", phis.Select(p => SymTable.Resolve(p) switch { ConcatSym { Parts: [var part, ..] } => SymTable.Resolve(part), var whole => whole })
            .Select(p => p is PhiSym { Projection: var (whole, bit) } ? $"{((oracle.TypeOf(whole) as DefinitionRef)?.Definition.Name ?? "?")}:{bit}" : "?"));
    }

    private static FieldDef[] Members(TypeDef owner, FieldAttributes access, params (TypeRef Type, int Offset)[] members) =>
        [.. members.Select((m, i) => new FieldDef { Index = i, Owner = owner, Name = $"F{i}", Type = m.Type, Attributes = access, Offset = m.Offset })];
}

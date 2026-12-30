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
        check.Equal("Awaiter:0 Awaiter:32", Joined(inner: true), "两边读的位置一个声明成 Task，一个声明成只包着它的 Awaiter");
        check.Equal("", Joined(other: Edge.Mixed), "反例：两段读自两个不同的字段");
        check.Equal("", Joined(inner: true, other: Edge.Mixed), "反例：一段读自 Awaiter 里的 Task，一段读自另一个 Task");
        check.Equal("Awaiter:0 Awaiter:32", Joined(inner: true, unread: true), "结构体里有一个字段从没用到，哪边都没有读它");
        check.Equal("", Joined(inner: true, unread: true, other: Edge.Mixed), "反例：有没读的字段时，读过的两段仍要来自同一个结构体");
        check.Equal("", Joined(masked: false), "反例：窄字段所在寄存器的高位不是零");
        check.Equal("", Joined(swapped: true), "反例：两边的字段对调了位置");
        check.Equal("", Joined(open: true), "字段都能访问时按字段写，不改");
        check.Equal("", Joined(gap: true), "反例：两段之间的距离与结构体里的不同");
        check.Equal("Task:0 Task:64", Nested(false), "一段是内层的整个结构体，放在一个宽寄存器里");
        check.Equal("", Nested(true), "反例：内层结构体读自另一个 Task");
        check.Equal("Triple:0:64 Triple:64:64", Packed(false), "一个寄存器装着两个字段：包着它们的合流也换成结构体合流的片，整体并得回来");
        check.Equal("Triple:0:32 不变", Packed(true), "反例：寄存器的另一半来自别处，只换字段");
        check.Equal("Triple:0:64 Triple:64:64", Packed(false, stored: true), "两个寄存器各自从对象字段里读出：合成一次读取之后同样并得回来");
    }

    /// <summary>
    /// Awaiter { Task { int source; short token } }。0x20：r0 = Get()，取 [0:32] 与 [32:16]，inner 时改为读 this.second（声明成 Task）的两段；0x40：读 this.first 的两段。0x60 处两个寄存器各自合流。
    /// 返回两个合流各是哪个结构体合流的第几位；没有还原时为空。
    /// </summary>
    private static string Joined(bool wide = false, Edge other = Edge.First, bool masked = true, bool swapped = false, bool open = false, bool gap = false, bool inner = false, bool unread = false)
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
        var second = unread ? 16 : 8;
        var task = new DefinitionRef(Struct("Task", unread ? 12 : 8, [(f.Int32, 0), (small, 4), .. unread ? [(f.Int32, 8)] : Array.Empty<(TypeRef, int)>()]), []);
        var awaiter = new DefinitionRef(Struct("Awaiter", unread ? 12 : 8, (task, 0)), []);
        TypeRef returned = wide ? new DefinitionRef(Struct("Wide", 16, (awaiter, 0), (f.Int64, 8)), []) : awaiter;
        var node = f.AddType("Tests.dll", "Node", TypeAttributes.Public);
        node.Size = 32;
        node.Fields = Members(node, FieldAttributes.Public, (awaiter, 0), (inner ? task : awaiter, second));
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
            _ => (Read(0, 32), Read(other == Edge.Mixed ? second + 4 : 4, 16)),
        };
        Block[] blocks =
        [
            new(0) { End = 0x20, Statements = [new Branch(0x10, new Compare(Cond.Eq, new Use(new Variable(Storage.Gpr(1), 0), 64), Expr.C(0, 64)), 0x20, 0x40)] },
            new(0x20) { End = 0x40, Statements = inner ? [new Define(0x24, a, Read(second, 32)), new Define(0x28, b, Read(second + 4, 16)), new Jump(0x2c, 0x60)]
                : [call, new Define(0x24, a, Extended(new Use(result, 32))), new Define(0x28, b, masked ? new Binary(BinOp.And, upper, Expr.C(0xffff, 64), 64) : upper), new Jump(0x2c, 0x60)] },
            new(0x40) { End = 0x60, Statements = [new Define(0x44, c, reads.Item1), new Define(0x48, d, reads.Item2), new Jump(0x4c, 0x60)] },
            new(0x60) { End = 0x80, Statements = [new Phi(0x60, low, [a, c]), new Phi(0x60, high, [b, d]), new Return(0x70)] },
        ];
        var (values, oracle) = Analyze(f, caller, blocks);
        var phis = new[] { low, high }.Select(v => values.Of(v)).ToArray();
        if (!oracle.JoinLeafPhis(phis.OfType<PhiSym>())) return "";
        return string.Join(" ", phis.Select(p => SymTable.Resolve(p) switch { ConcatSym { Parts: [var part, ..] } => SymTable.Resolve(part), var whole => whole })
            .Select(p => p is PhiSym { Projection: var (whole, bit) } ? $"{((oracle.TypeOf(whole) as DefinitionRef)?.Definition.Name ?? "?")}:{bit}" : "?"));
    }

    /// <summary>Task { long source; Result { int x; int y } result }：两条入边各从对象的一个 Task 字段读出 source 与整个 result。crossed：第二条边的 result 读自另一个字段。</summary>
    private static string Nested(bool crossed)
    {
        var f = new FoldedCallChecks.Fixture();
        ((DefinitionRef)f.Object).Definition.Size = 8;
        DefinitionRef Struct(string name, int size, params (TypeRef Type, int Offset)[] members)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
            type.Size = size;
            type.Fields = Members(type, FieldAttributes.Private, members);
            return new(type, []);
        }
        var task = Struct("Task", 16, (f.Int64, 0), (Struct("Result", 8, (f.Int32, 0), (f.Int32, 4)), 8));
        var node = f.AddType("Tests.dll", "Node", TypeAttributes.Public);
        node.Size = 48;
        node.Fields = Members(node, FieldAttributes.Public, (task, 0), (task, 16));
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000961, f.Param("node", new DefinitionRef(node, [])), f.Param("x", f.Int64));
        static Variable In(int register) => new(Storage.Gpr(register), 2);
        static Expr Read(int offset) => new Load(new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C((ulong)(TypeLayout.ObjectHeaderSize + offset), 64), 64), 64);
        var (source, result, a, b, c, d) = (In(19), In(20), In(21), In(22), In(23), In(24));
        Block[] blocks =
        [
            new(0) { End = 0x20, Statements = [new Branch(0x10, new Compare(Cond.Eq, new Use(new Variable(Storage.Gpr(1), 0), 64), Expr.C(0, 64)), 0x20, 0x40)] },
            new(0x20) { End = 0x40, Statements = [new Define(0x24, a, Read(0)), new Define(0x28, b, Read(8)), new Jump(0x2c, 0x60)] },
            new(0x40) { End = 0x60, Statements = [new Define(0x44, c, Read(16)), new Define(0x48, d, Read(crossed ? 8 : 24)), new Jump(0x4c, 0x60)] },
            new(0x60) { End = 0x80, Statements = [new Phi(0x60, source, [a, c]), new Phi(0x60, result, [b, d]), new Return(0x70)] },
        ];
        var (values, oracle) = Analyze(f, caller, blocks);
        var phis = new[] { source, result }.Select(v => values.Of(v)).ToArray();
        return !oracle.JoinLeafPhis(phis.OfType<PhiSym>()) ? "" : string.Join(" ", phis.Select(SymTable.Resolve)
            .Select(p => p is PhiSym { Projection: var (whole, bit) } ? $"{((oracle.TypeOf(whole) as DefinitionRef)?.Definition.Name ?? "?")}:{bit}" : "?"));
    }

    /// <summary>
    /// Triple { int a; short b; long c }：第一个寄存器装着 a 与 b。0x20：Get() 的两个寄存器；0x40：全零。用到的是第一个合流的两片与第二个合流。
    /// stored：0x20 处改为从对象的 Triple 字段分两次读出。foreign：0x20 处第一个寄存器的填充字节来自别处。返回两个寄存器的合流（foreign 时是 a 那一片与寄存器的合流）换成了什么。
    /// </summary>
    private static string Packed(bool foreign, bool stored = false)
    {
        var f = new FoldedCallChecks.Fixture();
        ((DefinitionRef)f.Object).Definition.Size = 8;
        var small = new DefinitionRef(f.AddType("mscorlib.dll", "Int16", TypeAttributes.Public, valueType: true, ns: "System"), []);
        var triple = f.AddType("Tests.dll", "Triple", TypeAttributes.Public, valueType: true);
        triple.Size = 16;
        triple.Fields = Members(triple, FieldAttributes.Private, (f.Int32, 0), (small, 4), (f.Int64, 8));
        var get = f.AddMethod(f.AddType("Tests.dll", "Source", TypeAttributes.Public), "Get", MethodAttributes.Public | MethodAttributes.Static, new DefinitionRef(triple, []), 0x06000960);
        var box = f.AddType("Tests.dll", "Box", TypeAttributes.Public);
        box.Size = 16;
        box.Fields = Members(box, FieldAttributes.Public, (new DefinitionRef(triple, []), 0));
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000961, f.Param("n", stored ? new DefinitionRef(box, []) : f.Int64), f.Param("x", f.Int64));
        static Variable In(int register) => new(Storage.Gpr(register), 2);
        static Expr Of(Variable variable) => new Use(variable, 64);
        static Expr Field(int offset) => new Load(new Binary(BinOp.Add, Of(new Variable(Storage.Gpr(0), 0)), Expr.C((ulong)offset, 64), 64), 64);
        var (first, second, a, b, c, d) = (In(19), In(20), In(21), In(22), In(23), In(24));
        var (low, high) = (new Variable(Storage.Gpr(0), 1), new Variable(Storage.Gpr(1), 1));
        var call = new Call(0x20, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(get, [], []), Results = [Storage.Gpr(0), Storage.Gpr(1)], Defines = [low, high] };
        Expr held = foreign ? new Binary(BinOp.Or, new Binary(BinOp.And, Of(low), Expr.C(0xffffffffffff, 64), 64), new Binary(BinOp.And, Of(new Variable(Storage.Gpr(0), 0)), Expr.C(0xffff000000000000, 64), 64), 64) : Of(low);
        Block[] blocks =
        [
            new(0) { End = 0x20, Statements = [new Branch(0x10, new Compare(Cond.Eq, Of(new Variable(Storage.Gpr(1), 0)), Expr.C(0, 64)), 0x20, 0x40)] },
            new(0x20) { End = 0x40, Statements = stored ? [new Define(0x24, a, Field(16)), new Define(0x28, b, Field(24)), new Jump(0x2c, 0x60)] : [call, new Define(0x24, a, held), new Define(0x28, b, Of(high)), new Jump(0x2c, 0x60)] },
            new(0x40) { End = 0x60, Statements = [new Define(0x44, c, Expr.C(0, 64)), new Define(0x48, d, Expr.C(0, 64)), new Jump(0x4c, 0x60)] },
            new(0x60) { End = 0x80, Statements = [new Phi(0x60, first, [a, c]), new Phi(0x60, second, [b, d]), new Return(0x70)] },
        ];
        var (values, oracle) = Analyze(f, caller, blocks);
        var (whole, rest) = (values.Of(first), values.Of(second));
        var (left, right) = (values.Syms.Slice(whole, 0, 32), values.Syms.Slice(whole, 32, 16));
        if (!oracle.JoinLeafPhis(new[] { left, right, rest }.OfType<PhiSym>())) return "";
        string Became(Sym sym) => SymTable.Resolve(sym) is PhiSym { Projection: var (joined, bit) } part && oracle.TypeOf(joined) is DefinitionRef { Definition.Name: "Triple" } ? $"Triple:{bit}:{part.Width}" : "不变";
        return foreign ? $"{Became(left)} {Became(whole)}" : $"{Became(whole)} {Became(rest)}";
    }

    /// <summary>四个块：0 分到 1 与 2，再汇合到 3。</summary>
    private static (ValueModel Values, TypeOracle Oracle) Analyze(FoldedCallChecks.Fixture f, MethodDef caller, Block[] blocks)
    {
        foreach (var (from, to) in new[] { (0, 1), (0, 2), (1, 3), (2, 3) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Renumber();
        var facts = f.BuildFacts([]);
        var method = new MethodRef(caller, [], []);
        var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
        var values = ValueModel.Build(function, environment);
        return (values, new TypeOracle(f.Types, facts, method, environment.Shape, values));
    }

    private static FieldDef[] Members(TypeDef owner, FieldAttributes access, params (TypeRef Type, int Offset)[] members) =>
        [.. members.Select((m, i) => new FieldDef { Index = i, Owner = owner, Name = $"F{i}", Type = m.Type, Attributes = access, Offset = m.Offset })];
}

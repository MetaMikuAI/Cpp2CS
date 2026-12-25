using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>按段读写的结构体合成整体访问。</summary>
internal static class WholeAccessChecks
{
    public static void Run(Assertions check)
    {
        InterleavedStores(check);
        NestedUpdate(check);
    }

    /// <summary>
    /// Outer { Inner x { float value; int unit }; float z }：x.value 与 z 是新算的，x.unit 原样来自另一处的 Inner，是私有字段。
    /// 组成 Outer 时内层要整个交给下一层（复制那一处再改 value），只列出改动的字段会把 unit 当成零。
    /// </summary>
    private static void NestedUpdate(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var single = f.Types.Single;
        FieldDef Field(TypeDef owner, int index, string name, TypeRef type, int offset, FieldAttributes access) =>
            new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = access, Offset = offset };
        var inner = f.AddType("Tests.dll", "Inner", TypeAttributes.Public, valueType: true);
        inner.Size = 8;
        inner.Fields = [Field(inner, 0, "value", single, 0, FieldAttributes.Private), Field(inner, 1, "unit", f.Int32, 4, FieldAttributes.Private)];
        var outer = f.AddType("Tests.dll", "Outer", TypeAttributes.Public, valueType: true);
        outer.Size = 12;
        outer.Fields = [Field(outer, 0, "x", new DefinitionRef(inner, []), 0, FieldAttributes.Public), Field(outer, 1, "z", single, 8, FieldAttributes.Public)];
        var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public);
        holder.Size = 8;
        holder.Fields = [Field(holder, 0, "Source", new DefinitionRef(inner, []), 0, FieldAttributes.Public)];
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Update", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000001,
            f.Param("from", new DefinitionRef(holder, [])));
        var read = new Variable(Storage.Vec(0), 1);
        var (values, oracle, _, _) = LocationChecks.Analyze(f, caller, [new Block(0) { End = 0x100, Statements = [
            new Define(1, read, new Load(new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(TypeLayout.ObjectHeaderSize, 64), 64), 64)), new Return(4)] }]);
        var source = values.Of(read);
        var computed = values.Syms.Unary(UnOp.FSqrt, values.Syms.Slice(source, 0, 32), 32);
        string Plan(Sym bits, TypeDef type) => oracle.Aggregate(bits, new DefinitionRef(type, [])) is { } plan
            ? (plan.Whole is not null ? "整体" : plan.Snapshot is not null ? "快照 " : "") + string.Join(" ", plan.Fields.Select(p => $"{string.Join(".", p.Projection.Path.Select(q => q.Field.Name))}:{p.Projection.Width}")) : "无";
        var updated = values.Syms.Concat([computed, values.Syms.Slice(source, 32, 32)]);
        check.Equal("快照 value:32", Plan(updated, inner), "一部分字段原样来自同一处：复制那一处再改其余字段");
        check.Equal("x:64 z:32", Plan(values.Syms.Concat([updated, computed]), outer), "内层是快照改写时整个交给下一层，原样的 unit 不能漏掉");
        check.Equal("x.value:32 z:32", Plan(values.Syms.Concat([computed, values.Syms.Const(0, 32), computed]), outer), "unit 确实为零时只列出不为零的字段");
    }

    /// <summary>结构体分两段读出，两段之间夹着一条语句：只有证明它不改动这个结构体时才合成一次整体读取。</summary>
    private static void InterleavedStores(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        FieldDef Field(TypeDef owner, int index, string name, TypeRef type, int offset) =>
            new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = FieldAttributes.Public, Offset = offset };
        var data = f.AddType("Tests.dll", "Data", TypeAttributes.Public, valueType: true);
        data.Size = 24;
        data.Fields = [Field(data, 0, "A", f.Int64, 0), Field(data, 1, "B", f.Int64, 8), Field(data, 2, "C", f.Int64, 16)];
        var structure = new DefinitionRef(data, []);
        var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public);
        holder.Size = 56;
        holder.Fields = [Field(holder, 0, "Value", structure, 0), Field(holder, 1, "Tail", f.Int64, 24), Field(holder, 2, "Other", structure, 32)];
        var type = new DefinitionRef(holder, []);
        var caller = f.AddMethod(holder, "Copy", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000001,
            f.Param("first", type), f.Param("second", type), f.Param("reference", new ByRefRef(structure)), f.Param("items", new ArrayRef(structure, 1) { IsVector = true }), f.Param("index", f.Int64));
        const int header = TypeLayout.ObjectHeaderSize;
        static Expr Argument(int index, long offset) => new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(index), 0), 64), Expr.C((ulong)offset, 64), 64);

        bool Whole(Func<Expr, Stmt> between, Expr? source = null)
        {
            source ??= Argument(0, header);
            var (low, high) = (new Variable(Storage.Vec(0), 1), new Variable(Storage.Vec(1), 1));
            var block = new Block(0) { End = 0x40, Statements = [
                new Define(1, low, new Load(source, 128)), between(new Use(low, 128)),
                new Define(3, high, new Load(new Binary(BinOp.Add, source, Expr.C(16, 64), 64), 64)), new Return(4)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [block] };
            function.Renumber();
            var facts = f.BuildFacts([]);
            var method = new MethodRef(caller, [], []);
            var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
            var values = ValueModel.Build(function, environment);
            var oracle = new TypeOracle(f.Types, facts, method, environment.Shape, values);
            return oracle.WholeRead(values.Syms.Concat([values.Of(low), values.Of(high)]), structure) is { Width: 192 };
        }
        Stmt Write(Expr target, Expr value) => new Store(2, target, value);
        bool Interleaved(Expr target, Expr? source = null) => Whole(value => Write(target, value), source);

        check.True(Whole(_ => new Nop(2, "")), "两段读取相邻时合成一次整体读取");
        check.True(Interleaved(new FrameAddress(-32)), "对象的读取之间写入栈帧：两者不相交");
        check.True(Interleaved(Argument(0, header + 32)), "同一对象中不重叠的字段：写入不影响读取");
        check.True(Interleaved(Argument(1, header + 32)), "另一个引用上不重叠的偏移：是不是同一个对象都不相交");
        check.True(Whole(_ => new Call(2, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.WriteBarrier, null), Arguments = [Argument(1, header), Expr.C(0, 64)] }), "写屏障不改动内容");
        var element = new Binary(BinOp.Add, Argument(3, 32), new Binary(BinOp.Mul, new Use(new Variable(Storage.Gpr(4), 0), 64), Expr.C(24, 64), 64), 64);
        check.True(Interleaved(new FrameAddress(-32), element), "数组元素的读取之间写入栈帧：两者不相交");
        check.True(!Interleaved(Argument(0, header + 8)), "反例：写入同一对象中正在读取的结构体");
        check.True(!Interleaved(Argument(1, header)), "反例：两个引用可能是同一个对象，偏移重叠时不能提前读取");
        check.True(!Interleaved(Argument(2, 0)), "反例：经 ref 的写入可能落在这个对象里");
        check.True(!Interleaved(new FrameAddress(-32), Argument(2, 0)), "反例：经 ref 读取的结构体可能就在栈帧里");
        check.True(!Interleaved(Argument(0, header), element), "反例：下标未知的元素与对象内的偏移不可比较");
        check.True(!Whole(_ => new Call(2, CallKind.Direct, Expr.C(0x4000, 64))), "反例：调用可能改动这个结构体");
    }
}

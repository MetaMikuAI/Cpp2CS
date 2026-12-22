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
    public static void Run(Assertions check) => InterleavedStores(check);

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

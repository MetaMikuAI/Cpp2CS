using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Managed;
using Cpp2CS.Output;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>一次写入跨过几个字段，或一个结构体读一段写一段地搬：写出来仍是对各个字段或整个结构体的写入。</summary>
internal static class SplitWriteChecks
{
    private const int Header = TypeLayout.ObjectHeaderSize;
    private static Expr Argument(int index, long offset) => new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(index), 0), 64), Expr.C((ulong)offset, 64), 64);
    private static FieldDef Field(TypeDef owner, int index, string name, TypeRef type, int offset, FieldAttributes access = FieldAttributes.Public) =>
        new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = access, Offset = offset };

    private static (TypeOracle Oracle, ValueModel Values, MethodAnalysis Analysis) Analyze(FoldedCallChecks.Fixture f, MethodDef caller, params Stmt[] statements) => Analyze(f, caller, new([]), statements);

    private static (TypeOracle Oracle, ValueModel Values, MethodAnalysis Analysis) Analyze(FoldedCallChecks.Fixture f, MethodDef caller, MemoryLayout layout, params Stmt[] statements)
    {
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [new Block(0) { End = 0x40, Statements = [.. statements, new Return(0x3c)] }] };
        function.Renumber();
        var facts = f.BuildFacts([]);
        var method = new MethodRef(caller, [], []);
        var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false)) { Layout = layout };
        var values = ValueModel.Build(function, environment);
        return (new(f.Types, facts, method, environment.Shape, values, layout), values, new(method, 0, environment.Signature, function, new(), layout, values) { Environment = environment });
    }

    public static void Run(Assertions check)
    {
        MovedOutOfBox(check);
        ThroughWrapper(check);
    }

    /// <summary>拆箱得到的结构体搬进字段：读一段写一段，后一段在前一段写完之后才读。</summary>
    private static void MovedOutOfBox(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var data = f.AddType("Tests.dll", "Data", TypeAttributes.Public, valueType: true);
        data.Size = 24;
        data.Fields = [Field(data, 0, "A", f.Int64, 0), Field(data, 1, "B", f.Int64, 8), Field(data, 2, "C", f.Int64, 16)];
        var structure = new DefinitionRef(data, []);
        var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public);
        holder.Size = 24;
        holder.Fields = [Field(holder, 0, "Value", structure, 0)];
        var caller = f.AddMethod(holder, "Copy", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000001,
            f.Param("boxed", f.Object), f.Param("target", new DefinitionRef(holder, [])), f.Param("reference", new ByRefRef(structure)));
        var unboxed = new Variable(Storage.Gpr(8), 1);
        bool Moved(Expr source, long second = 16)
        {
            var (low, high) = (new Variable(Storage.Vec(0), 1), new Variable(Storage.Vec(1), 1));
            var first = new Store(4, Argument(1, Header), new Use(low, 128));
            var (oracle, _, _) = Analyze(f, caller,
                new Call(1, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Unbox, structure), Arguments = [Argument(0, 0), new Symbol(SymbolKind.Class, structure)], Results = [unboxed.Storage], Defines = [unboxed] },
                new Define(2, low, new Load(source, 128)), first,
                new Define(6, high, new Load(new Binary(BinOp.Add, source, Expr.C((ulong)second, 64), 64), 64)), new Store(8, Argument(1, Header + 16), new Use(high, 64)));
            return oracle.StoreGroupOf(first) is { Members.Count: 2, Target.Path: [{ Field.Name: "Value" }], Value: var value } && oracle.WholeRead(value, structure) is not null;
        }
        check.True(Moved(new Use(unboxed, 64)), "从箱子里搬进对象的字段：两者不是同一个对象，合成一次整体写入");
        check.True(!Moved(Argument(2, 0)), "反例：经 ref 读取的来源可能就是正在写的字段");
        check.True(!Moved(new Use(unboxed, 64), 8), "反例：第二段读的不是接下来的那一段");
    }

    /// <summary>字段是只装着一个标量的结构体：跨过它和后面字段的写入同样按字段拆开。</summary>
    private static void ThroughWrapper(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        // 可以写到的字段 Token 里藏着私有的来源；Wrapper 里装着它的那个字段自己就是私有的。
        var token = f.AddType("Tests.dll", "Token", TypeAttributes.Public, valueType: true);
        token.Size = 8;
        token.Fields = [Field(token, 0, "source", f.Int64, 0, FieldAttributes.Private)];
        var wrapper = f.AddType("Tests.dll", "Wrapper", TypeAttributes.Public, valueType: true);
        wrapper.Size = 8;
        wrapper.Fields = [Field(wrapper, 0, "token", new DefinitionRef(token, []), 0, FieldAttributes.Private)];
        var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public);
        holder.Size = 32;
        holder.Fields = [Field(holder, 0, "Token", new DefinitionRef(token, []), 0), Field(holder, 1, "Next", f.Int64, 8), Field(holder, 2, "Wrapped", new DefinitionRef(wrapper, []), 16), Field(holder, 3, "Last", f.Int64, 24)];
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var caller = f.AddMethod(host, "Clear", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000002, f.Param("target", new DefinitionRef(holder, [])));
        (ManagedStatement[] Statements, int Holes) Lowered(MemoryLayout layout, params Stmt[] statements)
        {
            var (oracle, _, analysis) = Analyze(f, caller, layout, statements);
            var evidence = new InlineEvidence(f.Types, analysis.Method, _ => null);
            var lowered = BodyBuilder.Build(analysis, oracle, new TypeUseAnalysis(analysis, oracle).Run(), evidence, new InlineProof(f.Types, analysis.Method, _ => null, evidence));
            return ([.. (lowered.Body?.Blocks ?? []).SelectMany(b => b.Statements)], lowered.Holes.Count);
        }
        (string[] Written, int Holes) Lower(params Stmt[] statements) => Lowered(new([]), statements) is var (written, holes)
            ? ([.. written.OfType<ManagedStore>().Select(s => s.Target).OfType<FieldValue>().Select(v => v.Field.Field.Name)], holes) : default;
        check.True(Lower(new Store(4, Argument(0, Header), Expr.C(0, 128))) is { Holes: 0, Written: ["Token", "Next"] }, "一次清零跨过装着私有内容的结构体和后面的字段：前者整个写成 default");
        check.True(Lower(new Store(4, Argument(0, Header + 16), Expr.C(0, 64)), new Store(8, Argument(0, Header + 24), Expr.C(0, 64))) is { Holes: 0, Written: ["Wrapped", "Last"] },
            "相邻两次清零：装着私有内容的结构体按写得到的那一层写");
        // 挨着的两个局部一起清零：结构体里的字段自己就写不到，写的是整个局部。
        MethodDef Taking(string name, TypeRef type, uint token) => f.AddMethod(host, name, MethodAttributes.Public | MethodAttributes.Static, f.Void, token, f.Param("place", new ByRefRef(type)));
        Call Lend(ulong at, MethodDef to, long offset) => new(at, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(to, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new FrameAddress(offset), Expr.C(0, 64)] };
        var wrapped = new DefinitionRef(wrapper, []);
        var (locals, unknown) = Lowered(new([new Cell(0, LocalSpace.Frame, -0x20, 8, "调用实参"), new Cell(1, LocalSpace.Frame, -0x18, 8, "调用实参")]),
            new Store(4, new FrameAddress(-0x20), Expr.C(0, 64)), new Store(8, new FrameAddress(-0x18), Expr.C(0, 64)), Lend(12, Taking("First", wrapped, 0x06000003), -0x20), Lend(16, Taking("Second", f.Int64, 0x06000004), -0x18));
        check.True(unknown == 0 && locals.OfType<ManagedAssignment>().Any(a => a.Target.Type == wrapped) && !locals.OfType<ManagedStore>().Any(), "反例：局部里的字段自己就写不到，清零写的是整个局部");
    }
}

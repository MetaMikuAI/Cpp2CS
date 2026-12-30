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
        ReadAcross(check);
        OpenElements(check);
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

    /// <summary>连着复制几个字段，两次宽读取的边界落在一个字段中间：那个字段整个读出一次，两边各取各的位。</summary>
    private static void ReadAcross(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public);
        holder.Size = 24;
        holder.Fields = [Field(holder, 0, "A", f.Int64, 0), Field(holder, 1, "B", f.Int64, 8), Field(holder, 2, "C", f.Int64, 16)];
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Read", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000005, f.Param("source", new DefinitionRef(holder, [])), f.Param("target", new DefinitionRef(holder, [])));
        // 返回处理之后剩下的读取，写成“偏移:位数”。
        string Reads(params Stmt[] statements)
        {
            var (oracle, values, analysis) = Analyze(f, caller, statements);
            var next = 50;
            Recovery.Shape.FieldReads.Run(analysis.Function, values, oracle, bits => new(new Storage(Bank.Temp, next++, bits), 1));
            return string.Join(" ", analysis.Function.Blocks[0].Statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>().Select(l => $"{(long)((Const)((Binary)l.Address).Right).Value - Header}:{l.Width}"));
        }
        var (low, high) = (new Variable(Storage.Vec(0), 1), new Variable(new Storage(Bank.Temp, 9, 32), 1));
        Define First(long offset) => new(4, low, new Load(Argument(0, Header + offset), 128));
        var second = new Define(12, high, new Load(Argument(0, Header + 20), 32));
        check.Equal("0:64 8:64 16:64", Reads(First(4), second), "从前一个字段的中间读到后一个字段的中间：各字段整个读出，后一次读取用已经读出的那一个");
        check.Equal("0:64 8:64 16:64 16:64", Reads(First(4), new Store(8, Argument(1, Header), Expr.C(1, 64)), second), "反例：中间写过内存，后一次重新读");
        check.Equal("0:128", Reads(First(0)), "起止都在字段边界上：照旧");
        check.Equal("16:64", Reads(second), "只读一个字段的高位：整个读出再取");
        check.Equal("16:32", Reads(new Define(12, high, new Load(Argument(0, Header + 16), 32))), "反例：只读低位时照旧");
    }

    /// <summary>元素大小随类型实参而变的数组：地址按数组类里的元素大小乘下标算出，没有类型，按位置认得是哪个元素，经 FieldInfo 取它的字段。</summary>
    private static void OpenElements(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var (entry, host) = (f.AddType("Tests.dll", "Entry", TypeAttributes.Public, valueType: true), f.AddType("Tests.dll", "Host", TypeAttributes.Public));
        foreach (var type in new[] { entry, host }) type.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        entry.Fields = [Field(entry, 0, "count", f.Int32, 0), Field(entry, 1, "value", new GenericParameterRef("T", false, 0) { Parameter = entry.GenericParameters[0] }, 8)];
        var element = new DefinitionRef(entry, [new GenericParameterRef("T", false, 0) { Parameter = host.GenericParameters[0], Binding = new(NativeBindingKind.Shared, f.Object, 0) }]);
        var caller = f.AddMethod(host, "Read", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000006, f.Param("items", new ArrayRef(element, 1)), f.Param("at", f.Int32));
        var known = f.BuildFacts([]);
        var layout = known.RuntimeLayout;
        var items = new Use(new Variable(Storage.Gpr(0), 0), 64);
        bool Element(int sizeAt)
        {
            var size = new Ir.Convert(ConvKind.ZeroExtend, new Load(new Binary(BinOp.Add, new Load(items, 64), Expr.C((ulong)sizeAt, 64), 64), 32), 64);
            var scaled = new Binary(BinOp.Mul, new Ir.Convert(ConvKind.SignExtend, new Use(new Variable(Storage.Gpr(1), 0), 32), 64), size, 64);
            var taken = new Variable(Storage.Gpr(9), 1);
            var address = new Binary(BinOp.Add, new Binary(BinOp.Add, items, scaled, 64), Expr.C((ulong)known.Abi.DataLayout.ArrayDataOffset, 64), 64);
            var (oracle, _, analysis) = Analyze(f, caller, new Call(4, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.FieldAddress, null), Arguments = [address, new Symbol(SymbolKind.Field, new FieldRef(entry.Fields[0], element))], Results = [taken.Storage], Defines = [taken] },
                new Store(8, new Use(taken, 64), Expr.C(1, 32)));
            var evidence = new InlineEvidence(f.Types, analysis.Method, _ => null);
            var lowered = BodyBuilder.Build(analysis, oracle, new TypeUseAnalysis(analysis, oracle).Run(), evidence, new InlineProof(f.Types, analysis.Method, _ => null, evidence));
            return lowered.Body!.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().Any(a => a.Value is AddressValue { Target: FieldValue { Field.Field.Name: "count", Receiver: ArrayElementValue } });
        }
        check.True(Element(layout.ClassElementSize), "数组元素的字段：取元素里那个字段的地址");
        check.True(!Element(layout.ClassElementSize + 8), "反例：乘的不是元素大小，说不清是哪个元素");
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

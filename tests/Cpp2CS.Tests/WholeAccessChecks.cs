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
        SeparatedReads(check);
        OverlaidUpdate(check);
        RebuiltValue(check);
        UntypedCopies(check);
        ComposedNumbers(check);
        NarrowMerges(check);
    }

    private static FieldDef Member(TypeDef owner, int index, string name, TypeRef type, int offset) => new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = FieldAttributes.Public, Offset = offset };

    /// <summary>先读标志、标志成立才读值，两段在不同的块里：读标志的一处必定先执行、途中没有改动时，在那里整体读取。</summary>
    private static void SeparatedReads(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var data = f.AddType("Tests.dll", "Data", TypeAttributes.Public, valueType: true);
        data.Size = 16;
        data.Fields = [Member(data, 0, "Has", f.Int64, 0), Member(data, 1, "Value", f.Int64, 8)];
        var structure = new DefinitionRef(data, []);
        var token = 0x06000b00u;
        bool Whole(Stmt? between = null, bool joined = false)
        {
            var host = f.AddType("Tests.dll", $"Host{token}", TypeAttributes.Public);
            var caller = f.AddMethod(host, "Read", MethodAttributes.Public | MethodAttributes.Static, f.Void, token++, f.Param("place", new ByRefRef(structure)), f.Param("other", new ByRefRef(structure)), f.Param("flag", f.Int64));
            Expr At(int register, ulong offset) => new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(register), 0), 64), Expr.C(offset, 64), 64);
            var (low, high) = (new Variable(Storage.Temp(30), 1), new Variable(Storage.Temp(31), 1));
            Block[] blocks = [.. Enumerable.Range(0, 5).Select(i => new Block((ulong)i * 0x20) { End = (ulong)i * 0x20 + 0x20 })];
            blocks[0].Statements.AddRange([new Define(0, low, new Load(new Use(new Variable(Storage.Gpr(0), 0), 64), 64)), new Branch(8, new Compare(Cond.Ne, new Use(low, 64), Expr.C(0, 64)), 0x20, 0x80)]);
            if (between is not null) blocks[1].Statements.Add(between);
            blocks[1].Statements.Add(new Jump(0x28, 0x40));
            blocks[2].Statements.AddRange([new Define(0x40, high, new Load(At(0, 8), 64)), new Return(0x48)]);
            // 另有一条不经过第一段的路走到第二段。
            blocks[4].Statements.Add(joined ? new Jump(0x80, 0x40) : new Return(0x80));
            foreach (var (from, to) in new[] { (0, 1), (0, 4), (1, 2) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            if (joined) MachineFunction.AddEdge(blocks[4], blocks[2]);
            var (values, oracle, _, _) = LocationChecks.Analyze(f, caller, [.. blocks.Where((_, i) => i != 3)]);
            return oracle.WholeRead(values.Syms.Concat([values.Of(low), values.Of(high)]), structure) is { Width: 128 };
        }
        Expr Place(int register) => new Use(new Variable(Storage.Gpr(register), 0), 64);
        check.True(Whole(), "两段隔着分支，第二段之前必定先读过第一段：合成一次整体读取");
        check.True(!Whole(new Store(0x20, new Binary(BinOp.Add, Place(0), Expr.C(8, 64), 64), Expr.C(1, 64))), "反例：途中改写了第二段");
        check.True(!Whole(new Store(0x20, Place(1), Expr.C(1, 64))), "反例：途中的写入可能是同一处");
        check.True(!Whole(new Call(0x20, CallKind.Direct, Expr.C(0x5000, 64))), "反例：途中有调用");
        check.True(!Whole(joined: true), "反例：有一条路不经过第一段就走到第二段");
    }

    /// <summary>共用体式的结构体改了其中几个字节：写正好盖住那几个字节的字段，其余来自快照；没有字段正好盖住时不按改写算。</summary>
    private static void OverlaidUpdate(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var union = f.AddType("Tests.dll", "Union", TypeAttributes.Public | TypeAttributes.ExplicitLayout, valueType: true);
        union.Size = 16;
        union.Fields = [Member(union, 0, "Bits", f.Int64, 0), Member(union, 1, "Low", f.Int32, 0), Member(union, 2, "High", f.Int32, 4), Member(union, 3, "Tail", f.Int64, 8)];
        var structure = new DefinitionRef(union, []);
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Update", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000b20, f.Param("from", new ByRefRef(structure)));
        var read = new Variable(Storage.Vec(0), 1);
        var (values, oracle, _, _) = LocationChecks.Analyze(f, caller, [new Block(0) { End = 0x100, Statements = [new Define(1, read, new Load(new Use(new Variable(Storage.Gpr(0), 0), 64), 128)), new Return(4)] }]);
        var source = values.Of(read);
        Sym New(int width) => values.Syms.Binary(BinOp.Mul, values.Syms.Slice(source, 64, width), values.Syms.Slice(source, 64, width), width);
        string Plan(params Sym[] parts) => oracle.Aggregate(values.Syms.Concat([.. parts]), structure) is { } plan
            ? (plan.Whole is not null ? "整体" : plan.Snapshot is not null ? "快照 " : "") + string.Join(" ", plan.Fields.Select(p => p.Projection.Path[0].Field.Name)) : "无";
        check.Equal("快照 Low", Plan(New(32), values.Syms.Slice(source, 32, 96)), "只改低四字节：写 Low，不拆 Bits");
        check.Equal("快照 High", Plan(values.Syms.Slice(source, 0, 32), New(32), values.Syms.Slice(source, 64, 64)), "只改高四字节：写 High");
        check.Equal("快照 Bits", Plan(New(64), values.Syms.Slice(source, 64, 64)), "八个字节都改：写 Bits");
        check.True(!Plan(values.Syms.Slice(source, 64, 32), values.Syms.Slice(source, 0, 96)).StartsWith("整体", StringComparison.Ordinal), "反例：各段来自别的位置，不是原来的值");
    }

    /// <summary>一个结构体值拆开又按原来的位置拼回来，中间的填充没有定义：就是原来的值。位置对不上时不是。</summary>
    private static void RebuiltValue(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var data = f.AddType("Tests.dll", "Data", TypeAttributes.Public, valueType: true);
        data.Size = 16;
        data.Fields = [Member(data, 0, "Has", f.Int32, 0), Member(data, 1, "Value", f.Int64, 8)];
        var structure = new DefinitionRef(data, []);
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Keep", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000b30, f.Param("value", structure));
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [new Block(0) { End = 0x100, Statements = [new Return(4)] }] };
        function.Renumber();
        var facts = f.BuildFacts([]);
        var method = new MethodRef(caller, [], []);
        var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
        var values = ValueModel.Build(function, environment);
        var oracle = new TypeOracle(f.Types, facts, method, environment.Shape, values);
        // 按值传来的结构体分在两个寄存器里。
        var (first, second) = (values.Of(new Variable(Storage.Gpr(0), 0)), values.Of(new Variable(Storage.Gpr(1), 0)));
        bool Same(params Sym[] parts) => oracle.Aggregate(values.Syms.Concat([.. parts]), structure) is { Whole: ArgSym };
        check.True(Same(values.Syms.Slice(first, 0, 32), values.Syms.Undef(32), second), "填充没有定义：仍是原来的值");
        check.True(!Same(values.Syms.Slice(second, 0, 32), values.Syms.Undef(32), second), "反例：第一个字段取自别的位置");
    }

    /// <summary>void* 指着的内容没有类型，按访问的宽度当整数搬：宽的一次拆成几次，盖住同样的字节。</summary>
    private static void UntypedCopies(Assertions check)
    {
        (int Holes, int Writes) Copied(TypeRef element, int width)
        {
            var f = new FoldedCallChecks.Fixture();
            var pointer = new PointerRef(element);
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Copy", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000b40, f.Param("to", pointer), f.Param("from", pointer));
            Expr At(int register) => new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(register), 0), 64), Expr.C(4, 64), 64);
            var (statements, holes) = LocationChecks.Lowered(f, caller, new Store(0x10, At(0), new Load(At(1), width)));
            return (holes, statements.OfType<ManagedStore>().Count());
        }
        var nothing = new FoldedCallChecks.Fixture().Types.Corlib("System.Void");
        check.Equal("(0, 1)(0, 1)(0, 2)", $"{Copied(nothing, 32)}{Copied(nothing, 64)}{Copied(nothing, 128)}", "32 位、64 位各搬一次，128 位拆成两次");
    }

    /// <summary>按位拼出来的浮点数：先拼成同宽的整数再按位解释。</summary>
    private static void ComposedNumbers(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var single = f.Types.Single;
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Compose", MethodAttributes.Public | MethodAttributes.Static, single, 0x06000b50, f.Param("low", f.Int32), f.Param("high", f.Int32));
        Expr Argument(int register) => new Use(new Variable(Storage.Gpr(register), 0), 32);
        var composed = new Binary(BinOp.Or, new Binary(BinOp.And, Argument(0), Expr.C(0xffff, 32), 32), new Binary(BinOp.Shl, Argument(1), Expr.C(16, 32), 32), 32);
        var (blocks, holes) = LocationChecks.Lowered(f, caller, [new Block(0) { End = 0x100, Statements = [new Return(0xf0) { Pieces = [new(0, composed)] }] }]);
        check.True(holes == 0 && blocks[^1].Statements[^1] is ManagedReturn { Value: ConversionValue { Kind: ConvKind.Bitcast, Operand.Width: 32 } returned } && returned.Type.Equals(single), "两个整数各出一半位的单精度");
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

    /// <summary>两条路径各得一个 32 位的结果，在 64 位的寄存器里合流，高一半没有定义；之后只看其中几位。低 32 位单独合流，从那里取。</summary>
    private static void NarrowMerges(Assertions check)
    {
        (int Holes, bool Masked) Tested(int low, int width)
        {
            var f = new FoldedCallChecks.Fixture();
            var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
            var flags = f.AddMethod(host, "Flags", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000b60);
            var caller = f.AddMethod(host, "Choose", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000b61, f.Param("which", f.Int32));
            Variable R(int version) => new(Storage.Gpr(0), version);
            Block[] blocks = [.. Enumerable.Range(0, 4).Select(i => new Block((ulong)i * 0x20) { End = (ulong)i * 0x20 + 0x20 })];
            blocks[0].Statements.Add(new Branch(0, new Compare(Cond.Ne, new Use(R(0), 32), Expr.C(0, 32)), 0x20, 0x40));
            foreach (var i in new[] { 1, 2 })
                blocks[i].Statements.AddRange([new Call((ulong)i * 0x20, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(flags, [], []), Sources = [Storage.Gpr(0)], Arguments = [Expr.C(0, 64)], Results = [Storage.Gpr(0)], Defines = [R(i)] }, new Jump((ulong)i * 0x20 + 8, 0x60)]);
            var part = new Ir.Convert(ConvKind.Truncate, new Binary(BinOp.And, new Binary(BinOp.LShr, new Use(R(3), 64), Expr.C((ulong)low, 64), 64), Expr.C((1UL << width) - 1, 64), 64), 32);
            blocks[3].Statements.AddRange([new Phi(0x60, R(3), [R(1), R(2)]), new Return(0x68) { Pieces = [new(0, part)] }]);
            foreach (var (from, to) in new[] { (0, 1), (0, 2), (1, 3), (2, 3) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            var (written, holes) = LocationChecks.Lowered(f, caller, blocks);
            return (holes, written.SelectMany(b => b.Statements).OfType<ManagedReturn>().Any(r => r.Value is not null && ManagedValues.Walk(r.Value).OfType<BinaryValue>().Any(v => v is { Op: BinOp.And, Right: ConstantValue { Bits: var mask } } && mask == (1UL << width) - 1)));
        }
        check.True(Tested(0, 3) is (0, true) && Tested(4, 5) is (0, true), "低 32 位里的几位：从 32 位的合流里取，掩码不变");
        // 引用的低几位（对齐没对齐）：引用不能参加位运算，也没有引用类型的常量，按地址的整数取。
        var g = new FoldedCallChecks.Fixture();
        var aligned = g.AddMethod(g.AddType("Tests.dll", "Host", TypeAttributes.Public), "Aligned", MethodAttributes.Public | MethodAttributes.Static, g.Int32, 0x06000b70, g.Param("place", new ByRefRef(g.Int32)));
        var (bytes, left) = LocationChecks.Lowered(g, aligned, [new Block(0) { End = 0x100, Statements = [new Return(0xf0) { Pieces = [new(0, new Ir.Convert(ConvKind.Truncate, new Binary(BinOp.And, new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(7, 64), 64), 32))] }] }]);
        var constants = bytes.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<ConstantValue>().ToArray();
        check.True(left == 0 && constants.Any(c => c.Bits == 7) && constants.All(c => c.Type is not (ByRefRef or PointerRef)), "引用的低三位：掩码是整数");
    }
}

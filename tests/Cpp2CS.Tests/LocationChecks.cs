using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>元素下标的倍数与截断、跨几个字段的写入、ByReference 里的引用加下标怎样定位。</summary>
internal static class LocationChecks
{
    private sealed class ArgumentEnvironment : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => storage.Bank == Bank.Gpr ? syms.Arg(storage.Index, 64) : null;
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    internal static void Run(Assertions check)
    {
        Multiples(check);
        TruncatedIndex(check);
        SpanningLeader(check);
        ZeroedStructures(check);
        FirstField(check);
        ReferentElements(check);
        DeclaredSize(check);
        ChainedMerges(check);
        DenseMerges(check);
        LateResult(check);
        SearchedCursor(check);
        FixedBuffers(check);
        StringData(check);
        ChosenPlace(check);
        FlaggedField(check);
        WrappedReference(check);
        StringPointers(check);
        SameSizeStructures(check);
        StackParameters(check);
        KnownNull(check);
    }

    /// <summary>c ? o.B : o.A 合成以标志为下标的一次访问，A、B 是挨着的两个字段：按标志选出地址，再经它访问。</summary>
    private static void FlaggedField(Assertions check)
    {
        const int Header = TypeLayout.ObjectHeaderSize;
        var f = new FoldedCallChecks.Fixture();
        var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public);
        holder.Size = 32;
        FieldDef Field(int index, TypeRef type) => new() { Index = index, Owner = holder, Name = $"F{index}", Type = type, Attributes = FieldAttributes.Public, Offset = index * 8 };
        holder.Fields = [Field(0, f.Object), Field(1, f.Object), Field(2, f.Int64), Field(3, f.Object)];
        var flagged = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var caller = f.AddMethod(flagged, "Pick", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000992, f.Param("o", new DefinitionRef(holder, [])), f.Param("x", f.Int64), f.Param("ready", new DefinitionRef(f.Model.Types.First(t => t.Name == "Boolean"), [])));
        Expr And(Expr value, ulong mask) => new Binary(BinOp.And, value, Expr.C(mask, 64), 64);
        string? Chosen(Expr index, int field = 0)
        {
            var (values, oracle, function, _) = Analyze(f, caller, new Store(0x20, Plus(Plus(Argument(0), Times(index, 8)), Header + field * 8), Expr.C(0, 64)));
            return oracle.Locate(values.Operands(function.EntryBlock.Statements[0])[0], 64) is { Kind: LocationKind.Reference, Path.Count: 0, Type: var type, Base: OpSym { Op.Kind: OperatorKind.Select, Args: [_, var yes, var no] } } && type == f.Object
                ? string.Join(" ", new[] { yes, no }.Select(a => oracle.Locate(a, 64)?.Path is [var only] ? only.Field.Name : "?")) : null;
        }
        check.Equal("F1 F0", Chosen(And(Argument(1), 1)), "下标只有最低一位：为一时是后一个字段");
        var flag = new Ir.Convert(ConvKind.ZeroExtend, Argument(2, 8), 64);
        check.Equal("F1 F0", Chosen(new Binary(BinOp.Or, flag, And(Argument(1), 1), 64)), "布尔值与一位的值按位或：同样只有 0 和 1");
        check.True(Chosen(And(Argument(1), 3)) is null, "反例：下标可以是 2");
        check.True(Chosen(new Binary(BinOp.Or, And(Argument(1), 1), Argument(1), 64)) is null, "反例：按位或的另一边可以是任何值");
        check.True(Chosen(And(Argument(1), 1), 1) is null, "反例：两个字段的类型不同");
        check.True(Chosen(And(Argument(1), 1), 3) is null, "反例：后一个超出了对象");
    }

    /// <summary>编译器用路上已知为空的寄存器代替立即数 0：整数和它比较，就是和 0 比较。</summary>
    private static void KnownNull(Assertions check)
    {
        // a 为空走 0x20，否则走 0x40；两边都把 n 和 a 比较。返回那次比较的右边。
        string Compared(bool empty)
        {
            var f = new FoldedCallChecks.Fixture();
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000990, f.Param("a", f.Object), f.Param("n", f.Int64));
            Block[] blocks =
            [
                new(0) { End = 0x20, Statements = [new Branch(0x10, new Compare(Cond.Eq, Argument(0), Expr.C(0, 64)), 0x20, 0x40)] },
                new(0x20) { End = 0x40, Statements = [empty ? new Branch(0x30, new Compare(Cond.Ne, Argument(1), Argument(0)), 0x60, 0x80) : new Jump(0x30, 0x60)] },
                new(0x40) { End = 0x60, Statements = [empty ? new Jump(0x50, 0x60) : new Branch(0x50, new Compare(Cond.Ne, Argument(1), Argument(0)), 0x60, 0x80)] },
                new(0x60) { End = 0x80, Statements = [new Return(0x70)] },
                new(0x80) { End = 0xa0, Statements = [new Return(0x90)] },
            ];
            foreach (var (from, to) in empty ? new[] { (0, 1), (0, 2), (1, 3), (1, 4), (2, 3) } : [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4)]) MachineFunction.AddEdge(blocks[from], blocks[to]);
            var (lowered, _) = Lowered(f, caller, blocks);
            return lowered.Single(b => b.Address == (empty ? 0x20u : 0x40u)).Statements.OfType<ManagedBranch>().Single().Condition is ComparisonValue { Right: var right } ? right is ConstantValue { Bits: 0 } ? "0" : right.GetType().Name : "?";
        }
        check.Equal("0", Compared(true), "判过为空的一侧：整数和它比较写成和 0 比较");
        check.True(Compared(false) != "0", "反例：不为空的一侧不能换成 0");
    }

    /// <summary>写入经过不可访问的字段：字段是引用时取出来直接写它指的对象；是结构体时读出副本、改完再写回去。</summary>
    private static void WrappedReference(Assertions check)
    {
        // Builder 只有一个私有字段，整个值就是它；native 往它指的对象、或对象里的结构体写一个成员。
        string Written(bool wrapped, bool writable)
        {
            var f = new FoldedCallChecks.Fixture();
            var node = f.AddType("Tests.dll", "Node", TypeAttributes.Public);
            node.Size = 16;
            node.Fields = [Member(node, 0, f.Int64, 0), Member(node, 1, f.Int64, 8)];
            var pair = f.AddType("Tests.dll", "Pair", TypeAttributes.Public, valueType: true);
            pair.Size = 16;
            pair.Fields = [Member(pair, 0, f.Int64, 0), Member(pair, 1, f.Int64, 8)];
            var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public, valueType: wrapped);
            holder.Size = wrapped ? 8 : 16;
            var held = new FieldDef { Index = 0, Owner = holder, Name = "held", Type = new DefinitionRef(wrapped ? node : pair, []), Attributes = FieldAttributes.Private, Offset = 0 };
            holder.Fields = [held];
            var self = new DefinitionRef(holder, []);
            var (getter, setter) = (f.AddMethod(holder, "get_Held", MethodAttributes.Public, held.Type, 0x06000950), f.AddMethod(holder, "set_Held", MethodAttributes.Public, f.Void, 0x06000951, f.Param("value", held.Type)));
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000952, f.Param("holder", self), f.Param("x", f.Int64));
            var width = f.Types.ValueWidth(held.Type);
            var field = new FieldValue(new ArgumentValue(-1, wrapped ? new ByRefRef(self) : self, 64), new FieldRef(held, self), held.Type, width);
            MethodRecoveryResult? Accessor(MethodRef method) => method.Method == getter ? new(method, 0x100, new(method, [new(0, [new ManagedReturn(0, field)])]), [])
                : method.Method == setter && writable ? new(method, 0x200, new(method, [new(0, [new ManagedStore(0, field, new ArgumentValue(0, held.Type, width)), new ManagedReturn(1, null)])]), []) : null;
            var (blocks, holes) = Lowered(f, caller, [new Block(0) { End = 0x100, Statements = [new Store(0x10, Plus(Argument(0), 0x18), Argument(1)), new Return(0xf0)] }], template: Accessor);
            return $"{holes}：" + string.Join("；", blocks.SelectMany(b => b.Statements).Select(s => s switch
            {
                ManagedStore { Target: FieldValue { Field.Field.Name: var name, Receiver: var from } } => $"{(from is FieldValue { Field.Field.Name: var through, Accessor.Write: false } ? $"{through}." : from is AddressValue { Target: LocalValue } ? "副本." : "")}{name}=",
                ManagedAssignment { Value: FieldValue { Field.Field.Name: var read } } => $"副本={read}",
                ManagedReturn => "返回", _ => s.GetType().Name,
            }));
        }
        check.Equal("0：held.F1=；返回", Written(true, true), "引用取出来直接写它的字段，不必写回去");
        check.Equal("0：held.F1=；返回", Written(true, false), "只要取得到引用就行，不要求能写回去");
        check.Equal("0：副本=held；副本.F1=；held=；返回", Written(false, true), "反例：结构体改的是副本，要写回去");
    }

    /// <summary>字符串里的字符当指针传：取那个字符的引用，不写成对象加整数。</summary>
    private static void StringPointers(Assertions check)
    {
        string Passed(long offset, bool indexed)
        {
            var f = new FoldedCallChecks.Fixture();
            var text = ((DefinitionRef)f.Types.String).Definition;
            var character = new DefinitionRef(f.AddType("mscorlib.dll", "Char", TypeAttributes.Public, valueType: true, ns: "System"), []);
            text.Size = 8;
            text.Fields = [Member(text, 0, f.Int32, 0, FieldAttributes.Private), Member(text, 1, character, 4, FieldAttributes.Private)];
            var host = f.AddType("mscorlib.dll", "Host", TypeAttributes.Public);
            var callee = f.AddMethod(host, "Take", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000960, f.Param("place", new PointerRef(character)));
            var caller = f.AddMethod(host, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000961, f.Param("text", f.Types.String), f.Param("x", f.Int64));
            var address = Plus(indexed ? Plus(Argument(0), Times(Argument(1), 2)) : Argument(0), offset);
            var (statements, holes) = Lowered(f, caller, new Call(0x10, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(callee, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [address, Expr.C(0, 64)] });
            return holes > 0 ? "洞" : statements.OfType<ManagedCall>().Single().Invocation.Arguments[0] switch
            {
                AddressValue { Target: FieldValue { Field.Field.Name: var name } } => name,
                AddressValue { Target: IndirectValue { Address: PointerOffsetValue { Pointer: AddressValue { Target: FieldValue { Field.Field.Name: var name } } } } } => $"{name}+",
                var other => other.GetType().Name,
            };
        }
        check.Equal("F1", Passed(0x14, false), "首字符的地址");
        check.Equal("F1+", Passed(0x14, true), "第 x 个字符的地址");
        check.True(Passed(0x13, false) is not ("F1" or "F1+"), "反例：不在字符的开头");
    }

    /// <summary>大小相同、不含引用的两个结构体：按另一个类型读同一处内存，要引用得到 Unsafe.As。</summary>
    private static void SameSizeStructures(Assertions check)
    {
        string Stored(string assembly, bool reference = false)
        {
            var f = new FoldedCallChecks.Fixture();
            var helpers = f.AddType("mscorlib.dll", "Unsafe", TypeAttributes.NotPublic | TypeAttributes.Abstract | TypeAttributes.Sealed, ns: "System.Runtime.CompilerServices");
            GenericParameterRef Own(int position) => new($"T{position}", true, position) { Parameter = new GenericParameterDef { Name = $"T{position}", Position = position, Attributes = 0 } };
            var cast = f.AddMethod(helpers, "As", MethodAttributes.Public | MethodAttributes.Static, new ByRefRef(Own(1)), 0x06000970, f.Param("source", new ByRefRef(Own(0))));
            cast.GenericParameters = [Own(0).Parameter!, Own(1).Parameter!];
            TypeDef Structure(string name, params (TypeRef Type, int Offset)[] fields)
            {
                var type = f.AddType(assembly, name, TypeAttributes.Public, valueType: true);
                type.Size = fields.Max(x => x.Offset) + (reference && name == "From" ? 8 : 4);
                type.Fields = [.. fields.Select((x, i) => Member(type, i, x.Type, x.Offset))];
                return type;
            }
            var (from, to) = (new DefinitionRef(Structure("From", reference ? [(f.Object, 0)] : [(f.Int32, 0), (f.Int32, 4)]), []), new DefinitionRef(Structure("To", (f.Byte, 0), (f.Int32, 4)), []));
            var node = f.AddType(assembly, "Node", TypeAttributes.Public);
            node.Size = 8;
            node.Fields = [Member(node, 0, to, 0)];
            var caller = f.AddMethod(f.AddType(assembly, "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000971, f.Param("node", new DefinitionRef(node, [])), f.Param("value", from));
            var (statements, holes) = Lowered(f, caller, new Store(0x10, Plus(Argument(0), 0x10), Argument(1)));
            return $"{holes}：" + string.Join("；", statements.OfType<ManagedStore>().Select(s => s.Value is IndirectValue { Address: AddressValue { Target: ArgumentValue { Index: 1 } }, Type: var read } && read.Equals(to) ? "重读" : s.Value.GetType().Name));
        }
        check.Equal("0：重读", Stored("mscorlib.dll"), "大小相同的结构体换一个类型读");
        check.Equal("0：ArgumentValue", Stored("Tests.dll"), "反例：引用不到 Unsafe.As 时不换，写出时报类型不符");
        check.True(!Stored("mscorlib.dll", reference: true).Contains("重读"), "反例：里面有引用的不能换");
    }

    /// <summary>经栈传进来的形参取过地址：它的槽写成局部，进入时就有实参的内容。</summary>
    private static void StackParameters(Assertions check)
    {
        // 第十个形参在栈上。before：取地址之前做什么。
        string Entered(params Stmt[] before)
        {
            var f = new FoldedCallChecks.Fixture();
            var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
            var callee = f.AddMethod(host, "Take", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000980, f.Param("place", new ByRefRef(f.Int64)));
            var caller = f.AddMethod(host, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000981, [.. Enumerable.Range(0, 10).Select(i => f.Param($"a{i}", f.Int64))]);
            var take = new Call(0x40, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(callee, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new FrameAddress(8), Expr.C(0, 64)] };
            var (blocks, holes) = Lowered(f, caller, [new Block(0) { End = 0x100, Statements = [.. before, take, new Return(0xf0)] }], cells: [new Cell(0, LocalSpace.Frame, 8, 8, "调用实参")]);
            return $"{holes}：" + string.Join("；", blocks.SelectMany(b => b.Statements).Select(s => s switch
            {
                ManagedAssignment { Value: ArgumentValue { Index: var index } } => $"局部=实参{index}", ManagedAssignment { Value: ConstantValue { Bits: var bits } } => $"局部={bits}",
                ManagedCall { Invocation.Arguments: [AddressValue { Target: LocalValue }] } => "传地址", ManagedReturn => "返回", _ => s.GetType().Name,
            }));
        }
        check.Equal("0：局部=实参9；传地址；返回", Entered(), "槽里进来时是第十个实参");
        check.Equal("0：局部=7；传地址；返回", Entered(new Store(0x10, new FrameAddress(8), Expr.C(7, 64))), "反例：先整个写过，不用取实参的值");
    }

    /// <summary>按条件选出两个位置之一再写入：选的是引用，只写一次。</summary>
    private static void ChosenPlace(Assertions check)
    {
        string Written(ulong first, ulong second)
        {
            var f = new FoldedCallChecks.Fixture();
            var node = f.AddType("Tests.dll", "Node", TypeAttributes.Public);
            node.Size = 24;
            node.Fields = [Member(node, 0, f.Int64, 0), Member(node, 1, f.Int64, 8), Member(node, 2, f.Object, 16)];
            var type = new DefinitionRef(node, []);
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000940, f.Param("a", type), f.Param("b", type), f.Param("x", f.Int64));
            var address = new Select(new Compare(Cond.Eq, Argument(1), Expr.C(0, 64)), Plus(Argument(0), (long)first), Plus(Argument(1), (long)second), 64);
            var (statements, holes) = Lowered(f, caller, new Store(0x10, address, Argument(2)));
            return holes > 0 ? "洞" : string.Join("；", statements.OfType<ManagedStore>().Select(s => s.Target is IndirectValue { Address: ChoiceValue { True: var one, False: var other } } ? $"{Field(one)}/{Field(other)}" : s.Target.GetType().Name));
        }
        static string Field(ManagedValue value) => value is AddressValue { Target: FieldValue field } ? field.Field.Field.Name : value.GetType().Name;
        check.Equal("F0/F1", Written(0x10, 0x18), "两个对象的字段按条件选一个写入");
        check.Equal("洞", Written(0x10, 0x20), "反例：两边类型不同时没有共同的引用类型");
        check.Equal("洞", Written(0x10, 0), "反例：有一边不是字段");
    }

    /// <summary>固定缓冲区只有首元素一个字段，其余字节在布局里不属于任何字段：整个盖住时整体写，只盖住一部分时不能把其余字节当填充丢掉。</summary>
    private static void FixedBuffers(Assertions check)
    {
        // 对象的字段依次是 int、fixed byte[12]、int、long，从第一个字段起第 from 字节开始写 size 字节的零。nested：固定缓冲区和一个 int 装在一个结构体里。
        string Cleared(int from, int size, bool sized = true, bool nested = false)
        {
            var f = new FoldedCallChecks.Fixture();
            ((DefinitionRef)f.Object).Definition.Size = 8;
            var buffer = f.AddType("Tests.dll", "Buffer", TypeAttributes.Public, valueType: true, sized: sized);
            buffer.Size = 12;
            buffer.Fields = [Member(buffer, 0, f.Byte, 0)];
            TypeRef held = new DefinitionRef(buffer, []);
            if (nested)
            {
                var outer = f.AddType("Tests.dll", "Outer", TypeAttributes.Public, valueType: true);
                outer.Size = 16;
                outer.Fields = [Member(outer, 0, held, 0), Member(outer, 1, f.Int32, 12)];
                held = new DefinitionRef(outer, []);
            }
            var node = f.AddType("Tests.dll", "Node", TypeAttributes.Public);
            node.Size = 32;
            node.Fields = [Member(node, 0, f.Int32, 0), Member(node, 1, held, 4), Member(node, 2, f.Int32, nested ? 20 : 16), Member(node, 3, f.Int64, 24)];
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000950, f.Param("a", new DefinitionRef(node, [])));
            var (statements, holes) = Lowered(f, caller, new Store(0x10, Plus(Argument(0), 0x10 + from), Expr.C(0, size * 8)));
            static string Path(ManagedValue value) => value is not FieldValue { Receiver: var from, Field.Field.Name: var name } ? value.GetType().Name
                : from is FieldValue or AddressValue { Target: FieldValue } ? $"{Path(from is AddressValue { Target: var held } ? held : from)}.{name}" : name;
            return holes > 0 ? "洞" : string.Join("；", statements.OfType<ManagedStore>().Select(s => Path(s.Target)));
        }
        check.Equal("F0；F1；F2", Cleared(0, 20), "盖住整个固定缓冲区的清零整体写它");
        check.Equal("F0；F1；F2；F3", Cleared(0, 32), "其后的字段照常写，对齐的填充跳过");
        check.Equal("F0；F1.F0", Cleared(0, 16, nested: true), "固定缓冲区在里层的结构体中，只盖住它");
        check.Equal("洞", Cleared(0, 8), "反例：只盖住固定缓冲区的前 4 个字节");
        check.Equal("洞", Cleared(8, 12), "反例：从固定缓冲区中间开始");
        check.Equal("F0；F1.F0；F2", Cleared(0, 20, sized: false), "没有声明大小的结构体，首字段之后是填充");
    }

    /// <summary>fixed 语句取字符串首字符的偏移没有内联时是一次调用；首字符的字段引用不到时改用 GetRawStringData。</summary>
    private static void StringData(Assertions check)
    {
        // 返回 *(text + 偏移 + 2 * i) 是从哪里取的。named：偏移来自那个方法，还是同样返回 int 的别的方法。
        string Read(string assembly, bool named, bool raw)
        {
            var f = new FoldedCallChecks.Fixture();
            var text = ((DefinitionRef)f.Types.String).Definition;
            var character = new DefinitionRef(f.AddType("mscorlib.dll", "Char", TypeAttributes.Public, valueType: true, ns: "System"), []);
            text.Size = 8;
            text.Fields = [Member(text, 0, f.Int32, 0, FieldAttributes.Private), Member(text, 1, character, 4, FieldAttributes.Private)];
            if (raw) f.AddMethod(text, "GetRawStringData", MethodAttributes.Assembly, new ByRefRef(character), 0x06000930);
            var helpers = f.AddType("mscorlib.dll", "RuntimeHelpers", TypeAttributes.Public, ns: "System.Runtime.CompilerServices");
            var offset = f.AddMethod(helpers, named ? "get_OffsetToStringData" : "GetSomething", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000931);
            var caller = f.AddMethod(f.AddType(assembly, "Reader", TypeAttributes.Public), "Read", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000932,
                f.Param("text", f.Types.String), f.Param("x", f.Int64), f.Param("place", new ByRefRef(character)));
            var result = new Variable(Storage.Gpr(0), 1);
            var call = new Call(0x10, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(offset, [], []), Sources = [Storage.Gpr(0)], Arguments = [Expr.C(0, 64)], Results = [Storage.Gpr(0)], Defines = [result] };
            var address = Plus(Plus(Argument(0), new Ir.Convert(ConvKind.SignExtend, new Use(result, 32), 64)), Times(Argument(1), 2));
            var (statements, holes) = Lowered(f, caller, call, new Store(0x20, Argument(2), new Load(address, 16)));
            return holes > 0 ? "洞" : string.Join("；", statements.OfType<ManagedStore>().Select(s => s.Value).Select(v => v is IndirectValue { Address: PointerOffsetValue { Pointer: var from } }
                ? from is FieldValue { Accessor.Method.Method.Name: var name } ? name : from.GetType().Name : v.GetType().Name));
        }
        check.Equal("GetRawStringData", Read("mscorlib.dll", true, true), "首字符的偏移来自调用时照样认出是字符串的第几个字符");
        check.Equal("洞", Read("mscorlib.dll", false, true), "反例：别的方法返回的数不能当作首字符的偏移");
        check.Equal("AddressValue", Read("mscorlib.dll", true, false), "没有 GetRawStringData 时照旧写首字符的字段");
        check.Equal("洞", Read("Tests.dll", true, true), "反例：引用不到核心库内部方法的程序集不能调用它");
    }

    private static Expr Argument(int index, int width = 64) => new Use(new Variable(Storage.Gpr(index), 0), width);
    private static Expr Plus(Expr a, Expr b) => new Binary(BinOp.Add, a, b, 64);
    private static Expr Plus(Expr a, long b) => Plus(a, Expr.C((ulong)b, 64));
    private static Expr Times(Expr a, ulong b) => new Binary(BinOp.Mul, a, Expr.C(b, 64), 64);

    private static (ValueModel Values, TypeOracle Oracle, MachineFunction Function, MethodRef Method) Analyze(FoldedCallChecks.Fixture f, MethodDef caller, params Stmt[] statements) =>
        Analyze(f, caller, [new Block(0) { End = 0x100, Statements = [.. statements, new Return(0xf0)] }]);

    internal static (ValueModel Values, TypeOracle Oracle, MachineFunction Function, MethodRef Method) Analyze(FoldedCallChecks.Fixture f, MethodDef caller, Block[] blocks)
    {
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Renumber();
        var facts = f.BuildFacts([]);
        var values = ValueModel.Build(function, new ArgumentEnvironment());
        var method = new MethodRef(caller, [], []);
        return (values, new TypeOracle(f.Types, facts, method, c => new(c, [], null), values), function, method);
    }

    /// <summary>
    /// 一个标志接连经过几十个合流：每一层的来源只有常量和上一层，都求不出类型。问一次最多把整串算一遍；每问一次都从头再算，层数一多就算不完。
    /// 循环里的一串绕回开头那一个，途中得到的“求不出”只是暂时的，在开头那个求完之前也要能留用。
    /// </summary>
    private static void ChainedMerges(Assertions check)
    {
        const int count = 48;
        foreach (var looped in new[] { false, true })
        {
            var f = new FoldedCallChecks.Fixture();
            var caller = f.AddMethod(f.AddType("Tests.dll", "Chained", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000940, f.Param("place", new ByRefRef(f.Int64)), f.Param("x", f.Int64));
            Variable Flag(int level) => new(Storage.Gpr(20), level + 2);
            Variable One(int level) => new(Storage.Gpr(21), level + 2);
            var last = Flag(count);
            var blocks = new List<Block> { new(0) { Statements = [new Define(0, Flag(-1), Expr.C(0, 64)), new Jump(0, 8)] } };
            blocks.Add(new(8) { Statements = [new Phi(8, Flag(0), looped ? [Flag(-1), last] : [Flag(-1)]), new Jump(8, 16)] });
            for (var level = 1; level <= count; level++)
            {
                var at = (ulong)level * 16;
                blocks.Add(new(at) { Statements = [new Branch(at, new Compare(Cond.Eq, Argument(1), Expr.C((ulong)level, 64)), at + 4, at + 8)] });
                blocks.Add(new(at + 4) { Statements = [new Define(at + 4, One(level), Expr.C(1, 64)), new Jump(at + 4, at + 8)] });
                blocks.Add(new(at + 8) { Statements = [new Phi(at + 8, Flag(level), [Flag(level - 1), One(level)]), new Jump(at + 8, at + 16)] });
            }
            var end = (ulong)(count + 1) * 16;
            var store = new Store(end, Argument(0), new Use(last, 64));
            blocks.Add(new(end) { Statements = [store, looped ? new Branch(end, new Compare(Cond.Eq, Argument(1), Expr.C(0, 64)), 8, end + 4) : new Jump(end, end + 4)] });
            blocks.Add(new(end + 4) { Statements = [new Return(end + 4)] });
            Link(blocks);
            var (values, oracle, _, _) = Analyze(f, caller, [.. blocks]);
            var flag = values.Operands(store)[1];
            var chain = 0;
            for (var at = SymTable.Resolve(flag); at is PhiSym { Sources: [{ } previous, ..] } && chain < count; at = SymTable.Resolve(previous)) chain++;
            check.Equal(count, chain, "用例里的一串合流没有被化简掉");
            var solved = Task.Run(() => oracle.TypeOf(flag));
            check.True(solved.Wait(TimeSpan.FromSeconds(20)) && solved.Result is null, looped ? "循环里一串求不出类型的合流值，每个只算一遍" : "一串求不出类型的合流值，每个只算一遍");
        }
    }

    private static void Link(IReadOnlyList<Block> blocks)
    {
        var starts = blocks.ToDictionary(b => b.Start);
        foreach (var block in blocks)
            foreach (var target in block.Statements[^1] switch { Jump jump => [jump.Target], Branch branch => new[] { branch.Target, branch.Fallthrough }, _ => [] })
                MachineFunction.AddEdge(block, starts[target]);
    }

    /// <summary>
    /// 许多循环互相嵌套、交错，一个标志经过每个循环头：合流互相引用成一张网，都求不出类型。
    /// 网里的“求不出”依赖外面好几层，里面一层求完就丢掉的话，换一条路走到时又要重算，仍然层层相乘。
    /// </summary>
    private static void DenseMerges(Assertions check)
    {
        const int count = 200;
        var f = new FoldedCallChecks.Fixture();
        var caller = f.AddMethod(f.AddType("Tests.dll", "Dense", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000942, f.Param("place", new ByRefRef(f.Int64)), f.Param("x", f.Int64));
        static ulong At(int level) => (ulong)level * 16;
        Variable Flag(int level) => new(Storage.Gpr(20), level + 2);
        Variable Seed(int level) => new(Storage.Gpr(21), level + 2);
        // 第 i 块跳回前面第 i*7%41 块：来源是两条入边上的标志，常量只从开头进来。
        var blocks = new List<Block> { new(0) { Statements = [new Define(0, Seed(0), Expr.C(0, 64)), new Define(1, Seed(1), Expr.C(1, 64)), new Branch(2, new Compare(Cond.Eq, Argument(1), Expr.C(0, 64)), At(1), At(2))] } };
        for (var level = 1; level < count; level++)
            blocks.Add(new(At(level)) { Statements = [new Branch(At(level) + 2, new Compare(Cond.Eq, Argument(1), Expr.C((ulong)level, 64)), At(Math.Max(1, level - 1 - level * 7 % 41)), At(level + 1))] });
        var store = new Store(At(count), Argument(0), new Use(Flag(count), 64));
        blocks.Add(new(At(count)) { Statements = [store, new Return(At(count) + 2)] });
        Link(blocks);
        for (var level = 1; level <= count; level++)
            blocks[level].Statements.Insert(0, new Phi(At(level), Flag(level), [.. blocks[level].Predecessors.Select(p => p.Start == 0 ? Seed(level - 1) : Flag((int)(p.Start / 16)))]));
        var (values, oracle, _, _) = Analyze(f, caller, [.. blocks]);
        var merges = values.Syms.Phis.Where(p => p.Forward is null).ToArray();
        check.True(merges.Length > count / 2, "用例里的合流网没有被化简掉");
        var solved = Task.Run(() => merges.All(p => oracle.TypeOf(p) is null));
        check.True(solved.Wait(TimeSpan.FromSeconds(20)) && solved.Result, "互相引用成网的合流值求不出类型时，每个只算有限几遍");
    }

    /// <summary>循环头的来源先是循环里的合流、后是实参：求循环头的途中问到的里面那个合流还求不出，循环头有了类型以后就不能再这么回答。</summary>
    private static void LateResult(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var type = new DefinitionRef(f.AddType("Tests.dll", "Late", TypeAttributes.Public), []);
        var caller = f.AddMethod(f.AddType("Tests.dll", "Loop", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000943, f.Param("item", type), f.Param("x", f.Int64));
        static Variable In(int register) => new(Storage.Gpr(register), 2);
        var (given, head, none, inner) = (In(19), In(20), In(21), In(22));
        Block[] blocks =
        [
            new(0) { Statements = [new Define(0, none, Expr.C(0, 64)), new Branch(1, new Compare(Cond.Eq, Argument(1), Expr.C(0, 64)), 0x20, 0x8)] },
            new(0x8) { Statements = [new Define(0x8, given, Argument(0)), new Jump(0x9, 0x10)] },
            new(0x20) { Statements = [new Phi(0x20, inner, [none, head]), new Branch(0x21, new Compare(Cond.Eq, Argument(1), Expr.C(1, 64)), 0x10, 0x30)] },
            new(0x10) { Statements = [new Phi(0x10, head, [inner, given]), new Jump(0x11, 0x20)] },
            new(0x30) { Statements = [new Return(0x30)] },
        ];
        Link(blocks.OrderBy(b => b.Start == 0x8).ToArray());
        var (values, oracle, _, _) = Analyze(f, caller, blocks);
        PhiSym At(ulong start) => values.Syms.Phis.Single(p => p.Forward is null && p.Block.Start == start);
        check.True(SymTable.Resolve(At(0x10).Sources[0]!) == At(0x20), "循环头先看循环里的合流");
        check.True(type.Equals(oracle.TypeOf(At(0x10))) && type.Equals(oracle.TypeOf(At(0x20))), "外层有了类型以后，依赖它的“求不出”不再留用");
    }

    /// <summary>
    /// 找游标的途中问到用这个游标的合流：游标还没找出来，合流的一路先当作没有位置。这个“求不出”不能留到游标找出来以后，
    /// 那时两路都是数组元素的地址。
    /// </summary>
    private static void SearchedCursor(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var caller = f.AddMethod(f.AddType("Tests.dll", "Walk", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000941,
            f.Param("items", new ArrayRef(f.Int64, 1) { IsVector = true }), f.Param("other", new ByRefRef(f.Int64)), f.Param("n", f.Int64));
        static Variable In(int register) => new(Storage.Gpr(register), 2);
        static Expr Of(Variable variable) => new Use(variable, 64);
        static Compare When(ulong value) => new(Cond.Eq, Argument(2), Expr.C(value, 64));
        var (first, items, next, start, cursor, stepped, taken, second, place) = (In(19), In(20), In(21), In(22), In(23), In(24), In(25), In(26), In(27));
        var store = new Store(0x51, Of(place), Expr.C(1, 64));
        Block[] blocks =
        [
            new(0) { Statements = [new Define(0, first, Argument(0)), new Jump(1, 0x10)] },
            new(0x10) { Statements = [new Phi(0x10, items, [first, next]), new Define(0x11, start, Plus(Of(items), 0x24)), new Jump(0x12, 0x20)] },
            new(0x20) { Statements = [new Phi(0x20, cursor, [start, stepped]), new Define(0x21, stepped, Plus(Of(cursor), 8)), new Branch(0x22, When(0), 0x20, 0x30)] },
            new(0x30) { Statements = [new Define(0x30, taken, Plus(Of(cursor), 4)), new Define(0x31, second, Argument(1)), new Branch(0x32, When(1), 0x40, 0x48)] },
            new(0x40) { Statements = [new Jump(0x40, 0x50)] },
            new(0x48) { Statements = [new Jump(0x48, 0x50)] },
            new(0x50) { Statements = [new Phi(0x50, place, [taken, second]), store, new Define(0x52, next, new Load(Of(place), 64)), new Branch(0x53, When(2), 0x10, 0x60)] },
            new(0x60) { Statements = [new Return(0x60)] },
        ];
        Link(blocks);
        var (values, oracle, _, _) = Analyze(f, caller, blocks);
        var merged = (PhiSym)SymTable.Resolve(values.Operands(store)[0]);
        // 游标本身已由使用定为整数，问它的类型不会先去看来源；找游标要问数组，数组又经合流的读取问到这个合流。
        oracle.Use(values.Syms.Phis.Single(p => p.Forward is null && p.Block.Start == 0x20), f.Int64);
        oracle.Solve();
        check.True(oracle.Decompose(merged.Sources[0]!) is { Index: not null, Offset: 0x28, Scale: 8 }, "用例里的游标找得出来");
        check.True(oracle.TypeOf(merged) is ByRefRef { Element: var element } && element.Equals(f.Int64), "找游标途中问到的合流，游标找出来之后重新求");
    }

    /// <summary>元素大小不是 2 的幂时，下标的倍数由几次相加凑成：x*7 编成 (x + x*2) + x*4，再乘 8 是 56 字节的元素。</summary>
    private static void Multiples(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var element = f.AddType("Tests.dll", "Wide", TypeAttributes.Public, valueType: true);
        element.Size = 56;
        element.Fields = [.. Enumerable.Range(0, 7).Select(i => new FieldDef { Index = i, Owner = element, Name = $"F{i}", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = i * 8 })];
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var caller = f.AddMethod(host, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000500,
            f.Param("items", new ArrayRef(new DefinitionRef(element, []), 1) { IsVector = true }), f.Param("x", f.Int64), f.Param("y", f.Int64));
        var (x, y) = (Argument(1), Argument(2));
        Location? At(Expr multiple)
        {
            var (values, oracle, _, _) = Analyze(f, caller, new Store(0x10, Plus(Argument(0), Plus(Times(multiple, 8), 0x20 + 8)), Expr.C(0, 64)));
            var location = oracle.Locate(values.Operands(values.Function.EntryBlock.Statements[0])[0], 64);
            return location is { Kind: LocationKind.Element } && ReferenceEquals(location.Index, values.Syms.Arg(1, 64)) ? location : null;
        }
        check.True(At(Plus(Plus(x, Times(x, 2)), Times(x, 4))) is { Path: [{ Field.Name: "F1" }] }, "下标的倍数由几次相加凑成时逐层归并");
        check.True(At(Plus(Times(x, 4), Plus(Times(x, 2), x))) is not null, "几个倍数相加的次序不影响归并");
        check.True(At(Plus(Plus(y, Times(x, 2)), Times(x, 4))) is null && At(Plus(Plus(x, Times(y, 2)), Times(x, 4))) is null, "反例：混入另一个下标时不能归并");
        check.True(At(Plus(Plus(x, Times(x, 2)), Times(x, 2))) is null, "反例：倍数之和与元素大小不符时不是整元素的下标");

        // 移位时高位已经移出，归并之后要补回来：下标是负数时，截掉高位的值不是原来的下标。
        static Expr Shifted(Expr a, int bits) => new Binary(BinOp.Shl, a, Expr.C((ulong)bits, 64), 64);
        var pointed = f.AddMethod(host, "Pointed", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000510, f.Param("items", new PointerRef(f.Int64)), f.Param("x", f.Int64), f.Param("y", f.Int64));
        // 写入 p + multiple * 8，下标取 -1 与另一个负数时算出的字节偏移。
        (long, long)? Offsets(Expr multiple)
        {
            var (values, oracle, _, _) = Analyze(f, pointed, new Store(0x10, Plus(Argument(0), Shifted(multiple, 3)), Expr.C(0, 64)));
            if (oracle.Locate(values.Operands(values.Function.EntryBlock.Statements[0])[0], 64) is not { Kind: LocationKind.Reference, Index: { } element }) return null;
            return unchecked((Of(element, -1) * 8, Of(element, -12345) * 8));
        }
        // 第 1、2 个形参取 x、y 时的值。
        static long Of(Sym sym, long x, long y = 0)
        {
            ulong Bits(Sym part) => SymTable.Resolve(part) is var resolved ? Expr.Mask(resolved.Width) & resolved switch
            {
                ArgSym { Index: 1 } => (ulong)x, ArgSym { Index: 2 } => (ulong)y, ConstSym c => c.Value,
                SliceSym slice => Bits(slice.Base) >> slice.Low,
                ConcatSym concat => concat.Parts.Aggregate((Value: 0UL, Bit: 0), (sum, piece) => (sum.Value | Bits(piece) << sum.Bit, sum.Bit + piece.Width)).Value,
                OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [var narrow] } => (ulong)((long)(Bits(narrow) << 64 - narrow.Width) >> 64 - narrow.Width),
                OpSym { Op: { Kind: OperatorKind.Binary, Binary: var op }, Args: [var a, var b] } => op switch { BinOp.Add => Bits(a) + Bits(b), BinOp.Sub => Bits(a) - Bits(b), BinOp.Mul => Bits(a) * Bits(b), _ => throw new NotSupportedException(op.ToString()) },
                _ => throw new NotSupportedException(resolved.ToString()),
            } : 0;
            return unchecked((long)Bits(sym));
        }
        check.Equal((-168L, -12345L * 168), Offsets(Plus(Plus(Shifted(x, 4), x), Times(x, 4))), "x*21 编成 ((x<<4)+x)+x*4、移位在最左时，负的下标不能丢掉高位");
        check.Equal((-168L, -12345L * 168), Offsets(Plus(Plus(x, Shifted(x, 4)), Shifted(x, 2))), "移位不在最左时也一样");
        check.Equal((-24L, -12345L * 24), Offsets(Plus(x, Shifted(x, 1))), "两项的倍数同样");
        // 两个倍数分开加在地址上：x*8 + x*4 的步长是 12，两项各自移位。
        var (halves, spaced) = (new PointerRef(f.Int32), f.AddMethod(host, "Spaced", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000511, f.Param("items", new PointerRef(f.Int32)), f.Param("x", f.Int64)));
        var (parts, spacing, _, _) = Analyze(f, spaced, new Store(0x10, Plus(Plus(Argument(0), Shifted(x, 3)), Shifted(x, 2)), Expr.C(0, 32)));
        check.True(parts.Operands(parts.Function.EntryBlock.Statements[0])[0] is var spread && spacing.Decompose(spread) is { Scale: 12, Index: { } full } && ReferenceEquals(full, parts.Syms.Arg(1, 64)), "同一下标的两个倍数分开相加时，下标是没有截断的那个值");

        // 两个下标合成一个和：a[i + j]，i 为负时和仍可能在界内。
        var summed = f.AddMethod(host, "Summed", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000512, f.Param("items", new ArrayRef(f.Int64, 1) { IsVector = true }), f.Param("x", f.Int64), f.Param("y", f.Int64));
        var (sums, adding, _, _) = Analyze(f, summed, new Store(0x10, Plus(Plus(Plus(Argument(0), 0x20), Shifted(x, 3)), Shifted(y, 3)), Expr.C(0, 64)));
        check.True(adding.Locate(sums.Operands(sums.Function.EntryBlock.Statements[0])[0], 64) is { Kind: LocationKind.Element, Index: { } sum }
            && ReferenceEquals(sum, sums.Syms.Binary(BinOp.Add, sums.Syms.Arg(1, 64), sums.Syms.Arg(2, 64), 64)), "两个下标相加时用没有截断的值，一项为负时和不变");
        // 移位之前本身是一次相减，移出的高位补不回来：在界内时它们都与符号位相同。
        var (differences, subtracting, _, _) = Analyze(f, summed, new Store(0x10, Plus(Plus(Plus(Argument(0), 0x20), Shifted(new Binary(BinOp.Sub, x, y, 64), 3)), Shifted(y, 3)), Expr.C(0, 64)));
        check.True(subtracting.Locate(differences.Operands(differences.Function.EntryBlock.Statements[0])[0], 64) is { Kind: LocationKind.Element, Index: { } difference } && Of(difference, 2, 5) == 2, "移位前是一次相减、差为负时，与另一个下标相加的和不变");
    }

    /// <summary>a[(int)x] 用截断之后的值作下标，a[x] 用完整的 64 位；边界检查都只比较低 32 位。</summary>
    private static void TruncatedIndex(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var caller = f.AddMethod(host, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000501,
            f.Param("items", new ArrayRef(f.Int64, 1) { IsVector = true }), f.Param("x", f.Int64), f.Param("other", f.Int64));
        var x = Argument(1);
        Expr Low(Expr e) => new Cpp2CS.Ir.Convert(ConvKind.Truncate, e, 32);
        Expr Signed(Expr e) => new Cpp2CS.Ir.Convert(ConvKind.SignExtend, e, 64);
        var length = new Variable(Storage.Gpr(8), 1);
        // 元素访问用 used，越界检查用 position。
        bool Absorbed(Expr used, Expr position)
        {
            var (values, oracle, function, method) = Analyze(f, caller,
                new Define(0x10, length, new Load(Plus(Argument(0), 0x18), 32)),
                new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.BoundsCheck, null), Sources = [Storage.Gpr(1), Storage.Gpr(2)], Arguments = [position, new Use(length, 32)] },
                new Store(0x18, Plus(Plus(Argument(0), 0x20), Times(used, 8)), Expr.C(0, 64)));
            var operands = values.Operands(function.EntryBlock.Statements[1]);
            return new EffectAnalysis(values, oracle, method, [], function.Blocks).BoundsAbsorbed(function.EntryBlock, 2, operands[1], operands[2]);
        }
        check.True(Absorbed(Signed(Low(x)), Low(x)), "按截断后的下标访问元素时，同一截断值的越界检查由访问自带");
        check.True(Absorbed(x, Low(x)), "按 64 位下标访问元素时，只看低 32 位的检查仍由访问自带");
        check.True(!Absorbed(Signed(Low(x)), x), "反例：检查看完整的 64 位而元素只用低 32 位时，越界的情形不同");
        check.True(!Absorbed(Signed(Low(Argument(2))), Low(x)) && !Absorbed(Argument(2), Low(x)), "反例：检查的是另一个下标");

        // 单独写出的检查按机器比较的宽度写。
        f.AddMethod(f.AddType("mscorlib.dll", "IndexOutOfRangeException", TypeAttributes.Public, ns: "System"), ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000506);
        (ManagedValue? Condition, int Holes) Written(Expr position, Expr limit)
        {
            var (statements, holes) = Lowered(f, caller, new Define(0x10, length, new Load(Plus(Argument(0), 0x18), 32)),
                new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.BoundsCheck, null), Sources = [Storage.Gpr(1), Storage.Gpr(2)], Arguments = [position, limit] },
                new Store(0x18, Plus(Plus(Argument(0), 0x20), Times(Signed(Low(x)), 8)), Expr.C(0, 64)));
            return (statements.OfType<ManagedCheck>().SingleOrDefault()?.Condition, holes);
        }
        var narrow = new Use(length, 32);
        check.True(Written(x, new Cpp2CS.Ir.Convert(ConvKind.ZeroExtend, narrow, 64)) is (ComparisonValue { Condition: Cond.Uge, Left: ArgumentValue { Index: 1, Width: 64 }, Right.Width: 64 }, 0), "检查看完整的 64 位时，写出的比较也是 64 位");
        check.True(Written(x, narrow) is (null, 1), "反例：两边宽度不同时留洞，不截断");
    }

    /// <summary>复制结构体字段时，第一次写入可以一次搬过几个成员。</summary>
    private static void SpanningLeader(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        const int header = TypeLayout.ObjectHeaderSize;
        FieldDef Field(TypeDef owner, int index, TypeRef type, int offset, FieldAttributes access) => new() { Index = index, Owner = owner, Name = $"F{index}", Type = type, Attributes = access, Offset = offset };
        TypeDef Package(string name, FieldAttributes access)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
            type.Size = 24;
            type.Fields = [Field(type, 0, f.Object, 0, access), Field(type, 1, f.Object, 8, access), Field(type, 2, f.Int64, 16, access)];
            return type;
        }
        int Whole(FieldAttributes access, int first = 128, long at = 0, bool rest = true)
        {
            var package = Package($"Package{access}{first}{at}{rest}", access);
            var host = f.AddType("Tests.dll", $"Host{access}{first}{at}{rest}", TypeAttributes.Public);
            host.Size = 48;
            host.Fields = [Field(host, 0, f.Int64, 0, FieldAttributes.Public), Field(host, 1, new DefinitionRef(package, []), 8, FieldAttributes.Public), Field(host, 2, f.Int64, 32, FieldAttributes.Public), Field(host, 3, f.Int64, 40, FieldAttributes.Public)];
            var caller = f.AddMethod(f.AddType("Tests.dll", $"Other{access}{first}{at}{rest}", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000502,
                f.Param("target", new DefinitionRef(host, [])), f.Param("source", new ByRefRef(new DefinitionRef(package, []))));
            var (low, high) = (new Variable(Storage.Vec(0), 1), new Variable(Storage.Vec(1), 1));
            var leader = new Store(0x18, Plus(Argument(0), header + 8 + at), new Use(low, first));
            // 中间夹着同一对象另一个字段的写入，只能按区域合并。
            Stmt[] writes = [leader, new Store(0x1c, Plus(Argument(0), header + 32), Expr.C(1, 64)), .. rest ? [new Store(0x20, Plus(Argument(0), header + 8 + first / 8), new Use(high, 192 - first))] : Array.Empty<Stmt>()];
            var (_, oracle, _, _) = Analyze(f, caller, [new Define(0x10, low, new Load(Argument(1), first)), new Define(0x14, high, new Load(Plus(Argument(1), first / 8), 192 - first)), .. writes]);
            return oracle.StoreGroupOf(leader) switch
            {
                null => 0,
                { Target: { Path: [{ Field.Name: "F1" }], Type: DefinitionRef { Definition: var type } } } group when type == package => group.Members.Count,
                _ => -1,
            };
        }
        check.True(Whole(FieldAttributes.Private) == 2, "第一次写入跨过几个成员时，仍合成整个结构体字段的赋值");
        check.True(Whole(FieldAttributes.Private, first: 64) == 2, "第一次写入正好是一个成员时照旧合并");
        check.True(Whole(FieldAttributes.Private, rest: false) == 0, "反例：没有写满整个结构体时不合并");
        check.True(Whole(FieldAttributes.Public) == 0, "反例：成员都能直接访问时逐个字段写出");
        check.True(Whole(FieldAttributes.Private, at: -8) == 0, "反例：第一次写入从结构体之前开始时不合并");

        // 位置本身就是这个结构体，从另一处分两次搬来，末尾的填充不写。
        int Direct(FieldAttributes access, bool rest = true, bool copied = true)
        {
            var view = f.AddType("Tests.dll", $"View{access}{rest}{copied}", TypeAttributes.Public, valueType: true);
            view.Size = 16;
            view.Fields = [Field(view, 0, f.Object, 0, access), Field(view, 1, f.Int32, 8, access)];
            var place = new ByRefRef(new DefinitionRef(view, []));
            var caller = f.AddMethod(f.AddType("Tests.dll", $"Direct{access}{rest}{copied}", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000503,
                f.Param("target", place), f.Param("source", place), f.Param("item", f.Object), f.Param("count", f.Int32));
            var (low, high) = (new Variable(Storage.Temp(40), 1), new Variable(Storage.Temp(41), 1));
            var leader = new Store(0x18, Argument(0), copied ? new Use(low, 64) : Argument(2));
            var (_, oracle, _, _) = Analyze(f, caller, [new Define(0x10, low, new Load(Argument(1), 64)), new Define(0x14, high, new Load(Plus(Argument(1), 8), 32)), leader,
                .. rest ? [new Store(0x1c, Plus(Argument(0), 8), copied ? new Use(high, 32) : new Use(new Variable(Storage.Gpr(3), 0), 32))] : Array.Empty<Stmt>()]);
            return oracle.StoreGroupOf(leader) is { Target.Type: DefinitionRef { Definition: var type } } group && type == view ? group.Members.Count : 0;
        }
        check.True(Direct(FieldAttributes.Private) == 2, "写满引用所指的整个结构体（填充不计），内容整个来自另一处：合成一次赋值");
        check.True(Direct(FieldAttributes.Private, rest: false) == 0 && Direct(FieldAttributes.Public) == 0, "反例：没有写满、或成员都能直接访问时不合并");
        check.True(Direct(FieldAttributes.Private, copied: false) == 0, "反例：各成员是分别算出来的，那是内联的构造函数写的，留给折回");
    }

    private static FieldDef Member(TypeDef owner, int index, TypeRef type, int offset, FieldAttributes access = FieldAttributes.Public) =>
        new() { Index = index, Owner = owner, Name = $"F{index}", Type = type, Attributes = access, Offset = offset };

    /// <summary>按完整流程写出方法体，返回各语句与洞的个数。</summary>
    internal static (ManagedStatement[] Statements, int Holes) Lowered(FoldedCallChecks.Fixture f, MethodDef caller, params Stmt[] statements) =>
        Lowered(f, caller, [new Block(0) { End = 0x100, Statements = [.. statements, new Return(0xf0)] }]) is var (blocks, holes) ? ([.. blocks.SelectMany(b => b.Statements)], holes) : default;

    internal static (IReadOnlyList<ManagedBlock> Blocks, int Holes) Lowered(FoldedCallChecks.Fixture f, MethodDef caller, Block[] blocks, Func<MethodRef, MethodRecoveryResult?>? template = null, Cell[]? cells = null)
    {
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Renumber();
        var facts = f.BuildFacts([]);
        var method = new MethodRef(caller, [], []);
        var signature = facts.Abi.Machine(method, out _)!;
        var environment = new MethodEnvironment(method, signature, new CallShapes(facts, facts.Abi, (_, _) => false)) { Layout = new(cells ?? []) };
        var analysis = new MethodAnalysis(method, 0, signature, function, new(), environment.Layout, ValueModel.Build(function, environment)) { Environment = environment };
        var lowered = MethodDecompiler.Lower(analysis, f.Types, facts, template ?? (_ => null), template ?? (_ => null));
        return (lowered.Body?.Blocks ?? [], lowered.Holes.Count);
    }

    /// <summary>对第一个字段调用时地址与外层结构体相同，接收者要写成字段的地址。</summary>
    private static void FirstField(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var token = 0x06000520u;
        TypeDef Structure(string name, TypeRef first)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
            type.Fields = [Member(type, 0, first, 0), Member(type, 1, f.Int64, 8)];
            type.Size = 16;
            return type;
        }
        var choice = f.AddType("Tests.dll", "Choice", TypeAttributes.Public, isEnum: true);
        choice.Size = 4;
        choice.Fields = [Member(choice, 0, f.Int32, 0)];
        // 经 ref 实参收到外层结构体，对 method 调用；返回写出的各地址指向的字段名。
        string[] Addressed(TypeDef outer, MethodDef method)
        {
            var caller = f.AddMethod(f.AddType("Tests.dll", $"Host{token}", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, token++, f.Param("value", new ByRefRef(new DefinitionRef(outer, []))));
            var call = new Call(0x10, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(method, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [Argument(0), Expr.C(0, 64)] };
            var (statements, holes) = Lowered(f, caller, call);
            return holes > 0 ? ["洞"] : [.. statements.SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<AddressValue>().Select(a => a.Target).OfType<FieldValue>().Select(v => v.Field.Field.Name)];
        }
        var inner = Structure("Inner", f.Int32);
        var outer = Structure("Outer", new DefinitionRef(inner, []));
        var use = f.AddMethod(inner, "Use", MethodAttributes.Public, f.Void, token++);
        var hash = f.AddMethod(((DefinitionRef)f.Int32).Definition, "Hash", MethodAttributes.Public, f.Void, token++);
        check.True(Addressed(outer, f.AddMethod(outer, "Whole", MethodAttributes.Public, f.Void, token++)).Length == 0, "对外层结构体的调用直接用原来的引用");
        check.True(Addressed(Structure("Holder", new DefinitionRef(choice, [])), hash) is ["F0"], "枚举字段上调用整数的方法时写成字段的地址");
        check.True(Addressed(inner, hash) is ["F0"], "对第一个字段调用时写成字段的地址");
    }

    /// <summary>几次清零盖满外层结构体，其中一次属于内层结构体的写入组：外层剩下的字段也要写到。</summary>
    private static void ZeroedStructures(Assertions check)
    {
        const int header = TypeLayout.ObjectHeaderSize;
        // 对象依次是一个整数、外层结构体（内层 count 个整数，再加一个整数）、三个整数。
        // 返回每个字段最后一次写入的是不是零；没有写过的不在里面。
        Dictionary<string, bool> Written(int count, params (int At, int Width, bool Zero)[] writes)
        {
            var f = new FoldedCallChecks.Fixture();
            TypeDef Structure(string name, FieldAttributes access, params TypeRef[] fields)
            {
                var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
                var at = 0;
                type.Fields = [.. fields.Select((t, i) => { var member = Member(type, i, t, at, access); at += f.Types.Size(t); return member; })];
                type.Size = at;
                return type;
            }
            var inner = new DefinitionRef(Structure("Inner", FieldAttributes.Private, [.. Enumerable.Repeat(f.Int64, count)]), []);
            var outer = new DefinitionRef(Structure("Outer", FieldAttributes.Public, inner, f.Int64), []);
            var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
            var end = 16 + count * 8;
            host.Size = end + 24;
            host.Fields = [Member(host, 0, f.Int64, 0), Member(host, 1, outer, 8), .. Enumerable.Range(0, 3).Select(i => Member(host, 2 + i, f.Int64, end + i * 8))];
            var caller = f.AddMethod(f.AddType("Tests.dll", "Other", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000503, f.Param("target", new DefinitionRef(host, [])), f.Param("value", f.Int64));
            var (lowered, holes) = Lowered(f, caller, [.. writes.Select((w, i) => new Store(0x10 + (ulong)i * 4, Plus(Argument(0), header + w.At), w.Zero ? Expr.C(0, w.Width) : Argument(1)))]);
            var known = new Dictionary<string, bool>();
            string? Path(ManagedValue value) => value is AddressValue { Target: var target } ? Path(target) : value is not FieldValue { Field: var field, Receiver: var receiver } ? null
                : receiver is ArgumentValue ? field.Field.Name : Path(receiver) is { } outside ? $"{outside}.{field.Field.Name}" : null;
            foreach (var store in lowered.OfType<ManagedStore>())
            {
                if (Path(store.Target) is not { } path) continue;
                static bool Zero(ManagedValue value) => value is ConstantValue { Bits: 0 };
                // 组合出的结构体没有列出的叶子是零。
                if (store.Target.Type is DefinitionRef structure && f.Types.Kind(structure) == TypeKind.Struct)
                    foreach (var leaf in f.Types.Projections(structure))
                        known[path + string.Concat(leaf.Path.Select(p => "." + p.Field.Name))] = store.Value is ComposedValue composed && composed.Leaves.All(l => !l.Path.SequenceEqual(leaf.Path) || Zero(l.Value));
                else known[path] = Zero(store.Value);
            }
            if (holes > 0) known["洞"] = true;
            return known;
        }
        bool Zeroed(int count, params (int, int, bool)[] writes) => Written(count, writes) is var known
            && (known.ContainsKey("洞") || known.GetValueOrDefault("F1.F1") && Enumerable.Range(0, count).All(i => known.GetValueOrDefault($"F1.F0.F{i}")));
        check.True(Zeroed(3, (8, 128, true), (48, 64, true), (24, 64, true), (32, 128, true)), "内层由隔开的两次写入合成时，外层剩下的字段不能漏写");
        check.True(Zeroed(2, (8, 64, true), (16, 64, true), (40, 64, true), (24, 128, true)), "内层由相邻两次写入合成时也一样");
        check.True(Written(2, (8, 128, true), (24, 128, true)) is var direct && !direct.ContainsKey("洞") && Zeroed(2, (8, 128, true), (24, 128, true)), "外层由两次写入盖满、第二次跨出末尾时整体清零");
        // 内层的一个字段随后写了别的值：外层的清零不能盖掉它。
        var mixed = Written(2, (8, 64, true), (40, 64, true), (24, 128, true), (16, 64, false));
        check.True(mixed.ContainsKey("洞") || !mixed.GetValueOrDefault("F1.F0.F1", true) && mixed.GetValueOrDefault("F1.F0.F0") && mixed.GetValueOrDefault("F1.F1"), "反例：写入组里有不是零的值时，外层的清零不能盖掉它");
    }

    /// <summary>声明了大小的值类型（固定缓冲区只有首元素一个字段）：字段之后的字节也是内容，不是填充。</summary>
    private static void DeclaredSize(Assertions check)
    {
        const int header = TypeLayout.ObjectHeaderSize;
        int Members(bool declared, bool whole)
        {
            var f = new FoldedCallChecks.Fixture();
            var buffer = f.AddType("Tests.dll", "Buffer", TypeAttributes.Public, valueType: true, sized: declared);
            buffer.Size = 16;
            buffer.Fields = [Member(buffer, 0, f.Int64, 0)];
            var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public, valueType: true);
            holder.Size = 24;
            holder.Fields = [Member(holder, 0, new DefinitionRef(buffer, []), 0, FieldAttributes.Private), Member(holder, 1, f.Int64, 16, FieldAttributes.Private)];
            var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
            host.Size = 40;
            host.Fields = [Member(host, 0, new DefinitionRef(holder, []), 0), Member(host, 1, f.Int64, 24)];
            var caller = f.AddMethod(f.AddType("Tests.dll", "Other", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000504, f.Param("target", new DefinitionRef(host, [])), f.Param("value", f.Int64));
            var leader = new Store(0x10, Plus(Argument(0), header), Argument(1));
            var (_, oracle, _, _) = Analyze(f, caller, [leader, new Store(0x14, Plus(Argument(0), header + 24), Expr.C(1, 64)),
                .. whole ? [new Store(0x18, Plus(Argument(0), header + 8), Argument(1))] : Array.Empty<Stmt>(), new Store(0x1c, Plus(Argument(0), header + 16), Argument(1))]);
            return oracle.StoreGroupOf(leader)?.Members.Count ?? 0;
        }
        check.True(Members(declared: false, whole: false) == 2, "没有写的字节是对齐留下的填充时合成整体赋值");
        check.True(Members(declared: true, whole: false) == 0, "反例：只写固定缓冲区的首元素时，不能合成整体赋值把其余元素清零");
        check.True(Members(declared: true, whole: true) == 3, "固定缓冲区全部写到时照旧合成整体赋值");
    }

    /// <summary>Span 的索引器内联之后：ByReference 里的引用加上下标乘元素大小，读出整个元素或其中的字段。</summary>
    private static void ReferentElements(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        FieldDef Field(TypeDef owner, int index, string name, TypeRef type, int offset) => new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = FieldAttributes.Public, Offset = offset };
        // 元素里第 4 到 7 字节是填充。
        var item = f.AddType("Tests.dll", "Item", TypeAttributes.Public, valueType: true);
        item.Size = 32;
        item.BaseType = null; // 夹具里的 ValueType 没有布局，算不出哪些字节是填充
        item.Fields = [Field(item, 0, "Kind", f.Int32, 0), Field(item, 1, "Label", f.Object, 8), Field(item, 2, "Low", f.Int64, 16), Field(item, 3, "High", f.Int64, 24)];
        var itemType = new DefinitionRef(item, []);
        TypeDef Holder(string name, string space)
        {
            var type = f.AddType("mscorlib.dll", name, TypeAttributes.Public, valueType: true, ns: space);
            type.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
            type.Size = 8;
            type.Fields = [Field(type, 0, "_value", new DefinitionRef(f.Model.Types.First(t => t.Name == "IntPtr"), []), 0)];
            f.AddMethod(type, "get_Value", MethodAttributes.Public, new ByRefRef(new GenericParameterRef("T", false, 0) { Parameter = type.GenericParameters[0] }), 0x06000510);
            return type;
        }
        TypeRef View(string name, TypeDef holder, TypeRef element)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
            type.Size = 16;
            type.Fields = [Field(type, 0, "Pointer", new DefinitionRef(holder, [element]), 0), Field(type, 1, "Length", f.Int32, 8)];
            return new ByRefRef(new DefinitionRef(type, []));
        }
        var reference = Holder("ByReference`1", "System");
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        MethodDef Caller(string name, TypeRef view, TypeRef returned) => f.AddMethod(host, name, MethodAttributes.Public | MethodAttributes.Static, returned, 0x06000511, f.Param("view", view), f.Param("x", f.Int64));
        var items = Caller("Items", View("Items", reference, itemType), f.Int64);
        var numbers = Caller("Numbers", View("Numbers", reference, f.Int64), f.Int64);
        var box = f.AddType("Tests.dll", "Box", TypeAttributes.Public);
        box.Size = 8;
        box.Fields = [Field(box, 0, "First", f.Int32, 0), Field(box, 1, "Second", f.Int32, 4)];
        var boxType = new DefinitionRef(box, []);
        var boxes = Caller("Boxes", View("Boxes", reference, boxType), f.Int64);
        var foreign = Caller("Foreign", View("Foreign", Holder("ByReference`1", "Tests"), itemType), f.Int64);
        var (pointer, x) = (new Variable(Storage.Gpr(9), 1), Argument(1));
        var start = new Use(pointer, 64);
        (Location? Location, TypeOracle Oracle, Sym Address, SymTable Syms) At(MethodDef caller, Expr address, int width = 64)
        {
            var (values, oracle, function, _) = Analyze(f, caller, new Define(0x10, pointer, new Load(Argument(0), 64)), new Store(0x14, address, Expr.C(0, width)));
            var at = values.Operands(function.EntryBlock.Statements[1])[0];
            return (oracle.Locate(at, width), oracle, at, values.Syms);
        }
        bool Item(MethodDef caller, Expr address, string? field, Func<SymTable, Sym?> index, int width = 64)
        {
            var (location, _, _, syms) = At(caller, address, width);
            return location is { Kind: LocationKind.Reference, Through: ByRefRef { Element: var through } } && through == itemType
                && (field is null ? location.Path.Count == 0 && location.Type == itemType : location.Path is [{ Field.Name: var name }] && name == field)
                && ReferenceEquals(location.Index, index(syms)) && location.Strided == (location.Index is not null) && Equals(location.Element, location.Index is not null ? itemType : null);
        }
        Sym? None(SymTable syms) => null;
        Sym? X(SymTable syms) => syms.Arg(1, 64);
        check.True(Item(items, Plus(start, Plus(Times(x, 32), 8)), "Label", X) && Item(items, Plus(Times(x, 32), Plus(start, 8)), "Label", X), "引用加下标乘元素大小：定位到第 x 个元素的字段，相加的次序不影响");
        check.True(Item(items, Plus(start, Times(x, 32)), null, X, 256) && Item(items, start, null, None, 256), "一次读写整个元素");
        check.True(Item(items, Plus(start, 24), "High", None) && Item(items, Plus(start, 72), "Label", s => s.Const(2, 64)), "常量偏移含整数个元素时折成下标");
        check.True(Item(items, Plus(start, Plus(Times(x, 32), 72)), "Label", s => s.Binary(BinOp.Add, s.Arg(1, 64), s.Const(2, 64), 64)), "下标与整数个元素的常量偏移相加");
        check.True(Item(items, Plus(start, Plus(Times(x, 64), 8)), "Label", s => s.Binary(BinOp.Mul, s.Arg(1, 64), s.Const(2, 64), 64)), "步长是元素大小的整倍数时，倍数归到下标");
        check.True(At(numbers, Plus(start, Times(x, 8))).Location is { Strided: true, Path.Count: 0, Type: var number } && number == f.Int64, "元素是标量时同样按下标定位");
        check.True(At(items, Plus(start, Plus(Times(x, 8), 8))).Location is null && At(numbers, Plus(start, Times(x, 8)), 32).Location is null, "反例：步长不是元素大小的整倍数、或只访问标量的一部分时不定位");
        check.True(At(boxes, Plus(start, Times(x, 8))).Location is { Strided: true, Type: var single } && single == boxType && At(boxes, Plus(start, 4), 32).Location is null, "反例：元素是引用时，偏移不能落进它所指的对象");
        check.True(At(foreign, Plus(start, Plus(Times(x, 32), 8))).Location is null, "反例：别处同名的类型不是装着引用的那个");

        // 按 16 字节搬运时跨过两个字段和中间的填充。
        var (whole, oracle, address, _) = At(items, Plus(start, Times(x, 32)), 128);
        check.True(whole is null && oracle.Split(address, 128) is [{ Bit: 0, Leaf.Path: [{ Field.Name: "Kind" }] }, { Bit: 64, Leaf.Path: [{ Field.Name: "Label" }] }], "跨几个字段的读取按元素的布局拆开，填充不算");

        // 两条路径上不同元素的同一个字段合流之后，仍是那个字段的地址。
        TypeRef? Merged(uint stride)
        {
            var (left, right, merged) = (new Variable(Storage.Gpr(11), 1), new Variable(Storage.Gpr(11), 2), new Variable(Storage.Gpr(11), 3));
            var head = new Block(0) { End = 0x20, Statements = [new Define(0x10, pointer, new Load(Argument(0), 64)), new Branch(0x1c, new Compare(Cond.Eq, x, Expr.C(0, 64)), 0x20, 0x30)] };
            var (yes, no) = (new Block(0x20) { End = 0x30, Statements = [new Define(0x20, left, Plus(start, Plus(Times(x, stride), 8))), new Jump(0x24, 0x40)] }, new Block(0x30) { End = 0x40, Statements = [new Define(0x30, right, Plus(start, 8)), new Jump(0x34, 0x40)] });
            var join = new Block(0x40) { End = 0x50, Statements = [new Phi(0x40, merged, [left, right]), new Store(0x44, new Use(merged, 64), Expr.C(0, 64)), new Return(0x48)] };
            MachineFunction.AddEdge(head, yes); MachineFunction.AddEdge(head, no); MachineFunction.AddEdge(yes, join); MachineFunction.AddEdge(no, join);
            var (values, oracle, _, _) = Analyze(f, items, [head, yes, no, join]);
            return oracle.TypeOf(values.Operands(join.Statements[1])[0]);
        }
        check.True(Merged(32) is ByRefRef { Element: var labelled } && labelled == f.Object && Merged(8) is not ByRefRef, "两路元素地址合流之后是同一个字段的引用，步长不符时不是");

        // 写出：引用经 Value 取得，再按下标步进；字段本身声明成 IntPtr，不能当引用用。
        ManagedStatement[] Lower(MethodDef caller, params Stmt[] statements)
        {
            var (_, _, body, method) = Analyze(f, caller, [new Define(0x10, pointer, new Load(Argument(0), 64)), .. statements]);
            var facts = f.BuildFacts([]);
            var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
            var built = ValueModel.Build(body, environment);
            var builtOracle = new TypeOracle(f.Types, facts, method, environment.Shape, built);
            var analysis = new MethodAnalysis(method, 0, environment.Signature, body, new(), new([]), built) { Environment = environment };
            var evidence = new InlineEvidence(f.Types, method, _ => null);
            var lowered = BodyBuilder.Build(analysis, builtOracle, new TypeUseAnalysis(analysis, builtOracle).Run(), evidence, new InlineProof(f.Types, method, _ => null, evidence));
            return [.. (lowered.Body?.Blocks ?? []).SelectMany(b => b.Statements)];
        }
        var loaded = new Variable(Storage.Gpr(10), 1);
        var read = Lower(items, new Define(0x14, loaded, new Load(Plus(start, Plus(Times(x, 32), 16)), 64)), new Store(0x18, new Load(Argument(0), 64), new Use(loaded, 64)))
            .SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<FieldValue>().FirstOrDefault(v => v.Field.Field.Name == "Low");
        check.True(read is { Receiver: IndirectValue { Type: var target, Address: PointerOffsetValue { Pointer: FieldValue { Type: ByRefRef { Element: var held }, Accessor.Method.Method.Name: "get_Value" }, Offset: BinaryValue { Op: BinOp.Mul } } } }
            && target == itemType && held == itemType, "读取元素的字段写成经 Value 取得的引用加下标步长");

        // 整个元素的写入拆成逐个字段（字段不可访问，又没有构造函数能证明）：每一处的步长都是元素的大小，不是字段的大小。
        var pair = f.AddType("Tests.dll", "Pair", TypeAttributes.Public, valueType: true);
        pair.Size = 16;
        FieldDef Hidden(int index, string name, int offset) => new() { Index = index, Owner = pair, Name = name, Type = f.Int64, Attributes = FieldAttributes.Private, Offset = offset };
        pair.Fields = [Hidden(0, "first", 0), Hidden(1, "second", 8)];
        var pairType = new DefinitionRef(pair, []);
        var pairs = Caller("Pairs", View("Pairs", reference, pairType), f.Int64);
        var steps = Lower(pairs, new Store(0x14, Plus(start, Times(x, 16)), x), new Store(0x18, Plus(start, Plus(Times(x, 16), 8)), Expr.C(5, 64)))
            .OfType<ManagedStore>().Where(s => s.Target is FieldValue).Select(s => ManagedValues.Walk(s.Target).OfType<SizeOfValue>().Select(v => v.Target).ToArray()).ToArray();
        check.True(steps.Length == 2 && steps.All(s => s is [var stride] && stride.Equals(pairType)), "整个元素拆成逐个字段写入时，每一处都按元素的大小步进");
    }
}

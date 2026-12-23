using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Tests;

/// <summary>没有越界检查的数组元素访问：能引用到核心库的内部方法时按引用取，有检查的、说不清的照旧写数组下标。</summary>
internal static class UncheckedArrayChecks
{
    private static Expr Plus(Expr a, Expr b) => new Binary(BinOp.Add, a, b, 64);
    private static Expr Argument(int index, int width) => new Use(new Variable(Storage.Gpr(index), 0), width);
    private static Expr Wide(Expr narrow) => new Ir.Convert(ConvKind.SignExtend, narrow, 64);

    internal static void Run(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        var f = new FoldedCallChecks.Fixture();
        uint token = 0x06000700;
        var native = new DefinitionRef(f.Model.Types.First(t => t.Name == "IntPtr"), []);
        TypeRef Own(int position, string name) => new GenericParameterRef(name, true, position) { Parameter = new GenericParameterDef { Name = name, Position = position, Attributes = 0 } };
        MethodDef Generic(TypeDef owner, string name, int count, TypeRef returned, params TypeRef[] parameters)
        {
            var method = f.AddMethod(owner, name, shared, returned, token++, [.. parameters.Select((t, i) => f.Param($"a{i}", t))]);
            method.GenericParameters = [.. Enumerable.Range(0, count).Select(i => new GenericParameterDef { Name = $"T{i}", Position = i, Attributes = 0 })];
            return method;
        }
        var helpers = f.AddType("mscorlib.dll", "Unsafe", TypeAttributes.NotPublic | TypeAttributes.Abstract | TypeAttributes.Sealed, ns: "System.Runtime.CompilerServices");
        var item = new ByRefRef(Own(0, "T0"));
        Generic(helpers, "Add", 1, item, item, f.Int32);
        Generic(helpers, "Add", 1, item, item, native);
        Generic(helpers, "AddByteOffset", 1, item, item, native);
        Generic(helpers, "As", 2, new ByRefRef(Own(1, "T1")), item);
        f.AddMethod(f.AddType("mscorlib.dll", "Array", TypeAttributes.Public, ns: "System"), "GetRawSzArrayData", MethodAttributes.Assembly, new ByRefRef(f.Byte), token++);
        f.AddMethod(f.AddType("mscorlib.dll", "IndexOutOfRangeException", TypeAttributes.Public, ns: "System"), ".ctor",
            MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, token++);
        ParameterDef[] parameters = [f.Param("items", new ArrayRef(f.Int64, 1)), f.Param("i", f.Int32), f.Param("n", f.Int32), f.Param("w", f.Int64)];
        var inside = f.AddMethod(f.AddType("mscorlib.dll", "Reader", TypeAttributes.Public), "Read", shared, f.Void, token++, parameters);
        var outside = f.AddMethod(f.AddType("Tests.dll", "Reader", TypeAttributes.Public), "Read", shared, f.Void, token++, parameters);

        var items = Argument(0, 64);
        var (i, n) = (Argument(1, 32), Argument(2, 32));
        var length = new Load(Plus(items, Expr.C(0x18, 64)), 32);
        Expr Element(Expr index) => Plus(Plus(items, Expr.C(0x20, 64)), new Binary(BinOp.Shl, index, Expr.C(3, 64), 64));
        // 元素换成别的 8 字节类型；都在核心库里。
        MethodDef Holding(TypeRef element) => f.AddMethod(inside.Owner, $"Read{token}", shared, f.Void, token++, f.Param("items", new ArrayRef(element, 1)), f.Param("i", f.Int32), f.Param("n", f.Int32));
        Stmt Bounds(Expr index) => new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.BoundsCheck, null), Sources = [Storage.Gpr(1), Storage.Gpr(2)], Arguments = [index, length] };
        Stmt NotEmpty() => new Call(0x14, CallKind.Direct, Expr.C(0, 64))
            { Op = new RuntimeOp(OpKind.ThrowIf, "System.IndexOutOfRangeException"), Sources = [Storage.Gpr(1)], Arguments = [new Compare(Cond.Eq, length, Expr.C(0, 32))] };
        // 先做 before，再把第 index 个元素写成零；返回写入的目标是怎样取的。
        string Target(MethodDef method, Expr index, params Stmt[] before)
        {
            var (statements, holes) = LocationChecks.Lowered(f, method, [.. before, new Store(0x20, Element(index), Expr.C(0, 64))]);
            return holes > 0 ? "洞" : string.Join("；", statements.OfType<ManagedStore>().Select(s => Place(s.Target)));
        }
        // 先做 before，再把第 index 个元素的地址传给 ref long 形参；返回实参是怎样取的。
        var taker = f.AddType("mscorlib.dll", "Taker", TypeAttributes.Public);
        string Passing(Expr index, params Stmt[] before) => Taken(index, f.Int64, before);
        string Taken(Expr index, TypeRef element, params Stmt[] before) => From(element.Equals(f.Int64) ? inside : Holding(element), index, element, before);
        string From(MethodDef method, Expr index, TypeRef element, params Stmt[] before)
        {
            var taking = f.AddMethod(taker, $"Take{token}", shared, f.Void, token++, f.Param("place", new ByRefRef(element)));
            var call = new Call(0x20, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(taking, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [Element(index), Expr.C(0, 64)] };
            var (statements, holes) = LocationChecks.Lowered(f, method, [.. before, call]);
            return holes > 0 ? "洞" : string.Join("；", statements.OfType<ManagedCall>().Select(s => Place(s.Invocation.Arguments[0])));
        }
        string At(ManagedValue at) => at switch
        {
            ConstantValue c => ((long)c.Bits).ToString(),
            ArgumentValue a => $"#{a.Index}",
            ConversionValue { Operand: var inner } => At(inner),
            BinaryValue { Op: var op, Left: var left, Right: var right } => $"({At(left)} {op} {At(right)})",
            LocalValue => "局部",
            _ => "?",
        };
        string Place(ManagedValue value) => value switch
        {
            ArrayElementValue element => $"[{At(element.Index)}]",
            IndirectValue { Address: PointerOffsetValue { Pointer: var from, Offset: BinaryValue { Left: var count } } } => $"{Place(from)}+{At(count)}",
            IndirectValue { Address: var from } => $"ref {Place(from)}",
            AddressValue { Target: var target } => Place(target),
            ArrayDataValue => "数据区",
            _ => "?",
        };
        check.Equal("数据区+#1", Target(inside, Wide(i)), "长度没有用过：从数据区开头按引用取，不检查");
        check.Equal("[#1]+3", Target(inside, Plus(Wide(i), Expr.C(3, 64)), Bounds(i)), "检查的是 i、访问的是 i + 3：从检查过的元素往后数");
        check.Equal("[0]+#1", Target(inside, Wide(i), NotEmpty()), "只检查过数组不空：源码取的是第一个元素的引用");
        check.Equal("[#1]", Target(inside, Wide(i), Bounds(i)), "反例：检查过同一个下标时写数组下标");
        check.Equal("[1]", Target(inside, Expr.C(1, 64), Bounds(Expr.C(2, 32))), "反例：检查过更大的常量下标时写数组下标");
        check.Equal("[2]+1", Target(inside, Expr.C(3, 64), Bounds(Expr.C(2, 32))), "检查过的常量下标比它小时不算检查过");
        check.Equal("[#1]", Target(inside, Wide(i), Bounds(n)), "反例：检查的是另一个变量，说不清管不管这次访问，写数组下标");
        check.Equal("[#1]", Target(inside, Wide(i), new Call(0x10, CallKind.Direct, Expr.C(0, 64))
            { Op = new RuntimeOp(OpKind.ThrowIf, "System.NullReferenceException"), Sources = [Storage.Gpr(1)], Arguments = [new Compare(Cond.Sge, n, length)] }), "反例：长度参与过别的比较（提到循环外的检查）时写数组下标");
        check.Equal("[#1]", Target(outside, Wide(i)), "反例：引用不到核心库的内部方法时写数组下标");
        check.Equal("[#1]", Target(inside, Wide(i), Bounds(new Binary(BinOp.Add, i, Expr.C(1, 32), 32))), "反例：检查过 i + 1，i 的检查是由它省掉的，写数组下标");

        // 按 64 位核对的检查。
        var wide = Argument(3, 64);
        Stmt Long(Expr index) => new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.BoundsCheck, null), Sources = [Storage.Gpr(1), Storage.Gpr(2)], Arguments = [index, new Ir.Convert(ConvKind.ZeroExtend, length, 64)] };
        check.Equal("[#3]", Target(inside, wide, Long(Plus(wide, Expr.C(1, 64)))), "反例：检查过更大的下标，这一次的检查是由它省掉的");

        // 元素是引用类型：object[] 里装的可能是 string[]，取数组元素的引用会多核对一次元素类型。
        var (objects, closed, pointers) = (Holding(f.Object), Holding(new DefinitionRef(f.AddType("mscorlib.dll", "Sealed", TypeAttributes.Public | TypeAttributes.Sealed), [])), Holding(new PointerRef(f.Byte)));
        Expr Last() => new Ir.Convert(ConvKind.SignExtend, new Binary(BinOp.Sub, length, Expr.C(1, 32), 32), 64);
        foreach (var (method, name) in new[] { (inside, "long"), (objects, "object") })
        {
            check.True(Target(method, Last(), NotEmpty()) is ['[', _, .., not '+', ']'] last && !last.Contains('+'), $"a[a.Length - 1] 的检查化简成长度不为零：{name}[] 写数组下标");
            check.True(Target(method, Wide(new Binary(BinOp.URem, i, length, 32))).StartsWith('['), $"a[h % a.Length] 不用检查：{name}[] 写数组下标");
        }
        check.Equal("数据区+(#1 Add 3)", Target(objects, Plus(Wide(i), Expr.C(3, 64)), Bounds(i)), "引用类型又没有密封：从数据区起步，用完整的下标，不经过 ref a[i]");
        check.Equal("数据区+#1", Target(objects, Wide(i), NotEmpty()), "引用类型又没有密封：只检查过不空时也从数据区起步");
        check.Equal("[#1]+3", Target(closed, Plus(Wide(i), Expr.C(3, 64)), Bounds(i)), "密封的引用类型数组不会协变，从检查过的元素往后数");
        check.Equal("[#1]", Target(pointers, Wide(i)), "反例：指针元素不能作泛型实参，写数组下标");

        // 只取地址：恰好指到末尾之后也合法，证明了在界内才写数组下标。
        Stmt Unless(Expr failed) => new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.ThrowIf, "System.NullReferenceException"), Sources = [Storage.Gpr(1)], Arguments = [failed] };
        check.Equal("ref 数据区", Passing(Expr.C(0, 64)), "没有检查时取第一个元素的地址：空数组也不抛异常");
        check.Equal("[0]", Passing(Expr.C(0, 64), Unless(new Compare(Cond.Eq, length, Expr.C(0, 32)))), "反例：路上已经知道长度不为零时写 ref a[0]");
        check.Equal("[#1]", Passing(Wide(i), Unless(new Compare(Cond.Uge, i, length))), "反例：路上已经知道下标小于长度时写 ref a[i]");
        check.Equal("数据区+#1", Passing(Wide(i), Unless(new Compare(Cond.Ugt, i, length))), "只知道下标不超过长度：可能恰好指到末尾之后，不写 ref a[i]");
        check.Equal("[#1]", Passing(Wide(i), Unless(new Compare(Cond.Ule, length, i))), "反例：长度写在比较的左边也一样");
        check.Equal("数据区+#1", Passing(Wide(i), Unless(new Compare(Cond.Ult, length, i))), "长度在左边、只知道不超过时也一样");
        check.True(Passing(Wide(new Binary(BinOp.URem, i, length, 32))).StartsWith('['), "反例：除以长度的余数总在界内，写 ref a[h % a.Length]");
        check.True(Passing(Wide(new Binary(BinOp.SRem, i, length, 32))).StartsWith("数据区+"), "有符号的余数可以是负数，不能当作在界内");
        check.Equal("ref 数据区", Taken(Expr.C(0, 64), f.Object, Unless(new Compare(Cond.Eq, length, Expr.C(0, 32)))), "元素是没有密封的引用类型：ref a[0] 会多核对元素类型，从数据区取");
        check.True(Passing(Wide(new Ir.Convert(ConvKind.Truncate, wide, 32)), Long(wide)).StartsWith('['), "反例：检查的是 64 位的值、取的是它的低 32 位时，也算检查过");
        check.True(Passing(new Ir.Convert(ConvKind.SignExtend, length, 64)).StartsWith("数据区+"), "末尾之后的地址不写成 ref a[a.Length]");

        check.Equal("洞", From(outside, Expr.C(0, 64), f.Int64), "引用不到核心库的内部方法、又没有检查过：写成 ref a[0] 在空数组上会多抛异常，留洞");
        check.Equal("[0]", From(outside, Expr.C(0, 64), f.Int64, Unless(new Compare(Cond.Eq, length, Expr.C(0, 32)))), "反例：引用不到内部方法，但路上已经知道长度不为零时写 ref a[0]");

        // 元素的地址当指针传（fixed）：写成元素的引用，不写成数组加整数。
        string Pointing(params Stmt[] before)
        {
            var taking = f.AddMethod(taker, $"Take{token}", shared, f.Void, token++, f.Param("place", new PointerRef(f.Int64)));
            var (statements, holes) = LocationChecks.Lowered(f, inside, [.. before, new Call(0x20, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(taking, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [Element(Wide(i)), Expr.C(0, 64)] }]);
            return $"{holes}：" + string.Join("；", statements.OfType<ManagedCall>().Select(s => Place(s.Invocation.Arguments[0])));
        }
        check.Equal("0：[#1]", Pointing(Bounds(i)), "检查过下标：指针取自 ref a[i]");
        check.Equal("0：数据区+#1", Pointing(), "没有检查过：指针取自数据区加下标");

        // 同一个字段隔着调用读了两次：各自检查过的各自算数，对前一次的检查管不着后一次。
        string Twice(bool again)
        {
            var taking = f.AddMethod(taker, $"Take{token}", shared, f.Void, token++, f.Param("place", new ByRefRef(f.Int64)));
            var reading = f.AddMethod(outside.Owner, $"Twice{token}", shared, f.Void, token++, f.Param("place", new ByRefRef(new ArrayRef(f.Int64, 1))), f.Param("i", f.Int32));
            var (first, second) = (new Variable(Storage.Gpr(19), 1), new Variable(Storage.Gpr(19), 2));
            Expr Item(Variable from) => Plus(Plus(new Use(from, 64), Expr.C(0x20, 64)), new Binary(BinOp.Shl, Wide(i), Expr.C(3, 64), 64));
            Stmt Inside(Variable from) => new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.BoundsCheck, null), Sources = [Storage.Gpr(1), Storage.Gpr(2)], Arguments = [i, new Load(Plus(new Use(from, 64), Expr.C(0x18, 64)), 32)] };
            Stmt Take(ulong at, Variable from) => new Call(at, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(taking, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [Item(from), Expr.C(0, 64)] };
            var (statements, holes) = LocationChecks.Lowered(f, reading, [new Define(0x10, first, new Load(items, 64)), Inside(first), Take(0x20, first), new Define(0x24, second, new Load(items, 64)), .. again ? [Inside(second)] : Array.Empty<Stmt>(), Take(0x30, second)]);
            return $"{holes}：" + string.Join("；", statements.OfType<ManagedCall>().Select(s => Place(s.Invocation.Arguments[0])));
        }
        check.Equal("0：[#1]；[#1]", Twice(true), "同一个字段读了两次、各自检查过：都写 ref a[i]");
        check.Equal("1：", Twice(false), "反例：第二次读到的数组没有检查过，对前一次的检查不算数");

        // 数组是两个里选出来的一个，只检查过其中一个的别的下标。
        string Chosen(bool covered)
        {
            var taking = f.AddMethod(taker, $"Take{token}", shared, f.Void, token++, f.Param("place", new ByRefRef(f.Int64)));
            var choosing = f.AddMethod(inside.Owner, $"Choose{token}", shared, f.Void, token++, f.Param("items", new ArrayRef(f.Int64, 1)), f.Param("i", f.Int32), f.Param("n", f.Int32), f.Param("others", new ArrayRef(f.Int64, 1)));
            var others = Argument(3, 64);
            Stmt Inside(Expr from, Expr index) => new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.BoundsCheck, null), Sources = [Storage.Gpr(1), Storage.Gpr(2)], Arguments = [index, new Load(Plus(from, Expr.C(0x18, 64)), 32)] };
            var chosen = new Select(new Compare(Cond.Eq, n, Expr.C(0, 32)), items, others, 64);
            var at = Plus(Plus(chosen, Expr.C(0x20, 64)), new Binary(BinOp.Shl, Wide(i), Expr.C(3, 64), 64));
            var (statements, holes) = LocationChecks.Lowered(f, choosing, [Inside(items, covered ? i : n), new Call(0x20, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(taking, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [at, Expr.C(0, 64)] }]);
            return $"{holes}：" + string.Join("；", statements.OfType<ManagedCall>().Select(s => Place(s.Invocation.Arguments[0])));
        }
        check.Equal("0：数据区+#1", Chosen(false), "数组是选出来的，只检查过别的下标：不写 ref a[i]");
        check.Equal("0：数据区+#1", Chosen(true), "数组是选出来的，只检查过其中一个：另一个可能更短，不写 ref a[i]");

        // 检查在 try 里，抛出之后处理块取同一个元素的地址。
        string Handled(bool handler, Stmt? guard = null, bool branches = false)
        {
            var taking = f.AddMethod(taker, $"Take{token}", shared, f.Void, token++, f.Param("place", new ByRefRef(f.Int64)));
            var take = new Call(0x40, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(taking, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [Element(Wide(i)), Expr.C(0, 64)] };
            Block[] blocks = [new(0) { End = 0x20, Statements = [guard ?? Bounds(i), .. branches ? [new Branch(0x18, new Compare(Cond.Uge, i, length), 0x20, 0x60)] : Array.Empty<Stmt>()] }, new(0x20) { End = 0x40, Statements = [new Return(0x20)] }, new(0x40) { End = 0x60, IsLandingPad = handler, Statements = [take, new Return(0x44)] }, .. branches ? [new(0x60) { End = 0x70, Statements = [new Return(0x60)] }] : Array.Empty<Block>()];
            MachineFunction.AddEdge(blocks[0], blocks[handler ? 1 : 2]);
            if (branches) MachineFunction.AddEdge(blocks[0], blocks[3]);
            if (handler) MachineFunction.AttachHandler(blocks[0], blocks[2]);
            var (lowered, holes) = LocationChecks.Lowered(f, inside, handler ? blocks : [blocks[0], blocks[2]]);
            return $"{holes}：" + string.Join("；", lowered.SelectMany(b => b.Statements).OfType<ManagedCall>().Select(s => Place(s.Invocation.Arguments[0])));
        }
        check.Equal("0：[#1]", Handled(false), "检查做完了才走到：写 ref a[i]");
        check.Equal("0：数据区+#1", Handled(true), "反例：检查抛出之后经处理块走到，下标正是在界外的那个");
        check.Equal("0：[#1]", Handled(false, Unless(new Compare(Cond.Uge, i, length))), "别的条件说明在界内，做完了才走到：写 ref a[i]");
        check.Equal("0：数据区+#1", Handled(true, Unless(new Compare(Cond.Uge, i, length))), "反例：说明在界内的条件抛出之后经处理块走到");
        check.Equal("0：数据区+#1", Handled(true, new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.ThrowIf, "System.NullReferenceException"), Sources = [Storage.Gpr(1)], Arguments = [new Compare(Cond.Eq, n, Expr.C(0, 32))] }, branches: true), "反例：处理块不是前一块末尾分支的哪一侧");

        // 写出：过得了检查和 ILVerify。
        var array = new ArgumentValue(0, new ArrayRef(f.Int64, 1), 64);
        ManagedValue Count(ManagedValue count) => new BinaryValue(BinOp.Mul, count, new ConversionValue(ConvKind.ZeroExtend, new SizeOfValue(f.Int64, f.Int32), f.Int64, 64), f.Int64, 64);
        ManagedBody Body(MethodDef method) => new(new MethodRef(method, [], []), [new(0, [new ManagedStore(0, new IndirectValue(new PointerOffsetValue(new ArrayDataValue(array, f.Int64),
            Count(new ConversionValue(ConvKind.SignExtend, new ArgumentValue(1, f.Int32, 32), f.Int64, 64))), f.Int64, 64), new ConstantValue(1, f.Int64, 64)), new ManagedReturn(0, null)])]);
        var skeleton = new Skeleton(f.Model);
        var emitter = new BodyEmitter(skeleton, f.Types);
        var body = Body(inside);
        check.True(emitter.Check([body], EmissionPolicy.Checked).Count == 0, "按引用取数组元素过得了写出检查");
        check.True(emitter.Check([Body(outside)], EmissionPolicy.Checked).Values.ToArray() is [{ Kind: EmissionProblemKind.AccessDenied }], "反例：引用不到内部方法的地方不能这样写出");
        var built = emitter.BuildInstance(body);
        check.Equal("GetRawSzArrayData,As,Add", string.Join(",", built.Instructions.Select(x => (x.Operand as Mono.Cecil.MethodReference)?.Name).Where(x => x is not null)), "写成取数据区、换元素类型、按元素偏移三次调用");

        // 只读字段的地址加偏移：加在字段原来的位置上，不能先复制到临时局部。
        var holder = f.AddType("mscorlib.dll", "Holder", TypeAttributes.Public);
        holder.Fields = [new() { Index = 0, Owner = holder, Name = "first", Type = f.Int64, Attributes = FieldAttributes.Public | FieldAttributes.InitOnly, Offset = 0x10 }];
        var peek = f.AddMethod(inside.Owner, "Peek", shared, f.Int64, token++, f.Param("holder", new DefinitionRef(holder, [])));
        var first = new AddressValue(new FieldValue(new ArgumentValue(0, new DefinitionRef(holder, []), 64), new FieldRef(holder.Fields[0], new DefinitionRef(holder, [])), f.Int64, 64));
        var away = new BodyEmitter(new Skeleton(f.Model), f.Types).BuildInstance(new ManagedBody(new MethodRef(peek, [], []), [new(0, [new ManagedReturn(0, new IndirectValue(new PointerOffsetValue(first, new ConstantValue(8, f.Int64, 64)), f.Int64, 64))])]));
        check.Equal("ldflda,call", string.Join(",", away.Instructions.Select(x => x.OpCode.Name).Where(x => x is "ldflda" or "call" or "stloc" or "stloc.0" or "ldloca" or "ldloca.s")), "只读字段的地址加偏移，不经过临时局部");
        skeleton.Method(inside).Body = built;
        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-unchecked-" + Guid.NewGuid().ToString("N"));
        try
        {
            skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(p => Path.GetFileNameWithoutExtension(p)!, p => Path.GetFileName(p)!);
            var failures = PublishedCilVerifier.Check(directory, images, [new(Skeleton.ImageFileName(inside.Owner.Assembly), checked((int)skeleton.Method(inside).MetadataToken.ToUInt32()))]);
            check.Equal("", string.Join("；", failures.Values.Select(p => p.Detail)), "按引用取数组元素通过 ILVerify");
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }
    }
}

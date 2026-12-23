using System.Reflection;
using Cpp2CS.Output;
using Cpp2CS.Ir;

namespace Cpp2CS.Tests;

/// <summary>
/// 区域表：基址的类型决定它后面的内存怎么排。写出的位置按值算出地址，与机器访问的地址和宽度逐个对照；
/// 留洞可以，落到别处、宽度不同都不行。
/// </summary>
internal static class RegionChecks
{
    private const ulong Base = 0x7000_0000_1000;

    private static Expr Argument(int index, int width = 64) => new Use(new Variable(Storage.Gpr(index), 0), width);
    private static Expr Plus(Expr a, Expr b) => new Binary(BinOp.Add, a, b, 64);
    private static Expr Moved(Expr a, long by) => by == 0 ? a : Plus(a, Expr.C((ulong)by, 64));

    internal static void Run(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        TypeRef Core(string name) => new DefinitionRef(f.Model.Types.First(t => t.Namespace == "System" && t.Name == name), []);
        FieldDef Field(TypeDef owner, int index, string name, TypeRef type, int offset) => new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = FieldAttributes.Public, Offset = offset };
        var token = 0x06000a00u;
        TypeDef Struct(string name, string assembly, string space, int size, params (string Name, TypeRef Type, int Offset)[] fields)
        {
            var type = f.AddType(assembly, name, TypeAttributes.Public, valueType: true, ns: space);
            type.Size = size;
            type.BaseType = null;
            type.Fields = [.. fields.Select((x, i) => Field(type, i, x.Name, x.Type, x.Offset))];
            return type;
        }
        TypeDef Generic(TypeDef type)
        {
            type.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
            return type;
        }
        var characters = ((DefinitionRef)f.Types.String).Definition;
        characters.Size = 8;
        characters.Fields = [Field(characters, 0, "m_stringLength", f.Int32, 0), Field(characters, 1, "m_firstChar", Core("Char"), 4)];
        var item = new DefinitionRef(Struct("RegionItem", "Tests.dll", "Tests", 24, ("Kind", f.Int32, 0), ("Flags", f.Int32, 4), ("Total", f.Int64, 8), ("Low", f.Int32, 16), ("High", f.Int32, 20)), []);
        var reference = Generic(Struct("ByReference`1", "mscorlib.dll", "System", 8, ("_value", Core("IntPtr"), 0)));
        f.AddMethod(reference, "get_Value", MethodAttributes.Public, new ByRefRef(new GenericParameterRef("T", false, 0) { Parameter = reference.GenericParameters[0] }), token++);
        var native = Generic(Struct("NativeArray`1", "Tests.dll", "Unity.Collections", 16, ("m_Buffer", new PointerRef(f.Void), 0), ("m_Length", f.Int32, 8)));
        TypeRef View(TypeRef element) => new DefinitionRef(Struct($"View{token++}", "Tests.dll", "Tests", 16, ("Pointer", new DefinitionRef(reference, [element]), 0), ("Length", f.Int32, 8)), []);

        var elements = new[] { Core("Byte"), Core("Char"), f.Int32, f.Int64, Core("Double"), item };
        // 基址从哪里来：形参的类型；要先从形参所指的结构体里读出来时，loaded 为真。start 是第一个元素离基址多远。
        (string Name, Func<TypeRef, TypeRef> Holder, bool Loaded, long Start, TypeRef[] Elements)[] places =
        [
            ("字符串", _ => f.Types.String, false, 0x14, [Core("Char")]),
            ("指针", t => new PointerRef(t), false, 0, elements),
            ("引用", t => new ByRefRef(t), false, 0, elements),
            ("数组", t => new ArrayRef(t, 1) { IsVector = true }, false, 0x20, elements),
            ("Span 里的引用", t => new ByRefRef(View(t)), true, 0, elements),
            ("NativeArray 的缓冲区", t => new ByRefRef(new DefinitionRef(native, [t])), true, 0, elements),
        ];
        var host = f.AddType("Tests.dll", "RegionHost", TypeAttributes.Public);
        var (pointer, read) = (new Variable(Storage.Gpr(9), 1), new Variable(Storage.Gpr(10), 1));
        var (wrong, placed, total) = (new List<string>(), new Dictionary<string, int>(), 0);
        foreach (var (name, holder, loaded, start, types) in places)
            foreach (var element in types)
            {
                var caller = f.AddMethod(host, $"Caller{token}", MethodAttributes.Public | MethodAttributes.Static, f.Void, token++, f.Param("place", holder(element)), f.Param("x", f.Int64), f.Param("i", f.Int32), f.Param("value", f.Int64), f.Param("result", new ByRefRef(f.Int64)));
                var size = f.Types.Size(element);
                var from = Moved(loaded ? new Use(pointer, 64) : Argument(0), start);
                (string Name, Expr Value, Func<long, int, long> Of)[] indexes =
                [
                    ("没有下标", Expr.C(0, 64), (_, _) => 0),
                    ("64 位下标", Argument(1), (x, _) => x),
                    ("有符号的 32 位下标", new Ir.Convert(ConvKind.SignExtend, Argument(2, 32), 64), (_, i) => i),
                    ("无符号的 32 位下标", new Ir.Convert(ConvKind.ZeroExtend, Argument(2, 32), 64), (_, i) => (uint)i),
                ];
                foreach (var (index, value, of) in indexes)
                    foreach (var scale in new[] { size, size * 2, 1, 3 }.Distinct())
                        foreach (var offset in new[] { 0L, size, -size, 3 * size, 1, 4, 8, 16, 20 }.Distinct())
                            foreach (var width in new[] { 8, 16, 32, 64 })
                            {
                                var address = index == "没有下标" ? Moved(from, offset) : Moved(Plus(from, new Binary(BinOp.Mul, value, Expr.C((ulong)scale, 64), 64)), offset);
                                Access($"{name} {element} {index}×{scale}{offset:+0;-0;+0} {width} 位", true);
                                Access($"{name} {element} {index}×{scale}{offset:+0;-0;+0} {width} 位", false);

                                void Access(string what, bool writes)
                                {
                                    List<Stmt> statements = writes ? [new Store(0x14, address, width == 64 ? Argument(3) : new Ir.Convert(ConvKind.Truncate, Argument(3), width))]
                                        : [new Define(0x14, read, new Load(address, width)), new Store(0x18, Argument(4), width == 64 ? new Use(read, 64) : new Ir.Convert(ConvKind.ZeroExtend, new Use(read, width), 64))];
                                    if (loaded) statements.Insert(0, new Define(0x10, pointer, new Load(Argument(0), 64)));
                                    var (lowered, holes) = LocationChecks.Lowered(f, caller, [.. statements]);
                                    total++;
                                    if (holes > 0 || lowered.OfType<ManagedStore>().ToArray() is not [var store]) return;
                                    // 读取写进 ref 形参：里面只有一处读内存。
                                    if ((writes ? store.Target : Accessed(lowered, store.Value)) is not { } target) return;
                                    placed[name] = placed.GetValueOrDefault(name) + 1;
                                    // 数组下标为负或超出 int 时两边都越界，机器不检查、C# 抛异常：那里要另有越界检查才写成下标。
                                    foreach (var (x, i) in name == "数组" ? [(5, 5), (2, 7)] : new (long, int)[] { (5, 5), (-3, -3), (0x1_0000_0002, 7) })
                                    {
                                        var expected = unchecked(Base + (ulong)(start + of(x, i) * scale + offset));
                                        var (actual, bits) = (new Evaluated(f.Types, start, x, i).Place(target), target is ArrayLengthValue or ConversionValue ? 64 : f.Types.Bits(target.Type));
                                        // 只访问标量的一部分时落在整个标量上，再移位、截断或合并（取值对不对见 NarrowAccessChecks）。
                                        if ((actual != expected || bits != width) && !(bits > width && actual <= expected && expected + (ulong)width / 8 <= actual + (ulong)bits / 8))
                                            wrong.Add($"{(writes ? "写" : "读")} {what}：x={x} i={i} 落在 {actual:x}（{bits} 位），应为 {expected:x}");
                                    }
                                }
                            }
            }
        check.Equal("", string.Join("\n", wrong.Take(12)), "按区域表写出的位置与机器访问的地址、宽度相同");
        foreach (var (name, _, _, _, _) in places) check.True(placed.GetValueOrDefault(name) > 20, $"{name}：有相当多的写法写得出（{placed.GetValueOrDefault(name)}/{total}），不是靠留洞");

        // 只有一个的东西后面排着的不是同类的元素：结构体自己的 this 加上它的大小，不是第二个结构体。
        var self = f.AddMethod(item.Definition, "Touch", MethodAttributes.Public, f.Void, token++, f.Param("x", f.Int64));
        int Holes(Expr address) => LocationChecks.Lowered(f, self, new Store(0x14, address, Argument(1))).Holes;
        check.True(Holes(Moved(Argument(0), 8)) == 0 && Holes(Moved(Argument(0), 24 + 8)) > 0, "反例：结构体自己的 this 之后没有第二个元素");
        Written(check);
    }

    /// <summary>往 ByReference 里放引用写成构造它；ref 的元素类型不同时写成 Unsafe.As，不把错的类型直接交出去。</summary>
    private static void Written(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        var f = new FoldedCallChecks.Fixture();
        var token = 0x06000a00u;
        TypeRef Core(string name) => new DefinitionRef(f.Model.Types.First(t => t.Namespace == "System" && t.Name == name), []);
        TypeRef Own(int position, bool method = true) => new GenericParameterRef($"T{position}", method, position) { Parameter = new GenericParameterDef { Name = $"T{position}", Position = position, Attributes = 0 } };
        TypeDef Holding(string assembly, string name, string space, int index, string field, TypeRef type)
        {
            var holder = f.AddType(assembly, name, TypeAttributes.Public, valueType: true, ns: space);
            holder.Size = 8;
            holder.Fields = [new() { Index = index, Owner = holder, Name = field, Type = type, Attributes = FieldAttributes.Public, Offset = 0 }];
            return holder;
        }
        var reference = Holding("mscorlib.dll", "ByReference`1", "System", 0, "_value", Core("IntPtr"));
        reference.GenericParameters = [new GenericParameterDef { Name = "T0", Position = 0, Attributes = 0 }];
        f.AddMethod(reference, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, token++, f.Param("value", new ByRefRef(Own(0, method: false))));
        var held = new DefinitionRef(reference, [f.Int32]);
        var view = new DefinitionRef(Holding("Tests.dll", "Kept", "Tests", 1, "Pointer", held), []);
        var cast = f.AddMethod(f.AddType("mscorlib.dll", "Unsafe", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, ns: "System.Runtime.CompilerServices"), "As", shared, new ByRefRef(Own(1)), token++, f.Param("source", new ByRefRef(Own(0))));
        cast.GenericParameters = [new GenericParameterDef { Name = "T0", Position = 0, Attributes = 0 }, new GenericParameterDef { Name = "T1", Position = 1, Attributes = 0 }];
        var keeper = f.AddMethod(f.AddType("Tests.dll", "Keeper", TypeAttributes.Public), "Keep", shared, f.Void, token++, f.Param("view", new ByRefRef(view)), f.Param("same", new ByRefRef(f.Int32)), f.Param("other", new ByRefRef(Core("Double"))));
        string Kept(int argument, TypeRef element)
        {
            var place = new FieldValue(new AddressValue(new FieldValue(new ArgumentValue(0, new ByRefRef(view), 64), new FieldRef(view.Definition.Fields[0], view), held, 64)), new FieldRef(reference.Fields[0], held), Core("IntPtr"), 64);
            var body = new BodyEmitter(new Skeleton(f.Model), f.Types).BuildInstance(new ManagedBody(new MethodRef(keeper, [], []), [new(0, [new ManagedStore(0, place, new ArgumentValue(argument, new ByRefRef(element), 64)), new ManagedReturn(0, null)])]));
            return string.Join(",", body.Instructions.Select(x => x.OpCode.Name).Where(x => x is "call" or "newobj" or "stobj" or "stfld"));
        }
        check.Equal("newobj,stobj", Kept(1, f.Int32), "往 ByReference 里放引用：写成构造它，不写它声明成整数的字段");
        check.Equal("call,newobj,stobj", Kept(2, Core("Double")), "元素类型不同的引用先换类型");
    }

    /// <summary>值是由哪一处内存读取算出来的；读了不止一处时为 null。</summary>
    private static ManagedValue? Accessed(IReadOnlyList<ManagedStatement> statements, ManagedValue value) => value switch
    {
        ConversionValue conversion => Accessed(statements, conversion.Operand),
        BinaryValue { Right: ConstantValue } masked => Accessed(statements, masked.Left),
        LocalValue local => statements.OfType<ManagedAssignment>().Where(a => a.Target.Equals(local)).ToArray() is [var only] ? Accessed(statements, only.Value) : null,
        IndirectValue or FieldValue or ArrayElementValue or StringLengthValue or ArrayLengthValue => value,
        _ => null,
    };

    /// <summary>按值计算写出的位置落在哪个地址。形参 0 是基址或装着基址的结构体，1 是 64 位的 x，2 是 32 位的 i。</summary>
    private sealed class Evaluated(ManagedTypes types, long start, long x, int i)
    {
        public ulong Place(ManagedValue place) => place switch
        {
            IndirectValue indirect => Pointer(indirect.Address),
            FieldValue { Field.Field: { Name: "m_firstChar" }, Receiver: ArgumentValue { Index: 0 } } => unchecked(Base + (ulong)start),
            FieldValue field => (field.Receiver.Type is ByRefRef or PointerRef ? Pointer(field.Receiver) : Place(field.Receiver)) + (ulong)field.Field.Field.Offset,
            // 头里的长度。
            StringLengthValue => Base + 0x10,
            ArrayLengthValue or ConversionValue { Operand: ArrayLengthValue } => Base + 0x18,
            ArrayElementValue element => unchecked(Base + (ulong)start + (ulong)((long)(Integer(element.Index) << 64 - element.Index.Width) >> 64 - element.Index.Width) * (ulong)types.Size(element.Type)),
            _ => throw new NotSupportedException($"位置 {place}"),
        };

        private ulong Pointer(ManagedValue pointer) => pointer switch
        {
            ArgumentValue { Index: 0 } or LocalValue => Base,
            AddressValue address => Place(address.Target),
            ArrayDataValue => unchecked(Base + (ulong)start),
            PointerOffsetValue offset => unchecked(Pointer(offset.Pointer) + Integer(offset.Offset)),
            // 从形参所指的结构体里取出的基址。
            FieldValue { Field.Field.Name: "m_Buffer" or "_value" or "Pointer" } => Base,
            ConversionValue { Operand: var same } => Pointer(same),
            _ when pointer.Type is ByRefRef or PointerRef => Base,
            _ => throw new NotSupportedException($"指针 {pointer}"),
        };

        private ulong Integer(ManagedValue value) => Expr.Mask(value.Width) & value switch
        {
            ConstantValue constant => constant.Bits,
            ArgumentValue { Index: 1 } => (ulong)x,
            ArgumentValue { Index: 2 } => (uint)i,
            SizeOfValue size => (ulong)types.Size(size.Target),
            ConversionValue { Kind: ConvKind.SignExtend, Operand: var narrow } => (ulong)((long)(Integer(narrow) << 64 - narrow.Width) >> 64 - narrow.Width),
            ConversionValue { Kind: ConvKind.ZeroExtend or ConvKind.Truncate or ConvKind.Bitcast, Operand: var same } => Integer(same),
            BinaryValue { Op: BinOp.Add } sum => Integer(sum.Left) + Integer(sum.Right),
            BinaryValue { Op: BinOp.Sub } difference => Integer(difference.Left) - Integer(difference.Right),
            BinaryValue { Op: BinOp.Mul } product => Integer(product.Left) * Integer(product.Right),
            BinaryValue { Op: BinOp.Shl } shifted => Integer(shifted.Left) << (int)Integer(shifted.Right),
            _ => throw new NotSupportedException($"整数 {value}"),
        };
    }
}

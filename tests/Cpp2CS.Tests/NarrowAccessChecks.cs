using System.Reflection;
using Cpp2CS.Ir;

namespace Cpp2CS.Tests;

/// <summary>
/// 访问的宽度与那里放的标量不同：`(byte)a[i]` 编成一次 8 位读取，`a[i] = a[i] &amp; ~0xff | b` 编成一次 8 位写入。
/// 写出的方法体按值算一遍，与机器读写的字节对照；留洞可以，算出别的值、碰到标量之外的字节都不行。
/// </summary>
internal static class NarrowAccessChecks
{
    private const ulong Content = 0x8a9b_acbd_cedf_f1e2, Incoming = 0x1020_3040_5060_7080;

    internal static void Run(Assertions check)
    {
        Scalars(check);
        Checks(check);
    }

    private static Expr Argument(int index, int width = 64) => new Use(new Variable(Storage.Gpr(index), 0), width);
    private static Expr Plus(Expr a, Expr b) => new Binary(BinOp.Add, a, b, 64);
    private static Expr Moved(Expr a, long by) => by == 0 ? a : Plus(a, Expr.C((ulong)by, 64));
    private static Expr Signed(Expr value) => new Ir.Convert(ConvKind.SignExtend, value, 64);

    private static void Scalars(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        TypeRef Core(string name) => new DefinitionRef(f.Model.Types.First(t => t.Namespace == "System" && t.Name == name), []);
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var token = 0x06000770u;

        // 各种放着一个标量的地方：形参的类型，与这个标量的地址。
        (string Name, Func<TypeRef, TypeRef> Holder, Func<TypeRef, Expr> Address)[] places =
        [
            ("数组元素", t => new ArrayRef(t, 1) { IsVector = true }, t => Plus(Moved(Argument(1), 0x20), new Binary(BinOp.Mul, Signed(Argument(2, 32)), Expr.C((ulong)f.Types.Size(t), 64), 64))),
            ("固定下标的数组元素", t => new ArrayRef(t, 1) { IsVector = true }, t => Moved(Argument(1), 0x20 + 3 * f.Types.Size(t))),
            ("引用", t => new ByRefRef(t), _ => Argument(1)),
            ("指针", t => new PointerRef(t), _ => Argument(1)),
            ("字段", t => Holding(t, false), _ => Moved(Argument(1), 0x18)),
            ("结构体元素里的字段", t => new ArrayRef(Holding(t, true), 1) { IsVector = true }, _ => Plus(Moved(Argument(1), 0x28), new Binary(BinOp.Shl, Signed(Argument(2, 32)), Expr.C(4, 64), 64))),
        ];
        // 对象或结构体，标量是第二个字段。
        DefinitionRef Holding(TypeRef type, bool value)
        {
            var holder = f.AddType("Tests.dll", $"Holder{token++}", TypeAttributes.Public, valueType: value);
            holder.Size = 16;
            holder.Fields = [new() { Index = 0, Owner = holder, Name = "F0", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = 0 }, new() { Index = 1, Owner = holder, Name = "F1", Type = type, Attributes = FieldAttributes.Public, Offset = 8 }];
            return new(holder, []);
        }

        MethodDef Caller(TypeRef holder) => f.AddMethod(host, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, token++,
            f.Param("result", new ByRefRef(f.Int64)), f.Param("place", holder), f.Param("i", f.Int32), f.Param("value", f.Int64));
        var (report, loaded) = (new List<string>(), new Variable(Storage.Gpr(9), 1));
        void Read(string what, MethodDef caller, ulong stored, int bytes, Expr address, int width, Expr used, ulong expected)
        {
            var (read, _) = Execute(f, caller, stored, bytes, new Define(0x10, loaded, new Load(address, width)), new Store(0x14, Argument(0), used));
            report.Add($"{(read is null ? "洞" : read == expected ? "对" : "错")} 读 {what}：{read:x} / {expected:x}");
        }
        foreach (var (name, holder, address) in places)
            foreach (var type in new[] { "Int32", "UInt32", "Int64", "UInt64", "Int16", "Char", "Single", "Double", "IntPtr", "Boolean" }.Select(Core))
            {
                var size = f.Types.Size(type);
                var stored = Content & Expr.Mask(size * 8);
                foreach (var width in new[] { 8, 16, 32 }.Where(w => w < size * 8))
                    foreach (var inside in new[] { 0, width / 8 })
                    {
                        var caller = Caller(holder(type));
                        var part = stored >> inside * 8 & Expr.Mask(width);
                        foreach (var kind in new[] { ConvKind.ZeroExtend, ConvKind.SignExtend })
                            Read($"{name} {type} {width} 位 +{inside} {kind}", caller, stored, size, Moved(address(type), inside), width, new Ir.Convert(kind, new Use(loaded, width), 64),
                                kind == ConvKind.SignExtend ? (ulong)((long)(part << 64 - width) >> 64 - width) : part);
                        var mask = Expr.Mask(width) << inside * 8;
                        var (_, left) = Execute(f, caller, stored, size, new Store(0x14, Moved(address(type), inside), new Ir.Convert(ConvKind.Truncate, Argument(3), width)));
                        var changed = stored & ~mask | (Incoming & Expr.Mask(width)) << inside * 8;
                        report.Add($"{(left is null ? "洞" : left == changed ? "对" : "错")} 写 {name} {type} {width} 位 +{inside}：{left:x} / {changed:x}");
                    }
            }

        // 经引用或指针读得比所指的标量宽：读到的都要在，不能按标量的宽度截掉。
        foreach (var (name, holder, address) in places.Where(p => p.Name is "引用" or "指针"))
            foreach (var type in new[] { "Byte", "Char", "Int32", "Single" }.Select(Core))
            {
                var (caller, whole) = (Caller(holder(type)), new Use(loaded, 64));
                Read($"{name} {type} 64 位", caller, Content, 8, address(type), 64, whole, Content);
                Read($"{name} {type} 64 位的高半", caller, Content, 8, address(type), 64, new Binary(BinOp.LShr, whole, Expr.C(32, 64), 64), Content >> 32);
                Read($"{name} {type} 64 位里的 8 位", caller, Content, 8, address(type), 64, new Binary(BinOp.And, new Binary(BinOp.LShr, whole, Expr.C(40, 64), 64), Expr.C(0xff, 64), 64), Content >> 40 & 0xff);
            }
        // 字符串的长度：8 位只是它的低字节，64 位还带着头两个字符。
        var text = Caller(f.Types.String);
        Read("字符串长度 8 位", text, 0x1f2, 4, Moved(Argument(1), 0x10), 8, new Ir.Convert(ConvKind.ZeroExtend, new Use(loaded, 8), 64), 0xf2);
        Read("字符串长度 32 位", text, 0x1f2, 4, Moved(Argument(1), 0x10), 32, new Ir.Convert(ConvKind.ZeroExtend, new Use(loaded, 32), 64), 0x1f2);
        Read("字符串长度 64 位", text, 0x1f2, 4, Moved(Argument(1), 0x10), 64, new Use(loaded, 64), 0x0062_0061_0000_01f2);
        check.Equal("", string.Join("\n", report.Where(r => r[0] == '错')), "访问的宽度与标量不同时，写出的值与机器一致");
        check.True(report.Count(r => r[0] == '对') > report.Count * 3 / 4, "整数的各种宽度都写得出，不是靠留洞");
    }

    /// <summary>只访问元素的几个字节时，越界和判空同样由这次元素访问自带，不另外写检查。</summary>
    private static void Checks(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        f.AddMethod(f.AddType("mscorlib.dll", "IndexOutOfRangeException", TypeAttributes.Public, ns: "System"), ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000600);
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000601,
            f.Param("items", new ArrayRef(f.Int32, 1) { IsVector = true }), f.Param("i", f.Int32), f.Param("value", f.Int32));
        var length = new Variable(Storage.Gpr(8), 1);
        // 检查过 position 再写第 i 个元素的低 width 位；返回单独写出的检查个数，有洞时为 -1。
        int Left(Expr position, int width)
        {
            var (statements, holes) = LocationChecks.Lowered(f, caller, new Define(0x10, length, new Load(Moved(Argument(0), 0x18), 32)),
                new Call(0x14, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.BoundsCheck, null), Sources = [Storage.Gpr(1), Storage.Gpr(2)], Arguments = [position, new Use(length, 32)] },
                new Store(0x18, Plus(Moved(Argument(0), 0x20), new Binary(BinOp.Shl, Signed(Argument(1, 32)), Expr.C(2, 64), 64)), width == 32 ? Argument(2, 32) : new Ir.Convert(ConvKind.Truncate, Argument(2, 32), width)));
            return holes > 0 ? -1 : statements.OfType<ManagedCheck>().Count();
        }
        check.True(Left(Argument(1, 32), 32) == 0 && Left(Argument(1, 32), 8) == 0 && Left(Argument(1, 32), 16) == 0, "写元素的几个字节：同一下标的越界检查由元素访问自带");
        check.True(Left(Argument(2, 32), 8) == 1, "反例：检查的是另一个下标时照常写出");
    }

    /// <summary>执行写出的语句：result 里最后写入的值，与那个标量最后的内容；标量占 bytes 个字节，碰到它外面就不会与机器一致。有洞时都是 null。</summary>
    private static (ulong? Result, ulong? Content) Execute(FoldedCallChecks.Fixture f, MethodDef caller, ulong stored, int bytes, params Stmt[] statements)
    {
        var (lowered, holes) = LocationChecks.Lowered(f, caller, statements);
        if (holes > 0) return (null, null);
        var locals = new Dictionary<LocalValue, ulong>();
        ulong? result = null;
        var outside = false;
        // 从第 at 个字节起、类型为 type 的一段。
        int Bits(TypeRef type, int at)
        {
            outside |= at * 8 + f.Types.Bits(type) > bytes * 8;
            return f.Types.Bits(type);
        }
        // 就是那个标量：形参给出的元素、字段、引用所指的内容，或元素里的字段。
        static bool Here(ManagedValue place) => place switch
        {
            ArrayElementValue { Array: ArgumentValue { Index: 1 }, Index: ArgumentValue { Index: 2 } or ConstantValue { Bits: 3 } } or IndirectValue { Address: ArgumentValue { Index: 1 } } or StringLengthValue { String: ArgumentValue { Index: 1 } } => true,
            FieldValue { Field.Field.Name: "F1", Receiver: var receiver } => receiver is ArgumentValue { Index: 1 } || Here(receiver is AddressValue { Target: var target } ? target : receiver),
            _ => false,
        };
        ulong Read(ManagedValue value) => Expr.Mask(value.Width) & value switch
        {
            _ when Here(value) => stored & Expr.Mask(Bits(value.Type, 0)),
            ConstantValue constant => constant.Bits,
            ArgumentValue { Index: 3 } => Incoming,
            LocalValue local => locals[local],
            IndirectValue { Address: PointerOffsetValue { Pointer: ArgumentValue { Index: 1 }, Offset: ConstantValue by } } => stored >> (int)by.Bits * 8 & Expr.Mask(Bits(value.Type, (int)by.Bits)),
            ConversionValue { Kind: ConvKind.SignExtend, Operand: var narrow } => (ulong)((long)(Read(narrow) << 64 - narrow.Width) >> 64 - narrow.Width),
            ConversionValue { Kind: ConvKind.ZeroExtend or ConvKind.Truncate or ConvKind.Bitcast, Operand: var same } => Read(same),
            BinaryValue { Op: var op, Left: var left, Right: var right } => op switch
            {
                BinOp.And => Read(left) & Read(right),
                BinOp.Or => Read(left) | Read(right),
                BinOp.Shl => Read(left) << (int)Read(right),
                BinOp.LShr => Read(left) >> (int)Read(right),
                BinOp.AShr => (ulong)((long)(Read(left) << 64 - left.Width) >> 64 - left.Width >> (int)Read(right)),
                _ => throw new NotSupportedException(value.ToString()),
            },
            _ => throw new NotSupportedException(value.ToString()),
        };
        void Write(int at, int width, ulong bits) => stored = stored & ~(Expr.Mask(width) << at * 8) | (bits & Expr.Mask(width)) << at * 8;
        foreach (var statement in lowered)
            switch (statement)
            {
                case ManagedAssignment assignment: locals[assignment.Target] = Read(assignment.Value); break;
                case ManagedStore { Target: IndirectValue { Address: ArgumentValue { Index: 0 } }, Value: var value }: result = Read(value); break;
                case ManagedStore { Target: var target, Value: var value } store when Here(target): Write(0, Bits(store.Target.Type, 0), Read(value)); break;
                case ManagedStore { Target: IndirectValue { Address: PointerOffsetValue { Offset: ConstantValue by } }, Value: var value } store: Write((int)by.Bits, Bits(store.Target.Type, (int)by.Bits), Read(value)); break;
                case ManagedReturn: break;
                default: throw new NotSupportedException(statement.ToString());
            }
        return outside ? (0xbad, 0xbad) : (result ?? 0, stored);
    }
}

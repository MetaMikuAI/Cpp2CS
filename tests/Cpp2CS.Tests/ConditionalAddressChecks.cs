using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Callees;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>带条件的位移：同一个对象加两种取值之一的偏移，改写成按条件读取两个字段之一。</summary>
internal static class ConditionalAddressChecks
{
    private const ulong Callee = 0x500;
    private const ulong PairEntry = 0x600;

    /// <summary>
    /// 实例方法 Pick(int axis, bool flag, byte raw) 在 0 处，静态方法 Both(ref Pair place, Pair value) 在 0x600 处，三个平台各一份；
    /// 所在类的字段见 <see cref="Build"/>。
    /// </summary>
    private sealed record Fixture(ProgramFacts Facts, DefinitionRef Owner, Storage Self, Storage Axis, Storage Flag, Storage Raw, Storage Place, Storage Value, Storage Result);

    public static void Run(Assertions check)
    {
        foreach (var (name, arm, abi) in new[] { ("Win64", false, TargetAbi.Msvc), ("SysV", false, TargetAbi.Itanium), ("ARM64", true, TargetAbi.Itanium) })
        {
            var fixture = Build(arm, abi);
            SelectedLoads(check, fixture, name);
            CopiedShape(check, fixture, name);
        }
    }

    private static Use Input(Storage register, int width) => new(new Variable(register, 0), width);
    private static Expr Add(Expr left, Expr right) => new Binary(BinOp.Add, left, right, 64);
    private static Expr C(ulong value) => Expr.C(value, 64);
    private static Expr Zero(Expr value, int width = 64) => new Ir.Convert(ConvKind.ZeroExtend, value, width);
    private static Variable Temp(int index) => new(Storage.Temp(index), 1);
    private static Lazy<Func<Expr, TypeRef?>> Types(Fixture f, MachineFunction function) => new(() => DelegateCallNormalizer.TypeQuery(f.Facts, function));

    private static void SelectedLoads(Assertions check, Fixture f, string platform)
    {
        var self = Input(f.Self, 64);
        var axis = new Compare(Cond.Ne, Input(f.Axis, 32), Expr.C(0, 32));
        var flag = new Compare(Cond.Ne, Input(f.Flag, 8), Expr.C(0, 8));
        // setcc 写进清零的寄存器。
        Expr Set(Expr condition) => new Insert(C(0), Zero(condition, 8), 0);
        Expr Field(ulong offset, int width) => new Load(Add(self, C(offset)), width);
        Expr Choose(Expr condition, ulong whenTrue, ulong whenFalse, int width) => new Select(condition, Field(whenTrue, width), Field(whenFalse, width), width);
        var entry = 0UL;
        Expr Rewritten(Expr address, int width, params Stmt[] before)
        {
            var result = Temp(90);
            var block = new Block(0) { End = 0x20, Statements = [.. before, new Define(0x10, result, new Load(address, width)), new Return(0x14) { Value = new Use(result, width) }] };
            var function = new MachineFunction { Entry = entry, Range = new(0, 0x20, CodeRegion.Managed, default), Blocks = [block] };
            SelectedAddressLoads.Run(function, Types(f, function));
            return block.Statements.OfType<Define>().Single(d => d.Target == result).Value;
        }
        void Chosen(string name, Expr expected, Expr address, int width, params Stmt[] before) =>
            check.Equal(expected.ToString(), Rewritten(address, width, before).ToString(), $"{platform} 条件位移 {name}");
        void Kept(string name, Expr address, int width, params Stmt[] before) =>
            check.Equal(new Load(address, width).ToString(), Rewritten(address, width, before).ToString(), $"{platform} 反例 {name}");

        // 取值的来源
        var bit = new Define(4, Temp(1), Set(axis));
        var one = new Use(Temp(1), 64);
        Chosen("比较结果零扩展后选相邻的 bool 字段", Choose(axis, 0x19, 0x18, 8), Add(Add(one, self), C(0x18)), 8, bit);
        Chosen("先截断再零扩展的比较结果", Choose(axis, 0x19, 0x18, 8), Add(Add(Zero(new Ir.Convert(ConvKind.Truncate, one, 32)), self), C(0x18)), 8, bit);
        Chosen("两个比较的合取", Choose(new Logical(true, axis, flag), 0x19, 0x18, 8), Add(Add(Zero(new Logical(true, axis, flag)), self), C(0x18)), 8);
        Chosen("比较的否定", Choose(new Not(new Logical(true, axis, flag)), 0x19, 0x18, 8), Add(Add(Zero(new Not(new Logical(true, axis, flag))), self), C(0x18)), 8);
        Chosen("bool 形参异或 1 乘 8 后选引用字段", Choose(flag, 0x20, 0x28, 64),
            Add(Add(self, new Binary(BinOp.Mul, new Use(Temp(3), 64), C(8), 64)), C(0x20)), 64,
            new Define(4, Temp(2), Zero(Zero(new Ir.Convert(ConvKind.Truncate, Input(f.Flag, 64), 8), 32))), new Define(5, Temp(3), new Binary(BinOp.Xor, new Use(Temp(2), 64), C(1), 64)));
        Chosen("最低位左移后选引用字段", Choose(new Compare(Cond.Ne, new Binary(BinOp.And, Input(f.Flag, 64), C(1), 64), C(0)), 0x28, 0x20, 64),
            Add(Add(self, C(0x20)), new Binary(BinOp.Shl, new Binary(BinOp.And, Input(f.Flag, 64), C(1), 64), C(3), 64)), 64);
        var returned = new Variable(f.Result, 1);
        Call Returning(ulong target) => new(4, CallKind.Direct, C(target)) { Results = [f.Result], Defines = [returned] };
        Chosen("返回 bool 的调用乘 4 后选 int 字段", Choose(new Compare(Cond.Ne, new Use(returned, 8), Expr.C(0, 8)), 0x14, 0x10, 32),
            Add(Add(self, new Binary(BinOp.Mul, Zero(new Use(returned, 8)), C(4), 64)), C(0x10)), 32, Returning(Callee));
        // 选常量偏移
        Expr Offsets(Expr condition, ulong whenTrue, ulong whenFalse) => new Select(condition, Expr.C(whenTrue, 32), Expr.C(whenFalse, 32), 32);
        Chosen("32 位选择出的偏移零扩展后加到对象上", Choose(axis, 0x28, 0x20, 64), Add(Zero(Offsets(axis, 0x28, 0x20)), self), 64);
        Chosen("负偏移按符号扩展", Choose(axis, 0x20, 0x28, 64), Add(new Ir.Convert(ConvKind.SignExtend, Offsets(axis, 0xffff_fff8, 0), 64), Add(self, C(0x28))), 64);
        Chosen("同一条件的两个倍数之和", Choose(axis, 0x38, 0x20, 64), Add(Add(self, new Binary(BinOp.Add, new Binary(BinOp.Shl, one, C(3), 64), new Binary(BinOp.Shl, one, C(4), 64), 64)), C(0x20)), 64, bit);

        // 值不只有 0 和 1，或证不出
        Kept("int 形参作下标", Add(Add(Zero(Input(f.Axis, 32)), self), C(0x18)), 8);
        Kept("byte 形参作下标", Add(Add(Zero(Input(f.Raw, 8)), self), C(0x18)), 8);
        Kept("bool 形参 8 位以上的部分没有约定", Add(Add(Zero(Input(f.Flag, 32)), self), C(0x18)), 8);
        Kept("bool 字段读出的字节可能是别的值", Add(Add(Zero(new Use(Temp(4), 8)), self), C(0x18)), 8, new Define(4, Temp(4), Zero(Field(0x18, 8))));
        Kept("返回 int 的调用", Add(Add(Zero(new Use(returned, 8)), self), C(0x18)), 8, Returning(Callee + 0x10));
        Kept("取最低两位", Add(Add(new Binary(BinOp.And, Zero(Input(f.Axis, 32)), C(3), 64), self), C(0x18)), 8);
        Kept("setcc 只改了低 8 位，高位是旧值", Add(Add(new Insert(Input(f.Axis, 64), Zero(axis, 8), 0), self), C(0x18)), 8);
        Kept("比较结果放在第二个字节", Add(Add(new Insert(C(0), Zero(axis, 8), 8), self), C(0x18)), 8);
        var clobbered = new Use(new Variable(f.Axis, -1), 32);
        Kept("条件里的寄存器已被破坏", Add(Add(Zero(new Compare(Cond.Ne, clobbered, Expr.C(0, 32))), self), C(0x18)), 8);
        Kept("最低位取自已被破坏的寄存器", Add(Add(Zero(new Binary(BinOp.And, clobbered, Expr.C(1, 32), 32)), self), C(0x18)), 8);
        Kept("选择的条件里的寄存器已被破坏", Add(Zero(Offsets(new Compare(Cond.Ne, clobbered, Expr.C(0, 32)), 0x28, 0x20)), self), 64);
        // 条件里的读取之后有写入，不能挪到这里求值。
        var reading = new Compare(Cond.Ne, Field(0x10, 32), Expr.C(0, 32));
        var write = new Store(8, Add(self, C(0x10)), Expr.C(0, 32));
        Kept("条件是写入之前的读取", Add(Add(new Use(Temp(5), 64), self), C(0x18)), 8, new Define(4, Temp(5), Zero(reading)), write);

        // 接收者在写入之前读出，写入之后再读可能是另一个对象。
        var relink = new Store(8, Add(self, C(0x40)), C(0));
        foreach (var before in new[] { Add(Field(0x40, 64), one), Add(one, Field(0x40, 64)) })
            Kept("接收者是写入之前的读取", Add(new Use(Temp(5), 64), C(0x18)), 8, bit, new Define(5, Temp(5), before), relink);

        // 两臂不是同一个对象的两个整字段
        Kept("先按条件选对象再取同一个字段", new Use(Temp(5), 64), 32, new Define(4, Temp(6), Field(0x40, 64)),
            new Define(5, Temp(5), Add(new Select(axis, self, new Use(Temp(6), 64), 64), C(0x10))));
        Kept("一臂落在填充里", Add(Add(one, self), C(0x19)), 8, bit);
        Kept("一臂只是字段的一部分", Add(Add(new Binary(BinOp.Mul, one, C(2), 64), self), C(0x10)), 16, bit);
        Kept("一次读取跨过两个字段", Add(Add(new Binary(BinOp.Mul, one, C(8), 64), self), C(0x10)), 64, bit);
        var items = new Define(3, Temp(6), Field(0x30, 64));
        Kept("数组下标", Add(Add(new Use(Temp(6), 64), new Binary(BinOp.Shl, one, C(2), 64)), C(0x20)), 32, items, bit);
        Kept("先加过数据区偏移的数组", Add(new Use(Temp(7), 64), new Binary(BinOp.Shl, one, C(2), 64)), 32, items,
            new Define(3, Temp(7), Add(new Use(Temp(6), 64), C(0x20))), bit);
        // 两个条件有四种取值；都成立与都不成立时恰好各是一个字段，也不能当成两种。
        Kept("两个条件各选一次", Add(Add(Add(new Binary(BinOp.Shl, one, C(3), 64), new Binary(BinOp.Shl, new Use(Temp(2), 64), C(3), 64)), self), C(0x20)), 64, bit, new Define(5, Temp(2), Zero(flag)));

        // 不断翻倍的和展开后随层数成倍增长，超过上限就不再往下看。
        var doubled = Enumerable.Range(10, 60).Select(i => (Stmt)new Define(5, Temp(i + 1), new Binary(BinOp.Add, new Use(Temp(i), 64), new Use(Temp(i), 64), 64)));
        Kept("展开超过上限", Add(Add(new Use(Temp(70), 64), self), C(0x18)), 8, [new Define(4, Temp(10), Set(axis)), .. doubled]);

        // 接收者不是对象引用
        var statics = new Symbol(SymbolKind.StaticFields, f.Owner);
        Chosen("静态字段", new Select(axis, new Load(Add(statics, C(8)), 64), new Load(statics, 64), 64), Add(statics, new Binary(BinOp.Shl, one, C(3), 64)), 64, bit);
        entry = PairEntry;
        var place = Input(f.Place, 64);
        Chosen("结构体引用的字段", new Select(axis, new Load(Add(place, C(4)), 32), new Load(place, 32), 32), Add(place, new Binary(BinOp.Shl, one, C(2), 64)), 32, bit);
        // 字段布局里结构体的偏移含对象头，寄存器里的结构体值加同样的偏移不是它的字段。
        Kept("按值传递的结构体的位不是接收者", Add(Add(Input(f.Value, 64), new Binary(BinOp.Shl, one, C(2), 64)), C(0x10)), 32, bit);

        // 读取在条件已知的分支里时只有一臂。
        var chosen = Temp(91);
        var head = new Block(0) { End = 8, Statements = [bit, new Branch(6, axis, 8, 0x10)] };
        var taken = new Block(8) { End = 0x10, Statements = [new Define(8, chosen, new Load(Add(Add(one, self), C(0x18)), 8)), new Return(9)] };
        var other = new Block(0x10) { End = 0x18, Statements = [new Return(0x10)] };
        var branched = new MachineFunction { Entry = 0, Range = new(0, 0x20, CodeRegion.Managed, default), Blocks = [head, taken, other] };
        MachineFunction.AddEdge(head, taken);
        MachineFunction.AddEdge(head, other);
        check.True(SelectedAddressLoads.Run(branched, Types(f, branched)), $"{platform} 条件已知的分支里也改写");
        check.Equal(Field(0x19, 8).ToString(), taken.Statements.OfType<Define>().Single().Value.ToString(), $"{platform} 条件已知时只读一臂");
    }

    /// <summary>同一份函数体，一份的入口登记了方法，另一份是没有登记的副本：求形状时不看签名，两边相同。</summary>
    private static void CopiedShape(Assertions check, Fixture f, string platform)
    {
        string Shape(ulong entry, bool typed)
        {
            var (bit, result) = (Temp(1), Temp(2));
            var block = new Block(entry) { End = entry + 0x20, Statements = [
                new Define(entry + 4, bit, Zero(new Compare(Cond.Ne, Input(f.Axis, 32), Expr.C(0, 32)))),
                new Define(entry + 8, result, new Load(Add(Add(Input(f.Self, 64), new Binary(BinOp.Shl, new Use(bit, 64), C(3), 64)), C(0x20)), 64)),
                new Return(entry + 12) { Pieces = [new(0, new Use(result, 64))] }] };
            var function = new MachineFunction { Entry = entry, Range = new(entry, entry + 0x20, CodeRegion.Managed, default), Blocks = [block] };
            function.Renumber();
            var rewriter = typed ? new IdiomRewriter(f.Facts) { RecordFilter = _ => false } : NormalizedShapes.Rewriter(f.Facts.Base);
            check.Equal("", string.Join("；", rewriter.Run(function).Errors), $"{platform} 求形状的改写没有错误");
            return NormalizedShapes.Render(function, [f.Self, f.Axis], _ => null);
        }
        check.Equal(Shape(0, false), Shape(0x9000, false), $"{platform} 登记的函数与没有登记的副本含条件位移时形状相同");
        check.True(Shape(0, true) != Shape(0x9000, true), $"{platform} 按签名改写时只有登记的一份认得出字段，两边不同");
    }

    /// <summary>
    /// 字段：int A 0x10、int B 0x14、bool C 0x18、bool D 0x19、object E 0x20、object F 0x28、int[] Items 0x30、object G 0x38、Owner Next 0x40，静态字段 object S 0、object T 8；结构体 Pair { int X; int Y }。
    /// 0x500 处的方法返回 bool，0x510 处的返回 int。
    /// </summary>
    private static Fixture Build(bool arm, TargetAbi target)
    {
        var types = RuleCheckModel.Build(false).Types;
        var holder = new TypeDef
        {
            Index = 700, Assembly = "Tests.dll", Namespace = "Tests", Name = "Owner", Token = 0, Attributes = TypeAttributes.Public,
            IsValueType = false, IsEnum = false, Size = 0x48,
        };
        FieldDef Field(string name, TypeRef type, int offset, FieldAttributes attributes = FieldAttributes.Public, TypeDef? owner = null) =>
            new() { Index = 700 + offset, Owner = owner ?? holder, Name = name, Type = type, Attributes = attributes, Offset = offset };
        holder.Fields =
        [
            Field("A", types.Int32, 0x10), Field("B", types.Int32, 0x14), Field("C", types.Boolean, 0x18), Field("D", types.Boolean, 0x19),
            Field("E", types.Object, 0x20), Field("F", types.Object, 0x28), Field("Items", new ArrayRef(types.Int32, 1), 0x30),
            Field("G", types.Object, 0x38), Field("Next", new DefinitionRef(holder, []), 0x40),
            Field("S", types.Object, 0, FieldAttributes.Public | FieldAttributes.Static), Field("T", types.Object, 8, FieldAttributes.Public | FieldAttributes.Static),
        ];
        var pair = new TypeDef
        {
            Index = 701, Assembly = "Tests.dll", Namespace = "Tests", Name = "Pair", Token = 0, Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout,
            IsValueType = true, IsEnum = false, Size = 8,
        };
        pair.Fields = [Field("X", types.Int32, 0, owner: pair), Field("Y", types.Int32, 4, owner: pair)];
        MethodRef Method(string name, bool isStatic, TypeRef returns, params TypeRef[] parameters) => new(new MethodDef
        {
            Index = 700, Owner = holder, Name = name, Token = 0, Attributes = MethodAttributes.Public | (isStatic ? MethodAttributes.Static : 0),
            ImplAttributes = 0, Slot = -1, ReturnType = returns, Parameters = parameters.Select((p, i) => new ParameterDef($"p{i}", p, 0, null, false)).ToArray(),
        }, [], []);
        var pick = Method("Pick", false, types.Int32, types.Int32, types.Boolean, types.Byte);
        var both = Method("Both", true, types.Int32, new ByRefRef(new DefinitionRef(pair, [])), new DefinitionRef(pair, []));
        var entries = new (ulong Address, MethodRef Method)[] { (0, pick), (PairEntry, both), (Callee, Method("Test", true, types.Boolean)), (Callee + 0x10, Method("Count", true, types.Int32)) }
            .ToDictionary(e => e.Address, e => new[] { new CodeEntry(e.Address, EntryKind.Method, e.Method, 0, null) });
        var model = RuleCheckModel.Build(false).Model;
        var map = new IndirectCallChecks.StubCodeMap(model.Image);
        var layouts = new FieldLayouts(model);
        IManagedAbi abi = arm ? new ManagedAbi(layouts, RuntimeLayoutTable.Get(target)) : target == TargetAbi.Msvc ? new Win64ManagedAbi(layouts) : new SysVManagedAbi(layouts);
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = model, Code = map, Scan = new IndirectCallChecks.StubScan(map), Machine = new IndirectCallChecks.StubMachine(model.Image),
            Usages = new UsageSlots { Slots = new Dictionary<ulong, UsageSlot>(), UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>() },
            Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
            Layouts = layouts, Abi = abi, RuntimeLayout = RuntimeLayoutTable.Get(target), Helpers = HelperDirectory.Empty,
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [.. entries.Values.SelectMany(e => e)], ByAddress = entries,
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        });
        Storage[] Registers(MethodRef method) => abi.Classify(method, out _)!.Arguments.Select(a => a.Pieces[0].Register).ToArray();
        var (arguments, pairs) = (Registers(pick), Registers(both));
        return new(facts, new DefinitionRef(holder, []), arguments[0], arguments[1], arguments[2], arguments[3], pairs[0], pairs[1], abi.Convention.IntegerResults[0]);
    }
}

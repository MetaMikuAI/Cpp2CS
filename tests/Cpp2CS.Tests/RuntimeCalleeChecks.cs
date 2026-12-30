using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>
/// 副本把运行时小函数展开在体内、登记方法留作调用时的身份推断。以取偶舍入再转整数为例，写出两份机器程序：
/// 先用解释器逐点执行，再看推断结论；数值不同的近似写法都不能认成同一个方法。
/// </summary>
internal static class RuntimeCalleeChecks
{
    private const ulong Split = 0x10000, Floor = 0x10400, Ceiling = 0x10800, Round = 0x10c00, Unnamed = 0x11000;
    private const ulong Prepare = 0x20000, Original = 0x21000, Second = 0x22000, Many = 0x23000, Scalars = 0x24000, Copy = 0x30000, Local = 0x31000, Caller = 0x40000;
    private const ulong Global = 0x90000, Stop = 0xdead0000;

    /// <summary>一个平台上写机器程序要用到的寄存器。Kept 是跨调用保留的浮点寄存器，没有时把值放进帧里；Overflow 是浮点转整数越界时的结果。</summary>
    private sealed record Target(string Name, CallingConvention Convention, IManagedAbi Abi, Storage Pointer, Storage? Kept, FloatOverflowMode Overflow);

    private static readonly Storage Value = Storage.Vec(0), Scratch = Storage.Gpr(0);

    private sealed class Listing
    {
        private readonly List<Func<ulong, Func<string, ulong>, Stmt>> lines = [];
        private readonly Dictionary<string, int> labels = [];
        public List<(ulong Target, bool Tail)> Calls { get; } = [];

        public Listing Mark(string label) { labels[label] = lines.Count; return this; }
        private Listing Add(Func<ulong, Func<string, ulong>, Stmt> line) { lines.Add(line); return this; }
        public Listing Let(Storage target, Expr value) => Add((at, _) => new Assign(at, target, value));
        public Listing Put(Expr address, Expr value) => Add((at, _) => new Store(at, address, value));
        public Listing When(Expr condition, string label) => Add((at, to) => new Branch(at, condition, to(label), at + 4));
        public Listing Go(string label) => Add((at, to) => new Jump(at, to(label)));
        public Listing Back() => Add((at, _) => new Return(at));
        public Listing Invoke(ulong target, bool tail = false)
        {
            Calls.Add((target, tail));
            return Add((at, _) => new Call(at, tail ? CallKind.Tail : CallKind.Direct, Expr.C(target, 64)));
        }

        public Listing Through(Expr target) => Add((at, _) => new Call(at, CallKind.Indirect, target));
        public Listing Leap(Expr target) => Add((at, _) => new IndirectJump(at, target));
        public Listing Unknown() => Add((at, _) => new Opaque(at, "unknown"));

        public (Dictionary<ulong, Stmt[]> Program, ulong End) At(ulong start) =>
            (lines.Select((line, i) => (At: start + 4 * (ulong)i, line)).ToDictionary(l => l.At, l => new[] { l.line(l.At, name => start + 4 * (ulong)labels[name]) }), start + 4 * (ulong)lines.Count);
    }

    private static Expr Low(int width) => new Read(Value, width);
    private static Expr F(double value) => Expr.C(BitConverter.DoubleToUInt64Bits(value), 64);
    private static Expr Float(BinOp op, Expr left, Expr right) => new Binary(op, left, right, 64);
    private static Expr Lane(Expr value) => new Insert(new Read(Value, 128), value, 0);

    /// <summary>取整写法的可变之处；默认就是取偶舍入后截断成 32 位有符号整数。</summary>
    private sealed record Shape
    {
        public double Half { get; init; } = 0.5;
        public bool Even { get; init; } = true;
        public bool Fraction { get; init; } = true;
        public ulong Up { get; init; } = Floor;
        public ulong Down { get; init; } = Ceiling;
        public int Bits { get; init; } = 32;
        public FloatOverflowMode? Overflow { get; init; }
        public Expr? Result { get; init; }
        public bool Touches { get; init; }
        public bool Loops { get; init; }
        public bool Prepares { get; init; } = true;
        public ulong Helper { get; init; } = Round;
        /// <summary>每个出口各带一份收尾，而不是跳到公共的收尾。</summary>
        public bool Split { get; init; } = true;
    }

    private static Listing SplitFunction(Target t)
    {
        var x = Low(64);
        var infinite = new Compare(Cond.FEq, new Unary(UnOp.FAbs, x, 64), F(double.PositiveInfinity));
        var fraction = new Select(infinite, new Binary(BinOp.And, x, Expr.C(1UL << 63, 64), 64), Float(BinOp.FSub, x, new Unary(UnOp.FTrunc, x, 64)), 64);
        return new Listing().Put(new Read(t.Pointer, 64), new Unary(UnOp.FTrunc, x, 64)).Let(Value, Lane(fraction)).Back();
    }

    /// <summary>向下或向上取整。spins 时先空转几圈：含循环的函数不能逐路径执行，只能留作调用。</summary>
    private static Listing Rounding(UnOp op, bool spins)
    {
        var listing = new Listing();
        if (spins) listing.Let(Scratch, new Load(Expr.C(Global, 64), 64))
            .Mark("loop").When(new Compare(Cond.Eq, new Read(Scratch, 64), Expr.C(0, 64)), "done")
            .Let(Scratch, new Binary(BinOp.Sub, new Read(Scratch, 64), Expr.C(1, 64), 64)).Go("loop").Mark("done");
        return listing.Let(Value, Lane(new Unary(op, Low(64), 64))).Back();
    }

    private sealed class Frame(Target t, Listing code, int size, int slot)
    {
        private readonly Storage sp = t.Convention.StackPointer;
        public Expr At(int offset) => new Binary(BinOp.Add, new Read(sp, 64), Expr.C((ulong)offset, 64), 64);
        /// <summary>被取地址的局部。</summary>
        public Expr Whole => new Load(At(slot), 64);
        /// <summary>没有跨调用保留的浮点寄存器时，用来保留整数结果的寄存器。</summary>
        public Storage Preserved => t.Convention.PreservedIntegers[0];
        public void Enter()
        {
            code.Let(sp, new Binary(BinOp.Sub, new Read(sp, 64), Expr.C((ulong)size, 64), 64));
            if (t.Convention.ReturnLink is { } link) code.Put(At(8), new Read(link, 64));
            if (t.Kept is { } kept) code.Put(At(0x20), new Read(kept, 128)).Let(kept, new Read(Value, 128));
            else code.Put(At(0x28), new Read(Preserved, 64));
        }
        public void Leave()
        {
            if (t.Kept is { } kept) code.Let(kept, new Load(At(0x20), 128));
            else code.Let(Preserved, new Load(At(0x28), 64));
            if (t.Convention.ReturnLink is { } link) code.Let(link, new Load(At(8), 64));
            code.Let(sp, At(size));
        }
        public Expr Kept => t.Kept is { } kept ? new Read(kept, 64) : new Load(At(0), 64);
        public void Address() => code.Let(t.Pointer, At(slot));
        public void Restore() => code.Let(Value, t.Kept is { } kept ? new Read(kept, 128) : new Ir.Convert(ConvKind.ZeroExtend, new Load(At(0), 64), 128));
    }

    /// <summary>取偶舍入：小数部分恰为一半时按整数部分的奇偶决定，否则加减一半再向下、向上取整。finish 写出一个出口的收尾。</summary>
    private static void EvenRounding(Shape s, Listing code, Frame frame, Action finish)
    {
        void Exit(string next) { if (s.Split) finish(); else code.Go(next); }
        if (!s.Fraction)
        {
            code.Let(Value, Lane(Float(BinOp.FAdd, frame.Kept, F(s.Half)))).Invoke(s.Up);
            finish();
            return;
        }
        code.When(new Compare(Cond.FUlt, Low(64), F(0)), "negative");
        foreach (var (name, half, op, round) in new[] { ("positive", s.Half, BinOp.FAdd, s.Up), ("negative", -s.Half, BinOp.FSub, s.Down) })
        {
            if (name == "negative") code.Mark("negative");
            frame.Address();
            code.Invoke(Split).When(new Compare(Cond.FUnordered, Low(64), F(half)), name + ".round").When(new Compare(Cond.FNe, Low(64), F(half)), name + ".round")
                .Let(Value, new Ir.Convert(ConvKind.ZeroExtend, frame.Whole, 128));
            if (s.Even)
                code.Let(Scratch, new Ir.Convert(ConvKind.FloatToSInt, Low(64), 64) { FloatOverflow = FloatOverflowMode.Indefinite })
                    .When(new Compare(Cond.Eq, new Binary(BinOp.And, new Read(Scratch, 8), Expr.C(1, 8), 8), Expr.C(0, 8)), "join");
            code.Let(Value, Lane(Float(op, Low(64), F(1))));
            Exit("join");
            code.Mark(name + ".round");
            frame.Restore();
            code.Let(Value, Lane(Float(op, Low(64), F(s.Half)))).Invoke(round);
            Exit("join");
        }
        code.Mark("join");
        finish();
    }

    /// <summary>单独的取偶舍入函数，返回双精度。</summary>
    private static Listing RoundFunction(Target t, Shape s)
    {
        var code = new Listing();
        var frame = new Frame(t, code, 0x38, t.Kept is null ? 0x10 : 0x40);
        frame.Enter();
        if (t.Kept is null) code.Put(frame.At(0), Low(64));
        if (s.Touches) code.Put(Expr.C(Global, 64), Expr.C(1, 64));
        if (s.Loops) code.Let(Scratch, Expr.C(3, 64)).Mark("spin").Let(Scratch, new Binary(BinOp.Sub, new Read(Scratch, 64), new Load(Expr.C(Global, 64), 64), 64))
            .When(new Compare(Cond.Ne, new Read(Scratch, 64), Expr.C(0, 64)), "spin");
        EvenRounding(s, code, frame, () => { frame.Leave(); code.Back(); });
        return code;
    }

    /// <summary>
    /// 单精度转成双精度，取整，再转成整数，另外调用一次有身份的方法。inline 时把取整函数写在体内。
    /// 有跨调用保留的浮点寄存器时先调用再取整，否则先取整、把整数结果留在保留的寄存器里再调用。
    /// </summary>
    private static Listing Converter(Target t, Shape s, bool inline)
    {
        var code = new Listing();
        // 展开的那份把局部放在调用方预留的归位空间里，两份的帧大小和局部位置都不同。
        var frame = new Frame(t, code, inline ? 0x38 : 0x48, inline && t.Kept is not null ? 0x50 : 0x18);
        frame.Enter();
        if (s.Prepares && t.Kept is not null) code.Invoke(Prepare);
        // 寄存器的高半部分，展开的那份留着实参原来的内容，另一份清成零。
        Expr Wide(Storage from) => new Ir.Convert(ConvKind.FloatToFloat, new Read(from, 32), 64) is var wide && inline
            ? new Insert(new Read(from, 128), wide, 0) : new Ir.Convert(ConvKind.ZeroExtend, wide, 128);
        if (inline && t.Kept is { } kept) code.Let(kept, Wide(kept)).Let(Value, new Read(kept, 128));
        else code.Let(Value, Wide(t.Kept ?? Value));
        void Finish()
        {
            code.Let(Scratch, s.Result ?? new Ir.Convert(ConvKind.FloatToSInt, Low(64), s.Bits) { FloatOverflow = s.Overflow ?? t.Overflow });
            if (s.Prepares && t.Kept is null) code.Let(frame.Preserved, new Read(Scratch, 64)).Invoke(Prepare).Let(Scratch, new Read(frame.Preserved, 64));
            frame.Leave();
            code.Back();
        }
        if (inline)
        {
            if (t.Kept is null) code.Put(frame.At(0), Low(64));
            EvenRounding(s, code, frame, Finish);
        }
        else
        {
            code.Invoke(s.Helper);
            Finish();
        }
        return code;
    }

    private sealed record World(Target Target, Dictionary<ulong, Stmt[]> Program, BaseFacts Facts)
    {
        /// <summary>从入口执行到返回，实参寄存器的高半部分填入无关内容。</summary>
        public int? Run(ulong entry, float argument)
        {
            var convention = Target.Convention;
            var evaluator = new Evaluator(convention.ReturnLink, convention.StackPointer);
            evaluator.Registers[convention.StackPointer] = 0x70000000;
            evaluator.Registers[Value] = ((UInt128)0x1234567812345678 << 64) | 0xabcdef0000000000 | BitConverter.SingleToUInt32Bits(argument);
            if (convention.ReturnLink is { } link) evaluator.Registers[link] = Stop;
            for (var i = 0; i < 8; i++) evaluator.Written[0x70000000 + (ulong)i] = (byte)(Stop >> (8 * i));
            for (var i = 0; i < 8; i++) evaluator.Written[Global + (ulong)i] = (byte)(i == 0 ? 1 : 0);
            var pc = entry;
            for (var steps = 0; steps < 1000; steps++)
            {
                evaluator.Run(Program[pc], pc, pc + 4);
                if (evaluator.Failure is not null || evaluator.NextPc is not { } next) return null;
                evaluator.NextPc = null;
                if (next == Stop) return (int)(uint)evaluator.Get(Scratch);
                pc = next;
            }
            return null;
        }

        public string? Identity(ulong address = Copy) => UnregisteredInference.Build(Facts).At(address)?.Definition.Name;
    }

    /// <summary>登记方法 Convert 及内部调用的各份实现、没有登记的副本与它的一个调用者。</summary>
    private static World Create(Target t, Listing copy, Listing? original = null, Listing? round = null, Action<Dictionary<ulong, (CodeRegion Region, Listing Code)>>? change = null,
        Func<CodeFunction, CodeFunction>? function = null, Dictionary<ulong, RuntimeHelper>? helpers = null, bool named = true,
        (string Result, string Parameter)[]? scalars = null, ulong? nameless = null, bool narrow = false)
    {
        var bodies = new Dictionary<ulong, (CodeRegion Region, Listing Code)>
        {
            [Split] = (CodeRegion.Runtime, SplitFunction(t)), [Floor] = (CodeRegion.Runtime, Rounding(UnOp.FFloor, spins: true)), [Ceiling] = (CodeRegion.Runtime, Rounding(UnOp.FCeil, spins: false)),
            [Round] = (CodeRegion.Runtime, round ?? RoundFunction(t, new())), [Prepare] = (CodeRegion.Managed, new Listing().Back()),
            [Original] = (CodeRegion.Managed, original ?? Converter(t, new(), inline: false)), [Copy] = (CodeRegion.Managed, copy),
            [Caller] = (CodeRegion.Managed, new Listing().Invoke(Copy, tail: true)),
        };
        change?.Invoke(bodies);
        var functions = new List<CodeFunction>();
        var program = new Dictionary<ulong, Stmt[]>();
        var references = new List<CodeRef[]>();
        foreach (var (start, (region, code)) in bodies.OrderBy(b => b.Key))
        {
            var (statements, end) = code.At(start);
            foreach (var (at, statement) in statements) program[at] = statement;
            var range = new CodeFunction(start, end, region, BoundaryEvidence.Pdata);
            functions.Add(function?.Invoke(range) ?? range);
            references.Add([.. statements.SelectMany(s => s.Value).OfType<Call>().Where(c => c.Target is Const).Select(c => new CodeRef(c.Address, ((Const)c.Target).Value, c.Kind == CallKind.Tail ? RefKind.TailCall : RefKind.Call, 0))]);
        }
        var types = new List<TypeDef>();
        TypeDef Type(string assembly, string ns, string name, bool value)
        {
            types.Add(new() { Index = types.Count, Assembly = assembly, Namespace = ns, Name = name, Token = 0, Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = value, IsEnum = false });
            return types[^1];
        }
        TypeRef Primitive(string name) => new DefinitionRef(Type("mscorlib.dll", "System", name, true), []);
        var (single, number, integer, nothing) = (Primitive("Single"), Primitive("Double"), Primitive("Int32"), new PrimitiveRef("void"));
        var owner = Type("Tests.dll", "Tests", "Rounding", false);
        var methods = new List<MethodDef>();
        MethodDef Method(string name, ulong address, TypeRef result, params TypeRef[] parameters)
        {
            methods.Add(new()
            {
                Index = methods.Count, Owner = owner, Name = name, Token = (uint)(0x06000001 + methods.Count), Attributes = MethodAttributes.Public | MethodAttributes.Static,
                ImplAttributes = 0, Slot = -1, Address = address, ReturnType = result, Parameters = [.. parameters.Select((p, i) => new ParameterDef($"p{i}", p, 0, null, false))],
            });
            return methods[^1];
        }
        var registered = new List<MethodDef> { Method("Prepare", Prepare, nothing), Method("Convert", Original, integer, single) };
        if (bodies.ContainsKey(Second)) registered.Add(Method("Other", Second, narrow ? Primitive("Int16") : integer, single));
        if (bodies.ContainsKey(Many)) registered.Add(Method("Many", Many, nothing, [.. Enumerable.Repeat(integer, 9)]));
        // 同一地址上的几个方法，收一个标量浮点。
        foreach (var (result, parameter) in scalars ?? []) registered.Add(Method("Scalar", Scalars, Named(result), Named(parameter)));
        TypeRef Named(string name) => name switch { "Single" => single, "Double" => number, _ => nothing };
        var native = new Dictionary<ulong, MethodDef[]>
        {
            [Split] = [Method("Split", 0, number, number, new PointerRef(number))], [Floor] = [Method("Floor", 0, number, number)],
            [Ceiling] = [Method("Ceiling", 0, number, number)], [Round] = [Method("Round", 0, number, number)],
        };
        if (!named) native.Remove(Ceiling);
        var map = new Map(functions);
        var entries = registered.Select(m => new CodeEntry(m.Address, EntryKind.Method, new MethodRef(m, [], []), 0, null)).ToList();
        // 登记过、但不知道是哪个方法的入口。
        if (nameless is { } unknown) entries.Add(new(unknown, EntryKind.GenericMethod, null, 0, null));
        return new(t, program, new BaseFacts
        {
            Model = new ProgramModel
            {
                Image = map.Image, MetadataVersion = 31, Assemblies = [], Types = [.. types], Methods = [.. methods], Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
                Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
            },
            Code = map, Scan = new Scan(map, references), Machine = new Machine(program, t.Convention), Abi = t.Abi, Checks = new(),
            Usages = new() { Slots = new Dictionary<ulong, UsageSlot>(), UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>() },
            Helpers = new HelperDirectory(helpers ?? []), InternalCalls = new(native, native.Keys.ToHashSet()),
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = entries, ByAddress = entries.GroupBy(e => e.Address).ToDictionary(g => g.Key, g => g.ToArray()),
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        });
    }

    private static readonly float[] Points =
    [
        0f, -0f, 0.25f, -0.25f, 0.5f, -0.5f, 0.75f, -0.75f, 1f, -1f, 1.5f, -1.5f, 2.5f, -2.5f, 3.5f, -3.5f, 2.4999998f, -2.4999998f, 0.49999997f, -0.49999997f, 8388607.5f, -8388607.5f,
        16777216f, 2147483520f, -2147483648f, 2147483648f, -2147483904f, 4294967296f, 4294967808f, 1e19f, -1e19f, float.MaxValue, float.Epsilon, float.NaN, float.PositiveInfinity, float.NegativeInfinity,
    ];

    private static int Expected(Target t, float x) => Math.Round((double)x, MidpointRounding.ToEven) is >= int.MinValue and <= int.MaxValue and var rounded ? (int)rounded
        : t.Overflow == FloatOverflowMode.Indefinite || x < 0 ? int.MinValue : float.IsNaN(x) ? 0 : int.MaxValue;

    public static void Run(Assertions check)
    {
        var layouts = new Layouts();
        Target[] targets =
        [
            new("Win64", X64Machine.CreateWin64Convention(), new Win64ManagedAbi(layouts), X64Registers.GprRdx, Storage.Vec(6), FloatOverflowMode.Indefinite),
            new("SysV", X64Machine.CreateSysVConvention(), new SysVManagedAbi(layouts), X64Registers.GprRdi, null, FloatOverflowMode.Indefinite),
            new("ARM64", Arm64Machine.CreateConvention(), new ManagedAbi(layouts, RuntimeLayoutTable.Get(TargetAbi.Itanium)), Storage.Gpr(0), null, FloatOverflowMode.Saturate),
        ];
        foreach (var t in targets) Inlined(check, t);
        PathEquivalenceCases(check);
    }

    private static void Inlined(Assertions check, Target t)
    {
        World Of(Shape copy) => Create(t, Converter(t, copy, inline: true));
        var world = Of(new());
        foreach (var x in Points)
        {
            check.Equal(Expected(t, x), world.Run(Original, x), $"{t.Name}：留作调用的取整在 {x} 处的结果");
            check.Equal(Expected(t, x), world.Run(Copy, x), $"{t.Name}：展开在体内的取整在 {x} 处的结果");
        }
        check.Equal("Convert", world.Identity(), $"{t.Name}：把取整函数展开在体内、复制了尾部的副本认成登记方法");
        check.Equal("Convert", Of(new() { Split = false }).Identity(), $"{t.Name}：不复制尾部的同样认得");

        // 数值不同的写法：每一种都至少在一个输入上给出不同结果，因此不能认。
        var unsigned = new Ir.Convert(ConvKind.Truncate, new Ir.Convert(ConvKind.FloatToSInt, Low(64), 64) { FloatOverflow = FloatOverflowMode.Indefinite }, 32);
        (string Name, Shape Shape)[] different =
        [
            ("远离零取整（没有奇偶判断）", new() { Even = false }), ("加一半再向下取整", new() { Fraction = false }), ("一半的常数差一个末位", new() { Half = 0.49999999999999994 }),
            ("正数一侧改用向上取整", new() { Up = Ceiling }), ("负数一侧改用向下取整", new() { Down = Floor }),
            ("先转成 64 位再取低 32 位", new() { Result = unsigned }), ("越界时的结果不同", new() { Overflow = t.Overflow == FloatOverflowMode.Saturate ? FloatOverflowMode.Indefinite : FloatOverflowMode.Saturate }),
        ];
        foreach (var (name, shape) in different)
        {
            var other = Of(shape);
            check.True(Points.Any(x => other.Run(Copy, x) != world.Run(Original, x)), $"{t.Name}：{name}确实有不同的结果");
            check.True(other.Identity() is null, $"反例：{t.Name}：{name}，不认");
        }
        // 只做截断的方法连调用都不同；登记的近似方法各认各的。
        var truncating = new Listing().Invoke(Prepare).Let(Scratch, new Ir.Convert(ConvKind.FloatToSInt, new Ir.Convert(ConvKind.FloatToFloat, Low(32), 64), 32) { FloatOverflow = FloatOverflowMode.Indefinite }).Back();
        check.True(Create(t, truncating).Identity() is null, $"反例：{t.Name}：只截断，不认");
        var away = new Shape { Even = false, Helper = Unnamed };
        World Both(Shape copy) => Create(t, Converter(t, copy, inline: true), change: b =>
        {
            b[Unnamed] = (CodeRegion.Runtime, RoundFunction(t, away));
            b[Second] = (CodeRegion.Managed, Converter(t, away, inline: false));
        });
        check.Equal("Other", Both(new() { Even = false }).Identity(), $"{t.Name}：远离零取整的副本认成登记的远离零取整方法");
        check.Equal("Convert", Both(new()).Identity(), $"{t.Name}：同时登记了远离零取整的方法，取偶的副本仍只认取偶的方法");

        var inlined = Converter(t, new(), inline: true);
        check.True(Create(t, inlined, change: b => b[Second] = (CodeRegion.Managed, Converter(t, new(), inline: false))).Identity() is null, $"反例：{t.Name}：两个登记定义都相同，不认");
        check.True(Create(t, inlined, round: RoundFunction(t, new() { Touches = true })).Identity() is null, $"反例：{t.Name}：小函数另写了全局数据，不认");
        check.True(Create(t, inlined, round: RoundFunction(t, new() { Loops = true })).Identity() is null, $"反例：{t.Name}：要展开的小函数含循环，不认");
        check.True(Create(t, Converter(t, new() { Prepares = false }, inline: true), Converter(t, new() { Prepares = false }, inline: false)).Identity() is null,
            $"反例：{t.Name}：除了小函数没有任何有身份的引用，不作判断");
        check.True(Create(t, inlined, named: false).Identity() is null, $"反例：{t.Name}：签名未知的调用不知道收哪些实参，不认");
        CodeFunction Guarded(CodeFunction f, ulong start) => f.Start == start ? f with { ExceptionRegions = [new(f.Start, f.End, 0)] } : f;
        foreach (var (name, start) in new[] { ("小函数", Round), ("副本", Copy), ("登记方法", Original) })
            check.True(Create(t, inlined, function: f => Guarded(f, start)).Identity() is null, $"反例：{t.Name}：{name}有异常区，不认");
        check.True(Create(t, inlined, function: f => f.Start == Round ? f with { End = f.Start + 0x400 } : f).Identity() is "Convert"
            && Create(t, inlined, function: f => f.Start == Round ? f with { End = f.Start + 0x404 } : f, change: b => b.Remove(Unnamed)).Identity() is null, $"反例：{t.Name}：小函数超过大小上限，不展开");
        check.True(Create(t, inlined, Converter(t, new() { Helper = Round + 4 }, inline: false)).Identity() is null, $"反例：{t.Name}：调用落在运行时函数的中间，不展开");
        check.True(Create(t, inlined, nameless: Prepare).Identity() is null, $"反例：{t.Name}：被调地址上还登记了不知道是谁的方法，不认");
        check.True(Create(t, inlined, helpers: new() { [Round] = new(Round, HelperKind.NullCheck, null, "test", 1) }).Identity() is null, $"反例：{t.Name}：有身份的运行时函数不展开");
        check.True(Create(t, inlined, Converter(t, new() { Helper = Local }, inline: false), change: b => b[Local] = (CodeRegion.Managed, RoundFunction(t, new()))).Identity() is null,
            $"反例：{t.Name}：托管代码里的函数不当作运行时小函数展开");
        check.Equal("Convert", Create(t, inlined, Converter(t, new() { Split = false }, inline: true)).Identity(), $"{t.Name}：没有要展开的小函数，只是尾部复制不同时也认得");
        // 只差返回宽度的方法：结果先截成 16 位再符号扩展。副本是返回 32 位的那个方法的，低 16 位和它相同，越过 16 位就不同。
        var narrow = Converter(t, new() { Result = new Ir.Convert(ConvKind.SignExtend, new Ir.Convert(ConvKind.Truncate, new Ir.Convert(ConvKind.FloatToSInt, Low(64), 32) { FloatOverflow = t.Overflow }, 16), 32) }, inline: false);
        World Narrow(Func<CodeFunction, CodeFunction>? function = null) => Create(t, inlined, Converter(t, new() { Split = false }, inline: true), function: function, narrow: true, change: b => b[Second] = (CodeRegion.Managed, narrow));
        check.True(Narrow().Run(Copy, 40000f) != Narrow().Run(Second, 40000f), $"{t.Name}：返回 16 位的方法在 40000 处的结果确实不同");
        check.Equal("Convert", Narrow().Identity(), $"{t.Name}：认成返回宽度相同的方法");
        check.True(Narrow(f => Guarded(f, Original)).Identity() is null, $"反例：{t.Name}：真正的原方法不能比较时，不认成只差返回宽度的方法");
        check.Equal("Other", Create(t, inlined, change: b => b[Second] = (CodeRegion.Managed, Converter(t, new(), inline: true))).Identity(), $"{t.Name}：有形状完全相同的登记方法时，不看展开后才相同的");

        // 机器码同形、守卫或地址的用途却逐条核对不出来：归一之后相同才认。形状里抹掉的正是常数与地址，只差一个常数、一个数据地址的同形方法不能认。
        string? Shaped(Listing copy, Listing registered, bool twice = false) => Create(t, copy, registered, change: b => { if (twice) b[Second] = (CodeRegion.Managed, registered); }) is var world
            ? (world with { Facts = world.Facts with { ShapeEvidence = new OneShape(Copy, Original, twice ? Second : Original) } }).Identity() : null;
        Listing Marked(ulong value, ulong at = Global) => new Listing().Invoke(Prepare).Put(Expr.C(at, 64), new Read(Storage.Gpr(1), 64)).Let(Scratch, Expr.C(value, 64)).Back();
        check.Equal("Convert", Shaped(Marked(5), Marked(5)), $"{t.Name}：同形、核对不出地址用途，归一之后相同");
        check.True(Shaped(Marked(6), Marked(5)) is null, $"反例：{t.Name}：同形，只差返回的常数");
        check.True(Shaped(Marked(5, Global + 8), Marked(5)) is null, $"反例：{t.Name}：同形，只差写到哪个静态字段");
        check.True(Shaped(new Listing().Put(Expr.C(Global, 64), new Read(Storage.Gpr(1), 64)).Back(), new Listing().Put(Expr.C(Global, 64), new Read(Storage.Gpr(1), 64)).Back()) is null, $"反例：{t.Name}：同形，但没有任何有身份的引用");
        check.True(Shaped(Marked(5), Marked(5), twice: true) is null, $"反例：{t.Name}：两个登记方法都同形，不认");

        // 栈实参读没读：读出来直接返回、参加运算、转交给别人的都算；只读别的槽的不算。
        var slot = Storage.Slot(t.Convention.ShadowSpaceSize);
        Expr Incoming(int extra) => new Load(new Binary(BinOp.Add, new Read(t.Convention.StackPointer, 64), Expr.C((ulong)(t.Convention.IncomingStackArgumentOffset(t.Abi.DataLayout) + t.Convention.ShadowSpaceSize + extra), 64), 64), 64);
        bool Reads(Listing code) => new Cpp2CS.Kernel.Callees.NativeCalleeFacts(new ProgramFacts(Create(t, code).Facts), false).ReadsStack(Copy, slot);
        check.True(Reads(new Listing().Let(Scratch, Incoming(0)).Back()) && Reads(new Listing().Put(Expr.C(Global, 64), Incoming(0)).Back()), $"{t.Name}：栈实参读出来返回或写到别处，都是读过");
        check.True(!Reads(new Listing().Let(Scratch, Incoming(8)).Back()) && !Reads(new Listing().Back()), $"反例：{t.Name}：读的是下一个槽、什么都没读");
        // 不认识的指令读了什么看不出来；外提的处理体是另外的函数，经父函数的帧读它的实参，父函数自己可以一次也不读。
        check.True(Reads(new Listing().Unknown().Back()), $"{t.Name}：函数里有不认识的指令，一律按读过");
        bool Handled(int extra)
        {
            var world = Create(t, new Listing().Invoke(Prepare).Back());
            return new NativeCalleeFacts(new ProgramFacts(world.Facts with { Machine = new Machine(world.Program, t.Convention) { Exceptions = new OutlinedHandler([new Store(0x7ffff000, Expr.C(Global, 64), Incoming(extra)), new Return(0x7ffff004)]) } }), false).ReadsStack(Copy, slot);
        }
        check.True(Handled(0), $"{t.Name}：只有外提的处理体读栈实参，也是读过");
        check.True(!Handled(8), $"反例：{t.Name}：处理体读的是下一个槽");

        // 寄存器实参：出口跳到哪里说不清时，在那之前每条路上都已经整个改写、又没有人读过的，仍是不读。
        var (first, second) = (t.Convention.IntegerArguments[0], t.Convention.IntegerArguments[1]);
        bool Unread(Storage register, Listing code)
        {
            var world = Create(t, new Listing().Back(), change: b => b[Many] = (CodeRegion.Managed, code));
            return new NativeCalleeFacts(new ProgramFacts(world.Facts), true).UnusedInput(Many, register);
        }
        Listing Leaves(Action<Listing> before) { var code = new Listing(); before(code); return code.Leap(new Read(Storage.Gpr(11), 64)); }
        Expr Table(Storage from) => new Load(new Load(new Read(from, 64), 64), 64);
        check.True(Unread(first, Leaves(c => c.Let(Storage.Gpr(11), Table(second)).Let(first, new Read(second, 64)))), $"{t.Name}：间接跳转之前改写了第一个实参，没有读过");
        check.True(!Unread(second, Leaves(c => c.Let(Storage.Gpr(11), Table(second)).Let(first, new Read(second, 64)))), $"反例：{t.Name}：第二个实参读过");
        check.True(!Unread(first, Leaves(c => c.Let(Storage.Gpr(11), Table(second)))), $"反例：{t.Name}：跳转时第一个实参还是入口的值，去的地方可能读它");
        check.True(!Unread(first, Leaves(c => c.When(new Compare(Cond.Eq, new Read(second, 64), Expr.C(0, 64)), "leave").Let(first, new Read(second, 64)).Mark("leave").Let(Storage.Gpr(11), Table(second)))), $"反例：{t.Name}：有一条路没有改写");
        // 虚调用：目标与 MethodInfo 取自同一个虚表项，MethodInfo 是最后一个实参，排在它后面的寄存器没有传东西。
        var third = t.Convention.IntegerArguments[2];
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        Listing Virtual(Storage info, long entry, long method, bool stacked = false)
        {
            Expr Item(long offset) => new Load(new Binary(BinOp.Add, new Read(Storage.Gpr(10), 64), Expr.C((ulong)(layout.ClassVtable + offset), 64), 64), 64);
            var code = new Listing().Let(Storage.Gpr(10), new Load(new Read(first, 64), 64)).Let(Storage.Gpr(11), Item(entry)).Let(info, Item(method));
            if (stacked) code.Put(new Binary(BinOp.Add, new Read(t.Convention.StackPointer, 64), Expr.C((ulong)t.Convention.ShadowSpaceSize, 64), 64), new Read(info, 64));
            return code.Through(new Read(Storage.Gpr(11), 64)).Back();
        }
        var (item, half) = (layout.VirtualInvokeDataSize, layout.VirtualInvokeDataSize / 2);
        check.True(Unread(third, Virtual(second, item, item + half)), $"{t.Name}：MethodInfo 在第二个寄存器，虚调用没有用到第三个");
        check.True(!Unread(first, Virtual(second, item, item + half)) && !Unread(second, Virtual(third, item, item + half)), $"反例：{t.Name}：MethodInfo 前面的寄存器是实参");
        check.True(!Unread(third, Virtual(second, item, half)) && !Unread(third, Virtual(second, half, item)), $"反例：{t.Name}：寄存器里不是这一项的 MethodInfo，说不清它是不是最后一个");
        // 整数与浮点实参共用位置时，浮点那一位的整数寄存器空着，可以借来把 MethodInfo 搬到栈上；后面的寄存器照样是实参。
        check.True(!Unread(third, Virtual(second, item, item + half, stacked: true)), $"反例：{t.Name}：MethodInfo 从栈上传，寄存器只是经过");

        // 登记过的托管小方法也会在别的翻译单元里展开：哪一边展开都认得，凭两边都调用的、大得不会展开的那个方法找到彼此；它的内容不同、太大或有异常区时不认。
        World Helped(bool copied, Shape shape, Func<CodeFunction, CodeFunction>? change = null)
        {
            var (called, expanded) = (Converter(t, new() { Helper = Scalars }, inline: false), Converter(t, new(), inline: true));
            return Create(t, copied ? called : expanded, copied ? expanded : called, scalars: [("Double", "Double")], function: f => f.Start == Prepare ? f with { End = f.Start + 0x204 } : change?.Invoke(f) ?? f, change: b => b[Scalars] = (CodeRegion.Managed, RoundFunction(t, shape)));
        }
        foreach (var copied in new[] { false, true })
        {
            var side = copied ? "副本里留作调用、原方法里展开" : "副本里展开、原方法里留作调用";
            check.Equal("Convert", Helped(copied, new()).Identity(), $"{t.Name}：托管小方法在{side}，认得");
            check.True(Helped(copied, new() { Even = false }).Identity() is null, $"反例：{t.Name}：托管小方法在{side}，内容不同");
            check.True(Helped(copied, new(), f => f.Start == Scalars ? f with { End = f.Start + 0x104 } : f).Identity() is null, $"反例：{t.Name}：托管小方法在{side}，超过大小上限");
            check.True(Helped(copied, new(), f => Guarded(f, Scalars)).Identity() is null, $"反例：{t.Name}：托管小方法在{side}，有异常区");
        }

        // 标量浮点只有低位有定义：同一地址有几个方法时按最宽的算。两份程序的实参只在 32 位以上不同，结果按 64 位取用。
        Listing Scalar(bool inline, bool uses)
        {
            var one = Expr.C(BitConverter.SingleToUInt32Bits(1f), 32);
            var code = new Listing().Let(Value, uses || !inline ? new Ir.Convert(ConvKind.ZeroExtend, one, 128) : new Insert(new Read(Value, 128), one, 0)).Invoke(Scalars)
                .Let(Scratch, uses ? new Ir.Convert(ConvKind.FloatToSInt, Low(64), 64) { FloatOverflow = t.Overflow } : Expr.C(5, 64));
            if (inline) code.Let(Scratch, new Binary(BinOp.Add, new Read(Scratch, 64), Expr.C(1, 64), 64)); else code.Invoke(Unnamed);
            return code.Back();
        }
        string? Widest(bool uses, params (string Result, string Parameter)[] scalars) => Create(t, Scalar(inline: true, uses), Scalar(inline: false, uses), scalars: scalars, change: b =>
        {
            b[Unnamed] = (CodeRegion.Runtime, new Listing().Let(Scratch, new Binary(BinOp.Add, new Read(Scratch, 64), Expr.C(1, 64), 64)).Back());
            b[Scalars] = (CodeRegion.Managed, new Listing().Back());
        }).Identity();
        check.Equal("Convert", Widest(uses: false, ("void", "Single")), $"{t.Name}：单精度实参只看低 32 位");
        check.True(Widest(uses: false, ("void", "Double")) is null, $"反例：{t.Name}：双精度实参的高 32 位不同，不认");
        check.True(Widest(uses: false, ("void", "Single"), ("void", "Double")) is null && Widest(uses: false, ("void", "Double"), ("void", "Single")) is null,
            $"反例：{t.Name}：同一地址有双精度的方法时，高 32 位也算实参");
        check.True(Widest(uses: true, ("Single", "Single")) is null, $"反例：{t.Name}：单精度结果的高 32 位没有定义，取用了就不认");
        check.Equal("Convert", Widest(uses: true, ("Double", "Single")), $"{t.Name}：双精度结果 64 位都有定义");
        check.Equal("Convert", Widest(uses: true, ("Single", "Single"), ("Double", "Single")), $"{t.Name}：同一地址有返回双精度的方法时，64 位都算结果");
        check.Equal("Convert", Widest(uses: true, ("Double", "Single"), ("Single", "Single")), $"{t.Name}：同一地址几个方法的先后不影响结论");

        // 经栈传递的实参不在调用里：同一个槽随后又当局部用时，写进去的实参会被当作无用的写入清掉。
        Listing Passing(ulong callee, int[] slots, ulong value, bool inline)
        {
            var code = new Listing();
            var frame = new Frame(t, code, 0x78, 0x60);
            frame.Enter();
            // 先调用：各实参寄存器还是入口的值，两份程序相同，只有栈上的不同。
            foreach (var slot in slots) code.Put(frame.At(slot), Expr.C(value, 64));
            code.Invoke(callee).Invoke(Prepare);
            foreach (var slot in slots) code.Put(frame.At(slot), Expr.C(7, 64));
            code.Let(Scratch, new Binary(BinOp.Add, new Load(frame.At(slots[0]), 64), new Load(frame.At(slots[^1]), 64), 64));
            if (inline) code.Let(Scratch, new Binary(BinOp.Add, new Read(Scratch, 64), Expr.C(1, 64), 64));
            else code.Invoke(Unnamed);
            frame.Leave();
            return code.Back();
        }
        string? Passed(ulong callee, int[] slots, ulong value, CodeRegion region, Dictionary<ulong, RuntimeHelper>? helpers = null) =>
            Create(t, Passing(callee, slots, value, inline: true), Passing(callee, slots, 2, inline: false), helpers: helpers, change: b =>
            {
                b[Unnamed] = (CodeRegion.Runtime, new Listing().Let(Scratch, new Binary(BinOp.Add, new Read(Scratch, 64), Expr.C(1, 64), 64)).Back());
                b[callee] = (region, new Listing().Back());
            }).Identity();
        int[] stacked = t.Convention.ShadowSpaceSize > 0 ? [0x30, 0x40] : [0, 0x10];
        check.Equal("Convert", Passed(Prepare, stacked, 2, CodeRegion.Managed), $"{t.Name}：展开没有栈帧的小函数后认成登记方法");
        check.True(Passed(Many, stacked, 1, CodeRegion.Managed) is null, $"反例：{t.Name}：被调方从栈上取的实参不同，不认");
        if (t.Convention.IntegerArguments.Length < 6)
            check.True(Passed(Local, [0x20, 0x28], 1, CodeRegion.Runtime, new() { [Local] = new(Local, HelperKind.VirtualMethodLookup, null, "test", 1) { Prototype = new(null, 6, false) } }) is null,
                $"反例：{t.Name}：运行时函数从栈上取的实参不同，不认");
        check.True(Passed(Local, stacked, 1, CodeRegion.Runtime) is null, $"反例：{t.Name}：签名未知的函数可能从栈上取实参，不认");
        Listing Through(bool inline)
        {
            var code = new Listing().Invoke(Prepare).Through(new Load(Expr.C(Global, 64), 64));
            if (inline) code.Let(Scratch, new Binary(BinOp.Add, new Read(Scratch, 64), Expr.C(1, 64), 64)); else code.Invoke(Unnamed);
            return code.Back();
        }
        check.True(Create(t, Through(inline: true), Through(inline: false), change: b => b[Unnamed] = (CodeRegion.Runtime, new Listing().Let(Scratch, new Binary(BinOp.Add, new Read(Scratch, 64), Expr.C(1, 64), 64)).Back())).Identity() is null,
            $"反例：{t.Name}：间接调用不知道被调方收哪些实参，不认");
    }

    /// <summary>逐路径比较本身的正例与反例，直接用 SSA 形式写出两个函数。</summary>
    private static void PathEquivalenceCases(Assertions check)
    {
        const ulong Callee = 0x5000;
        var (x, y) = (new Use(new(Storage.Gpr(1), 0), 64), new Use(new(Storage.Gpr(2), 0), 64));
        var vector = new Use(new(Value, 0), 128);
        static Variable V(int version, Storage? storage = null) => new(storage ?? Storage.Gpr(0), version);
        static Use U(int version, Storage? storage = null) => new(V(version, storage), (storage ?? Storage.Gpr(0)).Width);
        static Expr Plus(Expr value, long offset) => new Binary(BinOp.Add, value, Expr.C((ulong)offset, 64), 64);
        static Expr At(Expr value, long offset = 0) => new Load(offset == 0 ? value : Plus(value, offset), 64);
        static Stmt Set(int version, Expr value) => new Define(0, V(version), value);
        static Stmt Returns(params Expr[] values) => new Return(0) { Pieces = [.. values.Select((v, i) => new ReturnPiece(8 * i, v))] };
        Call Calls(int version, params Expr[] arguments) => new(0, CallKind.Direct, Expr.C(Callee, 64))
        {
            Arguments = arguments, Sources = [.. arguments.Select((_, i) => Storage.Gpr(1 + i))], Results = [Scratch], Defines = [V(version)],
        };
        // 块从 0 起编号，跳转目标写块号。
        static MachineFunction Function(params Stmt[][] bodies)
        {
            var blocks = bodies.Select((b, i) => new Block((ulong)i) { Statements = [.. b], Index = i }).ToList();
            foreach (var block in blocks)
                foreach (var target in block.Statements.LastOrDefault() switch { Branch b => new[] { b.Target, b.Fallthrough }, Jump j => [j.Target], _ => [] })
                    MachineFunction.AddEdge(block, blocks[(int)target]);
            return new() { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, BoundaryEvidence.Pdata), Blocks = blocks };
        }
        bool Same(MachineFunction a, MachineFunction b, int width = 0, bool saved = false) => PathEquivalence.Same(a, b, c => c,
            (_, register) => width > 0 ? width : register.Width, _ => s => saved && s is Store { Target: FrameAddress }, (8, 0x28));
        void Equal(string name, MachineFunction a, MachineFunction b) => check.True(Same(a, b), $"逐路径比较：{name}");
        void Different(string name, MachineFunction a, MachineFunction b) => check.True(!Same(a, b), $"逐路径比较反例：{name}");

        Expr IsZero(Expr value) => new Compare(Cond.Eq, value, Expr.C(0, 64));
        MachineFunction Choice(Cond cond, ulong target, ulong fallthrough, ulong first = 1, ulong second = 2) =>
            Function([new Branch(0, new Compare(cond, x, Expr.C(0, 64)), target, fallthrough)], [Returns(Expr.C(first, 64))], [Returns(Expr.C(second, 64))]);
        Equal("条件取反、两臂对调", Choice(Cond.Eq, 1, 2), Choice(Cond.Ne, 2, 1));
        Different("条件取反、两臂不对调", Choice(Cond.Eq, 1, 2), Choice(Cond.Ne, 1, 2));
        Different("一条路径的返回值不同", Choice(Cond.Eq, 1, 2), Choice(Cond.Eq, 1, 2, second: 3));
        Different("条件不同", Choice(Cond.Eq, 1, 2), Choice(Cond.Slt, 1, 2));
        Different("条件不同也不相反，两臂对调", Choice(Cond.Eq, 1, 2), Choice(Cond.Slt, 2, 1));
        Equal("公共的尾部与各自的一份", Function([new Branch(0, IsZero(x), 1, 2)], [Set(1, x), new Jump(0, 3)], [Set(2, y), new Jump(0, 3)], [new Phi(0, V(3), [V(1), V(2)]), Returns(Plus(U(3), 1))]),
            Function([new Branch(0, IsZero(x), 1, 2)], [Returns(Plus(x, 1))], [Returns(Plus(y, 1))]));
        Different("合流取了另一臂的值", Function([new Branch(0, IsZero(x), 1, 2)], [Set(1, x), new Jump(0, 3)], [Set(2, y), new Jump(0, 3)], [new Phi(0, V(3), [V(2), V(1)]), Returns(Plus(U(3), 1))]),
            Function([new Branch(0, IsZero(x), 1, 2)], [Returns(Plus(x, 1))], [Returns(Plus(y, 1))]));
        Equal("展开之后已知的条件只走一臂", Function([Set(1, Expr.C(0, 64)), new Branch(0, IsZero(U(1)), 1, 2)], [Returns(x)], [Returns(y)]), Function([Returns(x)]));
        Different("已知的条件走的是另一臂", Function([Set(1, Expr.C(0, 64)), new Branch(0, IsZero(U(1)), 1, 2)], [Returns(y)], [Returns(x)]), Function([Returns(x)]));

        var broken = Function([Returns(x)]);
        broken.Problems.Add("指令不能解码");
        Different("构图时有未解决的问题", broken, broken);
        MachineFunction Protected()
        {
            var function = Function([Calls(1), new Jump(0, 1)], [Returns(x)], [Returns(y)]);
            MachineFunction.AttachHandler(function.Blocks[0], function.Blocks[2]);
            return function;
        }
        Different("调用在异常区里", Protected(), Protected());
        MachineFunction Guarded(params Stmt[][] bodies)
        {
            var function = Function(bodies);
            MachineFunction.AttachHandler(function.Blocks[0], function.Blocks[^1]);
            return function;
        }
        Different("异常区里的块以返回结束", Guarded([Returns(At(x))], [Returns(y)]), Guarded([Returns(At(x))], [Returns(y)]));
        Different("异常区里的块以分支结束", Guarded([new Branch(0, IsZero(At(x)), 1, 2)], [Returns(x)], [Returns(y)], [Returns(y)]), Guarded([new Branch(0, IsZero(At(x)), 1, 2)], [Returns(x)], [Returns(y)], [Returns(y)]));
        Different("不认识的语句", Function([new Fence(0, FenceKind.Unmodeled, "barrier"), Returns(x)]), Function([new Fence(0, FenceKind.Unmodeled, "barrier"), Returns(x)]));
        Different("内存栅栏", Function([new Nop(0, "barrier"), Returns(x)]), Function([Returns(x)]));
        Different("两边都有内存栅栏", Function([new Nop(0, "barrier"), Returns(x)]), Function([new Nop(0, "barrier"), Returns(x)]));
        Different("没有返回也没有后继的块", Function([Set(1, x)]), Function([Set(1, x)]));
        MachineFunction Loop() => Function([Set(1, x), new Jump(0, 1)], [new Phi(0, V(2), [V(1), V(3)]), new Branch(0, IsZero(At(U(2))), 3, 2)], [Set(3, Plus(U(2), 8)), new Jump(0, 1)], [Returns(U(2))]);
        Different("循环", Loop(), Loop());
        // 次数已知的循环逐圈执行：循环头的几个合流同时取值，互换两圈之后回到原来的次序。
        MachineFunction Swapping(int count) => Function([Set(1, Expr.C((ulong)count, 64)), new Jump(0, 1)],
            [new Phi(0, V(2), [V(1), V(5)]), new Phi(0, V(3), [new(Storage.Gpr(1), 0), V(4)]), new Phi(0, V(4), [new(Storage.Gpr(2), 0), V(3)]), new Branch(0, IsZero(U(2)), 3, 2)],
            [Set(5, Plus(U(2), -1)), new Jump(0, 1)], [Returns(U(3), U(4))]);
        Equal("循环头同时取值，换两次", Swapping(2), Function([Returns(x, y)]));
        Equal("循环头同时取值，换一次", Swapping(1), Function([Returns(y, x)]));
        MachineFunction Doubling(int count) => Function([Set(1, x), .. Enumerable.Range(1, count).Select(i => Set(i + 1, new Binary(BinOp.Mul, U(i), U(i), 64))), Returns(U(count + 1))]);
        Equal("值不超过大小上限", Doubling(6), Doubling(6));
        Different("值展开后超过大小上限", Doubling(11), Doubling(11));
        MachineFunction Long(int count) => Function([.. Enumerable.Range(0, count).Select(_ => new Nop(0, "nop")), Returns(x)]);
        Equal("不超过步数上限", Long(1000), Long(1000));
        Different("超过步数上限", Long(5000), Long(5000));

        MachineFunction Writes(Expr target, Expr value) => Function([new Store(0, target, value), Returns(x)]);
        Equal("写入相同", Writes(x, y), Writes(x, y));
        Different("写入的地址不同", Writes(x, y), Writes(Plus(x, 8), y));
        Different("写入的值不同", Writes(x, y), Writes(x, x));
        Different("写入的宽度不同", Writes(x, y), Writes(x, y with { Width = 32 }));
        Different("两次写入的次序不同", Function([new Store(0, x, y), new Store(0, y, x), Returns(x)]), Function([new Store(0, y, x), new Store(0, x, y), Returns(x)]));
        Different("同一地址先读后写与先写后读", Function([Set(1, At(x)), new Store(0, x, y), Returns(U(1))]), Function([new Store(0, x, y), Returns(At(x))]));
        Different("少一次写入", Writes(x, y), Function([Returns(x)]));
        Equal("自己写进帧里、没有提升的内容相同", Writes(new FrameAddress(-8), y), Writes(new FrameAddress(-8), y));
        Different("写进帧里的值不同", Writes(new FrameAddress(-8), y), Writes(new FrameAddress(-8), x));
        Different("少一次写进帧里", Writes(new FrameAddress(-8), y), Function([Returns(x)]));
        Equal("写经栈传入的实参自己的位置", Writes(new FrameAddress(0x28), y), Writes(new FrameAddress(0x28), y));
        check.True(Same(Writes(new FrameAddress(-8), y), Function([Returns(x)]), saved: true), "逐路径比较：没有人读的寄存器保存不影响行为");

        MachineFunction Uses(Call call) => Function([call, Returns(U(1))]);
        Equal("调用相同", Uses(Calls(1, x)), Uses(Calls(1, x)));
        Different("调用目标不同", Uses(Calls(1, x)), Uses(Calls(1, x) with { Target = Expr.C(Callee + 0x10, 64) }));
        Different("实参不同", Uses(Calls(1, x)), Uses(Calls(1, y)));
        Different("实参所在的寄存器不同", Uses(Calls(1, x)), Uses(Calls(1, x) with { Sources = [Storage.Gpr(2)] }));
        Different("实参的个数不同", Uses(Calls(1, x) with { Sources = [] }), Uses(Calls(1, x, y) with { Sources = [] }));
        Different("结果所在的寄存器不同", Uses(Calls(1, x)), Uses(Calls(1, x) with { Results = [Storage.Gpr(3)] }));
        Different("运行时操作不同", Uses(Calls(1, x) with { Op = new(OpKind.IsInst, null) }), Uses(Calls(1, x) with { Op = new(OpKind.Unbox, null) }));
        Different("委托接收者不同", Uses(Calls(1, x) with { DelegateReceiver = x }), Uses(Calls(1, x) with { DelegateReceiver = y }));
        Different("只有一边有委托接收者", Uses(Calls(1, x) with { DelegateReceiver = x, Sources = [], Arguments = [] }), Uses(Calls(1, x) with { Sources = [] }));
        Equal("不返回的调用结束路径", Function([Calls(1, x) with { DoesNotReturn = true }]), Function([Calls(1, x) with { DoesNotReturn = true }]));
        Equal("尾调用结束路径", Function([Calls(1, x) with { Kind = CallKind.Tail }]), Function([Calls(1, x) with { Kind = CallKind.Tail }]));
        Different("尾调用与返回别的值", Function([Calls(1, x) with { Kind = CallKind.Tail }]), Function([Calls(1, x), Returns(x)]));
        Different("取了另一次调用的结果", Function([Calls(1, x), Calls(2, x), Returns(U(1))]), Function([Calls(1, x), Calls(2, x), Returns(U(2))]));
        Equal("寄存器版本不同", Function([Calls(1, x), Calls(2, U(1)), Returns(U(2))]), Function([Calls(2, x), Calls(1, U(2)), Returns(U(1))]));
        Equal("调用之后读取", Function([Calls(1, x), Set(2, At(y)), Returns(U(2))]), Function([Calls(1, x), Returns(At(y))]));
        Different("读取与调用的次序不同", Function([Set(2, At(y)), Calls(1, x), Returns(U(2))]), Function([Calls(1, x), Returns(At(y))]));
        Different("返回被调用破坏的寄存器", Function([Calls(1, x), Returns(U(-1, Storage.Gpr(3)))]), Function([Calls(1, x), Returns(U(-1, Storage.Gpr(3)))]));

        // 帧地址：两边差同一个常数。
        MachineFunction Locals(long first, long second) => Function([Calls(1, new FrameAddress(first)), Calls(2, new FrameAddress(second)), Returns(At(new FrameAddress(first)))]);
        Equal("帧大小不同，局部的相对位置相同", Locals(-0x18, -0x10), Locals(-0x48, -0x40));
        Equal("归位空间里的局部与帧里的局部", Locals(0x10, 0x18), Locals(-0x48, -0x40));
        Different("两个局部的相对位置不同", Locals(-0x18, -0x10), Locals(-0x48, -0x38));
        Different("一边是局部，一边是经栈传入的实参", Locals(-0x18, 0x28), Locals(-0x48, -0x8));
        Different("经栈传入的实参不是同一个", Locals(-0x18, 0x28), Locals(-0x18, 0x30));
        Different("传的不是帧地址", Locals(-0x18, -0x10), Function([Calls(1, x), Calls(2, x), Returns(At(x))]));

        // 向量寄存器：标量结果只有低位有定义。
        MachineFunction Scalar(int width) => Function([Calls(1, x) with { Results = [Value], Defines = [V(1, Value)] }, Returns(new Use(V(1, Value), width))]);
        check.True(Same(Scalar(64), Scalar(64), width: 64), "逐路径比较：标量结果有定义的低位");
        check.True(!Same(Scalar(128), Scalar(128), width: 64), "逐路径比较反例：标量结果没有定义的高位");
        check.True(Same(Scalar(128), Scalar(128)), "逐路径比较：不知道宽度时整个寄存器都是结果");
        Different("实参寄存器的高半部分不同", Uses(Calls(1, vector)), Uses(Calls(1, new Insert(Expr.C(0, 128), vector with { Width = 64 }, 0))));
    }

    private sealed class Layouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => type is DefinitionRef { Definition.Name: var name } ? name is "Single" or "Int32" ? (4, 4) : name == "Int16" ? (2, 2) : (8, 8) : (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => SizeAndAlignment(type);
    }

    private sealed class Map(List<CodeFunction> functions) : ICodeMap
    {
        public ImageDocument Image { get; } = MinimalImage();
        public IReadOnlyList<CodeFunction> Functions => functions;
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => functions.FindIndex(f => f.Contains(address));
        public CodeFunction? At(ulong address) => functions.FirstOrDefault(f => f.Contains(address));
        public bool IsEntry(ulong address) => EntryIndex(address) >= 0;
        public int EntryIndex(ulong address) => functions.FindIndex(f => f.Start == address);
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => At(address)?.Region ?? CodeRegion.Other;
    }

    private sealed class Scan(ICodeMap map, List<CodeRef[]> references) : ICodeScan
    {
        public ICodeMap Map => map;
        public IReadOnlyList<CodeRef> All => [.. references.SelectMany(r => r)];
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => references[function];
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);
    }

    private sealed class Machine(Dictionary<ulong, Stmt[]> program, CallingConvention convention) : IMachine
    {
        public Architecture Architecture => convention.ReturnLink is null ? Architecture.X64 : Architecture.Arm64;
        public ImageDocument Image { get; } = MinimalImage();
        public CallingConvention Convention => convention;
        public IExceptionContract Exceptions { get; init; } = new StandardExceptionContract(new ExceptionEntryAbi(Scratch, null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;
        public int Lift(ulong address, List<Stmt> output)
        {
            if (!program.TryGetValue(address, out var statements)) return 0;
            output.AddRange(statements);
            return 4;
        }
    }

    /// <summary>前端说这几个函数机器码同形，里面地址的用途却证不出来。</summary>
    private sealed class OneShape(params ulong[] entries) : INativeShapeEvidence
    {
        public NativeShapeKey? TryBuildKey(CodeFunction function, out string description)
        {
            description = "";
            return entries.Contains(function.Start) ? new("同形", new HashSet<ulong>(), new Dictionary<ulong, ulong>(), new HashSet<ulong>()) : null;
        }

        public bool Verify(ulong entry, NativeShapeKey key, Action<string>? diagnostic = null) => false;
    }

    /// <summary>处理体编译成了另外的函数，展开时接回父函数的图里。</summary>
    private sealed class OutlinedHandler(Stmt[] body) : IExceptionContract, IExceptionCfgExpander
    {
        public ExceptionEntryAbi EntryAbi { get; } = new(Scratch, null);
        public long SelectorFilterAt(CodeFunction function, ulong landingPad) => 0;
        public IReadOnlyList<(ulong Handler, ulong[] Continuations)>? Catches(CodeFunction function) => [];
        public void ExpandExceptions(MachineFunction function, CfgBuilder cfg, IFunctionFacts facts, ICallModel calls)
        {
            var pad = new Block(body[0].Address) { End = body[^1].Address + 4, IsLandingPad = true, Statements = [.. body] };
            function.Blocks.Add(pad);
            MachineFunction.AttachHandler(function.EntryBlock, pad);
            function.Renumber();
        }
    }

    private static ImageDocument MinimalImage()
    {
        var bytes = new byte[120];
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(16), 3);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(18), 183);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(20), 1);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(32), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(52), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(54), 56);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(56), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(64), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(68), 4);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(96), 120);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(104), 120);
        return ImageDocument.Parse(bytes);
    }
}

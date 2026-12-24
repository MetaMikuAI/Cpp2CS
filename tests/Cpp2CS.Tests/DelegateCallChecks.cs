using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>委托调用的补认：目标写成寄存器或内存操作数、接收者与结果缓冲区按平台合同定位，以及证据不足时保持原样。</summary>
internal static class DelegateCallChecks
{
    private const ulong InvokeOffset = 0x18, MethodOffset = 0x28, ReceiverOffset = 0x40;

    private sealed class Layouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => TrySizeAndAlignment(type) ?? (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => type is DefinitionRef { Definition.Name: var name }
            ? name switch { "Void" => (0, 1), "Pair" => (8, 4), "Triple" => (12, 4), "Large" => (24, 8), _ => (8, 8) } : (8, 8);
    }

    private sealed class Fixture
    {
        public Fixture()
        {
            Base = Type("mscorlib.dll", "System", "MulticastDelegate", false, null);
            Object = new(Type("mscorlib.dll", "System", "Object", false, null), []);
            Void = new(Type("mscorlib.dll", "System", "Void", true, null), []);
            Model = RuleCheckModel.Build(false).Model;
            Abis =
            [
                ("ARM64", new ManagedAbi(new Layouts(), RuntimeLayoutTable.Get(TargetAbi.Itanium)), TargetAbi.Itanium),
                ("SysV", new SysVManagedAbi(new Layouts()), TargetAbi.Itanium),
                ("Win64", new Win64ManagedAbi(new Layouts()), TargetAbi.Msvc),
            ];
        }

        public TypeDef Base { get; }
        public DefinitionRef Object { get; }
        public DefinitionRef Void { get; }
        public ProgramModel Model { get; }
        public (string Name, IManagedAbi Abi, TargetAbi Target)[] Abis { get; }

        public static TypeDef Type(string assembly, string ns, string name, bool value, TypeDef? parent) => new()
        {
            Index = 0, Assembly = assembly, Namespace = ns, Name = name, Token = 0, IsValueType = value, IsEnum = false,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, BaseType = parent is null ? null : new DefinitionRef(parent, []),
        };

        public DefinitionRef Value(string name) => new(Type("Tests.dll", "Tests", name, true, null), []);

        public DefinitionRef Handler(TypeRef result, params TypeRef[] parameters) => Handler(Base, result, parameters);

        public static DefinitionRef Handler(TypeDef parent, TypeRef result, params TypeRef[] parameters)
        {
            var type = Type("Tests.dll", "Tests", "Handler", false, parent);
            type.Methods =
            [
                new()
                {
                    Index = 0, Owner = type, Name = "Invoke", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Virtual,
                    ImplAttributes = MethodImplAttributes.Runtime, Slot = -1, ReturnType = result,
                    Parameters = parameters.Select((p, i) => new ParameterDef($"p{i}", p, 0, null, false)).ToArray(),
                },
            ];
            return new(type, []);
        }

        public ProgramFacts Facts(IManagedAbi abi, TargetAbi target) => new(new BaseFacts
        {
            Model = Model, Abi = abi, RuntimeLayout = RuntimeLayoutTable.Get(target),
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        });
    }

    private static readonly Variable Holder = new(Storage.Gpr(12), 1), First = new(Storage.Gpr(13), 1), Second = new(Storage.Gpr(13), 2);
    private static readonly Expr Root = new Use(First, 64), Reread = new Use(Second, 64);

    private static Expr Field(Expr root, ulong offset) => new Load(new Binary(BinOp.Add, root, Expr.C(offset, 64), 64), 64);

    /// <summary>委托先读进寄存器，三个字段再各自读出；内存操作数的写法把目标的读取留在调用里。返回调用之后对两个结果寄存器的使用。</summary>
    private sealed class Site
    {
        public Call Call { get; }
        public MachineFunction Function { get; }

        public Site(CallingConvention convention, bool memoryOperand, CallKind kind, (Storage Register, Expr Value)[] inputs, Expr? target = null)
        {
            var invoke = new Variable(Storage.Temp(1), 1);
            var statements = new List<Stmt>
            {
                new Define(0, First, new Load(new Use(Holder, 64), 64)), new Define(2, Second, new Load(new Use(Holder, 64), 64)),
            };
            target ??= Field(Root, InvokeOffset);
            if (!memoryOperand)
            {
                statements.Add(new Define(4, invoke, target));
                target = new Use(invoke, 64);
            }
            var arguments = new List<Expr>();
            foreach (var (register, value) in inputs)
            {
                var read = new Variable(register, 7);
                statements.Add(new Define(6, read, value));
                arguments.Add(new Use(read, 64));
            }
            Storage[] results = [convention.IntegerResults[0], convention.FloatResults[0]];
            Call = new(8, kind, target)
            {
                Sources = inputs.Select(i => i.Register).ToArray(), Arguments = arguments.ToArray(),
                Results = results, Defines = results.Select(r => new Variable(r, 9)).ToArray(),
            };
            statements.Add(Call);
            statements.Add(new Return(12) { Pieces = Call.Defines.Select((d, i) => new ReturnPiece(i * 8, new Use(d, 64))).ToArray() });
            Function = new() { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [new(0) { Statements = statements }] };
        }

        public Call Run(ProgramFacts facts, TypeRef? type)
        {
            DelegateCallNormalizer.Run(facts, Function, new IdiomResult(), e => e == Root || e == Reread ? type : null);
            return Function.Blocks[0].Statements.OfType<Call>().Single();
        }

        /// <summary>调用后仍读得到的结果寄存器。</summary>
        public Storage[] Observed => Function.Blocks[0].Statements.OfType<Return>().Single().Pieces
            .Select(p => p.Value).OfType<Use>().Select(u => u.Variable.Storage).ToArray();
    }

    public static void Run(Assertions check)
    {
        var fixture = new Fixture();
        MemoryOperandTargets(check, fixture);
        ResultBuffers(check, fixture);
    }

    /// <summary>x64 的 call/jmp [内存] 把读取直接留在目标里；与先读进寄存器的写法同样要等类型求出后补认。</summary>
    private static void MemoryOperandTargets(Assertions check, Fixture fixture)
    {
        var type = fixture.Handler(fixture.Void);
        var invoke = DelegateFacts.Invoke(type)!;
        foreach (var (name, abi, target) in fixture.Abis)
        {
            var facts = fixture.Facts(abi, target);
            var registers = abi.Convention.IntegerArguments;
            foreach (var memoryOperand in new[] { false, true })
                foreach (var kind in new[] { CallKind.Indirect, CallKind.TailIndirect })
                {
                    Site Build(Expr receiver, Expr method, Expr? entry = null) => new(abi.Convention, memoryOperand, kind,
                        [(registers[0], receiver), (registers[1], method)], entry);
                    MethodRef[] Discover(Site site, TypeRef? root) => DelegateCallNormalizer.Discover(facts, site.Function,
                        e => e == Root || e == Reread ? root : null).Select(d => d.Invoke).ToArray();
                    var form = $"{name} {(memoryOperand ? "内存操作数" : "寄存器")} {kind}";
                    var proven = Build(Field(Root, ReceiverOffset), Field(Root, MethodOffset));
                    check.True(Discover(proven, type) is [var found] && found.Equals(invoke), $"类型求出后找到委托调用 {form}");
                    var call = proven.Run(facts, type);
                    check.True(call is { Op.Kind: OpKind.CallDelegate, Target: Symbol { Kind: SymbolKind.Method } } && invoke.Equals(call.Resolved)
                        && call.DelegateReceiver == Root && call.Kind == kind, $"委托调用改写为 Invoke {form}");

                    void Rejected(Site site, TypeRef? root, string reason)
                    {
                        check.True(Discover(site, root).Length == 0, $"反例：{reason}时不当作委托调用 {form}");
                        check.True(site.Run(facts, root) is { Op: null, Resolved: null }, $"反例：{reason}时保持原调用 {form}");
                    }
                    Rejected(Build(Field(Root, ReceiverOffset), Field(Root, MethodOffset)), null, "根的类型未知");
                    Rejected(Build(Field(Root, ReceiverOffset), Field(Root, MethodOffset)), fixture.Object, "根只知道是 object");
                    Rejected(Build(Field(Root, ReceiverOffset), Field(Root, MethodOffset)), new DefinitionRef(fixture.Base, []), "根只知道是委托的基类");
                    Rejected(Build(Field(Root, ReceiverOffset), Field(Root, MethodOffset)), Fixture.Handler(fixture.Object.Definition, fixture.Void), "根是带 Invoke 方法的普通类");
                    Rejected(Build(Field(Reread, ReceiverOffset), Field(Root, MethodOffset)), type, "接收者取自另一次读取");
                    Rejected(Build(Field(Root, ReceiverOffset), Field(Reread, MethodOffset)), type, "MethodInfo 取自另一次读取");
                    Rejected(Build(Field(Root, MethodOffset), Field(Root, MethodOffset)), type, "接收者不是委托的接收者字段");
                    Rejected(Build(Field(Root, ReceiverOffset), Field(Root, MethodOffset), Field(Root, 0)), type, "目标不是委托的入口字段");
                    Rejected(Build(Field(Root, ReceiverOffset), Field(Root, MethodOffset), Root), type, "目标是普通函数指针");
                }
            var resolved = new Site(abi.Convention, true, CallKind.Indirect, [(registers[0], Field(Root, ReceiverOffset)), (registers[1], Field(Root, MethodOffset))]);
            var statements = resolved.Function.Blocks[0].Statements;
            statements[statements.IndexOf(resolved.Call)] = resolved.Call with { Resolved = invoke };
            check.True(!DelegateCallNormalizer.Discover(facts, resolved.Function, e => e == Root ? type : null).Any(), $"已解析的调用不重复报告 {name}");
        }
    }

    /// <summary>
    /// 大结构体经隐藏缓冲区返回：缓冲区占用第一个整数实参时，委托的接收者与 MethodInfo 各后移一位；有专用寄存器的平台不移。
    /// 约定规定被调方交还缓冲区地址时，整数结果寄存器就是这个地址，之后经它读结果；没有这项约定的寄存器值没有含义。
    /// </summary>
    private static void ResultBuffers(Assertions check, Fixture fixture)
    {
        var buffer = new FrameAddress(-0x40);
        foreach (var (name, abi, target) in fixture.Abis)
        {
            var facts = fixture.Facts(abi, target);
            var convention = abi.Convention;
            var registers = convention.IntegerArguments;
            Site Build(params (Storage, Expr)[] inputs) => new(convention, true, CallKind.Indirect, inputs);
            var type = fixture.Handler(fixture.Value("Large"));
            var invoke = DelegateFacts.Invoke(type)!;
            var bufferRegister = convention.IndirectResult ?? registers[0];
            var shift = convention.IndirectResult is null ? 1 : 0;

            var site = Build((bufferRegister, buffer), (registers[shift], Field(Root, ReceiverOffset)), (registers[shift + 1], Field(Root, MethodOffset)));
            var call = site.Run(facts, type);
            check.True(invoke.Equals(call.Resolved) && call.DelegateReceiver == Root && call.Sources.SequenceEqual([bufferRegister]),
                $"返回大结构体的委托按签名给出的位置核对接收者，保留结果缓冲区 {name}");
            Storage[] expected = convention.ResultBufferReturnedInIntegerResult ? [convention.IntegerResults[0]] : [];
            check.True(call.Results.SequenceEqual(expected) && call.Defines.Length == expected.Length && site.Observed.SequenceEqual(expected),
                $"约定交还缓冲区地址时才保留整数结果寄存器，其余结果没有含义 {name}");

            check.True(Build((registers[shift], Field(Root, ReceiverOffset)), (registers[shift + 1], Field(Root, MethodOffset))).Run(facts, type).Resolved is null,
                $"反例：没有给出结果缓冲区时不改写 {name}");
            if (shift == 0) continue;
            check.True(Build((registers[0], Field(Root, ReceiverOffset)), (registers[1], Field(Root, MethodOffset))).Run(facts, type).Resolved is null,
                $"反例：缓冲区的位置上是接收者时不改写 {name}");
            check.True(Build((registers[0], buffer), (registers[1], Field(Reread, ReceiverOffset)), (registers[2], Field(Root, MethodOffset))).Run(facts, type).Resolved is null,
                $"反例：后移的接收者取自另一次读取时不改写 {name}");
        }

        // 8 字节的结构体经寄存器返回，接收者仍在第一个实参；12 字节的在 Win64 上经缓冲区返回。
        var (_, win, winTarget) = fixture.Abis.Single(a => a.Name == "Win64");
        var winFacts = fixture.Facts(win, winTarget);
        var slots = win.Convention.IntegerArguments;
        var result = win.Convention.IntegerResults[0];
        (Storage, Expr)[] direct = [(slots[0], Field(Root, ReceiverOffset)), (slots[1], Field(Root, MethodOffset))];
        (Storage, Expr)[] shifted = [(slots[0], buffer), (slots[1], Field(Root, ReceiverOffset)), (slots[2], Field(Root, MethodOffset))];
        Call Win(DefinitionRef handler, (Storage, Expr)[] inputs, out Site site)
        {
            site = new(win.Convention, true, CallKind.Indirect, inputs);
            return site.Run(winFacts, handler);
        }
        var pair = fixture.Handler(fixture.Value("Pair"));
        var triple = fixture.Handler(fixture.Value("Triple"));
        check.True(Win(pair, direct, out var small).Resolved is not null && small.Observed.SequenceEqual([result]), "可放进寄存器的结构体：接收者仍在第一个实参，结果就是返回值");
        check.True(Win(pair, shifted, out _).Resolved is null, "反例：可放进寄存器的结构体没有结果缓冲区，接收者后移时不改写");
        check.True(Win(triple, shifted, out var three).Resolved is not null && three.Observed.SequenceEqual([result]), "三个浮点的结构体经缓冲区返回，整数结果是缓冲区地址");
        check.True(Win(triple, direct, out _).Resolved is null, "反例：三个浮点的结构体在第一个实参上是接收者时不改写");

        var scalar = fixture.Handler(new DefinitionRef(Fixture.Type("mscorlib.dll", "System", "Double", true, null), []));
        check.True(Win(scalar, direct, out var number).Resolved is not null && number.Observed.SequenceEqual([win.Convention.FloatResults[0]]),
            "浮点返回值不经缓冲区：整数结果没有含义");

        // 完全共享的返回值由 C++ 的 void 函数写进显式参数之后的缓冲区，不交还地址。
        var shared = fixture.Handler(new DefinitionRef(Fixture.Type("mscorlib.dll", "Unity.IL2CPP.Metadata", "__Il2CppFullySharedGenericType", false, null), []));
        check.True(Win(shared, [(slots[0], Field(Root, ReceiverOffset)), (slots[1], buffer), (slots[2], Field(Root, MethodOffset))], out var open).Resolved is not null
            && open.Observed.Length == 0, "完全共享的返回值：缓冲区在实参之后，整数结果没有含义");

        // 实参占满寄存器时余下的在栈上：目标与接收者已经指名这个委托，栈上的在提升时按 Invoke 的签名从调用处的 SP 取。
        var wide = fixture.Handler(fixture.Value("Large"), fixture.Object, fixture.Object, fixture.Object);
        Call Stacked((Storage, Expr)[] inputs, Expr? stackPointer)
        {
            var site = new Site(win.Convention, true, CallKind.Indirect, inputs);
            var statements = site.Function.Blocks[0].Statements;
            statements[statements.IndexOf(site.Call)] = site.Call with { StackPointer = stackPointer };
            return site.Run(winFacts, wide);
        }
        (Storage, Expr)[] occupied = [.. shifted[..2], (slots[2], Root), (slots[3], Root)];
        var below = new FrameAddress(-0x80);
        check.True(Stacked(occupied, below) is { Resolved: not null, StackPointer: { } kept } named && kept == below && named.Sources.SequenceEqual([slots[2], slots[3], slots[0]]), "有实参落在栈上的委托照样改写，留着调用处的 SP");
        check.True(Stacked(occupied, null).Resolved is null, "反例：不知道调用处的 SP，栈上的实参取不到");
        check.True(Stacked([shifted[0], (slots[1], Field(Reread, ReceiverOffset)), (slots[2], Root), (slots[3], Root)], below).Resolved is null, "反例：有实参落在栈上，接收者又取自另一次读取");
        var full = fixture.Handler(fixture.Value("Large"), fixture.Object, fixture.Object);
        check.True(Win(full, [.. shifted[..2], (slots[2], Root), (slots[3], Root)], out _).Resolved is not null, "实参正好占满寄存器：MethodInfo 在栈上，目标与接收者同根即可");
    }
}

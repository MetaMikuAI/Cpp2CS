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

        public DefinitionRef Handler(TypeRef result, params TypeRef[] parameters)
        {
            var type = Type("Tests.dll", "Tests", "Handler", false, Base);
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
}

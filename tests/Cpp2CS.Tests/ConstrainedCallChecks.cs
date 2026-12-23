using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Front.Arm64;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>约束解析项指名的直接调用：目标没有名字、约束项恰在 MethodInfo 的位置、接收者是约束类型的地址时才认。</summary>
internal static class ConstrainedCallChecks
{
    private const ulong Unknown = 0x5000, Named = 0x5100, Registered = 0x5200, Unlisted = 0x5300, Stub = 0x5400;

    private sealed class Layouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    private sealed class CodeMap(ImageDocument image) : ICodeMap
    {
        public ImageDocument Image => image;
        public IReadOnlyList<CodeFunction> Functions => [];
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => -1;
        public CodeFunction? At(ulong address) => null;
        public bool IsEntry(ulong address) => false;
        public int EntryIndex(ulong address) => -1;
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => address == Stub ? CodeRegion.Plt : CodeRegion.Runtime;
    }

    private sealed class Scan(ICodeMap map) : ICodeScan
    {
        public ICodeMap Map => map;
        public IReadOnlyList<CodeRef> All => [];
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => [];
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);
    }

    private sealed class Machine(ImageDocument image) : IMachine
    {
        public Architecture Architecture => Architecture.Arm64;
        public ImageDocument Image => image;
        public CallingConvention Convention { get; } = Arm64Machine.CreateConvention();
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;
        public int Lift(ulong address, List<Stmt> output) => 0;
    }

    /// <summary>被约束的接口方法 void Run(object)：接收者在第 0、实参在第 1、MethodInfo 在第 2 个整数寄存器。</summary>
    private sealed record Site(string Name, bool Recognized)
    {
        public ulong Target { get; init; } = Unknown;
        public Expr Receiver { get; init; } = new FrameAddress(-32);
        public Expr Argument { get; init; } = new Use(new Variable(Storage.Gpr(19), 0), 64);
        /// <summary>约束项所在的寄存器。</summary>
        public int Entity { get; init; } = 2;
        /// <summary>调用方唯一的形参类型是 ref 约束类型，否则是 ref 另一个结构体。</summary>
        public bool RefParameter { get; init; } = true;
        /// <summary>接收者的位置传的是约束类型本身。</summary>
        public bool PassesType { get; init; }
        /// <summary>刚被别的调用破坏、没有重新写入的寄存器。</summary>
        public int? Residual { get; init; }
    }

    public static void Run(Assertions check)
    {
        var parameter = new Use(new Variable(Storage.Gpr(0), 0), 64);
        Site[] sites =
        [
            new("目标只有一条没认出身份的记录", true),
            new("目标不在 helper 目录里", true) { Target = Unlisted },
            new("接收者是对象里的字段地址", true) { Receiver = new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(19), 0), 64), Expr.C(0x18, 64), 64) },
            new("接收者是类型恰为 ref 约束类型的形参", true) { Receiver = parameter },
            new("目标是认出身份的 helper", false) { Target = Named },
            new("目标是登记的托管方法", false) { Target = Registered },
            new("约束项不在 MethodInfo 的寄存器上", false) { Entity = 1, Argument = Expr.C(0, 64) },
            new("接收者是读出的指针", false) { Receiver = new Load(new FrameAddress(-32), 64) },
            new("接收者是 ref 另一个类型的形参", false) { Receiver = parameter, RefParameter = false },
            // 目录里没有记录的目标不会是运行时函数，约束项足以指名：接收者可以是首字段的地址，和包着它的形参是同一个值。
            new("目标不在 helper 目录里，接收者是形参开头的字段", true) { Target = Unlisted, Receiver = parameter, RefParameter = false },
            new("目标不在 helper 目录里，接收者的位置传的是类型", false) { Target = Unlisted, PassesType = true },
            new("接收者的位置传的是类型", false) { PassesType = true },
            new("目标不在 helper 目录里，约束项是残值", false) { Target = Unlisted, Residual = 2 },
            new("目标不在 helper 目录里，签名要读的寄存器是残值", false) { Target = Unlisted, Residual = 1 },
            new("签名不读的寄存器是残值", true) { Residual = 3 },
            new("目标是导入函数的跳转桩", false) { Target = Stub },
            new("签名要读的实参寄存器没有值", false) { Argument = new Cpp2CS.Ir.Unknown("被调用破坏", 64) },
        ];
        foreach (var site in sites) check.Equal(site.Recognized, Recognized(site), $"约束项指名的直接调用：{site.Name}");
    }

    private static bool Recognized(Site site)
    {
        var fixture = RuleCheckModel.Build(false);
        var model = fixture.Model;
        TypeDef Type(int index, string name, bool value) => new()
        {
            Index = index, Assembly = "Tests.dll", Namespace = "Tests", Name = name, Token = 0, Attributes = TypeAttributes.Public, IsValueType = value, IsEnum = false,
        };
        var contract = Type(801, "Contract", false);
        var run = new MethodDef
        {
            Index = 801, Owner = contract, Name = "Run", Token = 0, Slot = 0, ImplAttributes = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, ReturnType = new PrimitiveRef("void"),
        };
        run.Parameters = [new("state", fixture.Types.Object, 0, null, false)];
        contract.Methods = [run];
        var constraint = new DefinitionRef(Type(802, "Waiter", true), []);
        var other = new DefinitionRef(Type(803, "Other", true), []);
        var owner = Type(804, "Host", false);
        var caller = new MethodDef
        {
            Index = 804, Owner = owner, Name = "Call", Token = 0, Slot = -1, ImplAttributes = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ReturnType = new PrimitiveRef("void"),
        };
        caller.Parameters = [new("waiter", new ByRefRef(site.RefParameter ? constraint : other), 0, null, false)];
        owner.Methods = [caller];
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var map = new CodeMap(model.Image);
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = model, Code = map, Scan = new Scan(map), Machine = new Machine(model.Image), Layouts = new FieldLayouts(model),
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]> { [Registered] = [new CodeEntry(Registered, EntryKind.Method, new MethodRef(caller, [], []), 0, null)] },
                Rgctx = new Dictionary<(string Image, uint Token), RgctxEntry[]>(), MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
            Usages = new UsageSlots { Slots = new Dictionary<ulong, UsageSlot>(), UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>() },
            Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
            {
                [Unknown] = new(Unknown, HelperKind.Unknown, null, "test", 1), [Named] = new(Named, HelperKind.NullCheck, null, "test", 1),
            }),
            Abi = new ManagedAbi(new Layouts(), layout), RuntimeLayout = layout, Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
        });
        var entity = new Variable(Storage.Gpr(site.Entity), 1);
        Expr[] arguments = [site.PassesType ? new Symbol(SymbolKind.Class, constraint) : site.Receiver, site.Argument, Expr.C(0, 64)];
        arguments[site.Entity] = new Use(entity, 64);
        var block = new Block(0)
        {
            End = 12,
            Statements =
            [
                new Define(0, entity, new Symbol(SymbolKind.Constrained, ((TypeRef)constraint, new MethodRef(run, [], [])))),
                new Call(4, CallKind.Direct, Expr.C(site.Target, 64)) { Arguments = arguments, Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)], Residual = site.Residual is { } residual ? [Storage.Gpr(residual)] : [] },
                new Return(8),
            ],
        };
        var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] };
        new IdiomState(new IdiomRewriter(facts), function) { self = new MethodRef(caller, [], []) }.InvokerCalls();
        return block.Statements.OfType<Call>().Single().Op?.Kind == OpKind.CallConstrained;
    }
}

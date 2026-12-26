using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>按报错出口里的函数名认静态链接的 C 数学函数：名字只能落到自己算得出函数值、并直接转到那个出口的函数身上。</summary>
internal static class StaticMathChecks
{
    private const ulong Handler = 0x5000, Other = 0x5100, Sine = 0x1000, Cosine = 0x1100, SineExit = 0x2000, CosineExit = 0x2100, TangentExit = 0x2200, Extra = 0x3000, ExtraExit = 0x3100;
    internal const ulong Strings = 0x400;
    private static readonly CallingConvention Convention = X64Machine.CreateWin64Convention();
    private static readonly Storage First = Convention.IntegerArguments[0], Second = Convention.IntegerArguments[1], Value = Storage.Vec(0);
    private static readonly string[] Names = ["sinf", "cosf", "tanf", "floor", "pow", "unknown"];

    private static ulong Text(string name) => Strings + (ulong)Names.TakeWhile(n => n != name).Sum(n => n.Length + 1);

    private static Stmt Let(Storage target, Expr value) => new Assign(0, target, value);
    private static Stmt Square() => Let(Value, new Insert(new Read(Value, 128), new Binary(BinOp.FMul, new Read(Value, 32), new Read(Value, 32), 32), 0));
    private static Stmt Move() => Let(Value, new Insert(new Read(Value, 128), new Binary(BinOp.And, new Read(Value, 32), Expr.C(0x7fffffff, 32), 32), 0));
    private static Stmt Name(string name, Storage? register = null) => Let(register ?? First, Expr.C(Text(name), 64));
    private static Stmt Invoke(ulong target, bool tail = false) => new Call(0, tail ? CallKind.Tail : CallKind.Direct, Expr.C(target, 64));
    private static Stmt Back() => new Return(0);
    private static Stmt[] Exit(string name, ulong handler = Handler) => [Name(name), Invoke(handler), Back()];

    /// <summary>一条语句占四个字节，null 是解码不了的指令；调用与取地址同时登记为引用。</summary>
    private static IReadOnlyDictionary<ulong, RuntimeHelper> Identify(Action<Dictionary<ulong, (CodeRegion Region, Stmt[] Body)>> change, ulong[]? internalCalls = null, Dictionary<ulong, HelperKind>? kinds = null)
    {
        var bodies = new Dictionary<ulong, (CodeRegion Region, Stmt[] Body)>
        {
            [Handler] = (CodeRegion.Runtime, [Square(), Back()]), [Other] = (CodeRegion.Runtime, [Back()]),
            [Sine] = (CodeRegion.Runtime, [Square(), Invoke(SineExit, tail: true)]), [Cosine] = (CodeRegion.Runtime, [Square(), Invoke(CosineExit), Square(), Back()]),
            [SineExit] = (CodeRegion.Runtime, Exit("sinf")), [CosineExit] = (CodeRegion.Runtime, Exit("cosf")), [TangentExit] = (CodeRegion.Runtime, Exit("tanf")),
        };
        change(bodies);
        var program = new Dictionary<ulong, Stmt>();
        var functions = new List<CodeFunction>();
        var references = new List<CodeRef[]>();
        foreach (var (start, (region, body)) in bodies.OrderBy(b => b.Key))
        {
            functions.Add(new(start, start + 4 * (ulong)body.Length, region, BoundaryEvidence.Pdata));
            var found = new List<CodeRef>();
            for (var i = 0; i < body.Length; i++)
            {
                var at = start + 4 * (ulong)i;
                if (body[i] is null) continue;
                program[at] = body[i] switch { Assign a => a with { Address = at }, Call c => c with { Address = at }, Return r => r with { Address = at }, Opaque o => o with { Address = at }, var s => throw new NotSupportedException(s.ToString()) };
                if (body[i] is Call { Target: Const target } call) found.Add(new(at, target.Value, call.Kind == CallKind.Tail ? RefKind.TailCall : RefKind.Call, 0));
                if (body[i] is Assign { Value: Const { Value: var address } } && (address >= Strings && address < Strings + 0x100 || bodies.ContainsKey(address))) found.Add(new(at, address, RefKind.Address, 8));
            }
            references.Add([.. found]);
        }
        var map = new Map(functions);
        var targets = references.SelectMany(r => r).Where(r => r.Kind != RefKind.Address).Select(r => r.Target).Concat([Sine, Cosine, .. bodies.Keys.Where(k => k is >= Extra and < Handler)]).Distinct();
        var directory = new HelperDirectory(targets.ToDictionary(t => t, t => new RuntimeHelper(t, kinds?.GetValueOrDefault(t, HelperKind.Unknown) ?? HelperKind.Unknown, null, "test", 1)));
        var implementations = new InternalCallImplementations(new Dictionary<ulong, MethodDef[]>(), (internalCalls ?? []).ToHashSet());
        return StaticMathFunctions.Name(new Machine(program), map, new Scan(map, references), directory, implementations).Helpers;
    }

    public static void Run(Assertions check)
    {
        string? Named(ulong address, Action<Dictionary<ulong, (CodeRegion Region, Stmt[] Body)>> change, ulong[]? internalCalls = null) =>
            Identify(change, internalCalls).GetValueOrDefault(address) is { Kind: HelperKind.Import, Detail: var name } ? name : null;
        void Unnamed(string reason, Action<Dictionary<ulong, (CodeRegion Region, Stmt[] Body)>> change, ulong address = Sine) => check.True(Named(address, change) is null, $"静态数学函数反例：{reason}");

        var plain = Identify(_ => { });
        check.True(plain[Sine] is { Kind: HelperKind.Import, Detail: "sinf" } && plain[Cosine] is { Kind: HelperKind.Import, Detail: "cosf" }, "静态数学函数：转到以自己为名报错的出口的函数得到这个名字");
        check.True(plain[SineExit].Kind == HelperKind.Unknown && plain[CosineExit].Kind == HelperKind.Unknown && plain[Handler].Kind == HelperKind.Unknown, "静态数学函数：出口与报错函数自己没有名字");
        check.Equal("sinf", Named(Sine, b => b[Sine] = (CodeRegion.Runtime, [new Opaque(0, "vfmadd"), Invoke(SineExit, tail: true)])), "静态数学函数：只有不认识的指令的版本也可能算出函数值");
        check.Equal("pow", Named(Extra, b => { b[ExtraExit] = (CodeRegion.Runtime, Exit("pow")); b[Extra] = (CodeRegion.Runtime, [Square(), Invoke(ExtraExit), Back()]); }), "静态数学函数：双精度的名字");

        // 报错代码留在函数自己里面，没有另设出口。
        check.Equal("pow", Named(Extra, b => b[Extra] = (CodeRegion.Runtime, [Square(), .. Exit("pow")])), "静态数学函数：自己报错的函数取它报的名字");
        Unnamed("自己报两个名字", b => b[Extra] = (CodeRegion.Runtime, [Square(), Name("pow"), Invoke(Handler), .. Exit("sinf")]), Extra);
        Unnamed("自己报错又转到别的名字的出口", b => b[Extra] = (CodeRegion.Runtime, [Square(), Invoke(CosineExit), .. Exit("pow")]), Extra);
        Unnamed("报错交给不共用的函数", b => b[Extra] = (CodeRegion.Runtime, [Square(), .. Exit("pow", Other)]), Extra);
        Unnamed("取整函数没有浮点运算，名字会落到先加一半再取整的调用者身上", b =>
        {
            b[ExtraExit] = (CodeRegion.Runtime, Exit("floor"));
            b[Extra] = (CodeRegion.Runtime, [Square(), Invoke(ExtraExit), Back()]);
        }, Extra);
        Unnamed("出口自己有浮点运算，可能就是函数本身", b => b[SineExit] = (CodeRegion.Runtime, [Square(), .. Exit("sinf")]));
        Unnamed("出口里有不认识的指令", b => b[SineExit] = (CodeRegion.Runtime, [new Opaque(0, "vmulsd"), .. Exit("sinf")]));
        Unnamed("转到两个名字不同的出口", b => b[Sine] = (CodeRegion.Runtime, [Square(), Invoke(CosineExit), Invoke(SineExit, tail: true)]));
        Unnamed("报错函数只为两个名字服务，看不出是共用的", b => b.Remove(TangentExit));
        Unnamed("转到别的函数，它把同样的名字交给别的函数", b => b[SineExit] = (CodeRegion.Runtime, Exit("sinf", Other)));
        Unnamed("出口里有解码不了的指令，不能确定没有浮点运算", b => b[SineExit] = (CodeRegion.Runtime, [Name("sinf"), Invoke(Handler), null!]));
        Unnamed("名字不在第一个实参", b => b[SineExit] = (CodeRegion.Runtime, [Name("sinf", Second), Let(First, Expr.C(0, 64)), Invoke(Handler), Back()]));
        Unnamed("同一个出口报两个名字", b => b[SineExit] = (CodeRegion.Runtime, [Name("sinf"), Invoke(Handler), Name("cosf"), Invoke(Handler), Back()]));
        Unnamed("不是数学函数的名字", b => b[SineExit] = (CodeRegion.Runtime, Exit("unknown")));
        Unnamed("函数自己没有浮点运算，只是转到出口", b => b[Sine] = (CodeRegion.Runtime, [Move(), Invoke(SineExit, tail: true)]));
        Unnamed("只取了出口的地址，没有转过去", b => b[Sine] = (CodeRegion.Runtime, [Square(), Let(Second, Expr.C(SineExit, 64)), Back()]));
        Unnamed("托管代码里的函数", b => b[Sine] = (CodeRegion.Managed, b[Sine].Body));
        Unnamed("托管代码里报错的函数不是运行库的出口", b => b[SineExit] = (CodeRegion.Managed, b[SineExit].Body));
        check.True(Named(Sine, _ => { }, internalCalls: [Sine]) is null, "静态数学函数反例：内部调用的实现由登记的方法指名");
        var middle = Identify(b => b[Extra] = (CodeRegion.Runtime, [Invoke(Sine + 4), Back()]));
        check.True(middle[Sine + 4].Kind == HelperKind.Unknown && middle[Sine].Detail == "sinf", "静态数学函数反例：目标落在函数中间时没有名字，入口照常");
        var known = Identify(_ => { }, kinds: new() { [Sine] = HelperKind.NullCheck });
        check.True(known[Sine].Kind == HelperKind.NullCheck && known[Cosine].Detail == "cosf", "静态数学函数：已有身份的运行时函数不改");
        Imports(check);
    }

    /// <summary>写成导入时的来源：Windows 映像取系统的 UCRT，其余取映像自己依赖的 libm。</summary>
    private static void Imports(Assertions check)
    {
        ManagedTypes Types(ImageDocument image)
        {
            var types = new List<TypeDef>();
            foreach (var name in new[] { "Void", "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64", "Single", "Double", "IntPtr", "UIntPtr", "RuntimeTypeHandle", "RuntimeFieldHandle", "RuntimeMethodHandle", "Object", "String" })
                types.Add(new() { Index = types.Count, Assembly = "mscorlib.dll", Namespace = "System", Name = name, Token = 0, Attributes = TypeAttributes.Public, IsValueType = name is not ("Object" or "String"), IsEnum = false });
            var core = new AssemblyDef { Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new(4, 0, 0, 0), Culture = "", PublicKey = [] };
            core.Types = types;
            return new(new ProgramModel
            {
                Image = image, MetadataVersion = 31, Assemblies = [core], Types = types, Methods = [], Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
                Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
            }, new Layouts());
        }
        var windows = Types(new Win64ExceptionChecks.SyntheticPeBuilder().Build());
        check.True(windows.MathImport("sinf")?.Method is { NativeImport: { Library: "ucrtbase.dll", EntryPoint: "sinf" }, Parameters.Count: 1 }, "静态数学函数：Windows 映像写成对 UCRT 的导入");
        check.True(windows.SinCosImport() is null, "静态数学函数：UCRT 没有 sincosf");
        check.True(windows.MathImport("unknown") is null, "静态数学函数：不认识的名字没有导入");
        check.True(Types(TextImage()).MathImport("sinf") is null, "静态数学函数：没有依赖 libm 的 ELF 映像没有导入");
    }

    private sealed class Layouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    private sealed class Map(List<CodeFunction> functions) : ICodeMap
    {
        public ImageDocument Image { get; } = TextImage();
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

    private sealed class Machine(Dictionary<ulong, Stmt> program) : IMachine
    {
        public Architecture Architecture => Architecture.X64;
        public ImageDocument Image { get; } = TextImage();
        public CallingConvention Convention => StaticMathChecks.Convention;
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;
        public int Lift(ulong address, List<Stmt> output)
        {
            if (!program.TryGetValue(address, out var statement)) return 0;
            output.Add(statement);
            return 4;
        }
    }

    /// <summary>只有一个只读数据节的映像，节里依次是 Names。</summary>
    /// <param name="code">字符串所在的节可执行。</param>
    internal static ImageDocument TextImage(bool code = false)
    {
        const int Headers = 0x100, SectionNames = 0x200;
        var text = Encoding.ASCII.GetBytes(string.Concat(Names.Select(n => n + "\0")));
        var names = Encoding.ASCII.GetBytes("\0.rodata\0.shstrtab\0");
        var bytes = new byte[0x600];
        void Half(int at, int value) => BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(at), (ushort)value);
        void Word(int at, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at), value);
        void Long(int at, ulong value) => BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(at), value);
        new byte[] { 0x7f, (byte)'E', (byte)'L', (byte)'F', 2, 1, 1 }.CopyTo(bytes, 0);
        Half(16, 3); Half(18, 62); Word(20, 1); Long(32, 64); Long(40, Headers); Half(52, 64); Half(54, 56); Half(56, 1); Half(58, 64); Half(60, 3); Half(62, 2);
        Word(64, 1); Word(68, 4); Long(96, (ulong)bytes.Length); Long(104, (ulong)bytes.Length); Long(112, 0x1000);
        void Section(int index, uint name, uint type, ulong flags, ulong address, ulong offset, int size)
        {
            var at = Headers + 64 * index;
            Word(at, name); Word(at + 4, type); Long(at + 8, flags); Long(at + 16, address); Long(at + 24, offset); Long(at + 32, (ulong)size);
        }
        Section(1, 1, 1, code ? 6UL : 2, Strings, Strings, text.Length);
        Section(2, 9, 3, 0, 0, SectionNames, names.Length);
        text.CopyTo(bytes, (int)Strings);
        names.CopyTo(bytes, SectionNames);
        return ImageDocument.Parse(bytes);
    }
}

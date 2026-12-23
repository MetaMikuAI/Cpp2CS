using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>保护区内的接口分派：删去命中一臂之后，查找与调用仍在各自原来的保护区里，落地块看到的值不变。</summary>
internal static class InterfaceProtectionChecks
{
    private const ulong Lookup = 0x44a6d4;
    private static readonly Variable Receiver = new(Storage.Gpr(20), 0);
    private static readonly Storage Kept = Storage.Gpr(24);

    private sealed class Layouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    private sealed class EmptyCodeMap(ImageDocument image) : ICodeMap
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
        public CodeRegion RegionOf(ulong address) => CodeRegion.Other;
    }

    /// <summary>哪些块在保护区内，以及落地块的 φ 在慢臂查找、慢臂调用、快臂调用三条异常边上的来源。</summary>
    private sealed record Shape(bool Find = true, bool Slow = true, bool Fast = true)
    {
        public (int Find, int Slow, int Fast) Sources { get; init; } = (1, 1, 1);
        /// <summary>快臂调用另有一个落地块。</summary>
        public bool OtherPad { get; init; }
        /// <summary>头块自身在保护区内。</summary>
        public bool Head { get; init; }
        /// <summary>落地块的来源是快臂内部算出的值。</summary>
        public bool Inner { get; init; }
        /// <summary>两臂都是尾调用，没有合流处。</summary>
        public bool Tail { get; init; }
        /// <summary>臂上不做调用的块另有异常边。</summary>
        public bool Exit { get; init; }
    }

    private sealed record Folded(bool Changed, MachineFunction Function, Block Head, Block Pad)
    {
        public Block? Dispatch => Function.Blocks.SingleOrDefault(b => b.Statements.OfType<Call>().Any(c => c is { Op: null, Kind: CallKind.Indirect or CallKind.TailIndirect }));
        public int Lookups => Function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Count(c => c.Op?.Kind == OpKind.InterfaceInvokeData);
        /// <summary>落地块在每条异常边上看到的值；各边相同时 φ 已由清理并掉。</summary>
        public IEnumerable<(ulong From, Variable Value)> Caught => Pad.Statements.OfType<Phi>().SingleOrDefault() is { } phi
            ? phi.Sources.Zip(Pad.Predecessors, (source, block) => (block.Start, source))
            : Pad.Predecessors.Select(b => (b.Start, ((Use)((Return)Pad.Statements[^1]).Pieces[0].Value).Variable));
    }

    private static Folded Run(ProgramFacts facts, Shape shape)
    {
        var layout = facts.RuntimeLayout;
        var result = facts.Abi.Convention.IntegerResults[0];
        var registers = facts.Abi.Convention.IntegerArguments;
        Block Make(ulong start, bool landing = false) => new(start) { End = start + 0x10, IsLandingPad = landing };
        var (head, find, slow, slowExit, hit, hitExit, merge, pad, other) =
            (Make(0), Make(0x10), Make(0x20), Make(0x30), Make(0x40), Make(0x50), Make(0x60), Make(0x70, true), Make(0x80, true));
        Expr Word(Expr address) => new Load(address, 64);
        Expr Add(Expr a, Expr b) => new Binary(BinOp.Add, a, b, 64);
        var self = new Use(Receiver, 64);
        var listed = Word(Add(Word(self), Expr.C((ulong)layout.ClassInterfaceOffsets, 64)));
        var iface = new Symbol(SymbolKind.Class, new DefinitionRef(new TypeDef
        {
            Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = "IWanted", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, IsValueType = false, IsEnum = false,
        }, []));
        var (data, offset, fromSlow, fromFast, joined) = (new Variable(result, 21), new Variable(Storage.Temp(500), 1), new Variable(result, 22), new Variable(result, 31), new Variable(result, 41));
        Call Invoke(ulong at, Expr target, Expr method, Variable defined) => new(at, shape.Tail ? CallKind.TailIndirect : CallKind.Indirect, target)
        {
            Arguments = [self, method], Sources = registers[..2], Results = shape.Tail ? [] : [result], Defines = shape.Tail ? [] : [defined],
        };
        head.Statements.Add(new Branch(8, new Compare(Cond.Ne, Word(listed), iface), find.Start, hit.Start));
        find.Statements.Add(new Call(0x10, CallKind.Direct, Expr.C(Lookup, 64)) { Arguments = [self, iface, Expr.C(0, 32)], Sources = registers[..3], Results = [result], Defines = [data] });
        slow.Statements.Add(Invoke(0x20, Word(new Use(data, 64)), Word(Add(new Use(data, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64))), fromSlow));
        slowExit.Statements.Add(new Jump(0x30, merge.Start));
        Expr Entry(int extra) => Word(Add(Add(Word(self), new Binary(BinOp.Shl, new Use(offset, 64), Expr.C(4, 64), 64)), Expr.C((ulong)(layout.VtableMethodPointer(0) + extra), 64)));
        hit.Statements.AddRange([new Define(0x40, offset, new Ir.Convert(ConvKind.SignExtend, new Load(Add(listed, Expr.C(8, 64)), 32), 64)), Invoke(0x44, Entry(0), Entry(layout.VirtualInvokeDataMethod), fromFast)]);
        hitExit.Statements.Add(new Jump(0x50, merge.Start));
        merge.Statements.AddRange([new Phi(0x60, joined, [fromSlow, fromFast]), new Return(0x64) { Pieces = [new(0, new Use(joined, 64))] }]);
        var caught = new Variable(Kept, 9);
        pad.Statements.Add(new Return(0x74) { Pieces = [new(0, new Use(caught, 64))] });
        other.Statements.Add(new Return(0x84));

        MachineFunction.AddEdge(head, find);
        MachineFunction.AddEdge(head, hit);
        MachineFunction.AddEdge(find, slow);
        if (!shape.Tail)
        {
            MachineFunction.AddEdge(slow, slowExit);
            MachineFunction.AddEdge(slowExit, merge);
            MachineFunction.AddEdge(hit, hitExit);
            MachineFunction.AddEdge(hitExit, merge);
        }
        var sources = new List<Variable>();
        void Protect(Block block, bool on, Block handler, int version)
        {
            if (!on) return;
            MachineFunction.AttachHandler(block, handler);
            if (handler == pad) sources.Add(shape.Inner && block == hit ? offset : new(Kept, version));
        }
        Protect(head, shape.Head, pad, 7);
        Protect(find, shape.Find, pad, shape.Sources.Find);
        Protect(slow, shape.Slow, pad, shape.Sources.Slow);
        Protect(hit, shape.Fast, shape.OtherPad ? other : pad, shape.Sources.Fast);
        Protect(hitExit, shape.Exit, pad, 1);
        pad.Statements.Insert(0, new Phi(0x70, caught, [.. sources]));
        List<Block> blocks = shape.Tail ? [head, find, slow, hit] : [head, find, slow, slowExit, hit, hitExit, merge];
        if (sources.Count > 0) blocks.Add(pad);
        if (shape is { Fast: true, OtherPad: true }) blocks.Add(other);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x90, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        var changed = new IdiomState(new IdiomRewriter(facts), function).InterfaceDispatch();
        function.Renumber();
        return new(changed, function, head, pad);
    }

    public static void Run(Assertions check)
    {
        foreach (var win64 in new[] { false, true })
        {
            var model = RuleCheckModel.Build(false).Model;
            var map = new EmptyCodeMap(model.Image);
            var layout = RuntimeLayoutTable.Get(win64 ? TargetAbi.Msvc : TargetAbi.Itanium);
            var facts = new ProgramFacts(new BaseFacts
            {
                Model = model, Code = map, Machine = new Arm64Machine(map), RuntimeLayout = layout,
                Abi = win64 ? new Cpp2CS.Front.X64.Win64ManagedAbi(new Layouts()) : new ManagedAbi(new Layouts(), layout),
                Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper> { [Lookup] = new(Lookup, HelperKind.InterfaceLookup, null, "test", 1) }),
                Registrations = new Registrations
                {
                    CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                    Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
                    TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
                },
            });
            var platform = win64 ? "Win64" : "ARM64";
            Folded Fold(Shape shape) => Run(facts, shape);

            var open = Fold(new(false, false, false));
            check.True(open is { Changed: true, Lookups: 1, Dispatch: { Handler: null } }, $"不在保护区内的两臂照常折叠 {platform}");
            check.True(Fold(new(false, false, false) { Tail = true }) is { Changed: true, Lookups: 1, Dispatch: { Handler: null } }, $"不在保护区内的尾调用照常折叠 {platform}");
            foreach (var (shape, name) in new[]
            {
                (new Shape(), "两臂都在保护区内"), (new Shape(Find: false), "慢臂的查找不在保护区内"), (new Shape(Slow: false), "慢臂的调用不在保护区内"), (new Shape(Fast: false), "快臂的调用不在保护区内"),
                (new Shape { OtherPad = true }, "两臂的落地块不同"), (new Shape(false, false, false) { Exit = true }, "臂上另有异常边"),
                (new Shape { Tail = true }, "尾调用在保护区内"), (new Shape(false, false, false) { Tail = true, Head = true }, "尾调用而头块在保护区内"),
                (new Shape { Sources = (1, 1, 2) }, "快臂到落地块的来源不同"), (new Shape { Sources = (2, 1, 1) }, "查找到落地块的来源不同"),
                (new Shape { Inner = true, Sources = (3, 4, 1) }, "快臂到落地块的来源是臂内算出的值"), (new Shape { Sources = (1, -1, 1) }, "查找破坏过的寄存器到落地块"),
                (new Shape { Head = true }, "头块也在保护区内"), (new Shape(false, false, false) { Head = true }, "头块在保护区内而两臂不在"),
            })
            {
                var folded = Fold(shape);
                check.True(folded is { Changed: true, Lookups: 1, Dispatch: { } dispatch } && dispatch != folded.Head
                    && dispatch.Handler == (shape.Slow ? folded.Pad : null) && folded.Head.Handler == (shape.Head ? folded.Pad : null)
                    && folded.Function.Blocks.Single(b => b.Start == 0x10).Handler == (shape.Find ? folded.Pad : null), $"{name}时各块仍在原来的保护区里 {platform}");
                if (shape is { Find: false, Slow: false, Head: false }) continue;
                check.True(folded.Caught.All(e => (e.From switch { 0 => 7, 0x10 => shape.Sources.Find, _ => shape.Sources.Slow }) is var version && (version < 0 || e.Value == new Variable(Kept, version))),
                    $"{name}时落地块每条边保留自己的来源 {platform}");
            }
        }
    }
}

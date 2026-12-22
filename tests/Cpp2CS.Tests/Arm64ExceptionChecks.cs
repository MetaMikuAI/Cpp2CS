using System.Buffers.Binary;
using System.Text;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Control;

namespace Cpp2CS.Tests;

/// <summary>ARM64 抛出点实参的来源证明、由它得出的全程序事实，以及依赖该事实的结束 catch 规范化。</summary>
internal static class Arm64ExceptionChecks
{
    private const ulong WrapperType = 0x200;
    private const ulong OtherType = 0x220;
    private const ulong Function = 0x1000;
    private const ulong Throw = 0x2000;

    // MOV X2, XZR；MOV X20, XZR；MOV X2, X20；BR X16；ADD X9, X8, X10, LSL #3；LDR X11, [X9, X10, LSL #3]
    private const uint ClearX2 = 0xaa1f03e2;
    private const uint ClearX20 = 0xaa1f03f4;
    private const uint CopyX20ToX2 = 0xaa1403e2;
    private const uint IndirectBranch = 0xd61f0200;
    private const uint AddShifted = 0x8b0a0d09;
    private const uint LoadIndexed = 0xf86a792b;

    public static void Run(Assertions check)
    {
        CheckDecoding(check);
        CheckThrowArguments(check);
        CheckSplitFacts(check);
        CheckEndCatchRemoval(check);
    }

    private static void CheckDecoding(Assertions check)
    {
        int[]? Writes(uint word)
        {
            var statements = A64ValueFlow.Decode(0x1000, word);
            return statements.Any(s => s is Opaque) ? null : statements.OfType<Assign>().Select(a => a.Target.Index).ToArray();
        }
        void Only(uint word, string name, params int[] expected) =>
            check.True(Writes(word) is { } writes && writes.SequenceEqual(expected), $"{name} 只写 {(expected.Length == 0 ? "内存、标志或向量寄存器" : $"X{expected[0]}")}");
        void Rejected(uint word, string name) => check.True(Writes(word) is null, $"{name} 不在已建模的编码内，按未知处理");

        Only(AddShifted, "ADD X9, X8, X10, LSL #3", 9);
        Only(0x4b8a7d09, "SUB W9, W8, W10, ASR #31", 9);
        Only(0xab0a0109, "ADDS X9, X8, X10", 9);
        Only(0xeb0a011f, "CMP X8, X10");
        Rejected(0x8bca0d09, "移位类型为保留值的 ADD");
        Rejected(0x0b0a8109, "移位量越界的 32 位 ADD");
        Rejected(0x8b2ac109, "ADD（扩展寄存器）");

        Only(LoadIndexed, "LDR X11, [X9, X10, LSL #3]", 11);
        Only(0xb8aa592b, "LDRSW X11, [X9, W10, UXTW #2]", 11);
        Only(0xf82a792b, "STR X11, [X9, X10, LSL #3]");
        Only(0xfc6a792b, "LDR D11, [X9, X10, LSL #3]");
        Only(0xf8aa6920, "PRFM [X9, X10]");
        Rejected(0xf82a012b, "LDADD X10, X11, [X9]");
        Rejected(0xf8201d2b, "LDRAA X11, [X9, #8]!");
    }

    private static void CheckThrowArguments(Assertions check)
    {
        ThrowSite Site(params uint[] words) => Sites(words).Single();

        check.True(Site(Adr(1, 0, WrapperType), ClearX2, AddShifted, LoadIndexed, Bl(4)) is { TypeInfo: WrapperType, Destructor: 0, Name: ThrowFacts.WrapperName },
            "移位寄存器加法与寄存器偏移读取只写自己的目标，不影响抛出实参");
        check.True(Site(Adr(1, 0, WrapperType), ClearX2, 0x8b0a0d02, Bl(3)) is { TypeInfo: WrapperType, Destructor: null },
            "移位寄存器加法写了 X2，析构器不再可知");
        check.True(Site(Adr(1, 0, WrapperType), ClearX2, 0xf86a7921, Bl(3)) is { TypeInfo: null, Destructor: 0 },
            "寄存器偏移读取写了 X1，RTTI 不再可知");
        check.True(Site(Adr(1, 0, WrapperType), ClearX2, 0x8b2ac109, Bl(3)) is { TypeInfo: null, Destructor: null },
            "未建模的指令使全部来源失效");
        check.True(Site(Adr(1, 0, WrapperType), ClearX2, AddShifted, Bl(3), IndirectBranch) is { TypeInfo: null, Destructor: null },
            "函数中有间接跳转时前驱不全，不能跨过其他指令反查");

        // CBZ X0 分出两路，在抛出点前合流；X20 在两路上都来自入口处的零。MOVZ X20, #1 使其中一路非零。
        const uint nonZero = 0xd2800034;
        uint[] Merge(uint left) => [Adr(1, 0, WrapperType), ClearX20, Cbz(2, 5), left, B(4, 5), Adr(1, 5, WrapperType), CopyX20ToX2, Bl(7)];
        check.True(Site(Merge(A64.Nop)) is { TypeInfo: WrapperType, Destructor: 0 }, "析构器的零来自其他块，沿全部前驱反查得出");
        check.True(Site(Merge(nonZero)) is { TypeInfo: WrapperType, Destructor: null }, "一路写入非零值时析构器不可知");

        check.True(Sites([ClearX20, Bl(1), Adr(1, 2, WrapperType), CopyX20ToX2, Bl(4)])[1] is { TypeInfo: WrapperType, Destructor: 0 },
            "被调用者保存的寄存器跨过调用仍保持原值");
        check.True(Sites([Adr(1, 0, WrapperType), ClearX2, Bl(2), Adr(1, 3, WrapperType), Bl(4)])[1] is { TypeInfo: WrapperType, Destructor: null },
            "X2 由调用者保存，隔了一次调用后不可知");
    }

    private static void CheckSplitFacts(Assertions check)
    {
        FactChecks Handled(ExceptionAction action, uint[] words)
        {
            var checks = new FactChecks();
            var (map, scan) = Program(words, action);
            ExceptionFacts.Check(checks, map, scan, HelperDirectory.Empty);
            return checks;
        }
        FactChecks Checks(params uint[] words) => Handled(CatchAll, words);
        bool Passed(FactChecks checks, string name) => checks.All.Single(c => c.Name == name).Passed;

        var proved = Checks(Adr(1, 0, WrapperType), ClearX2, Bl(2));
        check.True(Passed(proved, ThrowFacts.ThrowWrapperCheck) && ThrowFacts.WrapperWithoutDestructor(proved), "RTTI 与析构器都已证明");
        check.True(!ThrowFacts.WrapperWithoutDestructor(Checks(ClearX2, Bl(1))) && !ThrowFacts.WrapperWithoutDestructor(Checks(Adr(1, 0, OtherType), ClearX2, Bl(2))),
            "没有一处确认抛出 wrapper 时，得不出 wrapper 没有析构器");
        var foreign = Checks(Adr(1, 0, WrapperType), ClearX2, Bl(2), Adr(1, 3, OtherType), ClearX2, Bl(5));
        check.True(!Passed(foreign, ThrowFacts.ThrowWrapperCheck) && ThrowFacts.WrapperWithoutDestructor(foreign),
            "另一处抛出没有析构器的其他类型，只影响 E1");
        check.True(!ThrowFacts.WrapperWithoutDestructor(Checks(Adr(1, 0, WrapperType), Bl(1))), "析构器未知时事实不成立");
        check.True(!ThrowFacts.WrapperWithoutDestructor(Checks(Adr(1, 0, WrapperType), Adr(2, 1, Function), Bl(2))), "析构器非空时事实不成立");
        check.True(!ThrowFacts.WrapperWithoutDestructor(Checks(A64.Nop)), "没有任何抛出见证时事实不成立");

        var oneUnnamed = Checks(Adr(1, 0, WrapperType), ClearX2, Bl(2), ClearX2, Bl(4));
        check.True(!Passed(oneUnnamed, ThrowFacts.ThrowWrapperCheck) && ThrowFacts.WrapperWithoutDestructor(oneUnnamed),
            "多个抛出点中有一处 RTTI 未解析，析构器为空的事实仍成立");
        check.True(!ThrowFacts.WrapperWithoutDestructor(Checks(Adr(1, 0, WrapperType), ClearX2, Bl(2), Adr(1, 3, WrapperType), Bl(4))),
            "多个抛出点中有一处析构器未知，事实不成立");

        var typed = Handled(new ExceptionAction(0, 1, 0, OtherType, "typed-catch"), [Adr(1, 0, WrapperType), ClearX2, Bl(2)]);
        check.True(Passed(typed, ThrowFacts.ThrowDestructorCheck) && !Passed(typed, ThrowFacts.SelectorWrapperCheck) && !ThrowFacts.WrapperWithoutDestructor(typed),
            "处理体捕获的不是 wrapper 时，析构器都为空也不足以使事实成立");
    }

    private static void CheckEndCatchRemoval(Assertions check)
    {
        Block Handler(bool withoutDestructor, Action<MachineFunction, Block> finish)
        {
            var entry = new Block(1);
            var done = new Block(2);
            var pad = new Block(3) { IsLandingPad = true };
            var thrown = new Variable(Storage.Temp(0), 1);
            entry.Statements.Add(new Call(1, CallKind.Direct, Expr.C(0x5000, 64)));
            entry.Statements.Add(new Jump(1, 2));
            done.Statements.Add(new Return(2));
            pad.Statements.Add(new Define(3, thrown, new Intrinsic("eh_exception", [], 64)));
            pad.Statements.Add(new Call(3, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.BeginCatch, null), Arguments = [new Use(thrown, 64)] });
            MachineFunction.AddEdge(entry, done);
            MachineFunction.AttachHandler(entry, pad);
            var function = new MachineFunction { Entry = 1, Range = new(1, 4, CodeRegion.Managed, BoundaryEvidence.EhFrame), Blocks = [entry, done, pad] };
            finish(function, pad);
            ExceptionNormalization.Run(function, new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null)), withoutDestructor);
            return pad;
        }
        Call EndCatch(CallKind kind) => new(4, kind, Expr.C(0, 64)) { Op = new(OpKind.EndCatch, null) };
        bool Ends(Block block) => block.Statements.Any(s => s is Call { Op.Kind: OpKind.EndCatch });

        foreach (var kind in new[] { CallKind.Tail, CallKind.TailIndirect })
        {
            var tail = Handler(true, (_, pad) => pad.Statements.Add(EndCatch(kind)));
            check.True(!Ends(tail) && tail.Statements[^1] is Return { Address: 4 }, $"删去 {kind} 形式的结束 catch 后，块以返回终结");
        }
        var inner = Handler(true, (function, pad) =>
        {
            pad.Statements.Add(EndCatch(CallKind.Direct));
            pad.Statements.Add(new Jump(4, 2));
            MachineFunction.AddEdge(pad, function.Blocks[1]);
        });
        check.True(!Ends(inner) && inner.Statements[^1] is Jump && !inner.Statements.Any(s => s is Return), "普通调用形式的结束 catch 直接删去，原终结语句不变");
        var kept = Handler(false, (_, pad) => pad.Statements.Add(EndCatch(CallKind.Tail)));
        check.True(kept.Statements[^1] is Call { Kind: CallKind.Tail, Op.Kind: OpKind.EndCatch }, "析构器未证明为空时保留结束 catch");
    }

    private static readonly ExceptionAction CatchAll = new(0, 2, 0, 0, "catch-all");

    private static ThrowSite[] Sites(uint[] words)
    {
        var (map, scan) = Program(words, CatchAll);
        return ExceptionFacts.Throws(map, scan, HelperDirectory.Empty);
    }

    /// <summary>一个以 words 为代码的托管函数，它的落地块带一条动作；BL 都以 __cxa_throw 为目标。</summary>
    private static (StubCodeMap Map, StubScan Scan) Program(uint[] words, ExceptionAction action)
    {
        var end = Function + (ulong)words.Length * 4;
        var managed = new CodeFunction(Function, end, CodeRegion.Managed, BoundaryEvidence.EhFrame)
        {
            ExceptionRegions = [new ExceptionRegion(end, end, end) { Actions = [action] }],
        };
        var import = new CodeFunction(Throw, Throw + 4, CodeRegion.Plt, BoundaryEvidence.EhFrame) { Import = "__cxa_throw" };
        var map = new StubCodeMap(Image(), words, managed, import);
        var calls = words.Select((word, i) => (Word: word, Site: Function + (ulong)i * 4)).Where(c => A64.IsBl(c.Word))
            .Select(c => new CodeRef(c.Site, A64.Imm26Target(c.Word, c.Site), RefKind.Call, 0)).ToArray();
        return (map, new StubScan(map, calls));
    }

    private static uint Offset(int index, ulong target) => unchecked((uint)(target - (Function + (ulong)index * 4)));
    private static uint Adr(int register, int index, ulong target)
    {
        var offset = Offset(index, target);
        return 0x10000000 | (offset & 3) << 29 | ((offset >> 2) & 0x7ffff) << 5 | (uint)register;
    }
    private static uint Bl(int index) => 0x94000000 | ((Offset(index, Throw) >> 2) & 0x3ffffff);
    private static uint B(int index, int to) => 0x14000000 | (uint)(to - index);
    private static uint Cbz(int index, int to) => 0xb4000000 | (uint)(to - index) << 5;

    /// <summary>只含两个类型信息对象及其名称的 AArch64 ELF。</summary>
    private static ImageDocument Image()
    {
        var bytes = new byte[0x400];
        var b = bytes.AsSpan();
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(b[16..], 3);
        BinaryPrimitives.WriteUInt16LittleEndian(b[18..], 183);
        BinaryPrimitives.WriteUInt32LittleEndian(b[20..], 1);
        BinaryPrimitives.WriteUInt64LittleEndian(b[32..], 64);
        BinaryPrimitives.WriteUInt16LittleEndian(b[52..], 64);
        BinaryPrimitives.WriteUInt16LittleEndian(b[54..], 56);
        BinaryPrimitives.WriteUInt16LittleEndian(b[56..], 1);
        BinaryPrimitives.WriteUInt32LittleEndian(b[64..], 1);
        BinaryPrimitives.WriteUInt32LittleEndian(b[68..], 4);
        BinaryPrimitives.WriteUInt64LittleEndian(b[96..], (ulong)bytes.Length);
        BinaryPrimitives.WriteUInt64LittleEndian(b[104..], (ulong)bytes.Length);
        void Type(ulong address, int name, string text)
        {
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan((int)address + 8), (ulong)name);
            Encoding.UTF8.GetBytes(text).CopyTo(bytes, name);
        }
        Type(WrapperType, 0x300, ThrowFacts.WrapperName);
        Type(OtherType, 0x340, "9Exception");
        return ImageDocument.Parse(bytes);
    }

    private sealed class StubCodeMap(ImageDocument image, uint[] words, params CodeFunction[] list) : ICodeMap
    {
        public ImageDocument Image => image;
        public IReadOnlyList<CodeFunction> Functions => list;
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => Array.FindIndex(list, f => f.Contains(address));
        public CodeFunction? At(ulong address) => list.FirstOrDefault(f => f.Contains(address));
        public bool IsEntry(ulong address) => EntryIndex(address) >= 0;
        public int EntryIndex(ulong address) => Array.FindIndex(list, f => f.Start == address);
        public uint? Word(ulong pc) => pc >= Function && (pc - Function) / 4 < (ulong)words.Length ? words[(pc - Function) / 4] : null;
        public CodeRegion RegionOf(ulong address) => At(address)?.Region ?? CodeRegion.Other;
    }

    private sealed class StubScan(ICodeMap map, CodeRef[] calls) : ICodeScan
    {
        public ICodeMap Map => map;
        public IReadOnlyList<CodeRef> All => calls;
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => function == 0 ? calls : [];
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);
    }
}

using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Tests;

/// <summary>CFG 入口环占位块与入口栈指针循环 φ 归一的检查。</summary>
internal static class FlowEntryChecks
{
    public static void Run(Assertions check)
    {
        CfgEntryLoopStub(check);
        StackPointerPhiNormalization(check);
    }

    private sealed class StubCodeMap(params CodeFunction[] functions) : ICodeMap
    {
        private readonly Dictionary<ulong, CodeFunction> byStart = functions.ToDictionary(f => f.Start);
        public ImageDocument Image => null!;
        public IReadOnlyList<CodeFunction> Functions => functions;
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => -1;
        public CodeFunction? At(ulong address) => byStart.GetValueOrDefault(address);
        public bool IsEntry(ulong address) => byStart.ContainsKey(address);
        public int EntryIndex(ulong address) => -1;
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => byStart.GetValueOrDefault(address)?.Region ?? CodeRegion.Other;
    }

    private sealed class StubMachine(Dictionary<ulong, Stmt[]> program) : IMachine
    {
        public Architecture Architecture => Architecture.Arm64;
        public ImageDocument Image => null!;
        public CallingConvention Convention { get; } = Arm64Machine.CreateConvention();
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;
        public int Lift(ulong address, List<Stmt> output)
        {
            if (!program.TryGetValue(address, out var statements)) return 0;
            output.AddRange(statements);
            return 4;
        }
    }

    private static void CfgEntryLoopStub(Assertions check)
    {
        var code = new StubCodeMap(
            new CodeFunction(0x100, 0x108, CodeRegion.Managed, BoundaryEvidence.EhFrame),
            new CodeFunction(0x200, 0x208, CodeRegion.Managed, BoundaryEvidence.EhFrame));
        var machine = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x100] = [new Branch(0x100, Expr.C(1, 1), 0x100, 0x104)],
            [0x104] = [new Return(0x104)],
            [0x200] = [new Branch(0x200, Expr.C(0, 1), 0x204, 0x200)],
            [0x204] = [new Return(0x204)],
        });
        var loop = new CfgBuilder(machine, code).Build(0x100);
        check.True(loop.Problems.Count == 0 && loop.Blocks.Count == 3
            && loop.Blocks[0].Start != 0x100 && loop.Blocks[0].Start >> 61 == 1
            && loop.Blocks.Select(b => b.Start).Distinct().Count() == loop.Blocks.Count,
            "入口在环上时独立的起始块地址不与循环头冲突");
        var plain = new CfgBuilder(machine, code).Build(0x200);
        check.True(plain.Blocks.Count == 2 && plain.Blocks[0].Start == 0x200, "入口不在环上时不增加起始块");
    }

    private static void StackPointerPhiNormalization(Assertions check)
    {
        var convention = Arm64Machine.CreateConvention();
        MachineFunction Build(bool loop)
        {
            var entrySp = new Variable(convention.StackPointer, 0);
            var copy = new Variable(Storage.Temp(0), 1);
            var result = new Variable(Storage.Temp(1), 2);
            var block = new Block(0) { End = 16 };
            block.Statements.Add(new Define(0, copy, new Use(entrySp, 64)));
            block.Statements.Add(new Define(8, result, new Use(copy, 64)));
            if (loop) block.Statements.Add(new Phi(12, result, [result]));
            block.Statements.Add(new Return(16) { Value = new Use(result, 64) });
            return new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [block] };
        }
        MachineFunction Lift(bool withStackPointer)
        {
            var function = Build(false);
            Propagate.Run(function, Dominators.Compute(function), withStackPointer ? convention.StackPointer : null);
            return function;
        }
        var normalized = Lift(true);
        var unnormalized = Lift(false);
        bool HasEntrySp(MachineFunction function) => function.Blocks.SelectMany(b => b.Statements)
            .SelectMany(s => Cpp2CS.Ir.ExprMap.Operands(s)).SelectMany(Cpp2CS.Ir.ExprMap.Walk)
            .OfType<Use>().Any(u => u.Variable.Version == 0 && u.Variable.Storage == convention.StackPointer);
        check.True(!HasEntrySp(normalized), "入口栈指针归一为 FrameAddress(0)，不留下入口寄存器读取");
        check.True(normalized.Blocks.SelectMany(b => b.Statements).SelectMany(s => Cpp2CS.Ir.ExprMap.Operands(s))
            .SelectMany(Cpp2CS.Ir.ExprMap.Walk).OfType<FrameAddress>().Any(), "循环或复制后的栈指针使用写为帧地址");
        check.True(HasEntrySp(unnormalized), "未提供栈指针存储时保留原始入口读取");
    }

}

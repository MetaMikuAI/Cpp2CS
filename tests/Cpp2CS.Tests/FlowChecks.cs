using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>控制流构建与不返回判定在函数间不共享上下文。</summary>
internal static class FlowChecks
{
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

    public static void Run(Assertions check)
    {
        TerminalCallIsLocal(check);
        BoundaryCallIsTail(check);
        CyclicQueryOrderIsStable(check);
        DepthLimitDoesNotLeakCachedResult(check);
    }

    private static void TerminalCallIsLocal(Assertions check)
    {
        var callee = new CodeFunction(0x200, 0x204, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var caller = new CodeFunction(0x100, 0x104, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var user = new CodeFunction(0x300, 0x308, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var code = new StubCodeMap(callee, caller, user);
        var machine = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x100] = [new Call(0x100, CallKind.Direct, Expr.C(0x200, 64))],
            [0x200] = [new Return(0x200)],
            [0x300] = [new Call(0x300, CallKind.Direct, Expr.C(0x200, 64))],
            [0x304] = [new Return(0x304)],
        });
        var builder = new CfgBuilder(machine, code);
        var first = builder.Build(0x100);
        var terminal = first.Blocks.SelectMany(b => b.Statements).Single() as Call;
        check.True(first.Problems.Count == 0 && terminal is { DoesNotReturn: true },
            "函数末尾的直接调用只把当前调用标为不返回");
        var second = builder.Build(0x300);
        var call = second.Blocks.SelectMany(b => b.Statements).OfType<Call>().Single();
        check.True(second.Problems.Count == 0 && !call.DoesNotReturn && second.Blocks.SelectMany(b => b.Statements).OfType<Return>().Any(),
            "前一个函数末尾的调用不把被调者记为不返回，也不截断后续函数的控制流");
    }

    private static void BoundaryCallIsTail(Assertions check)
    {
        var callee = new CodeFunction(0x200, 0x204, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var boundary = new CodeFunction(0x400, 0x404, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var code = new StubCodeMap(callee, boundary);
        var machine = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x200] = [new Return(0x200)],
            [0x400] = [new Call(0x400, CallKind.Direct, Expr.C(0x200, 64))],
        });
        var first = new NoReturnOracle(machine, code);
        check.True(!first.IsNoReturn(0x400) && !first.IsNoReturn(0x200),
            "函数范围末尾的直接调用按尾调用判定，可返回的被调者使调用方也可返回");
        var second = new NoReturnOracle(machine, code);
        check.True(!second.IsNoReturn(0x200) && !second.IsNoReturn(0x400),
            "不返回判定的结果不随查询次序改变");
    }

    private static void CyclicQueryOrderIsStable(Assertions check)
    {
        var a = new CodeFunction(0x500, 0x504, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var b = new CodeFunction(0x600, 0x604, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var code = new StubCodeMap(a, b);
        var machine = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x500] = [new Call(0x500, CallKind.Tail, Expr.C(0x600, 64))],
            [0x600] = [new Call(0x600, CallKind.Tail, Expr.C(0x500, 64))],
        });
        var forward = new NoReturnOracle(machine, code);
        var forwardA = forward.IsNoReturn(0x500);
        var forwardB = forward.IsNoReturn(0x600);
        var backward = new NoReturnOracle(machine, code);
        var backwardB = backward.IsNoReturn(0x600);
        var backwardA = backward.IsNoReturn(0x500);
        check.True(forwardA == backwardA && forwardB == backwardB && !forwardA && !forwardB,
            "互递归调用的不返回判定不随查询次序改变");
    }

    private static void DepthLimitDoesNotLeakCachedResult(Assertions check)
    {
        const ulong start = 0x1000;
        const int count = 70;
        var functions = Enumerable.Range(0, count)
            .Select(i => new CodeFunction(start + (ulong)i * 8, start + (ulong)i * 8 + 8, CodeRegion.Managed, BoundaryEvidence.EhFrame))
            .ToArray();
        var code = new StubCodeMap(functions);
        var program = new Dictionary<ulong, Stmt[]>();
        for (var i = 0; i < count; i++)
        {
            var address = start + (ulong)i * 8;
            if (i + 1 < count)
            {
                program[address] = [new Call(address, CallKind.Direct, Expr.C(address + 8, 64))];
                program[address + 4] = [new Return(address + 4)];
            }
            else program[address] = [new Trap(address, "test")];
        }
        var machine = new StubMachine(program);
        var shallow = start;
        var deep = start + 63 * 8;
        var first = new NoReturnOracle(machine, code);
        var shallowBefore = first.IsNoReturn(shallow);
        var deepResult = first.IsNoReturn(deep);
        var shallowAfter = first.IsNoReturn(shallow);
        var second = new NoReturnOracle(machine, code);
        var deepFirst = second.IsNoReturn(deep);
        var shallowAfterDeep = second.IsNoReturn(shallow);
        check.True(!shallowBefore && deepResult && shallowBefore == shallowAfter
            && deepFirst == deepResult && shallowAfterDeep == shallowBefore,
            "深度超限的近似结果不因别处缓存的深层结论而改变");
    }

}

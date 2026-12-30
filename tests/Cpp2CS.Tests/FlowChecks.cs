using System.Buffers.Binary;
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

    private sealed class StubMachine(Dictionary<ulong, Stmt[]> program, ImageDocument? image = null) : IMachine
    {
        public Architecture Architecture => Architecture.Arm64;
        public ImageDocument Image => image!;
        public CallingConvention Convention { get; } = Arm64Machine.CreateConvention();
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
        public IStackGuardContract StackGuard { get; init; } = NullStackGuardContract.Instance;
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
        RelativeRvaAndTwoLevelJumpTables(check);
        StackProbeBecomesNopInCfg(check);
        PushedArgumentsAreReclaimed(check);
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

    private static void RelativeRvaAndTwoLevelJumpTables(Assertions check)
    {
        const ulong baseAddress = 0x100;
        const ulong rvaTable = 0x400;
        const ulong indexTable = 0x440;
        const ulong twoLevelRvaTable = 0x450;
        const ulong badRvaTable = 0x470;
        var rodata = new byte[0x80];
        // 一级 RVA 表：3 项 -> 0x200, 0x204, 0x208
        BinaryPrimitives.WriteUInt32LittleEndian(rodata.AsSpan(0x00), 0x100);
        BinaryPrimitives.WriteUInt32LittleEndian(rodata.AsSpan(0x04), 0x104);
        BinaryPrimitives.WriteUInt32LittleEndian(rodata.AsSpan(0x08), 0x108);
        // 二级索引表：4 项字节索引 [1, 0, 1, 1] -> RVA 表 [0x120, 0x124] -> 0x220, 0x224
        rodata[0x40] = 1; rodata[0x41] = 0; rodata[0x42] = 1; rodata[0x43] = 1;
        BinaryPrimitives.WriteUInt32LittleEndian(rodata.AsSpan(0x50), 0x120);
        BinaryPrimitives.WriteUInt32LittleEndian(rodata.AsSpan(0x54), 0x124);
        // 反例表：含越界目标 0x900
        BinaryPrimitives.WriteUInt32LittleEndian(rodata.AsSpan(0x70), 0x100);
        BinaryPrimitives.WriteUInt32LittleEndian(rodata.AsSpan(0x74), 0x900);
        var image = TableImage(rvaTable, rodata);

        var r0 = Storage.Gpr(0);
        var r1 = Storage.Gpr(1);
        var r2 = Storage.Gpr(2);
        var sp = Arm64Machine.CreateConvention().StackPointer;
        var flags = Storage.Flags;

        // 1. 常量基址 + 无符号 32 位 RVA，且下标为减常量的计算表达式
        var fn1 = new CodeFunction(0x180, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var m1 = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x180] =
            [
                new Assign(0x180, r1, new Binary(BinOp.Sub, new Ir.Convert(ConvKind.Truncate, new Read(r0, 64), 32), Expr.C(4, 32), 32)),
                new Assign(0x180, flags, new Flags(FlagKind.Sub, new Read(r1, 32), Expr.C(2, 32), 32)),
                new Branch(0x180, new TestFlags(new Read(flags, flags.Width), FlagCondition.Hi), 0x200, 0x184),
            ],
            [0x184] =
            [
                new Assign(0x184, r2, Expr.C(baseAddress, 64)),
                new Assign(0x184, r1, new Binary(BinOp.Sub, new Ir.Convert(ConvKind.Truncate, new Read(r0, 64), 32), Expr.C(4, 32), 32)),
                new Assign(0x184, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.SignExtend, new Read(r1, 32), 64), Expr.C(2, 64), 64), new Binary(BinOp.Add, new Read(r2, 64), Expr.C(rvaTable - baseAddress, 64), 64), 64), 32)),
                new IndirectJump(0x184, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), new Read(r2, 64), 64)),
            ],
            [0x200] = [new Return(0x200)],
            [0x204] = [new Return(0x204)],
            [0x208] = [new Return(0x208)],
        }, image);
        var cfg1 = new CfgBuilder(m1, new StubCodeMap(fn1)).Build(0x180);
        check.True(cfg1.JumpTables == 1 && cfg1.UnresolvedIndirectJumps == 0
            && cfg1.Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single().Targets.SequenceEqual([0x200UL, 0x204UL, 0x208UL]),
            "支持常量基址相对的无符号 32 位 RVA 与偏移下标跳转表");

        // 2. 二级字节索引 + 32 位 RVA 跳转表
        var fn2 = new CodeFunction(0x190, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var m2 = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x190] =
            [
                new Assign(0x190, flags, new Flags(FlagKind.Sub, new Ir.Convert(ConvKind.Truncate, new Read(r0, 64), 32), Expr.C(3, 32), 32)),
                new Branch(0x190, new TestFlags(new Read(flags, flags.Width), FlagCondition.Hi), 0x220, 0x194),
            ],
            [0x194] =
            [
                new Assign(0x194, r2, Expr.C(baseAddress, 64)),
                new Assign(0x194, r1, new Load(new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Ir.Convert(ConvKind.Truncate, new Read(r0, 64), 32), 64), Expr.C(indexTable, 64), 64), 8)),
                new Assign(0x194, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 8), 64), Expr.C(2, 64), 64), Expr.C(twoLevelRvaTable, 64), 64), 32)),
                new IndirectJump(0x194, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), new Read(r2, 64), 64)),
            ],
            [0x220] = [new Return(0x220)],
            [0x224] = [new Return(0x224)],
        }, image);
        var cfg2 = new CfgBuilder(m2, new StubCodeMap(fn2)).Build(0x190);
        check.True(cfg2.JumpTables == 1 && cfg2.UnresolvedIndirectJumps == 0
            && cfg2.Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single().Targets.SequenceEqual([0x224UL, 0x220UL, 0x224UL, 0x224UL]),
            "支持二级字节索引与 RVA 跳转表");

        // 3. 位掩码上界（有栈写穿插仍可通过位掩码定长）
        var fn3 = new CodeFunction(0x1a0, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var m3 = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x1a0] =
            [
                new Store(0x1a0, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(16, 64), 64), Expr.C(1, 32)),
                new Assign(0x1a0, r1, new Binary(BinOp.And, new Load(new Binary(BinOp.Add, new Read(sp, 64), Expr.C(8, 64), 64), 32), Expr.C(2, 32), 32)),
                new Assign(0x1a0, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(2, 64), 64), Expr.C(rvaTable, 64), 64), 32)),
                new IndirectJump(0x1a0, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(baseAddress, 64), 64)),
            ],
            [0x200] = [new Return(0x200)],
            [0x204] = [new Return(0x204)],
            [0x208] = [new Return(0x208)],
        }, image);
        var cfg3 = new CfgBuilder(m3, new StubCodeMap(fn3)).Build(0x1a0);
        check.True(cfg3.JumpTables == 1 && cfg3.UnresolvedIndirectJumps == 0
            && cfg3.Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single().Targets.SequenceEqual([0x200UL, 0x204UL, 0x208UL]),
            "位掩码索引的跳转表不受同块无关内存写入阻断");
        check.True(cfg1.Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single().Table == new JumpTable(rvaTable, 4, TwoLevel: false)
            && cfg2.Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single().Table == new JumpTable(indexTable, 1, TwoLevel: true),
            "记下选择值直接索引的那张表：一级表的地址与步长，二级时是内层索引表的");
        // 相邻两个下标的表项重叠时不是这张表的下标；步长大于表项宽度时按步长取。
        MachineFunction Stepped(ulong factor, int? known = null) => new CfgBuilder(new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x1a0] =
            [
                new Assign(0x1a0, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Binary(BinOp.And, new Read(r0, 32), Expr.C(1, 32), 32), 64), Expr.C((ulong)System.Numerics.BitOperations.Log2(factor), 64), 64), Expr.C(rvaTable, 64), 64), 32)),
                new IndirectJump(0x1a0, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(0x200, 64), 64)),
            ],
            [0x200] = [new Return(0x200)], [0x204] = [new Return(0x204)], [0x208] = [new Return(0x208)],
        }, OverlappingImage()), new StubCodeMap(new CodeFunction(0x1a0, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame))).Build(0x1a0, known is { } count ? new Dictionary<ulong, int> { [0x1a0] = count } : null);
        // 偏移相对 0x200：按 2 字节的步长读，第二项由前后两项各一半拼成 0，恰好也落在函数内。
        ImageDocument OverlappingImage()
        {
            var bytes = new byte[0x80];
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(0x00), 4);
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(0x08), 8);
            return TableImage(rvaTable, bytes);
        }
        check.True(Stepped(8) is { JumpTables: 1 } wide && wide.Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single() is { Table.Stride: 8 } jump8
            && jump8.Targets.SequenceEqual([0x204UL, 0x208UL]), "步长是表项宽度的两倍时隔项取目标");
        check.True(Stepped(2) is { JumpTables: 0, UnresolvedIndirectJumps: 1 }, "反例：步长小于表项宽度，相邻表项重叠");
        check.True(Stepped(4, known: 2).JumpTables == 1 && Stepped(8, known: 2).JumpTables == 0, "另行证明的项数按表项宽度计，步长不同时不能用");

        // 检查与查表各算一遍下标，来源是调用的返回值；second 为 true 时检查的是另一次调用的返回值。
        MachineFunction Recomputed(bool second)
        {
            var saved = Storage.Gpr(19);
            Expr Index(Storage source) => new Ir.Convert(ConvKind.Truncate, new Binary(BinOp.Add, new Read(source, 64), Expr.C(unchecked((ulong)-4L), 64), 64), 32);
            Call Invoke(ulong at) => new(at, CallKind.Direct, Expr.C(0x900, 64));
            return new CfgBuilder(new StubMachine(new Dictionary<ulong, Stmt[]>
            {
                [0x180] = [Invoke(0x180)],
                [0x184] = [new Assign(0x184, saved, new Read(r0, 64))],
                [0x188] = second ? [Invoke(0x188)] : [new Nop(0x188, "")],
                [0x18c] =
                [
                    new Assign(0x18c, r1, Index(r0)),
                    new Assign(0x18c, flags, new Flags(FlagKind.Sub, new Read(r1, 32), Expr.C(2, 32), 32)),
                    new Branch(0x18c, new TestFlags(new Read(flags, flags.Width), FlagCondition.Hi), 0x200, 0x190),
                ],
                [0x190] =
                [
                    new Assign(0x190, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.SignExtend, Index(saved), 64), Expr.C(2, 64), 64), Expr.C(rvaTable, 64), 64), 32)),
                    new IndirectJump(0x190, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(baseAddress, 64), 64)),
                ],
                [0x200] = [new Return(0x200)], [0x204] = [new Return(0x204)], [0x208] = [new Return(0x208)],
            }, image), new StubCodeMap(new CodeFunction(0x180, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame))).Build(0x180);
        }
        check.True(Recomputed(second: false) is { JumpTables: 1, UnresolvedIndirectJumps: 0 } again
            && again.Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single().Targets.SequenceEqual([0x200UL, 0x204UL, 0x208UL]), "检查与查表各算一遍下标，也是同一个下标");
        check.True(Recomputed(second: true) is { JumpTables: 0, UnresolvedIndirectJumps: 1 }, "反例：检查的是另一次调用的返回值");
        // 下标的拷贝在更早的块里就分成两份，检查时原来的寄存器已经减过；changed 为 true 时另一条路改过其中一份。
        MachineFunction Copied(bool changed)
        {
            var saved = Storage.Gpr(19);
            Expr Index(Storage source) => new Ir.Convert(ConvKind.Truncate, new Binary(BinOp.Add, new Read(source, 64), Expr.C(unchecked((ulong)-4L), 64), 64), 32);
            return new CfgBuilder(new StubMachine(new Dictionary<ulong, Stmt[]>
            {
                [0x180] = [new Call(0x180, CallKind.Direct, Expr.C(0x900, 64))],
                [0x184] = [new Assign(0x184, saved, new Read(r0, 64))],
                [0x188] = [new Branch(0x188, new Compare(Cond.Eq, new Read(Storage.Gpr(20), 64), Expr.C(0, 64)), 0x1a0, 0x18c)],
                [0x18c] =
                [
                    new Assign(0x18c, r0, Index(r0)),
                    new Assign(0x18c, flags, new Flags(FlagKind.Sub, new Read(r0, 32), Expr.C(2, 32), 32)),
                    new Branch(0x18c, new TestFlags(new Read(flags, flags.Width), FlagCondition.Hi), 0x200, 0x190),
                ],
                [0x190] =
                [
                    new Assign(0x190, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.SignExtend, Index(saved), 64), Expr.C(2, 64), 64), Expr.C(rvaTable, 64), 64), 32)),
                    new IndirectJump(0x190, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(baseAddress, 64), 64)),
                ],
                [0x1a0] = changed ? [new Assign(0x1a0, saved, Expr.C(5, 64)), new Jump(0x1a0, 0x18c)] : [new Jump(0x1a0, 0x18c)],
                [0x200] = [new Return(0x200)], [0x204] = [new Return(0x204)], [0x208] = [new Return(0x208)],
            }, image), new StubCodeMap(new CodeFunction(0x180, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame))).Build(0x180);
        }
        check.True(Copied(changed: false) is { JumpTables: 1, UnresolvedIndirectJumps: 0 } early
            && early.Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single().Targets.SequenceEqual([0x200UL, 0x204UL, 0x208UL]), "检查与查表各用一份更早的拷贝，每条路上都来自同一个值");
        check.True(Copied(changed: true) is { JumpTables: 0, UnresolvedIndirectJumps: 1 }, "反例：有一条路改过其中一份");
        // 检查与查表各读一次同一处内存；两次读取在同一块里，或者读完之后还隔着一次分支。
        MachineFunction Reread(Stmt between, bool split)
        {
            var (saved, slot) = (Storage.Gpr(19), new Read(Storage.Gpr(20), 64));
            return new CfgBuilder(new StubMachine(new Dictionary<ulong, Stmt[]>
            {
                [0x180] = [new Assign(0x180, Storage.Gpr(22), new Load(slot, 32))],
                [0x184] = [between],
                [0x188] = split ? [new Assign(0x188, saved, new Load(slot, 32)), new Branch(0x188, new Compare(Cond.Eq, new Read(Storage.Gpr(23), 64), Expr.C(0, 64)), 0x204, 0x18c)] : [new Assign(0x188, saved, new Load(slot, 32))],
                [0x18c] =
                [
                    new Assign(0x18c, flags, new Flags(FlagKind.Sub, new Read(Storage.Gpr(22), 32), Expr.C(2, 32), 32)),
                    new Branch(0x18c, new TestFlags(new Read(flags, flags.Width), FlagCondition.Hi), 0x200, 0x190),
                ],
                [0x190] =
                [
                    new Assign(0x190, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Read(saved, 32), 64), Expr.C(2, 64), 64), Expr.C(rvaTable, 64), 64), 32)),
                    new IndirectJump(0x190, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(baseAddress, 64), 64)),
                ],
                [0x200] = [new Return(0x200)], [0x204] = [new Return(0x204)], [0x208] = [new Return(0x208)],
            }, image), new StubCodeMap(new CodeFunction(0x180, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame))).Build(0x180);
        }
        foreach (var split in new[] { false, true })
        {
            check.True(Reread(new Nop(0x184, ""), split) is { JumpTables: 1 }, $"两次读取之间没有写入和调用，检查的就是查表用的下标（隔着分支：{split}）");
            foreach (var between in new Stmt[] { new Store(0x184, new Read(Storage.Gpr(20), 64), new Read(Storage.Gpr(21), 32)), new Call(0x184, CallKind.Direct, Expr.C(0x900, 64)),
                new OrderedAccess(0x184, new Read(Storage.Gpr(20), 64), 32, MemoryOrder.Release, new Read(Storage.Gpr(21), 32), null) })
                check.True(Reread(between, split) is { JumpTables: 0 }, $"反例：两次读取之间有 {between.GetType().Name}（隔着分支：{split}）");
        }
        // 另行证明的项数少算了表尾目标相同的几项。
        ImageDocument Repeated()
        {
            var bytes = new byte[0x80];
            uint[] entries = [0, 4, 8, 8, 8, 4];
            for (var i = 0; i < entries.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), entries[i]);
            return TableImage(rvaTable, bytes);
        }
        ulong[] Known(int count) => new CfgBuilder(new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x1a0] =
            [
                new Assign(0x1a0, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Read(r0, 64), Expr.C(2, 64), 64), Expr.C(rvaTable, 64), 64), 32)),
                new IndirectJump(0x1a0, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(0x200, 64), 64)),
            ],
            [0x200] = [new Return(0x200)], [0x204] = [new Return(0x204)], [0x208] = [new Return(0x208)],
        }, Repeated()), new StubCodeMap(new CodeFunction(0x1a0, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame))).Build(0x1a0, new Dictionary<ulong, int> { [0x1a0] = count })
            .Blocks.SelectMany(b => b.Statements).OfType<IndirectJump>().Single().Targets;
        check.True(Known(3).SequenceEqual([0x200UL, 0x204UL, 0x208UL, 0x208UL, 0x208UL]) && Known(2).SequenceEqual([0x200UL, 0x204UL]), "另行证明的项数之后，只补目标与最后一项相同的");

        // 4. 反例：内存索引在比较后被写入污染，不误认作有界跳转表
        var fn4 = new CodeFunction(0x1b0, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var m4 = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x1b0] =
            [
                new Assign(0x1b0, flags, new Flags(FlagKind.Sub, new Load(new Binary(BinOp.Add, new Read(sp, 64), Expr.C(8, 64), 64), 32), Expr.C(2, 32), 32)),
                new Store(0x1b0, new Binary(BinOp.Add, new Read(sp, 64), Expr.C(8, 64), 64), Expr.C(99, 32)),
                new Branch(0x1b0, new TestFlags(new Read(flags, flags.Width), FlagCondition.Hi), 0x200, 0x1b4),
            ],
            [0x1b4] =
            [
                new Assign(0x1b4, r1, new Load(new Binary(BinOp.Add, new Read(sp, 64), Expr.C(8, 64), 64), 32)),
                new Assign(0x1b4, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(2, 64), 64), Expr.C(rvaTable, 64), 64), 32)),
                new IndirectJump(0x1b4, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(baseAddress, 64), 64)),
            ],
            [0x200] = [new Return(0x200)],
        }, image);
        var cfg4 = new CfgBuilder(m4, new StubCodeMap(fn4)).Build(0x1b0);
        check.True(cfg4.JumpTables == 0 && cfg4.UnresolvedIndirectJumps == 1,
            "反例：内存下标在边界检查之后出现写入时拒绝绑定为跳转表");

        // 5. 反例：RVA 目标落在函数范围外时拒绝解析
        var fn5 = new CodeFunction(0x1c0, 0x300, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var m5 = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x1c0] =
            [
                new Assign(0x1c0, flags, new Flags(FlagKind.Sub, new Ir.Convert(ConvKind.Truncate, new Read(r0, 64), 32), Expr.C(1, 32), 32)),
                new Branch(0x1c0, new TestFlags(new Read(flags, flags.Width), FlagCondition.Hi), 0x200, 0x1c4),
            ],
            [0x1c4] =
            [
                new Assign(0x1c4, r1, new Load(new Binary(BinOp.Add, new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Ir.Convert(ConvKind.Truncate, new Read(r0, 64), 32), 64), Expr.C(2, 64), 64), Expr.C(badRvaTable, 64), 64), 32)),
                new IndirectJump(0x1c4, new Binary(BinOp.Add, new Ir.Convert(ConvKind.ZeroExtend, new Read(r1, 32), 64), Expr.C(baseAddress, 64), 64)),
            ],
            [0x200] = [new Return(0x200)],
        }, image);
        var cfg5 = new CfgBuilder(m5, new StubCodeMap(fn5)).Build(0x1c0);
        check.True(cfg5.JumpTables == 0 && cfg5.UnresolvedIndirectJumps == 1,
            "反例：RVA 跳转目标超出函数范围时拒绝解析");
    }

    private static ImageDocument TableImage(ulong tableAddress, byte[] rodata)
    {
        const int shoff = 0x180, shstrtabOffset = 0x300;
        const int fileOffset = 0x400;
        var names = new[] { "", ".rodata", ".shstrtab" };
        var shstr = new List<byte>();
        var nameOffsets = new uint[names.Length];
        for (var i = 0; i < names.Length; i++)
        {
            nameOffsets[i] = (uint)shstr.Count;
            shstr.AddRange(System.Text.Encoding.ASCII.GetBytes(names[i]));
            shstr.Add(0);
        }
        var length = fileOffset + rodata.Length + 0x40;
        var bytes = new byte[length];
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(16), 3);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(18), 183);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(20), 1);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(32), 64);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(40), shoff);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(52), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(54), 56);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(56), 1);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(58), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(60), 3);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(62), 2);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(64), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(68), 4);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(96), (ulong)length);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(104), (ulong)length);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(112), 0x1000);
        rodata.CopyTo(bytes, fileOffset);
        shstr.ToArray().CopyTo(bytes, shstrtabOffset);
        void Section(int index, uint type, ulong flags, ulong addr, ulong off, ulong size)
        {
            var p = shoff + index * 64;
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(p), nameOffsets[index]);
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(p + 4), type);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 8), flags);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 16), addr);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 24), off);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 32), size);
            BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(p + 48), 1);
        }
        Section(1, 1, 2, tableAddress, fileOffset, (ulong)rodata.Length);
        Section(2, 3, 0, 0, shstrtabOffset, (ulong)shstr.Count);
        return ImageDocument.Parse(bytes);
    }

    private sealed class ProbeGuard(ulong probeTarget) : IStackGuardContract
    {
        public bool IsThreadPointer(Expr value) => false;
        public bool IsGuardLoad(Expr expression) => false;
        public bool IsFailureImport(string importSymbol) => false;
        public Storage? StackProbeSizeRegister => Storage.Gpr(0);
        public bool IsStackProbe(ulong target) => target == probeTarget;
    }

    /// <summary>为调用压栈的实参：展开表给出各处压了多少，落地块看到的 SP 是收回它们之后的。</summary>
    private static void PushedArgumentsAreReclaimed(Assertions check)
    {
        // advance 3；CFA 偏移 32（长操作数）；args_size 16；advance 9（一字节）；带表达式的规则；args_size 0。
        byte[] program = [0x43, 0x0e, 0xa0, 0x01, 0x2e, 0x10, 0x02, 0x09, 0x10, 0x03, 0x02, 0x77, 0x08, 0x2e, 0x00];
        check.True(FunctionTable.PushedArguments(program, 0x100, 1) is [(0x103, 16), (0x10c, 0)], "展开表程序里压栈字节数的变化");
        check.True(FunctionTable.PushedArguments([0x2e, 0x08, 0x1c, 0x2e, 0x00], 0x100, 1) is [(0x100, 8)], "遇到不认识的指令就停下，之前的仍然有效");

        // 0x100 压栈，0x104 调用（受保护），0x108 返回；落地块 0x10c 用 SP。
        Expr Landing(params (ulong, int)[] pushed)
        {
            var stack = Arm64Machine.CreateConvention().StackPointer;
            var fn = new CodeFunction(0x100, 0x114, CodeRegion.Managed, BoundaryEvidence.EhFrame) { ExceptionRegions = [new(0x104, 0x108, 0x10c)], PushedArguments = pushed };
            var machine = new StubMachine(new Dictionary<ulong, Stmt[]>
            {
                [0x100] = [new Assign(0x100, stack, new Binary(BinOp.Sub, new Read(stack, 64), Expr.C(16, 64), 64))], [0x104] = [new Call(0x104, CallKind.Direct, Expr.C(0x9000, 64))], [0x108] = [new Return(0x108)],
                [0x10c] = [new Assign(0x10c, Storage.Gpr(1), new Read(stack, 64))], [0x110] = [new Return(0x110)],
            });
            var pad = new CfgBuilder(machine, new StubCodeMap(fn)).Build(0x100).Blocks.Single(b => b.IsLandingPad);
            return pad.Statements.OfType<Assign>().LastOrDefault(a => a.Target == stack)?.Value ?? Expr.C(0, 64);
        }
        check.True(Landing((0x104, 16)) is Read { Storage.Bank: Bank.Temp }, "落地块的 SP 取自调用之前算好的、压栈之前的位置");
        check.True(Landing() is Const, "没有压过栈时不改");
    }

    private static void StackProbeBecomesNopInCfg(Assertions check)
    {
        var fn = new CodeFunction(0x100, 0x114, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var code = new StubCodeMap(fn);
        var machine = new StubMachine(new Dictionary<ulong, Stmt[]>
        {
            [0x100] = [new Assign(0x100, Storage.Gpr(0), Expr.C(0x2000, 64))],
            [0x104] = [new Call(0x104, CallKind.Direct, Expr.C(0x9000, 64))],
            [0x108] = [new Call(0x108, CallKind.Direct, Expr.C(0x9004, 64))],
            [0x10c] = [new Assign(0x10c, Storage.Gpr(31), new Binary(BinOp.Sub, new Read(Storage.Gpr(31), 64), new Read(Storage.Gpr(0), 64), 64))],
            [0x110] = [new Return(0x110)],
        })
        { StackGuard = new ProbeGuard(0x9000) };
        var cfg = new CfgBuilder(machine, code).Build(0x100);
        var stmts = cfg.Blocks.SelectMany(b => b.Statements).ToArray();
        check.True(!stmts.OfType<Call>().Any(c => c.Target is Const { Value: 0x9000 })
            && stmts.OfType<Nop>().Any(n => n.Address == 0x104)
            && stmts.OfType<Call>().Any(c => c.Target is Const { Value: 0x9004 }),
            "CfgBuilder 将平台栈探测调用替换为空操作并保留普通调用");
    }
}

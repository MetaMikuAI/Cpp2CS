using Cpp2CS.Diagnostics;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Managed;
using Cpp2CS.Output;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Shape;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

internal static class ControlFlowChecks
{
    public static void Run(Assertions check, ManagedTypes types)
    {
        var source = new Block(1);
        var join = new Block(2);
        var pad = new Block(3) { IsLandingPad = true };
        MachineFunction.AddEdge(source, join);
        MachineFunction.AttachHandler(source, pad);
        var graph = new MachineFunction { Entry = 1, Range = new(1, 4, CodeRegion.Managed, default), Blocks = [source, join, pad] };
        var witness = new NativeSuccessors(graph);
        var labels = witness.Labels;
        var deleted = graph.CreateBlock(labels.Allocate(graph, join.Start), 0);
        var other = graph.CreateBlock(labels.Allocate(graph, pad.Start), 0);
        graph.Blocks.Remove(deleted);
        var copy = graph.CreateBlock(labels.Allocate(graph, join.Start), 0);
        check.True(copy.Start != other.Start && NativeSuccessors.CheckLabels(graph) is null, "删掉早期副本后新标签仍唯一");
        graph.CreateBlock(copy.Start, 0);
        check.True(NativeSuccessors.CheckLabels(graph) is not null, "同址块在按标签裁剪可达性前被拒绝");
        graph.Blocks.RemoveAt(graph.Blocks.Count - 1);
        MachineFunction.RemoveEdge(source, join);
        MachineFunction.AddEdge(source, copy);
        check.True(witness.CheckExit(source, [copy.Start]) is null, "原生后继的副本可以承接出口");
        check.True(witness.CheckExit(source, [other.Start]) is not null, "终结语句与机器边不一致");
        MachineFunction.RemoveEdge(source, copy);
        MachineFunction.AddEdge(source, other);
        check.True(witness.CheckExit(source, [other.Start]) is not null, "标签与机器边一致但副本来自别的后继");

        labels.CopyExit(copy.Start, source.Start);
        labels.CopyExit(other.Start, copy.Start);
        check.True(labels.Exit(other.Start) == source.Start && labels.Origin(other.Start) == pad.Start, "多次复制保留入口和终结语句各自的来源");

        var table = new Block(4);
        var another = new Block(5);
        table.Statements.Add(new IndirectJump(4, Expr.C(0, 64)) { Targets = [2, 5, 2] });
        MachineFunction.AddEdge(table, join);
        MachineFunction.AddEdge(table, another);
        graph.Blocks.AddRange([table, another]);
        var indexed = new NativeSuccessors(graph);
        check.True(indexed.CheckExit(table, [2, 5, 2]) is null && indexed.CheckExit(table, [2, 5, 5]) is not null, "相同后继集合仍须按跳转表下标逐项核对");

        var method = MethodRef.Open(types.Corlib("System.Object").Definition.Methods.First());
        LocalValue Local(int n) => new(new Variable(Storage.Temp(n), 1), types.Int32, 32);
        var result = Local(1);
        var zero = new ConstantValue(0, types.Int32, 32);
        var write = new ManagedCopy(result, zero);
        ManagedBody Body(params ManagedCopy[] copies) => new(method,
        [
            new(1, [new ManagedBranch(1, new ArgumentValue(0, types.Boolean, 8), new(2, [write]), new(3, []))]),
            new(2, [new ManagedJump(2, new(4, []))]),
            new(3, [new ManagedJump(3, new(4, copies))]),
            new(4, [new ManagedReturn(4, result)]),
        ]);
        check.True(LocalDefinitions.Check(Body(write)) is null, "两路均在边上定义局部");
        check.True(LocalDefinitions.Check(Body()) is not null, "合流处只有部分路径定义局部");
        check.True(LocalDefinitions.Check(Body(write, new ManagedCopy(Local(2), result))) is not null, "平行复制不能读取同一条边的新定义");

        var exception = new LocalValue(new Variable(Storage.Temp(3), 1), types.Object, 64);
        var call = new ManagedCall(1, new ManagedInvocation(method, null, [], false), result);
        ManagedBody Protected(ManagedValue read) => new(method,
        [
            new(1, [call, new ManagedJump(1, new(2, []))]),
            new(2, [new ManagedReturn(2, result)]),
            new(3, [new ManagedReturn(3, read)]),
        ]) { Regions = [new ManagedRegion([1], 3, [3], exception, ManagedRegionKind.Catch)] };
        check.True(LocalDefinitions.Check(Protected(exception)) is null, "正常边定义调用结果，异常边定义捕获对象");
        check.True(LocalDefinitions.Check(Protected(result)) is not null, "异常边不能读取尚未返回的调用结果");

        // 内层处理块先给局部赋值，再抛到外层；外层读到的定义取决于内层是不是接住了一切。
        var inner = new LocalValue(new Variable(Storage.Temp(5), 1), types.Object, 64);
        ManagedBody Nested(ManagedRegionKind kind, TypeRef? type = null, bool written = true, bool outerFirst = false)
        {
            ManagedRegion[] regions = [new([1], 3, [3], kind == ManagedRegionKind.Catch ? inner : null, kind) { CatchType = type }, new([1, 3], 4, [4], exception, ManagedRegionKind.Catch)];
            return new(method,
            [
                new(1, [call with { Result = null }, new ManagedJump(1, new(2, []))]),
                new(2, [new ManagedReturn(2, zero)]),
                new(3, [.. written ? [new ManagedAssignment(3, result, zero)] : Array.Empty<ManagedStatement>(), call with { Address = 3, Result = null }, new ManagedJump(3, new(2, []))]),
                new(4, [new ManagedReturn(4, result)]),
            ]) { Regions = outerFirst ? [regions[1], regions[0]] : regions };
        }
        check.True(LocalDefinitions.Check(Nested(ManagedRegionKind.Catch)) is null && LocalDefinitions.Check(Nested(ManagedRegionKind.Catch, outerFirst: true)) is null, "内层接住一切时，外层处理块只从内层处理块到达");
        check.True(LocalDefinitions.Check(Nested(ManagedRegionKind.Catch, written: false)) is not null, "反例：内层处理块也没有定义");
        check.True(LocalDefinitions.Check(Nested(ManagedRegionKind.Catch, types.Object)) is not null && LocalDefinitions.Check(Nested(ManagedRegionKind.Fault)) is not null, "反例：内层只接住一部分，或执行完仍往外抛");

        var selector = Local(4);
        var one = new ConstantValue(1, types.Int32, 32);
        var arg = new ArgumentValue(0, types.Int32, 32);
        ManagedBody Dispatch(ConstantValue otherIndex) => new(method,
        [
            new(1, [new ManagedBranch(1, new ArgumentValue(0, types.Boolean, 8),
                new(2, [write, new(selector, zero)]), new(2, [new(selector, otherIndex)]))]),
            new(2, [new ManagedSwitch(2, selector, [new(3, []), new(4, [])])]),
            new(3, [new ManagedReturn(3, result)]),
            new(4, [new ManagedReturn(4, zero)]),
        ]);
        check.True(LocalDefinitions.Check(Dispatch(one)) is null, "外部入口写入的序号决定实际分派目标");
        check.True(LocalDefinitions.Check(Dispatch(zero)) is not null, "相同入口号仍须合流");
        check.True(LocalDefinitions.Check(Dispatch(new(2, types.Int32, 32))) is not null, "越界分派落到第零项");

        ManagedBranch Test(Cond condition, ConstantValue k, ulong yes, ulong no) =>
            new(1, new ComparisonValue(condition, selector, k, types.Boolean), new(yes, []), new(no, []));
        ManagedBody Range(ManagedValue? replace) => new(method,
        [
            new(1, [new ManagedAssignment(1, selector, arg), Test(Cond.Slt, zero, 5, 2)]),
            new(2, [Test(Cond.Sgt, one, 5, 3)]),
            new(3, [Test(Cond.Eq, zero, 5, 4)]),
            new(4, replace is null ? [Test(Cond.Eq, one, 5, 6)] : [new ManagedAssignment(4, selector, replace), Test(Cond.Eq, one, 5, 6)]),
            new(5, [new ManagedReturn(5, zero)]),
            new(6, [new ManagedReturn(6, result)]),
        ]);
        check.True(LocalDefinitions.Check(Range(null)) is null, "分派条件穷尽剩余状态时没有落空路径");
        check.True(LocalDefinitions.Check(Range(arg)) is not null, "覆盖状态后不能沿用原区间");

        var div = new BinaryValue(BinOp.SDiv, one, arg, types.Int32, 32);
        var first = new Block(1);
        var operation = new Call(2, CallKind.Direct, Expr.C(0, 64));
        first.Statements.Add(new Define(1, result.Variable, Expr.C(1, 32)));
        first.Statements.Add(operation);
        MachineFunction.AttachHandler(first, pad);
        var read = new ManagedAssignment(1, result, div);
        var entry = new ManagedBody(method,
        [
            new(1, [read, call with { Address = 2 }, new ManagedReturn(2, result)]),
            new(3, [new ManagedReturn(3, result)]),
        ]) { Regions = [new ManagedRegion([1], 3, [3], exception, ManagedRegionKind.Catch)] };
        var native = new MachineFunction
        {
            Entry = 1, Blocks = [first, pad],
            Range = new(1, 4, CodeRegion.Managed, BoundaryEvidence.EhFrame) { ExceptionRegions = [new(2, 3, 3)] },
            Instructions = new Dictionary<ulong, (ulong, bool)> { [1] = (2, true), [2] = (3, true) },
        };
        Dictionary<ManagedStatement, ulong> Sources(ManagedBody body) =>
            body.Blocks.SelectMany(b => b.Statements).ToDictionary(s => s, s => s.Address);
        var trimmed = ExceptionEntries.TrimPrefix(entry, native, Sources(entry));
        check.True(LocalDefinitions.Check(entry) is not null && LocalDefinitions.Check(trimmed) is null
            && trimmed.Blocks[1].Statements[0] is ManagedCall && trimmed.Regions[0].Try.Single() == trimmed.Blocks[1].Address,
            "处理体读取的局部在进入保护范围前赋值，受保护操作留在范围内");
        var unknown = Sources(entry);
        unknown.Remove(read);
        check.True(LocalDefinitions.Check(ExceptionEntries.TrimPrefix(entry, native, unknown)) is not null, "没有原生前缀依据时不能移动边界");
        check.True(ExceptionEntries.ArrivalIndex(first, [read, read with { Address = 2 }]) == 1, "调用降成可抛出的赋值后仍在它之前传递异常边局部");
        check.True(ExceptionEntries.ArrivalIndex(first, [read]) < 0, "无关读取不充当受保护的调用");
        // 受保护的调用在地址 2；它之前的语句里，除法在托管写法里也可能抛出。
        int Arrival(ManagedValue value, params ManagedStatement[] before) => ExceptionEntries.ArrivalIndex(first, [.. before, call with { Address = 2 }], [new(Local(7), value)]);
        var harmless = new ManagedAssignment(1, Local(8), zero);
        check.Equal((1, 0), (Arrival(Local(6), harmless, read), Arrival(zero, read)), "调用之前的语句也可能抛出时，处理块用的值在它之前就绪");
        check.Equal(1, Arrival(Local(6), harmless), "调用之前的语句不会抛出时，位置不变");
        check.Equal((0, 1), (ExceptionEntries.ArrivalIndex(first, [read], [new(Local(7), Local(6))]), ExceptionEntries.ArrivalIndex(first, [harmless], [new(Local(7), Local(6))])), "受保护的操作已并入后面的访问时，从块末往前找");
        check.Equal((1, 1), (Arrival(result, read), Arrival(div, read)), "反例：值由前面的语句算出，或要重新求值时不提前");
        check.Equal((1, 1), (Arrival(Local(6), new ManagedAssignment(1, result, new BinaryValue(BinOp.SDiv, zero, Local(7), types.Int32, 32))), Arrival(Local(6), call with { Address = 1, Result = null })), "反例：不越过用到目标的语句和前面的调用");
        check.Equal((1, 2), (Arrival(Local(6), new ManagedAssignment(1, Local(8), new StaticCallValue(method, types.Int32, 32, false))), Arrival(Local(6), read, new ManagedAssignment(1, Local(9), new AddressValue(Local(6))))), "反例：不越过值里的调用，也不越过取址");

        var owner = types.Corlib("System.Text.StringBuilder");
        var field = new FieldRef(owner.Definition.Fields.First(f => !f.IsStatic), owner);
        var load = read with { Value = new FieldValue(new ArgumentValue(0, owner, 64), field, types.Int32, 32) };
        var body = entry with { Blocks = [new(1, [load, call with { Address = 2 }]), entry.Blocks[1]] };
        var gap = ExceptionEntries.TrimPrefix(body, native, Sources(body));
        check.True(gap.Regions[0].Try[0] != 1 && gap.Blocks[0].Statements[0] == load, "ELF 表项空隙内的读取可移出");

        var states = new WindowsFh4FuncInfo(0, 0, null, null, [], [new(2, 1, 1)], [], [1]);
        var pe = new MachineFunction
        {
            Entry = 1, Blocks = [first, pad],
            Range = new(1, 5, CodeRegion.Managed, BoundaryEvidence.Pdata),
            Instructions = new Dictionary<ulong, (ulong, bool)> { [1] = (3, true), [3] = (4, true) },
            ProtectionByState = (_, end) => X64Fh4Expander.IsProtected(states, 1, end),
        };
        var peBody = body with { Blocks = [new(1, [load, call with { Address = 3 }]), body.Blocks[1]] };
        var protectedRead = ExceptionEntries.TrimPrefix(peBody, pe, Sources(peBody));
        var validation = new BodyValidation(types, EmissionPolicy.Recovered, method);
        check.True(protectedRead.Regions[0].Try[0] == 1 && protectedRead.Regions[0].ProtectedPrefix == 1
            && validation.Check(protectedRead, true) is { Kind: EmissionProblemKind.ControlFlow } failure
            && failure.Message.Contains("保护段内的前缀"), "FH4 以指令末字节查状态，保护段内的字段读取不能移出");
        var quiet = new ManagedAssignment(1, selector, zero);
        var barrier = body with { Blocks = [new(1, [quiet, load with { Address = 3 }]), body.Blocks[1]] };
        var reversed = states with { IpStates = [new(1, 0, 1), new(3, -1, 1)] };
        pe.ProtectionByState = (_, end) => X64Fh4Expander.IsProtected(reversed, 1, end);
        check.True(ExceptionEntries.TrimPrefix(barrier, pe, Sources(barrier)).Regions[0].Try[0] == 1,
            "不可抛出的受保护语句也阻止跨越，状态零仍在保护范围");

        var boundary = new Block(1) { End = 2 };
        boundary.Statements.Add(operation);
        native.Blocks = [boundary, pad];
        var atEnd = body with { Blocks = [new(1, [call with { Address = boundary.End }, new ManagedReturn(2, result)]), body.Blocks[1]] };
        check.True(boundary.Handler is null && ExceptionEntries.TrimPrefix(atEnd, native, Sources(atEnd)).Regions[0].ProtectedPrefix == 2,
            "ELF 调用地址等于所在块末尾时仍按落地块表项保留");

        boundary.Statements.Clear();
        boundary.Statements.Add(operation with { Address = 1, NativeExceptionSite = 2 });
        var folded = ExceptionEntries.TrimPrefix(body, native, Sources(body));
        check.True(folded.Regions[0].ProtectedPrefix == 2 && folded.Regions[0].Try[0] == 1,
            "折叠后的分支没有保护时仍要检查原生抛出点");
        var ordinary = body with { Blocks = [new(1, [load, new ManagedReturn(1, selector)]), body.Blocks[1]] };
        check.True(validation.Check(ExceptionEntries.TrimPrefix(ordinary, native, Sources(ordinary)), true) is { } plain
            && !plain.Message.Contains("保护段内的前缀"), "普通路径的未定义读取不归因于其他处理体");

        // 两条路径只在分派号为零时需要 result。先合流会丢失这个关系，细分后每个串联块多一个状态。
        ManagedBody Chain(int count)
        {
            var dispatch = Dispatch(one);
            var chain = Enumerable.Range(0, count).Select(n => new ManagedBlock((ulong)n + 2,
                [new ManagedJump(2, new((ulong)n + 3, []))]));
            var choose = new ManagedBlock((ulong)count + 2,
                [new ManagedSwitch(2, selector, [new(5000, []), new(5001, [])])]);
            return dispatch with { Blocks = [dispatch.Blocks[0], .. chain, choose,
                new(5000, [new ManagedReturn(3, result)]), new(5001, [new ManagedReturn(4, zero)])] };
        }
        check.True(LocalDefinitions.Check(Chain(4095)) is null, "附加状态恰好达到预算仍能证明定义齐全");
        check.True(validation.Check(Chain(4096), true) is { Kind: EmissionProblemKind.ControlFlow } budget
            && budget.Message.Contains("局部条件分析超过预算"), "附加状态超过预算时拒绝写出");

        SplitCopiesOwnStatements(check);
        SplitCriticalEdgesKeepUniqueLabels(check);
    }

    private sealed class CaptureSink : IDiagnosticSink
    {
        public Dictionary<string, List<string[]>> Stages { get; } = [];
        public void Write(string category, ulong entry, string message)
        {
            foreach (var line in message.Split('\n', StringSplitOptions.RemoveEmptyEntries))
            {
                var cols = line.Split('\t');
                if (cols.Length < 8 || cols[3] == "block") continue;
                var stage = cols[2];
                if (!Stages.TryGetValue(stage, out var rows)) Stages[stage] = rows = [];
                rows.Add(cols);
            }
        }
    }

    private sealed class SplitEnvironment : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) =>
            storage == Storage.Gpr(0) ? syms.Arg(0, 64)
            : storage == Storage.Gpr(1) ? syms.Arg(1, 64)
            : null;
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    /// <summary>调用读写它收到的结构体，并可能经里面的指针写入。</summary>
    private sealed class ThroughStructure : Cpp2CS.Machine.Storage.IFrameCallEffects
    {
        public Cpp2CS.Machine.Storage.ArgumentUse Argument(Call call, int index) => new(8, MemoryAccess.ReadWrite, false);
        public bool WritesEscaped(Call call) => true;
        public int? StackRead(Call call) => 0;
    }

    /// <summary>
    /// 拆开合流块之后，每个副本有自己的语句：局部的地址存进结构体、再把结构体传给调用，两条路径上的调用都可能改写那个局部。
    /// 两个副本共用语句时，按语句记的位置只剩后一个，前一个副本里就看不出“先存地址、后调用”。
    /// </summary>
    private static void SplitCopiesOwnStatements(Assertions check)
    {
        var convention = Arm64Machine.CreateConvention();
        var fixture = RuleCheckModel.Build(false);
        var method = fixture.Callers["Store"];
        method.Parameters = [new("a", fixture.Types.Object, 0, null, false), new("b", fixture.Types.Object, 0, null, false)];
        var facts = new ProgramFacts { Model = fixture.Model, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Itanium) };
        var types = new ManagedTypes(fixture.Model, new FieldLayouts(fixture.Model));
        Variable T(int index) => new(Storage.Temp(index), 1);
        Expr Entry(int index) => new Use(new(Storage.Gpr(index), 0), 64);
        const long local = -8, structure = -32;
        var (entry, left, right, merge) = (new Block(0) { End = 0x10 }, new Block(0x10) { End = 0x20 }, new Block(0x20) { End = 0x30 }, new Block(0x40) { End = 0x60 });
        entry.Statements.AddRange([new Store(0, new FrameAddress(local), Expr.C(0, 64)), new Branch(4, new Compare(Cond.Eq, Entry(2), Expr.C(0, 64)), 0x10, 0x20)]);
        left.Statements.AddRange([new Define(0x10, T(1), Entry(0)), new Jump(0x14, 0x40)]);
        right.Statements.AddRange([new Define(0x20, T(2), Entry(1)), new Jump(0x24, 0x40)]);
        merge.Statements.AddRange([new Phi(0x40, T(3), [T(1), T(2)]), new Store(0x40, new Use(T(3), 64), Expr.C(0, 32)), new Store(0x44, new FrameAddress(structure), new FrameAddress(local)),
            new Call(0x48, CallKind.Direct, Expr.C(0x1000, 64)) { Arguments = [new FrameAddress(structure)], Sources = [Storage.Gpr(0)] },
            new Define(0x4c, T(4), new Load(new FrameAddress(local), 64)), new Store(0x50, Entry(3), new Use(T(4), 64)), new Return(0x54)]);
        MachineFunction.AddEdge(entry, left);
        MachineFunction.AddEdge(entry, right);
        MachineFunction.AddEdge(left, merge);
        MachineFunction.AddEdge(right, merge);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x70, CodeRegion.Managed, default), Blocks = [entry, left, right, merge] };
        function.Renumber();
        var count = PathSplitting.Run(function, f => ValueModel.Build(f, new SplitEnvironment()), values => new TypeOracle(types, facts, new MethodRef(method, [], []), c => new(c, [], null), values),
            new ConservativeCallModel(convention), convention.StackPointer, new PathSplitting.SplitLabels());
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        check.True(count == 1 && statements.OfType<Call>().Count() == 2, "合流块拆成两份，每条路径各有一次调用");
        check.Equal(statements.Length, statements.Distinct<Stmt>(ReferenceEqualityComparer.Instance).Count(), "拆开之后每条语句只在函数里出现一次");
        var model = new Cpp2CS.Machine.Storage.FrameModel(function, new ThroughStructure());
        foreach (var block in function.Blocks.Where(b => b.Statements.OfType<Call>().Any()))
        {
            var read = block.Statements.ToList().FindIndex(s => s is Define { Value: Load { Address: FrameAddress { Offset: local } } });
            check.True(read > 0 && !model.Reach(block, read, local, 8).Complete, $"局部的地址先存进结构体：之后的调用可能改写局部（副本 {(block == left ? "一" : "二")}）");
            var stored = block.Statements.ToList().FindIndex(s => s is Store { Target: FrameAddress { Offset: structure } });
            check.True(!model.UnobservedAfter(block, stored, structure, 8), $"存进结构体的地址由调用读走，那次写入不能删（副本 {(block == left ? "一" : "二")}）");
        }
        // 两块共用一条语句：校验要报出来。
        var shared = new Store(0x10, Entry(0), Expr.C(1, 64));
        var (head, tail) = (new Block(0) { Statements = [shared, new Jump(0x14, 0x20)] }, new Block(0x20) { Statements = [shared, new Return(0x24)] });
        MachineFunction.AddEdge(head, tail);
        var twice = new MachineFunction { Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default), Blocks = [head, tail] };
        twice.Renumber();
        check.True(SsaCheck.Verify(twice, Dominators.Compute(twice)) is [var error] && error.Contains("出现两次"), "同一条语句出现两次时校验报错");
    }

    private static void SplitCriticalEdgesKeepUniqueLabels(Assertions check)
    {
        var convention = Arm64Machine.CreateConvention();
        var fixture = RuleCheckModel.Build(false);
        var targetMethod = fixture.Callers["Store"];
        targetMethod.Parameters =
        [
            new("a", fixture.Types.Object, 0, null, false),
            new("b", fixture.Types.Object, 0, null, false),
        ];
        var facts = new ProgramFacts { Model = fixture.Model, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Itanium) };
        var modelTypes = new ManagedTypes(fixture.Model, new FieldLayouts(fixture.Model));
        var caller = new MethodRef(targetMethod, [], []);

        var t1 = new Variable(Storage.Temp(1), 1);
        var t2 = new Variable(Storage.Temp(2), 1);
        var t3 = new Variable(Storage.Temp(3), 1);
        var t4 = new Variable(Storage.Temp(4), 1);
        var phiA = new Variable(Storage.Temp(5), 1);
        var phiB = new Variable(Storage.Temp(6), 1);
        var r0 = new Variable(Storage.Gpr(0), 0);
        var r1 = new Variable(Storage.Gpr(1), 0);
        var r2 = new Variable(Storage.Gpr(2), 0);
        // 前驱里的分支另用一个条件：与入口相同的话，它在前驱里本来就恒真，会被折掉。
        var r3 = new Variable(Storage.Gpr(3), 0);

        var entry = new Block(0) { End = 0x10 };
        entry.Statements.Add(new Branch(0, new Compare(Cond.Eq, new Use(r2, 64), Expr.C(0, 64)), 0x10, 0x20));
        var p0 = new Block(0x10) { End = 0x20 };
        p0.Statements.AddRange([
            new Define(0x10, t1, new Use(r0, 64)),
            new Define(0x14, t3, new Use(r0, 64)),
            new Branch(0x18, new Compare(Cond.Eq, new Use(r3, 64), Expr.C(0, 64)), 0x40, 0x50),
        ]);
        var p1 = new Block(0x20) { End = 0x30 };
        p1.Statements.AddRange([
            new Define(0x20, t2, new Use(r1, 64)),
            new Define(0x24, t4, new Use(r1, 64)),
            new Branch(0x28, new Compare(Cond.Eq, new Use(r3, 64), Expr.C(0, 64)), 0x40, 0x50),
        ]);
        var mergeA = new Block(0x40) { End = 0x50 };
        mergeA.Statements.AddRange([
            new Phi(0x40, phiA, [t1, t2]),
            new Store(0x44, new Use(phiA, 64), Expr.C(0, 32)),
            new Return(0x48),
        ]);
        var mergeB = new Block(0x50) { End = 0x60 };
        mergeB.Statements.AddRange([
            new Phi(0x50, phiB, [t3, t4]),
            new Store(0x54, new Use(phiB, 64), Expr.C(0, 32)),
            new Return(0x58),
        ]);

        MachineFunction.AddEdge(entry, p0);
        MachineFunction.AddEdge(entry, p1);
        MachineFunction.AddEdge(p0, mergeA);
        MachineFunction.AddEdge(p0, mergeB);
        MachineFunction.AddEdge(p1, mergeA);
        MachineFunction.AddEdge(p1, mergeB);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x70, CodeRegion.Managed, default), Blocks = [entry, p0, p1, mergeA, mergeB] };
        function.Renumber();

        var sink = new CaptureSink();
        var trace = new EdgeTrace(new DiagnosticOptions { Sink = sink }, 0);
        Block? deleted = null;
        Block? kept = null;
        var redirected = false;
        // 第一轮按逆后序先切开 mergeB 产生两个副本，改道 p0 使早期副本不可达并被清理，再在第二轮切开 mergeA。
        var splitCount = PathSplitting.Run(
            function,
            fn => ValueModel.Build(fn, new SplitEnvironment()),
            values => new TypeOracle(modelTypes, facts, caller, c => new(c, [], null), values),
            new ConservativeCallModel(convention),
            convention.StackPointer,
            new PathSplitting.SplitLabels(),
            fn =>
            {
                if (redirected) return false;
                redirected = true;
                var cutIdx = p0.Successors.FindIndex(b => b.Start >= 0xffff_fff0_0000_0000);
                var otherIdx = p1.Successors.FindIndex(b => b.Start >= 0xffff_fff0_0000_0000);
                deleted = p0.Successors[cutIdx];
                kept = p1.Successors[otherIdx];
                var exit = new Block(0x60) { End = 0x64, Statements = [new Return(0x60)] };
                fn.Blocks.Add(exit);
                p0.Successors[cutIdx] = exit;
                exit.Predecessors.Add(p0);
                deleted.Predecessors.Remove(p0);
                var branch = (Branch)p0.Statements[^1];
                p0.Statements[^1] = cutIdx == 0 ? branch with { Target = exit.Start } : branch with { Fallthrough = exit.Start };
                return true;
            },
            trace);

        bool CheckCutStage(string stage, string edgeKind, ulong mergeLabel, string[] sources)
        {
            if (!sink.Stages.TryGetValue(stage, out var raw)) return false;
            var rows = raw.Select(cols => (Block: cols[3], Kind: cols[4], Target: cols[5], Index: cols[6], TargetIndex: cols[7])).ToArray();
            var blocks = rows.Select(r => (r.Index, r.Block)).Distinct().ToArray();
            if (blocks.Select(b => b.Block).Distinct().Count() != blocks.Length) return false;
            foreach (var source in sources)
            {
                var edge = rows.Where(r => r.Block == source && r.Kind == edgeKind).ToArray();
                if (edge.Length != 1) return false;
                var cut = rows.Where(r => r.Index == edge[0].TargetIndex).ToArray();
                if (cut.Length != 1 || cut[0].Kind != "jump" || cut[0].Target != $"{mergeLabel:x}") return false;
            }
            return true;
        }

        check.True(splitCount == 2 && deleted is not null && !function.Blocks.Contains(deleted)
            && kept is not null && function.Blocks.Contains(kept)
            && NativeSuccessors.CheckLabels(function) is null
            && CheckCutStage("cut-0", "fallthrough", 0x50, ["10", "20"])
            && CheckCutStage("cut-1", "taken", 0x40, ["10", "20"]),
            "切关键边删掉早期副本后再切，所有块标签唯一且新块仍指向原合流块");
    }
}

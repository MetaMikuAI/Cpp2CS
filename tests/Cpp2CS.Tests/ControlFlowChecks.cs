using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Output;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Shape;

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
    }
}

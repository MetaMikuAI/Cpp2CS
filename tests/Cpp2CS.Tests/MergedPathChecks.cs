using System.Reflection;
using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Shape;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>
/// 编译器把几条路径的尾部合在一起、把用完的实参槽另作他用、把实参写在动态分配出来的那一段里之后，规则仍按语义认：
/// 检查各在自己的入边上，槽号由各条路径带来，读到的是不是入口时的内容逐次判断。
/// </summary>
internal static class MergedPathChecks
{
    private static readonly Variable Object = new(Storage.Gpr(0), 0), Other = new(Storage.Gpr(1), 0), Flag = new(Storage.Gpr(2), 0);

    private static MachineFunction Graph(params (ulong Start, Stmt[] Statements)[] parts)
    {
        var blocks = parts.Select(p => new Block(p.Start) { End = p.Start + 0x10, Statements = [.. p.Statements] }).ToList();
        foreach (var block in blocks)
            foreach (var target in block.Statements[^1] switch { Jump j => [j.Target], Branch b => [b.Target, b.Fallthrough], _ => Array.Empty<ulong>() })
                MachineFunction.AddEdge(block, blocks.Single(b => b.Start == target));
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        return function;
    }

    private static Expr Add(Expr root, long offset) => new Binary(BinOp.Add, root, Expr.C((ulong)offset, 64), 64);
    private static Expr Word(Expr address) => new Load(address, 64);
    private static DefinitionRef Value(string name) => new(new TypeDef
    {
        Index = 910, Assembly = "Tests.dll", Namespace = "Tests", Name = name, Token = 0,
        Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
    }, []);

    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false, dispatch: true);
        var facts = ContractChecks.GuardFacts(fixture);
        UnboxChecks(check, facts);
        ChosenSlots(check, facts);
        ReusedArguments(check);
        PassedThroughAllocation(check, fixture);
        Receivers(check, fixture);
        PointerResults(check, facts, fixture);
        ResolvedIntoBuffer(check, fixture);
        SharedLookups(check, facts);
        SharedConstruction(check, facts);
        SplitShape(check, facts);
        SplitKeepsRegions(check, facts);
        SplitLoopHeader(check, facts);
        SplitInTry(check, facts);
    }

    /// <summary>几次接口查找共用慢路径、命中计算和间接调用：分开之后各是一次分派，参数、槽号和接收者都是自己那条路径的。</summary>
    private static void SharedLookups(Assertions check, ProgramFacts guard)
    {
        const ulong lookup = 0x9000, slow = 0x90, hit = 0xa0, merge = 0xb0;
        var facts = new ProgramFacts(guard.Base with { Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper> { [lookup] = new(lookup, HelperKind.InterfaceLookup, null, "test", 1) }) });
        var (layout, registers) = (facts.RuntimeLayout, facts.Abi.Convention.IntegerArguments);
        var iface = new DefinitionRef(new TypeDef
        {
            Index = 912, Assembly = "Tests.dll", Namespace = "Tests", Name = "IShared", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, IsValueType = false, IsEnum = false,
        }, []);
        // 每条路径：读类和接口表，逐项扫描，命中与没命中都走到共用的块。
        (Call[] Calls, IReadOnlyList<string> Errors) Folded(Variable[] receivers, ulong[] slots, Variable[] arguments)
        {
            Variable T(int path, int n) => new(Storage.Temp(100 + 20 * path + n), 1);
            var parts = new List<(ulong, Stmt[])> { (0, [new Branch(0, new Compare(Cond.Eq, new Use(Flag, 64), Expr.C(0, 64)), 0x10, 0x50)]) };
            foreach (var path in new[] { 0, 1 })
            {
                var at = 0x10 + 0x40UL * (ulong)path;
                var entry = new Binary(BinOp.Add, new Use(T(path, 2), 64), new Binary(BinOp.Shl, new Use(T(path, 3), 64), Expr.C(4, 64), 64), 64);
                parts.Add((at, [new Define(at, T(path, 0), Word(new Use(receivers[path], 64))), new Define(at, T(path, 1), new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(new Use(T(path, 0), 64), 0x12a), 16), 64)),
                    new Define(at, T(path, 2), Word(Add(new Use(T(path, 0), 64), layout.ClassInterfaceOffsets))), new Branch(at, new Compare(Cond.Eq, new Use(T(path, 1), 64), Expr.C(0, 64)), slow, at + 0x10)]));
                parts.Add((at + 0x10, [new Phi(at + 0x10, T(path, 3), [new(Storage.Temp(99), 0), T(path, 4)]), new Define(at + 0x10, T(path, 5), entry),
                    new Branch(at + 0x18, new Compare(Cond.Eq, Word(new Use(T(path, 5), 64)), new Symbol(SymbolKind.Class, iface)), at + 0x30, at + 0x20)]));
                parts.Add((at + 0x20, [new Define(at + 0x20, T(path, 4), Add(new Use(T(path, 3), 64), 1)), new Branch(at + 0x28, new Compare(Cond.Ult, new Use(T(path, 4), 64), new Use(T(path, 1), 64)), at + 0x10, slow)]));
                parts.Add((at + 0x30, [new Define(at + 0x30, T(path, 6), new Binary(BinOp.Add, new Load(Add(new Use(T(path, 5), 64), 8), 32), Expr.C(slots[path], 32), 32)), new Jump(at + 0x38, hit)]));
            }
            Variable M(int n) => new(Storage.Temp(200 + n), 1);
            Variable[] PerPath(Func<int, Variable> of) => [of(0), of(0), of(1), of(1)];
            var numbers = new[] { 0, 1 }.Select(path => M(20 + path)).ToArray();
            parts[0] = (0, [.. numbers.Select((n, path) => (Stmt)new Define(0, n, Expr.C(slots[path], 32))), .. parts[0].Item2]);
            var data = new Variable(registers[0], 21);
            parts.Add((slow, [new Phi(slow, M(0), PerPath(p => receivers[p])), new Phi(slow, M(1), PerPath(p => numbers[p])), new Phi(slow, M(2), PerPath(p => arguments[p])),
                new Call(slow, CallKind.Direct, Expr.C(lookup, 64)) { Arguments = [new Use(M(0), 64), new Symbol(SymbolKind.Class, iface), new Use(M(1), 32)], Sources = [.. registers.Take(3)], Results = [data.Storage], Defines = [data] }, new Jump(slow + 8, merge)]));
            parts.Add((hit, [new Phi(hit, M(3), receivers), new Phi(hit, M(4), [T(0, 0), T(1, 0)]), new Phi(hit, M(5), [T(0, 6), T(1, 6)]), new Phi(hit, M(6), arguments),
                new Define(hit, M(7), Add(new Binary(BinOp.Add, new Use(M(4), 64), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.SignExtend, new Use(M(5), 32), 64), Expr.C(4, 64), 64), 64), layout.VtableMethodPointer(0))), new Jump(hit + 8, merge)]));
            var result = new Variable(registers[0], 41);
            parts.Add((merge, [new Phi(merge, M(8), [M(0), M(3)]), new Phi(merge, M(9), [data, M(7)]), new Phi(merge, M(10), [M(2), M(6)]),
                new Call(merge, CallKind.Indirect, Word(new Use(M(9), 64))) { Arguments = [new Use(M(8), 64), new Use(M(10), 64), Word(Add(new Use(M(9), 64), layout.VirtualInvokeDataMethod))], Sources = [.. registers.Take(3)], Results = [result.Storage], Defines = [result] },
                new Return(merge + 8) { Value = new Use(result, 64) }]));
            var function = Graph([.. parts]);
            var done = new IdiomRewriter(facts).Run(function);
            return ([.. function.Blocks.SelectMany(b => b.Statements).OfType<Call>()], done.Errors);
        }
        (Expr Receiver, int Slot, Expr Argument)[] Dispatches(Call[] calls) => [.. calls.Where(c => c.Op is { Kind: OpKind.CallInterface }).Select(c => (c.Arguments[0], ((ValueTuple<object?, int>)c.Op!.Operand!).Item2, c.Arguments[1]))];
        void Apart(string name, Variable[] receivers, ulong[] slots, Variable[] arguments)
        {
            var (calls, errors) = Folded(receivers, slots, arguments);
            var expected = new[] { 0, 1 }.Select(p => ((Expr)new Use(receivers[p], 64), (int)slots[p], (Expr)new Use(arguments[p], 64)));
            check.True(errors.Count == 0 && Dispatches(calls).ToHashSet().SetEquals(expected) && calls.All(c => c.Op is not null), $"共用慢路径的两次查找各成一次分派：{name}");
        }
        var (first, second) = (new Variable(Storage.Gpr(20), 0), new Variable(Storage.Gpr(21), 0));
        Apart("槽号不同", [Object, Object], [1, 4], [first, first]);
        Apart("接收者不同", [Object, Other], [2, 2], [first, first]);
        Apart("只有别的实参不同", [Object, Object], [3, 3], [first, second]);
        var same = Folded([Object, Object], [3, 3], [first, first]);
        check.True(same.Errors.Count == 0 && Dispatches(same.Calls) is { Length: 2 } both && both.Distinct().Count() == 1, "两次扫描互不相干、其余全同：按扫描分开");
    }

    /// <summary>几处新建的对象共用一次构造：分开之后各自构造；已经构造完才合流的不拆。</summary>
    private static void SharedConstruction(Assertions check, ProgramFacts facts)
    {
        const ulong constructor = 0x5000, other = 0x6000;
        var (left, right, merged, argument) = (new Variable(Storage.Gpr(0), 1), new Variable(Storage.Gpr(0), 2), new Variable(Storage.Gpr(0), 3), new Variable(Storage.Gpr(1), 0));
        Call Allocate(ulong at, Variable into, string type) => new(at, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NewObject, Value(type)), Arguments = [new Symbol(SymbolKind.Class, Value(type))], Results = [into.Storage], Defines = [into] };
        Call Use(ulong at, ulong target, Variable subject) => new(at, CallKind.Direct, Expr.C(target, 64)) { Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(subject, 64), new Use(argument, 64)] };
        (bool Split, MachineFunction Function) Merged(string second, Stmt[] before, Stmt[] after)
        {
            var function = Graph((0, [new Branch(0, new Compare(Cond.Ne, new Use(argument, 64), Expr.C(0, 64)), 0x10, 0x20)]),
                (0x10, [Allocate(0x10, left, "Node"), .. before, new Jump(0x18, 0x30)]), (0x20, [Allocate(0x20, right, second), .. before.Select(s => s is Call c ? c with { Arguments = [new Use(right, 64), .. c.Arguments.Skip(1)] } : s), new Jump(0x28, 0x30)]),
                (0x30, [new Phi(0x30, merged, [left, right]), .. after]), (0x40, [new Return(0x40)]));
            var split = new IdiomState(new IdiomRewriter(facts), function).SplitMergedPaths();
            check.Equal(0, SsaCheck.Verify(function, Dominators.Compute(function)).Count, "拆分之后每个变量仍然先定义后使用");
            return (split, function);
        }
        int Count(MachineFunction function, ulong target) => function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Count(c => c.Target is Const at && at.Value == target);
        foreach (var second in new[] { "Node", "Leaf" })
        {
            var apart = Merged(second, [], [Use(0x30, constructor, merged), new Return(0x34)]);
            check.True(apart.Split && Count(apart.Function, constructor) == 2, $"两条路径各分配一个对象（{second}），共用的构造分到各自的路径");
        }
        var shared = Merged("Node", [], [Use(0x30, constructor, merged), Use(0x34, other, argument), new Jump(0x38, 0x40)]);
        check.True(shared.Split && Count(shared.Function, constructor) == 2 && Count(shared.Function, other) == 1, "构造之后的调用只留一份");
        check.True(!Merged("Node", [Use(0x14, constructor, left)], [Use(0x30, other, merged), new Return(0x34)]).Split, "反例：对象已经各自构造完才合流");
        check.True(!Merged("Node", [], [new Return(0x34) { Value = new Use(merged, 64) }]).Split, "反例：合流之后没有构造");
        // 进循环前与每一轮末尾各新建一个，循环头才构造。
        (int Calls, int Errors) Repeated(bool made)
        {
            var function = Graph((0, [Allocate(0, left, "Node"), new Jump(0x8, 0x10)]), (0x10, [new Phi(0x10, merged, [left, right]), Use(0x10, constructor, merged), Use(0x14, other, argument), new Branch(0x18, new Compare(Cond.Ne, new Use(argument, 64), Expr.C(0, 64)), 0x20, 0x30)]),
                (0x20, [made ? Allocate(0x20, right, "Node") : new Define(0x20, right, new Use(merged, 64)), new Jump(0x28, 0x10)]), (0x30, [new Return(0x30)]));
            new IdiomState(new IdiomRewriter(facts), function).SplitMergedPaths();
            return (Count(function, constructor) * 10 + Count(function, other), SsaCheck.Verify(function, Dominators.Compute(function)).Count);
        }
        check.True(Repeated(true) == (21, 0), "进循环前与每轮末尾各新建一个，循环头的构造分到两处，之后的调用只留一份");
        check.True(Repeated(false) == (11, 0), "反例：循环里用的一直是同一个对象，循环头不拆");
        // 先选类、再分配、再构造：两个类的构造函数折叠在一个入口，选定类之后都要分开。
        var (node, leaf) = (Value("Node"), Value("Leaf"));
        MachineFunction Chosen(DefinitionRef second)
        {
            var (one, two, klass) = (new Variable(Storage.Gpr(2), 1), new Variable(Storage.Gpr(2), 2), new Variable(Storage.Gpr(2), 3));
            var function = Graph((0, [new Branch(0, new Compare(Cond.Ne, new Use(argument, 64), Expr.C(0, 64)), 0x10, 0x20)]),
                (0x10, [new Define(0x10, one, new Symbol(SymbolKind.Class, node)), new Jump(0x18, 0x30)]), (0x20, [new Define(0x20, two, new Symbol(SymbolKind.Class, second)), new Jump(0x28, 0x30)]),
                (0x30, [new Phi(0x30, klass, [one, two]), new Call(0x30, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NewObject, null), Arguments = [new Use(klass, 64)], Results = [merged.Storage], Defines = [merged] }, Use(0x34, constructor, merged), new Return(0x38)]));
            new IdiomState(new IdiomRewriter(facts), function).SplitMergedPaths();
            return function;
        }
        check.True(Count(Chosen(leaf), constructor) == 2, "先合流了类再分配：分配与构造一起分开");
        check.True(Count(Chosen(node), constructor) == 1, "反例：两条路径选的是同一个类");
        // 同一个块里按条件选类（csel），再分配对象或数组：分开之后每次分配的类都已知，条件的两臂不能对调。
        Dictionary<ulong, string> Selected(OpKind kind, Expr otherwise, bool guarded = false)
        {
            var klass = new Variable(Storage.Gpr(2), 1);
            var function = Graph((0, [new Define(0, klass, new Select(new Compare(Cond.Ne, new Use(argument, 64), Expr.C(0, 64)), new Symbol(SymbolKind.Class, node), otherwise, 64)),
                new Call(4, CallKind.Direct, Expr.C(0, 64)) { Op = new(kind, null), Arguments = [new Use(klass, 64), new Use(argument, 64)], Results = [merged.Storage], Defines = [merged] }, new Return(8) { Value = new Use(merged, 64) }]));
            if (guarded)
            {
                var pad = new Block(0x80) { IsLandingPad = true, Statements = [new Return(0x80)] };
                function.Blocks.Add(pad);
                MachineFunction.AttachHandler(function.Blocks[0], pad);
                function.Renumber();
            }
            var state = new IdiomState(new IdiomRewriter(facts), function);
            state.SplitMergedPaths();
            check.Equal(0, SsaCheck.Verify(function, Dominators.Compute(function)).Count, "选择写成分支之后每个变量仍然先定义后使用");
            // 分支两臂各走到哪个类的分配。
            var found = new Dictionary<ulong, string>();
            if (function.Blocks[0].Statements[^1] is not Branch branch) return found;
            foreach (var (name, start) in new[] { (1UL, branch.Target), (0UL, branch.Fallthrough) })
                for (var at = function.Blocks.Single(b => b.Start == start); at is not null; at = at.NormalSuccessors.FirstOrDefault())
                    if (at.Statements.OfType<Call>().FirstOrDefault() is { Arguments: [var used, ..] }) { found[name] = $"{state.defs.Expand(used)}"; break; }
            return found;
        }
        foreach (var kind in new[] { OpKind.NewObject, OpKind.NewArray })
            check.True(Selected(kind, new Symbol(SymbolKind.Class, leaf)) is { Count: 2 } arms && arms[1] == $"{new Symbol(SymbolKind.Class, node)}" && arms[0] == $"{new Symbol(SymbolKind.Class, leaf)}", $"{kind}：按条件选类再分配，两臂各分配自己的类");
        check.True(Selected(OpKind.NewObject, new Load(new Use(argument, 64), 64)).Count == 0, "反例：有一臂不知道是哪个类，不写成分支");
        check.True(Selected(OpKind.NewObject, new Symbol(SymbolKind.Class, leaf), guarded: true).Count == 0, "反例：受保护的块里不写成分支");
    }

    /// <summary>引擎：同组的入边共用一份副本。</summary>
    private static void SplitShape(Assertions check, ProgramFacts facts)
    {
        var picked = new Variable(Storage.Gpr(3), 9);
        MachineFunction Three() => Graph((0, [new Branch(0, new Use(Flag, 1), 0x10, 0x20)]), (0x10, [new Jump(0x10, 0x40)]), (0x20, [new Branch(0x20, new Use(Flag, 1), 0x30, 0x40)]), (0x30, [new Jump(0x30, 0x40)]),
            (0x40, [new Phi(0x40, picked, [Object, Other, Object]), new Call(0x44, CallKind.Direct, Expr.C(0x5000, 64)) { Arguments = [new Use(picked, 64)], Sources = [Storage.Gpr(0)] }, new Return(0x48)]));
        int Copies(int[]? groups)
        {
            var function = Three();
            var merge = function.Blocks[^1];
            MergeSplitting.Run(function, () => function.Blocks.Contains(merge) ? [new(merge, groups)] : [], new ConservativeCallModel(facts.Abi.Convention), new SplitLabels());
            return function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Count();
        }
        check.True(Copies(null) == 3 && Copies([0, 1, 0]) == 2, "取值相同的入边归为一组时共用一份副本，不分组时每条入边一份");

        // 合流块在 try 里：副本仍由同一个处理块保护，处理块读到的是各条路径自己的值。
        var (seen, handler) = (new Variable(Storage.Gpr(4), 9), new Block(0x80) { IsLandingPad = true });
        handler.Statements.AddRange([new Phi(0x80, seen, [picked, Flag, Flag, Flag]), new Return(0x84) { Value = new Use(seen, 64) }]);
        var guarded = Three();
        var protectedMerge = guarded.Blocks[^1];
        protectedMerge.Statements[^1] = new Jump(0x48, 0x50);
        var after = new Block(0x50) { Statements = [new Return(0x50)] };
        guarded.Blocks.AddRange([after, handler]);
        MachineFunction.AddEdge(protectedMerge, after);
        MachineFunction.AttachHandler(protectedMerge, handler);
        foreach (var from in protectedMerge.Predecessors) MachineFunction.AttachHandler(from, handler);
        guarded.Renumber();
        var splits = MergeSplitting.Run(guarded, () => guarded.Blocks.Contains(protectedMerge) ? [new(protectedMerge, [0, 1, 0])] : [], new ConservativeCallModel(facts.Abi.Convention), new SplitLabels());
        var copies = guarded.Blocks.Where(b => b.Statements.Any(s => s is Call)).ToArray();
        check.True(splits == 1 && copies.Length == 2 && copies.All(b => b.Handler == handler)
            && handler.Statements.OfType<Phi>().Single() is var caught && copies.All(b => b.Statements.OfType<Call>().Single().Arguments[0] is Use passed && caught.Sources[handler.Predecessors.IndexOf(b)] == passed.Variable)
            && caught.Sources.ToHashSet().SetEquals([Object, Other, Flag]) && SsaCheck.Verify(guarded, Dominators.Compute(guarded)).Count == 0, "合流块在 try 里：副本各自受同一个处理块保护，处理块取到自己那条路径的值");
    }

    /// <summary>拆分前后，每个调用落在哪些 try 里应当相同；拆开会改变的不拆，其余照拆。</summary>
    private static void SplitKeepsRegions(Assertions check, ProgramFacts facts)
    {
        var picked = new Variable(Storage.Gpr(3), 9);
        Call To(ulong at, ulong target) => new(at, CallKind.Direct, Expr.C(target, 64)) { Arguments = [new Use(Object, 64)], Sources = [Storage.Gpr(0)] };
        Phi Join(int edges) => new(0x40, picked, [.. Enumerable.Range(0, edges).Select(e => e % 2 == 0 ? Object : Other)]);
        Call Shared() => To(0x44, 0x5000) with { Arguments = [new Use(picked, 64)] };
        Branch Either(ulong at, ulong yes, ulong no) => new(at, new Use(Flag, 1), yes, no);
        var (trampolines, refused) = (false, false);
        string Protection(MachineFunction function)
        {
            if (trampolines) Cpp2CS.Recovery.Control.ExceptionNormalization.Run(function, facts.Exceptions, false);
            var built = Cpp2CS.Recovery.Control.ExceptionRegions.Build(function);
            if (!built.TryGet(out var plan, out var wrong)) return $"失败 {wrong.Address:x} {wrong.Reason}";
            var regions = plan.Regions;
            return string.Join("；", function.Blocks.SelectMany(b => b.Statements.OfType<Call>().Select(c => (((Const)c.Target).Value, In: string.Join("+", regions.Where(r => r.Try.Contains(b)).Select(r => $"{r.Pad.Start:x}").Order()))))
                .GroupBy(c => c.Value).OrderBy(g => g.Key).Select(g => $"{g.Key:x}:{string.Join("|", g.Select(c => c.In).Distinct().Order())}"));
        }
        void Case(string name, bool opens, (ulong From, ulong Pad)[] handlers, ulong[] pads, params (ulong, Stmt[])[] graph)
        {
            MachineFunction Make()
            {
                var blocks = graph.Select(g => new Block(g.Item1) { End = g.Item1 + 0x10, IsLandingPad = pads.Contains(g.Item1), Statements = [.. g.Item2.Select(s => s is Call c ? c.Duplicate() : s with { })] }).ToList();
                Block At(ulong start) => blocks.Single(b => b.Start == start);
                foreach (var block in blocks)
                    foreach (var target in block.Statements[^1] switch { Jump j => [j.Target], Branch b => [b.Target, b.Fallthrough], _ => Array.Empty<ulong>() }) MachineFunction.AddEdge(block, At(target));
                var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = blocks };
                foreach (var (from, pad) in handlers) MachineFunction.AttachHandler(At(from), At(pad));
                function.Renumber();
                return function;
            }
            var before = Protection(Make());
            var after = Make();
            var merge = after.Blocks.Single(b => b.Start == 0x40);
            var split = MergeSplitting.Run(after, () => after.Blocks.Contains(merge) ? [new(merge)] : [], new ConservativeCallModel(facts.Abi.Convention), new SplitLabels());
            var now = Protection(after);
            check.True(before == now || refused && now.StartsWith("失败", StringComparison.Ordinal), $"{name}：拆分前 {before}，拆分后 {now}");
            check.Equal(opens ? 0 : 1, split, $"{name}：{(opens ? "会换掉保护，不拆" : "照样拆开")}");
        }
        Case("受保护的合流是 try 的第一块", true, [(0x40, 0x80)], [0x80],
            (0, [Either(0, 0x10, 0x20)]), (0x10, [To(0x10, 0x7000), new Jump(0x18, 0x40)]), (0x20, [new Jump(0x20, 0x40)]), (0x40, [Join(2), Shared(), new Jump(0x48, 0x50)]), (0x50, [new Return(0x50)]), (0x80, [new Return(0x80)]));
        Case("合流在 try 外，之后分支到两个受保护的块", true, [(0x50, 0x80), (0x60, 0x80)], [0x80],
            (0, [Either(0, 0x10, 0x20)]), (0x10, [To(0x10, 0x7000), new Jump(0x18, 0x40)]), (0x20, [new Jump(0x20, 0x40)]), (0x40, [Join(2), Either(0x48, 0x50, 0x60)]),
            (0x50, [To(0x50, 0x5100), new Jump(0x58, 0x70)]), (0x60, [To(0x60, 0x5200), new Jump(0x68, 0x70)]), (0x70, [new Return(0x70)]), (0x80, [new Return(0x80)]));
        Case("嵌套：前驱与合流都在内层", false, [(0x10, 0x80), (0x20, 0x80), (0x40, 0x80), (0x50, 0x90), (0x80, 0x90)], [0x80, 0x90],
            (0, [To(0, 0x7000), Either(0, 0x10, 0x20)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x40)]), (0x20, [To(0x20, 0x5200), new Jump(0x28, 0x40)]), (0x40, [Join(2), Shared(), new Jump(0x48, 0x50)]),
            (0x50, [To(0x50, 0x5300), new Jump(0x58, 0x60)]), (0x60, [To(0x60, 0x7100), new Return(0x68)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x60)]), (0x90, [new Return(0x90)]));
        Case("嵌套：一个前驱只在外层，合流在内层", false, [(0x10, 0x90), (0x20, 0x80), (0x40, 0x80), (0x50, 0x90), (0x80, 0x90)], [0x80, 0x90],
            (0, [Either(0, 0x10, 0x20)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x40)]), (0x20, [To(0x20, 0x5200), new Jump(0x28, 0x40)]), (0x40, [Join(2), Shared(), new Jump(0x48, 0x50)]),
            (0x50, [To(0x50, 0x5300), new Jump(0x58, 0x60)]), (0x60, [To(0x60, 0x7100), new Return(0x68)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x60)]), (0x90, [new Return(0x90)]));
        Case("嵌套：内层 try 的两个出口合到外层里的清理", false, [(0x10, 0x80), (0x20, 0x80), (0x40, 0x90), (0x80, 0x90)], [0x80, 0x90],
            (0, [Either(0, 0x10, 0x20)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x40)]), (0x20, [To(0x20, 0x5200), new Jump(0x28, 0x40)]), (0x40, [Join(2), Shared(), new Jump(0x48, 0x60)]),
            (0x60, [To(0x60, 0x7100), new Return(0x68)]), (0x80, [To(0x80, 0x5000), new Jump(0x88, 0x60)]), (0x90, [new Return(0x90)]));
        Case("嵌套：外层只有合流块会抛，前面有不受保护的调用", true, [(0x10, 0x80), (0x20, 0x80), (0x40, 0x90)], [0x80, 0x90],
            (0, [To(0, 0x7000), Either(0, 0x10, 0x20)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x40)]), (0x20, [To(0x20, 0x5200), new Jump(0x28, 0x40)]), (0x40, [Join(2), Shared(), new Jump(0x48, 0x60)]),
            (0x60, [To(0x60, 0x7100), new Return(0x68)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x60)]), (0x90, [new Return(0x90)]));
        Case("循环头在 try 之前：头里判断次数，体里 try 之后还有不受保护的调用", false, [(0x50, 0x80)], [0x80],
            (0, [new Jump(0, 0x40)]), (0x40, [Join(2), Either(0x48, 0x50, 0x70)]), (0x50, [To(0x50, 0x5100), new Jump(0x58, 0x60)]), (0x60, [To(0x60, 0x7000), new Jump(0x68, 0x40)]), (0x70, [new Return(0x70)]), (0x80, [new Return(0x80)]));
        Case("处理块跳回 try 中间的合流块", true, [(0x10, 0x80), (0x40, 0x80)], [0x80],
            (0, [new Jump(0, 0x10)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x40)]), (0x40, [Join(2), Shared(), new Jump(0x48, 0x50)]), (0x50, [new Return(0x50)]), (0x60, [new Jump(0x60, 0x40)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x60)]));
        Case("最外层 try 的处理块与正常结尾合流，里面还有一层 try", false, [(0x10, 0x80), (0x20, 0x90), (0x90, 0x80)], [0x80, 0x90],
            (0, [new Jump(0, 0x10)]), (0x10, [To(0x10, 0x5100), Either(0x18, 0x20, 0x30)]), (0x20, [To(0x20, 0x5200), new Jump(0x28, 0x30)]), (0x30, [new Jump(0x30, 0x40)]), (0x40, [Join(2), Shared(), new Return(0x48)]),
            (0x60, [new Jump(0x60, 0x40)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x60)]), (0x90, [To(0x90, 0x5500), new Jump(0x98, 0x30)]));
        refused = true;
        Case("内层处理块和外层 try 的出口合到两层之外", false, [(0, 0x80), (0x10, 0x90), (0x80, 0x90)], [0x80, 0x90],
            (0, [To(0, 0x5100), new Jump(8, 0x10)]), (0x10, [To(0x10, 0x5200), new Jump(0x18, 0x20)]), (0x20, [new Jump(0x20, 0x40)]), (0x30, [new Jump(0x30, 0x40)]),
            (0x40, [Join(2), To(0x44, 0x7000), new Return(0x48)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x30)]), (0x90, [new Return(0x90)]));
        Case("内层处理块在两层之外合流后，外层处理块也到那里", false, [(0, 0x80), (0x10, 0x90), (0x80, 0x90)], [0x80, 0x90],
            (0, [To(0, 0x5100), new Jump(8, 0x10)]), (0x10, [To(0x10, 0x5200), new Jump(0x18, 0x40)]),
            (0x40, [Join(3), To(0x44, 0x7000), new Return(0x48)]), (0x60, [new Jump(0x60, 0x40)]), (0x70, [new Jump(0x70, 0x40)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x60)]), (0x90, [new Jump(0x90, 0x70)]));
        refused = false;
        Case("单层 try 与处理块之后的合流", false, [(0x10, 0x80)], [0x80],
            (0, [new Jump(0, 0x10)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x40)]), (0x40, [Join(2), Shared(), new Return(0x48)]), (0x60, [new Jump(0x60, 0x40)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x60)]));
        Case("两个 try 先后排列，第二个之后的合流", false, [(0x10, 0x80), (0x30, 0x90)], [0x80, 0x90],
            (0, [new Jump(0, 0x10)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x30)]), (0x30, [To(0x30, 0x5200), new Jump(0x38, 0x40)]), (0x40, [Join(2), Shared(), new Return(0x48)]),
            (0x60, [new Jump(0x60, 0x40)]), (0x80, [To(0x80, 0x5400), new Return(0x88)]), (0x90, [To(0x90, 0x5500), new Jump(0x98, 0x60)]));
        Case("正常路径与异常路径共用的 finally，受外层 try 保护", false, [(0x10, 0x80), (0x40, 0x90), (0x80, 0x90)], [0x80, 0x90],
            (0, [new Jump(0, 0x10)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x20)]), (0x20, [new Jump(0x20, 0x40)]), (0x40, [Join(2), Shared(), new Jump(0x48, 0x50)]), (0x50, [new Return(0x50)]),
            (0x60, [new Jump(0x60, 0x40)]), (0x80, [To(0x80, 0x5400), new Jump(0x88, 0x60)]), (0x90, [new Return(0x90)]));
        // 规则阶段拆分时落地跳板还没有合并，两个抛出点各有自己的落地块，共用的处理块不是落地块；规范化之后才看得出 0x30 在处理块里。
        (trampolines, refused) = (true, true);
        Case("内层处理块经两个跳板进入，出口合到两层之外", false, [(0x10, 0x80), (0x18, 0x88), (0x20, 0x90), (0xa0, 0x90)], [0x80, 0x88, 0x90],
            (0, [Either(0, 0x10, 0x18)]), (0x10, [To(0x10, 0x5100), new Jump(0x14, 0x20)]), (0x18, [To(0x18, 0x5110), new Jump(0x1c, 0x20)]), (0x20, [To(0x20, 0x5200), new Jump(0x24, 0x28)]), (0x28, [new Jump(0x28, 0x40)]), (0x30, [new Jump(0x30, 0x40)]),
            (0x40, [Join(2), To(0x44, 0x7000), new Return(0x48)]), (0x80, [new Jump(0x80, 0xa0)]), (0x88, [new Jump(0x88, 0xa0)]), (0x90, [new Return(0x90)]), (0xa0, [To(0xa0, 0x5400), new Jump(0xa8, 0x30)]));

        // 不拆分时区域本身的范围。循环在末尾判断次数，抛出块就是循环头：循环体里 try 之后的调用经回边也到得了它。
        (string Calls, ulong[] Try) Rotated(Call? after, params ExceptionRegion[] sites)
        {
            var function = Graph((0, [new Jump(0, 0x10)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x20)]), (0x20, [.. after is null ? Array.Empty<Stmt>() : [after], Either(0x28, 0x10, 0x30)]), (0x30, [new Return(0x30)]));
            function = new() { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default) { ExceptionRegions = sites }, Blocks = function.Blocks };
            var landing = new Block(0x80) { IsLandingPad = true, Statements = [new Return(0x80)] };
            function.Blocks.Add(landing);
            MachineFunction.AttachHandler(function.Blocks.Single(b => b.Start == 0x10), landing);
            function.Renumber();
            return (Protection(function), Cpp2CS.Recovery.Control.ExceptionRegions.Build(function).TryGet(out var plan, out _) ? [.. plan.Regions.Single().Try.Select(b => b.Start).Order()] : []);
        }
        var outside = Rotated(To(0x20, 0x7000));
        check.True(outside is { Calls: "5100:80；7000:", Try: [0x10] }, "循环在末尾判断次数，try 之后不受保护的调用不进 try");
        check.True(Rotated(To(0x20, 0x7000), new(0x10, 0x14, 0x80), new ExceptionRegion(0x20, 0x24, 0)).Try is [0x10], "调用点表里登记为不受保护：同样不进 try");
        check.True(Rotated(null).Try is [0x10, 0x20], "反例：循环体其余部分没有调用，整个循环仍在 try 里");
        check.True(Rotated(To(0x20, 0x7000) with { Op = new(OpKind.WriteBarrier, null) }).Try is [0x10, 0x20], "反例：其余部分的调用不会抛出，范围不变");
        check.True(Rotated(To(0x20, 0x7000), new ExceptionRegion(0x10, 0x14, 0x80)).Try is [0x10, 0x20], "反例：调用点表没有登记那次调用，编译器认定它不抛，范围不变");

        // 两个抛出块共用一个处理块，之间夹着不受保护的调用：它的异常原生不接，不能因为位于两者之间就进 try。
        var byState = false;
        ulong[] Around(params (ulong, Stmt[])[] graph)
        {
            var function = Graph(graph);
            var landing = new Block(0x80) { IsLandingPad = true, Statements = [new Return(0x80)] };
            function.Blocks.Add(landing);
            foreach (var start in new ulong[] { 0x10, 0x30 }) MachineFunction.AttachHandler(function.Blocks.Single(b => b.Start == start), landing);
            if (byState) function.ProtectionByState = (site, _) => site is < 0x20 or >= 0x30;
            function.Renumber();
            return Cpp2CS.Recovery.Control.ExceptionRegions.Build(function).TryGet(out var plan, out _) ? [.. plan.Regions.Single().Try.Select(b => b.Start).Order()] : [];
        }
        ulong[] Between(Call middle) => Around((0, [new Jump(0, 0x10)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x20)]), (0x20, [middle, new Jump(0x28, 0x30)]), (0x30, [To(0x30, 0x5200), new Jump(0x38, 0x40)]), (0x40, [new Return(0x40)]));
        check.True(Between(To(0x20, 0x7000)) is [0x10, 0x30], "夹在两个受保护的调用之间、自己不受保护的调用不进 try");
        check.True(Between(To(0x20, 0x7000) with { Op = new(OpKind.Import, "memset") }) is [0x10, 0x20, 0x30], "反例：夹在中间的是不会抛出的库函数，范围不变");
        check.True(Around((0, [new Jump(0, 0x10)]), (0x10, [To(0x10, 0x5100), new Jump(0x18, 0x30)]), (0x30, [To(0x30, 0x5200), new Jump(0x38, 0x40)]), (0x40, [To(0x40, 0x7000), Either(0x48, 0x30, 0x50)]), (0x50, [new Return(0x50)]))
            is [0x10, 0x30], "循环里受保护的调用之后，不受保护的调用不经回边进 try");
        byState = true;
        check.True(Between(To(0x20, 0x7000)) is [0x10, 0x20, 0x30], "反例：按状态登记保护的平台，编译器知道不会抛出的调用也没有登记，范围不变");
    }

    /// <summary>引擎：合流块是循环头时，它的 φ 互为来源。φ 同时取值，副本里的赋值有先后，拆开前后执行的结果要相同。</summary>
    private static void SplitLoopHeader(Assertions check, ProgramFacts facts)
    {
        Variable V(int n) => new(Storage.Temp(300 + n), 1);
        var (a, b, i, a0, b0, i0, next, stepped, left, right) = (V(0), V(1), V(2), V(3), V(4), V(5), V(6), V(7), V(8), V(9));
        Expr Plus(Variable v, ulong by) => new Binary(BinOp.Add, new Use(v, 64), Expr.C(by, 64), 64);
        Expr Below(Variable v, ulong bound) => new Compare(Cond.Ult, new Use(v, 64), Expr.C(bound, 64));
        // 头里判断次数；循环体按次数的奇偶走两条路径，各自回到头里或先合到一处。
        MachineFunction Loop(int[] order, Variable fromA, Variable fromB, bool twoLatches)
        {
            Phi[] phis = [new(0x10, a, twoLatches ? [a0, fromA, fromA] : [a0, fromA]), new(0x10, b, twoLatches ? [b0, fromB, fromB == stepped ? next : fromB] : [b0, fromB]), new(0x10, i, twoLatches ? [i0, next, next] : [i0, next])];
            return Graph([(0, [new Define(0, a0, Expr.C(1, 64)), new Define(0, b0, Expr.C(2, 64)), new Define(0, i0, Expr.C(0, 64)), new Jump(8, 0x10)]),
                (0x10, [.. order.Select(n => phis[n]), new Branch(0x18, Below(i, 4), 0x20, 0x50)]),
                (0x20, [new Define(0x20, next, Plus(i, 1)), new Define(0x24, stepped, Plus(i, 100)), twoLatches ? new Branch(0x28, Below(i, 2), 0x30, 0x40) : new Jump(0x28, 0x30)]),
                (0x30, [new Jump(0x30, 0x10)]), .. twoLatches ? new (ulong, Stmt[])[] { (0x40, [new Jump(0x40, 0x10)]) } : [],
                (0x50, [new Phi(0x50, left, [a]), new Phi(0x50, right, [b]), new Return(0x58) { Value = new Binary(BinOp.Add, new Binary(BinOp.Mul, new Use(left, 64), Expr.C(1000, 64), 64), new Use(right, 64), 64) }])]);
        }
        ulong? Execute(MachineFunction function)
        {
            var values = new Dictionary<Variable, ulong>();
            ulong Of(Expr e) => (ulong)new Evaluator().Eval(ExprMap.Map(e, x => x is Use u ? Expr.C(values[u.Variable] & Expr.Mask(u.Width), u.Width) : null));
            Block? from = null;
            var block = function.EntryBlock;
            for (var steps = 0; steps < 200; steps++)
            {
                var edge = from is null ? 0 : block.Predecessors.IndexOf(from);
                foreach (var (target, value) in block.Statements.OfType<Phi>().Select(p => (p.Target, values[p.Sources[edge]])).ToArray()) values[target] = value;
                foreach (var define in block.Statements.OfType<Define>()) values[define.Target] = Of(define.Value);
                if (block.Statements[^1] is Return { Value: { } result }) return Of(result);
                var to = block.Statements[^1] switch { Jump j => j.Target, Branch t => Of(t.Condition) != 0 ? t.Target : t.Fallthrough, _ => ulong.MaxValue };
                (from, block) = (block, function.Blocks.Single(x => x.Start == to));
            }
            return null;
        }
        void Same(string name, Variable fromA, Variable fromB, bool twoLatches = false, int[]? groups = null)
        {
            foreach (var order in new int[][] { [0, 1, 2], [1, 0, 2] })
            {
                var expected = Execute(Loop(order, fromA, fromB, twoLatches));
                var function = Loop(order, fromA, fromB, twoLatches);
                var header = function.Blocks[1];
                var split = MergeSplitting.Run(function, () => function.Blocks.Contains(header) ? [new(header, groups)] : [], new ConservativeCallModel(facts.Abi.Convention), new SplitLabels());
                check.True(split == 1 && !function.Blocks.Contains(header) && expected is not null && Execute(function) == expected, $"拆开循环头之后取到的仍是前一次循环的值：{name}，φ 的次序 {string.Join(",", order)}");
            }
        }
        Same("移位", b, stepped);
        Same("互换", b, a);
        Same("互不相干", next, stepped);
        Same("两条回边共用一份副本，移位", b, stepped, true, [0, 1, 1]);
        Same("两条回边共用一份副本，互换", b, a, true, [0, 1, 1]);
        Same("两条回边各一份副本，移位", b, stepped, true);
    }

    /// <summary>拆开 try 里的合流不能把 try 变大：前驱在 try 外的不拆，否则取接收者的调用会进 try，它们的异常被错误地接住。</summary>
    private static void SplitInTry(Assertions check, ProgramFacts facts)
    {
        const ulong left = 0x5000, right = 0x6000, shared = 0x7000, before = 0x8000, opening = 0x9000;
        Call Invoke(ulong at, ulong target, Variable? into = null) => new(at, CallKind.Direct, Expr.C(target, 64)) { Results = into is null ? [] : [into.Storage], Defines = into is null ? [] : [into] };
        // 0 处是 try 之前的调用；两条路径在 0x10、0x20 各取一个接收者，经只有跳转的块到 0x30 合流后调用。guarded 是挂着处理块的块，合流块总在其中。
        (int Splits, int Copies, ulong? Before, ulong? After, ulong[] Guarded) Built(params ulong[] guarded)
        {
            var (one, two, picked) = (new Variable(Storage.Gpr(0), 1), new Variable(Storage.Gpr(0), 2), new Variable(Storage.Gpr(0), 3));
            var function = Graph((0, [Invoke(0, before), new Jump(2, 4)]), (4, [Invoke(4, opening), new Jump(6, 8)]), (8, [new Branch(8, new Use(Flag, 1), 0x10, 0x20)]),
                (0x10, [Invoke(0x10, left, one), new Jump(0x14, 0x18)]), (0x18, [new Jump(0x18, 0x30)]), (0x20, [Invoke(0x20, right, two), new Jump(0x24, 0x28)]), (0x28, [new Jump(0x28, 0x30)]),
                (0x30, [new Phi(0x30, picked, [one, two]), new Call(0x34, CallKind.Direct, Expr.C(shared, 64)) { Arguments = [new Use(picked, 64)], Sources = [Storage.Gpr(0)] }, new Jump(0x38, 0x40)]), (0x40, [new Return(0x40)]));
            var pad = new Block(0x80) { IsLandingPad = true, Statements = [new Return(0x80)] };
            function.Blocks.Add(pad);
            foreach (var block in function.Blocks.Where(b => b.Start == 0x30 || guarded.Contains(b.Start))) MachineFunction.AttachHandler(block, pad);
            function.Renumber();
            ExceptionRegionPlan? Region() => ExceptionRegions.Build(function).TryGet(out var plan, out _) ? plan.Regions.Single() : null;
            var entry = Region()?.Try[0].Start;
            var merge = function.Blocks.Single(b => b.Start == 0x30);
            var splits = MergeSplitting.Run(function, () => function.Blocks.Contains(merge) ? [new(merge)] : [], new ConservativeCallModel(facts.Abi.Convention), new SplitLabels());
            ulong[] Targets(IEnumerable<Block> blocks) => [.. blocks.SelectMany(b => b.Statements).OfType<Call>().Select(c => ((Const)c.Target).Value)];
            return (splits, Targets(function.Blocks).Count(t => t == shared), entry, Region()?.Try[0].Start, Targets(Region()?.Try ?? []));
        }
        check.True(Built() is { Before: 0x30, After: 0x30, Guarded: [shared] }, "合流块是 try 的开头：取接收者的两次调用不进 try");
        check.True(Built(4) is { Splits: 1, Copies: 2, Before: 4, After: 4, Guarded: var opened } && !opened.Contains(before), "前驱自己不抛，但都受 try 里的抛出块支配：拆开，try 的入口不变，前面的调用不在里面");
        check.True(Built(0x10, 0x20) is { Splits: 1, Copies: 2, Before: 8, After: 8, Guarded: var both } && !both.Contains(before) && !both.Contains(opening), "两条路径各有自己的抛出块支配：同样拆开，入口不变");
        check.True(Built(0x10) is { Splits: 1, Copies: 2, Guarded: var upper } && upper.Contains(left) && !upper.Contains(right) && Built(0x20) is { Splits: 1, Copies: 2, Guarded: var lower } && lower.Contains(right) && !lower.Contains(left),
            "只有一条路径上另有抛出块：照样拆开，另一条路径上不受保护的调用不进 try");

        // 第一处合流有一条入边来自跳转表，拆不了：不动它，接着拆后面的。
        var (first, second) = (new Variable(Storage.Gpr(5), 3), new Variable(Storage.Gpr(6), 3));
        var tabled = Graph((0, [new Branch(0, new Use(Flag, 1), 0x10, 0x20)]), (0x10, [new Nop(0x10, "nop")]), (0x20, [new Jump(0x20, 0x30)]), (0x30, [new Phi(0x30, first, [Object, Other]), Invoke(0x30, left), Invoke(0x34, right), new Branch(0x38, new Use(Flag, 1), 0x40, 0x50)]),
            (0x40, [new Jump(0x40, 0x60)]), (0x50, [new Jump(0x50, 0x60)]), (0x60, [new Phi(0x60, second, [Object, Other]), new Call(0x60, CallKind.Direct, Expr.C(shared, 64)) { Arguments = [new Use(second, 64)], Sources = [Storage.Gpr(0)] }, new Return(0x64)]));
        var (table, early, late) = (tabled.Blocks.Single(b => b.Start == 0x10), tabled.Blocks.Single(b => b.Start == 0x30), tabled.Blocks.Single(b => b.Start == 0x60));
        table.Statements[^1] = new IndirectJump(0x10, new Use(Flag, 64)) { Targets = [0x30] };
        early.Predecessors.Insert(0, table);
        table.Successors.Add(early);
        var kept = early.Statements.OfType<Call>().First();
        var done = MergeSplitting.Run(tabled, () => new[] { early, late }.Where(tabled.Blocks.Contains).Select(b => new MergeSplitting.Demand(b, null, b == early ? kept : null)), new ConservativeCallModel(facts.Abi.Convention), new SplitLabels());
        var remaining = tabled.Blocks.SelectMany(b => b.Statements).OfType<Call>().Select(c => ((Const)c.Target).Value).ToArray();
        check.True(done == 1 && tabled.Blocks.Contains(early) && early.Statements.OfType<Call>().Count() == 2 && remaining.Count(t => t == left) == 1 && remaining.Count(t => t == shared) == 2, "入边来自跳转表的合流不动，后面能拆的照样拆");
    }

    /// <summary>泛型虚方法的解析：结果从返回值来，或由运行时写进第三个实参所指的缓冲区。</summary>
    private static void ResolvedIntoBuffer(Assertions check, RuleCheckModel.Fixture fixture)
    {
        const ulong resolver = 0x9000;
        var guard = ContractChecks.GuardFacts(fixture);
        var facts = new ProgramFacts(guard.Base with { Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper> { [resolver] = new(resolver, HelperKind.GenericVirtualResolver, null, "test", 1) }) });
        var layout = facts.RuntimeLayout;
        var owner = (DefinitionRef)fixture.HolderClass;
        var generic = new MethodRef(new MethodDef
        {
            Index = 0, Owner = owner.Definition, Name = "Load", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 3, ReturnType = new PrimitiveRef("void"),
            GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }],
        }, [], [fixture.Types.Object]);
        var registers = facts.Abi.Convention.IntegerArguments;
        var buffer = new FrameAddress(-0x20);
        (Store[] Written, Call Resolver) Resolved(Expr third, bool returned = false, bool read = true)
        {
            var (result, target) = (new Variable(Storage.Gpr(0), 5), new Variable(Storage.Gpr(0), 6));
            var function = Graph((0,
            [
                new Call(0, CallKind.Direct, Expr.C(resolver, 64))
                {
                    Arguments = [Word(Add(Word(new Use(Object, 64)), layout.VtableMethodInfo(3))), new Symbol(SymbolKind.Method, generic), third], Sources = [.. registers.Take(3)], Results = [result.Storage], Defines = [result],
                },
                .. read ? new Stmt[] { new Define(4, target, Word(buffer)), new Call(8, CallKind.Indirect, new Use(target, 64)) { Arguments = [new Use(Object, 64)], Sources = [registers[0]] } } : [],
                new Return(12) { Value = returned ? new Use(result, 64) : null },
            ]));
            new IdiomState(new IdiomRewriter(facts), function).Calls();
            return ([.. function.Blocks[0].Statements.OfType<Store>()], function.Blocks[0].Statements.OfType<Call>().First());
        }
        var found = Resolved(buffer);
        check.True(found.Resolver is { Op.Kind: OpKind.ResolveGenericVirtual, Defines: [{ } method] } && found.Written is [{ Target: FrameAddress { Offset: -0x20 }, Value: Load { Address: Binary { Left: Use pointer, Right: Const at } } }, { Target: FrameAddress second, Value: Use held }]
            && pointer.Variable == method && at.Value == (ulong)layout.MethodVirtualPointer && second.Offset == -0x20 + layout.VirtualInvokeDataMethod && held.Variable == method, "解析结果写进缓冲区：补上方法指针与 MethodInfo 的写入");
        check.True(Resolved(buffer, returned: true) is { Written: [], Resolver.Op.Kind: OpKind.ResolveGenericVirtual }, "反例：用的是返回值，第三个寄存器里的帧地址只是残值");
        check.True(Resolved(buffer, read: false).Written is [], "反例：没有人从那里读，不补写入");
        check.True(Resolved(new Use(Other, 64)).Written is [], "反例：第三个实参不是帧上的缓冲区");
    }

    /// <summary>拆箱之前的类型检查各在自己的入边上。</summary>
    private static void UnboxChecks(Assertions check, ProgramFacts facts)
    {
        var (point, other) = (Value("Point"), Value("Other"));
        var element = facts.RuntimeLayout.ClassElementClass;
        Stmt Checked(ulong at, DefinitionRef type, Variable obj) => new Call(at, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
            Arguments = [new Compare(Cond.Ne, Word(Add(Word(new Use(obj, 64)), element)), Word(Add(new Symbol(SymbolKind.Class, type), element)))],
        };
        (bool Changed, Call Unbox, MachineFunction Function) Merged(Stmt[] left, Stmt[] right)
        {
            var function = Graph((0, [new Branch(0, new Use(Flag, 1), 0x10, 0x20)]), (0x10, [.. left, new Jump(0x18, 0x30)]), (0x20, [.. right, new Jump(0x28, 0x30)]),
                (0x30, [new Call(0x30, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Unbox, null), Arguments = [new Use(Object, 64), Expr.C(0, 64)], Results = [Storage.Gpr(0)], Defines = [new(Storage.Gpr(0), 1)] }, new Return(0x34)]));
            var state = new IdiomState(new IdiomRewriter(facts), function);
            return (state.UnboxGuards(), function.Blocks[^1].Statements.OfType<Call>().Single(), function);
        }
        bool Gone(MachineFunction function) => !function.Blocks.SelectMany(b => b.Statements).Any(s => s is Call { Op.Kind: OpKind.ThrowIf });

        var same = Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Object)]);
        check.True(same.Changed && Equals(same.Unbox.Op!.Operand, point) && Gone(same.Function), "两条路径各自检查同一个类型，尾部合用一次拆箱：类型由检查给出");
        var different = Merged([Checked(0x10, point, Object)], [Checked(0x20, other, Object)]);
        check.True(different.Changed && different.Unbox is { Op.Operand: null, Arguments: [_, Use { Variable: var joined }] } && different.Function.Blocks[^1].Statements[0] is Phi phi && phi.Target == joined && Gone(different.Function),
            "两条路径检查的类型不同：类型是合流值，留给路径拆分");
        check.True(!Merged([Checked(0x10, point, Object)], []).Changed, "反例：有一条路径没有检查过");
        check.True(!Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Other)]).Changed, "反例：有一条路径检查的是别的对象");
        check.True(!Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Object), new Call(0x24, CallKind.Direct, Expr.C(0x4000, 64))]).Changed, "反例：检查之后还有调用，检查不能移过它");

        // m_value == (int)obj：检查、读自己的字段、拆箱。检查不能移过读取，拆箱提到检查处。
        MachineFunction Straight(Stmt[] between, DefinitionRef? bound = null, Variable? unboxed = null) => Graph((0, [Checked(4, point, Object), new Jump(8, 0x10)]),
            (0x10, [.. between, new Call(0x18, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Unbox, null), Arguments = [new Use(unboxed ?? Object, 64), bound is null ? Expr.C(0, 64) : new Symbol(SymbolKind.Class, bound)], Results = [Storage.Gpr(0)], Defines = [new(Storage.Gpr(0), 1)] }, new Return(0x1c)]));
        bool Raised(MachineFunction function) => new IdiomState(new IdiomRewriter(facts), function).UnboxGuards() && Gone(function)
            && function.Blocks[0].Statements is [Call { Address: 4, Op: { Kind: OpKind.Unbox, Operand: var type }, Defines: [{ Version: 1 }] }, Jump] && Equals(type, point)
            && !function.Blocks[1].Statements.Any(s => s is Call);
        var read = new Define(0x10, new(Storage.Temp(40), 1), Word(new Use(Other, 64)));
        var guarded = Straight([read]);
        check.True(Raised(guarded) && guarded.Blocks[1].Statements[0] == read, "检查与拆箱之间隔着读取：拆箱提到检查处，读取照旧在检查之后");
        check.True(!Raised(Straight([read, new Call(0x14, CallKind.Direct, Expr.C(0x4000, 64))])), "反例：检查与拆箱之间还有调用");
        check.True(!Raised(Straight([read, new Store(0x14, new Use(Other, 64), Expr.C(0, 64))])), "反例：检查与拆箱之间写过内存");
        check.True(!Raised(Straight([read], other)), "反例：拆箱的类型与检查的不同");
        check.True(!Raised(Straight([read], unboxed: Other)), "反例：拆的是别的对象");
        var copied = new Variable(Storage.Temp(41), 1);
        check.True(!Raised(Straight([read, new Define(0x14, copied, new Use(Object, 64))], unboxed: copied)), "反例：对象放进了途中才定义的变量，检查处还没有它");
    }

    /// <summary>接口查找的槽号起初是合流值，拆开之后补到查找与调用上。</summary>
    private static void ChosenSlots(Assertions check, ProgramFacts facts)
    {
        var iface = new DefinitionRef(new TypeDef
        {
            Index = 911, Assembly = "Tests.dll", Namespace = "Tests", Name = "IWanted", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, IsValueType = false, IsEnum = false,
        }, []);
        (bool Changed, Call[] Calls) Refreshed(Expr number, int known = InterfaceLookups.ChosenSlot)
        {
            var data = new Variable(Storage.Gpr(0), 5);
            var function = Graph((0,
            [
                new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.InterfaceInvokeData, ((object?)iface, known)), Arguments = [new Use(Object, 64), new Symbol(SymbolKind.Class, iface), number], Results = [Storage.Gpr(0)], Defines = [data] },
                new Call(4, CallKind.Indirect, Word(new Use(data, 64))) { Op = new(OpKind.CallInterface, ((object?)iface, known)), Arguments = [new Use(Object, 64)], Sources = [Storage.Gpr(0)] },
                new Return(8),
            ]));
            var changed = new IdiomState(new IdiomRewriter(facts), function).RefreshInterfaceOperands();
            return (changed, [.. function.Blocks[0].Statements.OfType<Call>()]);
        }
        check.True(Refreshed(Expr.C(3, 32)) is { Changed: true, Calls: var settled } && settled.All(c => c.Op!.Operand is ValueTuple<object?, int> { Item2: 3 }), "槽号定下来之后，查找与用它结果的调用都补上");
        check.True(Refreshed(new Use(Other, 32)) is { Changed: false, Calls: var open } && open.All(c => c.Op!.Operand is ValueTuple<object?, int> { Item2: InterfaceLookups.ChosenSlot }), "反例：槽号还是变量，不猜");
        check.True(!Refreshed(Expr.C(3, 32), 0).Changed, "反例：已经定下的槽号不改");

        // 槽号由合流块的 φ 带来的查找，合流块按路径分开。
        int Separated(int known)
        {
            var (first, second, picked, data) = (new Variable(Storage.Temp(1), 1), new Variable(Storage.Temp(2), 1), new Variable(Storage.Temp(3), 1), new Variable(Storage.Gpr(0), 5));
            var function = Graph((0, [new Branch(0, new Compare(Cond.Eq, new Use(Flag, 64), Expr.C(0, 64)), 0x10, 0x20)]), (0x10, [new Define(0x10, first, Expr.C(0, 64)), new Jump(0x18, 0x30)]), (0x20, [new Define(0x20, second, Expr.C(5, 64)), new Jump(0x28, 0x30)]),
                (0x30, [new Phi(0x30, picked, [first, second]), new Call(0x34, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.InterfaceInvokeData, ((object?)iface, known)), Arguments = [new Use(Object, 64), new Symbol(SymbolKind.Class, iface), new Use(picked, 64)], Results = [Storage.Gpr(0)], Defines = [data] },
                    new Return(0x38) { Value = new Use(data, 64) }]));
            var fixture = RuleCheckModel.Build(false);
            return PathSplitting.Run(function, f => ValueModel.Build(f, new Arguments()), values => new TypeOracle(fixture.Types, facts, new(fixture.Callers["Store"], [], []), c => new(c, [], null), values),
                new ConservativeCallModel(facts.Abi.Convention), new SplitLabels());
        }
        check.True(Separated(InterfaceLookups.ChosenSlot) == 1, "槽号待定的查找所在的合流块按路径分开");
        check.True(Separated(0) == 0, "反例：槽号已定的不为它拆分");
    }

    /// <summary>实参槽用完之后存别的局部：写入之前读到的仍是入口时的内容。</summary>
    private static void ReusedArguments(Assertions check)
    {
        var fixture = new FoldedCallChecks.Fixture();
        var large = fixture.AddType("Tests.dll", "Large", TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
        large.Size = 24;
        large.Fields = [.. Enumerable.Range(0, 3).Select(i => new FieldDef { Index = i, Owner = large, Name = $"F{i}", Type = fixture.Int64, Attributes = FieldAttributes.Public, Offset = i * 8 })];
        var abi = new Win64ManagedAbi(new FoldedCallChecks.TestLayouts());
        var method = fixture.AddMethod(fixture.AddType("Tests.dll", "Host", TypeAttributes.Public), "Many", MethodAttributes.Public | MethodAttributes.Static, fixture.Void, 0x06000901,
            [.. Enumerable.Range(0, 5).Select(i => fixture.Param($"p{i}", fixture.Int64)), fixture.Param("large", new DefinitionRef(large, []))]);
        var reference = new MethodRef(method, [], []);
        var signature = abi.Classify(reference, out _)!;
        var machine = abi.Machine(reference, out _)!;
        var (fifth, sixth) = (machine.Arguments[4].Pieces[0].Register, machine.Arguments[5].Pieces[0].Register);
        var incoming = abi.Convention.IncomingStackArgumentOffset(abi.DataLayout);
        var (first, second, address) = (new Variable(Storage.Gpr(8), 1), new Variable(Storage.Gpr(8), 2), new Variable(Storage.Gpr(9), 1));
        var slot = new FrameAddress(incoming + fifth.Index);
        Define[] Read(params Stmt[] between)
        {
            var function = Graph((0, [new Define(0, first, new Load(slot, 64)), .. between, new Define(8, second, new Load(slot, 64)), new Define(9, address, new Load(new FrameAddress(incoming + sixth.Index), 64)), new Return(12)]));
            StackInputNormalizer.Run(function, abi, [signature], out _);
            return [.. function.Blocks[0].Statements.OfType<Define>()];
        }
        bool Incoming(Define define, Storage storage) => define.Value is Use { Variable: { Version: 0, Storage: var s } } && s == storage;

        check.Equal(Bank.Stack, sixth.Bank, "副本的地址在栈上传入");
        check.True(Read() is [var a, var b, var c] && Incoming(a, fifth) && Incoming(b, fifth) && Incoming(c, sixth), "没有写过的实参槽读到的都是入口值，按引用传入的副本读到的是它的地址");
        check.True(Read(new Store(4, slot, Expr.C(7, 64))) is [var before, { Value: Load }, _] && Incoming(before, fifth), "写入之前的读取仍是入口值，之后的读到的是新值");
        check.True(Read(new Call(4, CallKind.Direct, Expr.C(0x4000, 64)) { Arguments = [slot], Sources = [Storage.Gpr(1)] }) is [var early, { Value: Load }, _] && Incoming(early, fifth), "地址交出去之前的读取仍是入口值，之后可能已被改写");

        // 栈上传入的副本地址指着那份副本：经它的读取落在副本里。
        var copied = Graph((0, [new Define(0, address, new Load(new Use(new Variable(sixth, 0), 64), 64)), new Return(4) { Value = new Use(address, 64) }]));
        var facts = fixture.BuildFacts([], abi);
        var layout = MemoryPromotion.Run(copied, machine, new CallShapes(facts, abi, (_, _) => false).Of, abi, new ConservativeCallModel(abi.Convention), abi.Convention.StackPointer);
        check.True(layout.TryGet(out var cells, out _) && cells.Find(LocalSpace.Copy(5), 0, 8) is { Promoted: true }, "经栈上传入的地址读副本，副本的那一段是可提升的单元");
    }

    /// <summary>动态分配之后，局部的地址经写在新分到那一段里的槽交给调用。</summary>
    private static void PassedThroughAllocation(Assertions check, RuleCheckModel.Fixture fixture)
    {
        var abi = new Win64ManagedAbi(fixture.Types.Layouts);
        var method = new MethodRef(fixture.Callers["Convert"], [], []);
        var signature = abi.Machine(method, out _)!;
        var allocated = new Variable(Storage.Gpr(12), 1);
        var passed = new Variable(Storage.Gpr(1), 1);
        bool Promoted(bool leaked)
        {
            var slot = Add(new Use(allocated, 64), 0x20);
            var function = Graph((0,
            [
                new Store(0, new FrameAddress(-0x20), Expr.C(5, 64)),
                new Define(2, allocated, new StackAllocation(2, fixture.Target)),
                new Store(4, slot, new FrameAddress(-0x20)),
                .. leaked ? new Stmt[] { new Call(5, CallKind.Direct, Expr.C(0x4000, 64)) { Arguments = [slot], Sources = [abi.Convention.IntegerArguments[0]] } } : [],
                new Define(6, passed, new Load(slot, 64)),
                new Define(8, new Variable(Storage.Gpr(3), 1), new Load(new Use(passed, 64), 64)),
                new Return(10) { Value = new Use(new Variable(Storage.Gpr(3), 1), 64) },
            ]));
            var layout = MemoryPromotion.Run(function, signature, c => new(c, [], null), abi, new ConservativeCallModel(abi.Convention), abi.Convention.StackPointer);
            return layout.TryGet(out _, out _) && !function.Blocks[0].Statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).Any(e => e is Load);
        }
        check.True(Promoted(false), "局部的地址只经分配出来的私有槽转手，局部照旧提升");
        check.True(!Promoted(true), "反例：那个槽的地址也交了出去，别人拿得到局部的地址");
    }

    internal sealed class Arguments : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => syms.Arg((int)storage.Index, 64);
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    /// <summary>经虚表槽的调用：接收者在哪个位置由方法的签名定，而且一定是对象。</summary>
    private static void Receivers(Assertions check, RuleCheckModel.Fixture fixture)
    {
        MethodRef? Resolved(IManagedAbi abi, int position, TypeRef type)
        {
            var register = abi.Convention.IntegerArguments[position];
            var facts = new ProgramFacts(new BaseFacts { Model = fixture.Model, Abi = abi, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Msvc) });
            var call = new Call(0, CallKind.Indirect, Expr.C(0x4000, 64)) { Op = new(OpKind.CallVirtual, 0), Arguments = [new Use(new Variable(register, 0), 64)], Sources = [register] };
            var function = Graph((0, [call, new Return(4)]));
            var values = ValueModel.Build(function, new Arguments());
            var host = new TypeDef { Index = 912, Assembly = "Tests.dll", Namespace = "Tests", Name = "Host", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
            var caller = new MethodDef
            {
                Index = 0, Owner = host, Name = "Call", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1, ReturnType = new PrimitiveRef("void"),
                Parameters = [.. Enumerable.Range(0, 8).Select(i => new ParameterDef($"p{i}", type, 0, null, false))],
            };
            var oracle = new TypeOracle(fixture.Types, facts, new(caller, [], []), c => new(c, [], null), values);
            return DispatchResolution.Find(function, values, oracle).TryGetValue(call.Site, out var found) ? found.Method : null;
        }
        // 经缓冲区返回大结构体的方法：缓冲区占去第一个整数实参，接收者在第二个。
        MethodRef? Buffered(int position)
        {
            var f = new FoldedCallChecks.Fixture();
            var large = f.AddType("Tests.dll", "Large", TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
            large.Size = 24;
            large.Fields = [.. Enumerable.Range(0, 3).Select(i => new FieldDef { Index = i, Owner = large, Name = $"F{i}", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = i * 8 })];
            var owner = f.AddType("Tests.dll", "Producer", TypeAttributes.Public);
            owner.Methods = [new() { Index = 0, Owner = owner, Name = "Produce", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 4, ReturnType = new DefinitionRef(large, []), Parameters = [] }];
            var abi = new Win64ManagedAbi(new FoldedCallChecks.TestLayouts());
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Call", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000950, [.. Enumerable.Range(0, 8).Select(i => f.Param($"p{i}", new DefinitionRef(owner, [])))]);
            var register = abi.Convention.IntegerArguments[position];
            var call = new Call(0, CallKind.Indirect, Expr.C(0x4000, 64)) { Op = new(OpKind.CallVirtual, 4), Arguments = [new Use(new Variable(register, 0), 64)], Sources = [register] };
            var function = Graph((0, [call, new Return(4)]));
            var values = ValueModel.Build(function, new Arguments());
            var oracle = new TypeOracle(f.Types, f.BuildFacts([], abi), new(caller, [], []), c => new(c, [], null), values);
            return DispatchResolution.Find(function, values, oracle).TryGetValue(call.Site, out var found) ? found.Method : null;
        }
        check.True(Buffered(1)?.Method.Name == "Produce", "结果缓冲区占去第一个整数实参时，接收者在第二个");
        check.True(Buffered(0) is null, "反例：结果缓冲区的位置上不是接收者");

        // 基类里对派生类的对象分派一个受保护的虚方法：写基类自己的声明。
        var family = new FoldedCallChecks.Fixture();
        TypeDef Layer(string name, TypeDef? parent, MethodAttributes access)
        {
            var layer = family.AddType("Tests.dll", name, TypeAttributes.Public);
            layer.BaseType = parent is null ? family.Object : new DefinitionRef(parent, []);
            layer.Methods = [new() { Index = 0, Owner = layer, Name = "React", Token = 0, Attributes = access | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 7, ReturnType = family.Void, Parameters = [] }];
            return layer;
        }
        var declared = Layer("Reactor", null, MethodAttributes.Family);
        var (overriding, open, stranger) = (Layer("Panel", declared, MethodAttributes.Family), Layer("Button", declared, MethodAttributes.Public), family.AddType("Tests.dll", "Stranger", TypeAttributes.Public));
        TypeDef Written(TypeDef caller, TypeDef receiver) => DispatchResolution.Reachable(family.Types, caller, new(receiver.Methods[0], [], []), new DefinitionRef(receiver, [])).Method.Owner;
        check.True(Written(declared, overriding) == declared, "派生类的受保护重写在基类里不能指名，写同一个槽上能访问的声明");
        check.True(Written(overriding, overriding) == overriding && Written(declared, open) == open, "反例：重写本来就能访问时不变");
        check.True(Written(stranger, overriding) == overriding, "反例：哪一层都不能访问时不变");
        var win64 = new Win64ManagedAbi(fixture.Types.Layouts);
        var holder = (DefinitionRef)fixture.HolderClass;
        check.True(Resolved(win64, 0, holder)?.Method == holder.Definition.Methods.Single(m => m.Name == "Virtual"), "接收者在第一个整数实参");
        check.True(Resolved(win64, 1, holder) is null, "反例：方法不经缓冲区返回，第二个整数实参不是它的接收者");
        check.True(Resolved(win64, 0, fixture.Types.Int32) is null, "反例：还没有定下类型的字先被当成整数，不按整数的虚表分派");
    }

    /// <summary>经确定的 MethodInfo 取指针调用，返回寄存器里就是它声明的返回类型。</summary>
    private static void PointerResults(Assertions check, ProgramFacts facts, RuleCheckModel.Fixture fixture)
    {
        var convert = new MethodRef(fixture.Callers["Convert"], [], []);
        var (own, foreign) = (new Variable(facts.Abi.Convention.IntegerResults[0], 1), new Variable(facts.Abi.Convention.FloatResults[0], 1));
        var function = Graph((0,
        [
            new Call(0, CallKind.Indirect, Word(new Symbol(SymbolKind.Method, convert))) { Op = new(OpKind.CallMethodPointer, convert), Results = [own.Storage, foreign.Storage], Defines = [own, foreign] },
            new Return(4),
        ]));
        var query = DelegateCallNormalizer.TypeQuery(facts, function);
        check.True(Equals(query(new Use(own, 64)), convert.Method.ReturnType), "经方法指针调用的结果取方法声明的返回类型");
        check.True(query(new Use(foreign, 64)) is null, "反例：不放返回值的寄存器没有类型");
    }
}

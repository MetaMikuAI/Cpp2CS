using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>代码折叠逐候选筛选、保守读宽与 Win64 栈金丝雀契约单测。</summary>
internal static class FoldedCallChecks
{
    public static void Run(Assertions check)
    {
        Win64SecurityCookie(check);
        SharedIndirectInput(check);
        MixedAbiFiltering(check);
        NarrowArgumentIdentity(check);
        ConstructedCopy(check);
        ClassInitStrictDominance(check);
        NarrowReturnAndPointerDereference(check);
        MultiPendingChainAndTieBreak(check);
        AccessAndFallback(check);
        DispatchAndFallback(check);
        ReturnFlowThroughPhi(check);
        ConstructedCopyReferenceAndUnpromoted(check);
        ParameterTightnessAndTiers(check);
        SharedConstructorInitializes(check);
        ReturnedPieces(check);
    }

    private static void Win64SecurityCookie(Assertions check)
    {
        var image = RuleCheckModel.Build(false).Model.Image;
        const ulong cookieSlot = 0x180012340;
        var guard = new Win64StackGuard(image, cookieSlot);
        var noSlot = new Win64StackGuard(image, null);

        check.True(guard.IsThreadPointer(new Intrinsic("gs_base", [], 64)),
            "Win64 栈保护识别 gs_base 为线程指针");
        check.True(!guard.IsThreadPointer(new Intrinsic("fs_base", [], 64)),
            "Win64 栈保护拒绝 fs_base");
        check.True(guard.IsGuardLoad(new Load(Expr.C(cookieSlot, 64), 64)),
            "Win64 栈保护匹配 SecurityCookieSlot 64 位读取");
        check.True(!guard.IsGuardLoad(new Load(Expr.C(cookieSlot + 8, 64), 64)),
            "Win64 栈保护拒绝非 SecurityCookieSlot 读取");
        check.True(!guard.IsGuardLoad(new Load(Expr.C(cookieSlot, 64), 32)),
            "Win64 栈保护拒绝非 64 位金丝雀读取");
        check.True(!noSlot.IsGuardLoad(new Load(Expr.C(cookieSlot, 64), 64)),
            "无 SecurityCookieSlot 时 Win64 栈保护不匹配任意常量地址读取");
        check.True(guard.IsFailureImport("__security_check_cookie") && guard.IsFailureImport("__report_gsfailure")
            && !guard.IsFailureImport("__stack_chk_fail"),
            "Win64 栈保护只识别 MSVC 金丝雀失败导入");
    }

    private static void SharedIndirectInput(Assertions check)
    {
        var f = BuildFixture();
        var owner = f.AddType("Tests.dll", "Shared", TypeAttributes.Public);
        var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 };
        var type = new GenericParameterRef("T", true, 0) { Parameter = parameter };
        var method = f.AddMethod(owner, "Read", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000001,
            f.Param("value", type), f.Param("output", new ByRefRef(type)));
        method.GenericParameters = [parameter];
        var small = new MethodRef(method, [], [f.Int32]);
        var large = new MethodRef(method, [], [f.Int64]);
        var facts = f.BuildFacts(new() { [0x4000] = [small, large] });
        var abi = new Win64ManagedAbi(new TestLayouts(), TargetDataLayout.PeX64, X64Machine.CreateWin64Convention());
        var shapes = new CallShapes(facts, abi, (_, _) => false, _ => 0);
        CallShape Shape(MethodRef witness, int slot)
        {
            var home = abi.Convention.PrivateHomeRange(abi.DataLayout)!.Value;
            return shapes.Of(new Call(0, CallKind.Direct, Expr.C(0x4000, 64))
            {
                Sources = [abi.Convention.IntegerArguments[0], abi.Convention.IntegerArguments[1], abi.Convention.IntegerArguments[slot]],
                Arguments = [Expr.C(1, 64), new FrameAddress(home.Start), new Symbol(SymbolKind.Method, witness)],
            });
        }
        check.True(Shape(small, 2).Signature?.Indirections.Single().Size == 4
            && Shape(large, 2).Signature?.Indirections.Single().Size == 8, "共享入口由隐藏实参确定私有槽的访问宽度");
        check.True(Shape(small, 3).Signature is null && Shape(new MethodRef(method, [], [f.Object]), 2).Signature is null,
            "反例：隐藏实参位置不符或实例无入口证据时保留未知访问");
    }

    private static void MixedAbiFiltering(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4000;
        var t = f.AddType("Tests.dll", "Mixed", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var single = f.AddMethod(t, "One", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000001,
            f.Param("a", f.Int32));
        var three = f.AddMethod(t, "Three", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000002,
            f.Param("a", f.Int32), f.Param("b", f.Int32), f.Param("c", f.Int32));
        var caller = f.AddMethod(t, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000003);

        // 传入 2 个槽位（arg0 与 single 的 MethodInfo 槽）：three 缺少第 3 个实参被淘汰，single 唯一存活。
        var callWithTwoSlots = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Arguments = [Expr.C(7, 64), Expr.C(0, 64)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        };
        var ok = AnalyzeFolded(f, entry, [single, three], caller, [callWithTwoSlots, new Return(0x14)], out var bindingOk, out var shapeOk);
        check.True(shapeOk.HasMixedAbi && shapeOk.Signature is null && shapeOk.CandidateForms.Count == 2,
            "不同 ABI 折叠候选保留 CandidateForms 且公共签名为空");
        check.True(ok && bindingOk.Method?.Method == single && !bindingOk.FoldedAmbiguous && bindingOk.SurvivingCandidates?.Count == 1,
            "混合 ABI 折叠调用逐候选检查实参定义，淘汰缺参候选后保留唯一合法目标");

        var site = bindingOk.At(callWithTwoSlots.Address, entry, shapeOk.EntryCandidates);
        check.True(site.EntryCandidates.Count == 2 && site.Remaining == 1 && site.SurvivingIndices is null
            && site.Rejections.GetValueOrDefault("缺少输入寄存器") == 1,
            "入口保留所有候选，调用点统计缺失输入");

        // 只传入 0 个实参：两个候选都因缺少必需实参而被淘汰。
        var callNoArgs = new Call(0x10, CallKind.Direct, Expr.C(entry, 64));
        AnalyzeFolded(f, entry, [single, three], caller, [callNoArgs, new Return(0x14)], out var bindingFail, out _);
        check.True(bindingFail.Method is null && bindingFail.SurvivingCandidates is null && !bindingFail.FoldedAmbiguous,
            "全部混合 ABI 候选实参均未定义时不选出目标");

        // 共用地址的调用按各候选签名的并集记录寄存器，其中有的只是入口残值：不属于调用方形参的入口寄存器不能当作实参。
        var two = f.AddMethod(t, "Two", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000004, f.Param("a", f.Int32), f.Param("b", f.Int32));
        MethodDef? Chosen(Expr second, params Storage[] residual)
        {
            var call = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
            {
                Arguments = [Expr.C(7, 64), second, Expr.C(0, 64)], Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)], Residual = residual,
            };
            AnalyzeFolded(f, entry, [single, two], caller, [call, new Return(0x14)], out var binding, out _);
            return binding.Method?.Method;
        }
        check.True(Chosen(new Use(new Variable(Storage.Gpr(1), 0), 64)) == single, "第二个实参的寄存器里是入口残值：需要它的候选被淘汰");
        check.True(Chosen(Expr.C(5, 64)) == two, "第二个实参由调用方给出时选中需要它的候选");
        check.True(Chosen(Expr.C(0, 64)) is null && Chosen(Expr.C(0, 64), Storage.Gpr(1)) == single, "某条路径上刚被别的调用破坏的寄存器不是实参，即使传播后只剩一个常量");
        ResidualRegisters(check);

        // 前一次调用也是未决的共用地址：结果寄存器按并集登记，只有它的每个候选都写出时才能当作后一次调用的实参。
        const ulong previous = 0x4b00;
        var first = f.AddMethod(t, "First", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000005);
        var second = f.AddMethod(t, "Second", MethodAttributes.Public | MethodAttributes.Static, f.Int64, 0x06000006);
        var nothing = f.AddMethod(t, "Nothing", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000007);
        CallBinding After(params MethodDef[] producers)
        {
            var produced = new Variable(Storage.Gpr(0), 1);
            var moved = new Variable(Storage.Gpr(1), 1);
            var before = new Call(0x8, CallKind.Direct, Expr.C(previous, 64)) { Arguments = [Expr.C(0, 64)], Sources = [Storage.Gpr(0)], Results = [Storage.Gpr(0)], Defines = [produced] };
            var call = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
            {
                Arguments = [Expr.C(7, 64), new Use(moved, 64), Expr.C(0, 64)], Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)],
            };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x20, CodeRegion.Managed, default),
                Blocks = [new(0) { End = 0x18, Statements = [before, new Define(0xc, moved, new Use(produced, 64)), call, new Return(0x14)] }] };
            var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]>
            {
                [previous] = [.. producers.Select(m => new MethodRef(m, [], []))], [entry] = [new(single, [], []), new(two, [], [])],
            });
            var shapes = new CallShapes(facts, facts.Abi, (_, _) => false);
            return new TypeOracle(f.Types, facts, new MethodRef(caller, [], []), shapes.Of, ValueModel.Build(function, new TestValueEnv())).Binding(call);
        }
        check.True(After(first, second) is { Method: null, SurvivingCandidates.Count: 2 }, "前一次调用的全部候选都写出结果寄存器：可以作为后一次的实参");
        check.True(After(first, nothing).Rejections.GetValueOrDefault("寄存器实参无定义") == 1 && !After(first, second).Rejections.ContainsKey("寄存器实参无定义"),
            "反例：只有个别候选写出的结果寄存器不能当作后一次的实参");
    }

    /// <summary>残值在传播之前标记：φ 的一条入边上寄存器被调用破坏。传播把它并成另一条入边的常量之后，标记仍在。</summary>
    private static void ResidualRegisters(Assertions check)
    {
        (Storage[] Residual, Expr Argument) Merge(bool destroyed)
        {
            var register = Storage.Gpr(1);
            var (kept, other, merged) = (new Variable(register, 1), new Variable(register, destroyed ? -1 : 2), new Variable(register, 3));
            var entry = new Block(0) { Statements = [new Define(0, kept, Expr.C(0, 64)), new Branch(0, new Use(new Variable(Storage.Gpr(0), 0), 1), 4, 8)] };
            var left = new Block(4) { Statements = destroyed ? [new Jump(4, 8)] : [new Define(4, other, Expr.C(5, 64)), new Jump(4, 8)] };
            var call = new Call(8, CallKind.Direct, Expr.C(0x40, 64)) { Arguments = [new Use(merged, 64)], Sources = [register] };
            var end = new Block(8) { Statements = [new Phi(8, merged, [kept, other]), call, new Return(12)] };
            MachineFunction.AddEdge(entry, end);
            MachineFunction.AddEdge(entry, left);
            MachineFunction.AddEdge(left, end);
            var function = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [entry, left, end] };
            function.Renumber();
            Cpp2CS.Machine.Ssa.ResidualInputs.Mark(function);
            Cpp2CS.Machine.Ssa.Propagate.Run(function, Cpp2CS.Machine.Ssa.Dominators.Compute(function));
            var after = end.Statements.OfType<Call>().Single();
            return (after.Residual, after.Arguments[0]);
        }
        var destroyed = Merge(destroyed: true);
        check.True(destroyed.Argument is Const { Value: 0 } && destroyed.Residual is [{ Bank: Bank.Gpr, Index: 1 }], "一条路径上被破坏的寄存器：传播后是常量，残值标记保留");
        check.True(Merge(destroyed: false).Residual.Length == 0, "反例：每条路径都写过的寄存器不是残值");
    }

    private static void ConstructedCopy(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4900;
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const MethodAttributes ctor = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        MethodDef Constructor(string name, uint token, bool overlap = false)
        {
            var owner = f.AddType("Types.dll", name, TypeAttributes.Public
                | (overlap ? TypeAttributes.ExplicitLayout : TypeAttributes.SequentialLayout), valueType: true);
            owner.Size = 24;
            owner.Fields = Enumerable.Range(0, 3).Select(i => new FieldDef
            {
                Index = i, Owner = owner, Name = $"Field{i}", Type = f.Int64, Attributes = FieldAttributes.Public,
                Offset = overlap && i == 1 ? 0 : i * 8,
            }).ToArray();
            return f.AddMethod(owner, ".ctor", ctor, f.Void, token, f.Param("n", f.Int32));
        }
        var first = Constructor("First", 0x06000001);
        var second = Constructor("Second", 0x06000002);
        var host = f.AddType("Types.dll", "Host", TypeAttributes.Public);
        var caller = f.AddMethod(host, "Build", shared, f.Void, 0x06000003);
        var takeFirst = f.AddMethod(host, "TakeFirst", shared, f.Void, 0x06000004, f.Param("item", new DefinitionRef(first.Owner, [])));
        var takeSecond = f.AddMethod(host, "TakeSecond", shared, f.Void, 0x06000005, f.Param("item", new DefinitionRef(second.Owner, [])));
        var cell = new Cell(0, LocalSpace.Frame, -24, 24, null);
        var output = new Variable(cell.Storage, 1);
        Call Consume(MethodDef method, int bits = 192) => new((ulong)method.Index + 0x20, CallKind.Direct, Expr.C(0x5000, 64))
        {
            Resolved = new(method, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1), cell.Storage],
            Arguments = [new FrameAddress(-24), Expr.C(0, 64), new Use(output, 192)],
            Memory = [new(cell.Storage, 0, 192, 0, 0, bits, false)],
        };
        MethodDef[] candidates = [first, second];
        Call Create() => new(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)],
            Arguments = [new FrameAddress(-24), Expr.C(1, 64), Expr.C(0, 64)],
            Results = [cell.Storage], Defines = [output], Memory = [new(cell.Storage, -1, 192, 0, 0, 192, true)],
        };
        CallBinding Resolve(params Stmt[] users)
        {
            var create = Create();
            var block = new Block(0) { End = 0x80, Statements = [create, .. users] };
            if (block.Statements[^1] is not Return) block.Statements.Add(new Return(0x78));
            AnalyzeFoldedBlocks(f, entry, candidates, caller, [block], create, out _, out var oracle, out _, new([cell]));
            return oracle.ResolveWithFoldedTieBreak(create);
        }
        bool Ambiguous(params Stmt[] users) => Resolve(users) is { FoldedAmbiguous: true, SurvivingCandidates.Count: 2 };
        check.True(Resolve(Consume(takeSecond)) is { FoldedAmbiguous: false, Method.Method: var match } && match == second,
            "整值复制的形参类型排除不相容的值类型构造");
        check.True(Resolve(Consume(takeSecond), Consume(takeSecond)).Method?.Method == second,
            "多次整值复制的形参类型一致时仍可排除不相容候选");
        check.True(Ambiguous(Consume(takeSecond, 128)), "部分复制不能确定构造类型");
        check.True(Resolve(Consume(takeSecond), Consume(takeFirst)) is { Method: null, SurvivingCandidates: null, FoldedAmbiguous: false },
            "同一整值流向相互矛盾的形参时没有可绑定的候选");
        bool Second(params Stmt[] users) => Resolve(users) is { FoldedAmbiguous: false, Method.Method: var m } && m == second;
        check.True(Second(Consume(takeSecond), Consume(takeFirst, 128)), "部分读不影响已确认的整值复制");
        var unknown = new Store(0x40, Expr.C(256, 64), new Use(output, 192));
        check.True(Second(unknown, Consume(takeSecond)), "未知存储不影响整值形参的排除证据");
        var copy = Consume(takeSecond);
        check.True(Second(copy, Consume(takeFirst) with { Resolved = null }), "未知签名不影响已知形参的排除证据");
        check.True(Second(copy with { Memory = [.. copy.Memory, new(cell.Storage, 1, 64, 0, 0, 64, false)] }),
            "同一调用的额外读取不影响整值形参");
        var otherCell = Storage.Local(1, 192);
        var boxedType = new DefinitionRef(second.Owner, []);
        var box = new Call(0x28, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new RuntimeOp(OpKind.Box, boxedType),
            Sources = [Storage.Gpr(0), Storage.Gpr(1), otherCell],
            Arguments = [new Symbol(SymbolKind.Class, boxedType), new FrameAddress(-48), new Use(output, 192)],
            Memory = [new(otherCell, 1, 192, 0, 0, 192, false)],
        };
        check.True(Second(box, unknown), "跨槽整值装箱按运行时指针输入的类型排除其他候选");
        check.True(Ambiguous(box with { Memory = [new(otherCell, 1, 192, 0, 0, 128, false)] }),
            "装箱只读到值的一部分时不提供类型证据");
        check.True(Resolve(box, Consume(takeFirst)) is { Method: null, SurvivingCandidates: null },
            "整值装箱和已知形参冲突时留洞");
        check.True(Second(copy with
        {
            Sources = [Storage.Gpr(0), Storage.Gpr(1), otherCell],
            Memory = [new(otherCell, 0, 192, 0, 0, 192, false)],
        }), "原样复制到另一帧槽后仍按实参所用的 SSA 值核对");
        var alias = new Variable(otherCell, 1);
        var pass = copy with { Arguments = [copy.Arguments[0], copy.Arguments[1], new Use(alias, 192)] };
        check.True(Second(new Define(0x18, alias, new Use(output, 192)), pass), "整值经 SSA 复制传给已知形参");
        check.True(Ambiguous(new Define(0x18, alias, new Ir.Convert(ConvKind.Bitcast, new Use(output, 192), 192)), pass),
            "SSA 复制中间有重解释时不能排除");
        var returned = new Return(0x74) { Pieces = [new ReturnPiece(0, new Use(output, 192))] };
        caller.ReturnType = new DefinitionRef(second.Owner, []);
        check.True(Second(returned), "原样返回的完整值排除与返回类型冲突的构造");
        caller.ReturnType = f.Void;
        var target = new FieldDef { Index = 0, Owner = host, Name = "Target", Attributes = FieldAttributes.Public | FieldAttributes.Static,
            Type = new DefinitionRef(second.Owner, []), Offset = 0 };
        host.Size = TypeLayout.ObjectHeaderSize;
        host.Fields = [target];
        var store = new Store(0x30, new Symbol(SymbolKind.StaticFields, new DefinitionRef(host, [])), new Use(output, 192));
        check.True(Second(store), "整值流向有声明类型的字段时排除冲突构造");
        check.True(Ambiguous(copy with { Arguments = [copy.Arguments[0], copy.Arguments[1],
            new Ir.Convert(ConvKind.Bitcast, new Use(output, 192), 192)] }), "同宽重解释不能提供构造类型证据");
        // 下游签名到决胜后才可知，不能靠跨类型逐字段复制消除差异。
        var tied = Resolve(copy with { Resolved = null });
        var selected = Create() with { Resolved = tied.Method };
        var consumer = new MethodRef(caller, [], []);
        var function = new MachineFunction
        {
            Entry = 0, Range = new(0, 0x80, CodeRegion.Managed, default),
            Blocks = [new Block(0) { End = 0x80, Statements = [selected, copy, new Return(0x78)] }],
        };
        function.Renumber();
        var facts = f.BuildFacts(new() { [entry] = candidates.Select(m => new MethodRef(m, [], [])).ToArray() });
        var env = new MethodEnvironment(consumer, facts.Abi.Machine(consumer, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false))
            { Layout = new([cell]) };
        var analysis = new MethodAnalysis(consumer, 0, env.Signature, function, new(), env.Layout, ValueModel.Build(function, env))
        {
            Environment = env, FoldedCalls = new Dictionary<CallSite, CallBinding> { [selected.Site] = tied },
        };
        var late = MethodDecompiler.Lower(analysis, f.Types, facts, _ => null, _ => null);
        check.True(tied.FoldedAmbiguous && late.Body is null && late.HasAmbiguousFoldedCall
            && late.Holes.Any(h => h.Reason.Contains("折叠决胜后的")), "迟到的类型矛盾阻止决胜后合成转换");

        var union = Constructor("Union", 0x06000006, overlap: true);
        candidates = [first, union];
        var takeUnion = f.AddMethod(host, "TakeUnion", shared, f.Void, 0x06000007, f.Param("value", new DefinitionRef(union.Owner, [])));
        check.True(Ambiguous(Consume(takeUnion)), "整值复制涉及重叠布局时保留构造歧义");
        check.True(Resolve(Consume(takeFirst), Consume(takeSecond)) is { Method: null, SurvivingCandidates: null },
            "已知用途矛盾时不能单独留下布局不明的候选");
        var alternate = f.AddMethod(second.Owner, ".ctor", ctor, f.Void, 0x06000008, f.Param("n", f.Types.UInt32));
        candidates = [first, second, alternate];
        check.True(Resolve(Consume(takeSecond)) is { FoldedAmbiguous: true, SurvivingCandidates: [var a, var b] }
            && a.Method == second && b.Method == alternate, "按整值用途排除后同类仍有多个候选时按歧义决胜");
        var third = Constructor("Third", 0x06000009);
        var takeThird = f.AddMethod(host, "TakeThird", shared, f.Void, 0x0600000a, f.Param("item", new DefinitionRef(third.Owner, [])));
        check.True(Resolve(Consume(takeThird)) is { Method: null, SurvivingCandidates: null },
            "整值用途与所有候选冲突时保留缺口");
    }

    private static void NarrowArgumentIdentity(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4800;
        const MethodAttributes ctor = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        var early = f.AddType("A.dll", "Early", TypeAttributes.Public);
        var mode = f.AddType("A.dll", "Mode", TypeAttributes.Public, isEnum: true);
        mode.Fields = [new FieldDef { Index = 0, Owner = mode, Name = "value__", Type = f.Int32, Attributes = FieldAttributes.Public, Offset = 0 }];
        var root = f.AddType("Z.dll", "Root", TypeAttributes.Public);
        var parent = f.AddType("Z.dll", "Parent", TypeAttributes.Public);
        parent.BaseType = new DefinitionRef(root, []);
        var child = f.AddType("Z.dll", "Child", TypeAttributes.Public);
        child.BaseType = new DefinitionRef(parent, []);
        var childType = new DefinitionRef(child, []);
        var takeEnum = f.AddMethod(early, "Select", shared, f.Void, 0x06000001, f.Param("mode", new DefinitionRef(mode, [])));
        var takeInt = f.AddMethod(early, "Take", shared, f.Void, 0x06000002, f.Param("number", f.Int32));
        var rootCtor = f.AddMethod(root, ".ctor", ctor, f.Void, 0x06000003);
        var parentCtor = f.AddMethod(parent, ".ctor", ctor, f.Void, 0x06000004);
        var childCtor = f.AddMethod(child, ".ctor", ctor, f.Void, 0x06000005);
        var instance = f.AddMethod(child, "Run", MethodAttributes.Public, f.Void, 0x06000006);
        var invoke = f.AddMethod(child, "Invoke", shared, f.Void, 0x06000007, f.Param("target", childType));
        var convert = f.AddMethod(child, "Convert", shared, f.Void, 0x06000008, f.Param("number", f.Int64));
        var first = Storage.Gpr(0);
        var input = new Use(new Variable(first, 0), 64);
        Call Invoke(Expr value) => new(0x20, CallKind.Direct, Expr.C(entry, 64))
        {
            Sources = [first, Storage.Gpr(1)], Arguments = [value, Expr.C(0, 64)],
        };

        AnalyzeFolded(f, entry, [takeEnum, rootCtor, parentCtor], childCtor,
            [Invoke(input), new Return(0x24)], out var chaining, out _);
        check.True(chaining.Method?.Method == parentCtor, "未初始化的接收者只匹配直接基类构造，排除排在前面的枚举参数和更远祖类");
        AnalyzeFolded(f, entry, [takeEnum, rootCtor], childCtor,
            [Invoke(input), new Return(0x24)], out var distant, out _);
        check.True(distant is { Method: null, SurvivingCandidates: null, ConstructorInputs: [var ancestor] } && ancestor.Method == rootCtor,
            "越级构造只交给内联证明，不直接绑定");
        Call Named(MethodDef target) => new(0x20, CallKind.Direct, Expr.C(entry, 64))
        {
            Sources = [first, Storage.Gpr(1)], Arguments = [input, new Symbol(SymbolKind.Method, new MethodRef(target, [], []))],
        };
        AnalyzeFolded(f, entry, [parentCtor, rootCtor], childCtor,
            [Named(rootCtor), new Return(0x24)], out var namedRoot, out _);
        AnalyzeFolded(f, entry, [parentCtor, rootCtor], childCtor,
            [Named(parentCtor), new Return(0x24)], out var namedParent, out _);
        check.True(namedRoot is { Method: null, ConstructorInputs: [var named] } && named.Method == rootCtor
            && namedParent.Method?.Method == parentCtor,
            "隐藏实参明确指名的构造也必须满足 this 的直接构造约束");

        var mixed = Invoke(input) with { StackPointer = new FrameAddress(-32) };
        var callerRef = new MethodRef(childCtor, [], []);
        var mixedFacts = f.BuildFacts(new() { [entry] = [new(takeEnum, [], []), new(rootCtor, [], [])] });
        var mixedAbi = mixedFacts.Abi;
        var environment = new MethodEnvironment(callerRef, mixedAbi.Machine(callerRef, out _)!, new CallShapes(mixedFacts, mixedAbi, (_, _) => false));
        var signatures = new Dictionary<CallSite, MachineSignature> { [mixed.Site] = environment.ConstructorSignature(distant)! };
        var frame = new MachineFunction
        {
            Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default),
            Blocks = [new Block(0) { End = 0x40, Statements = [mixed, new Return(0x24)] }],
        };
        frame.Renumber();
        var promoted = MemoryPromotion.Run(frame, environment.Signature, c => environment.PromotionShape(c, signatures), mixedAbi,
            new Cpp2CS.Machine.Lifting.FactsCallModel(mixedFacts, mixedAbi.Convention), mixedAbi.Convention.StackPointer);
        check.True(environment.Shape(mixed).HasMixedAbi && promoted.TryGet(out _, out _)
            && frame.Blocks[0].Statements.OfType<Call>().Single() is { StackPointer: null, Resolved: null },
            "祖先签名只用于排除无关栈读，不能把混合入口绑定到祖先");
        var result = new Variable(first, 1);
        Call Allocate() => new(0x10, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new RuntimeOp(OpKind.NewObject, childType), Results = [first], Defines = [result],
        };
        CallBinding AfterAllocation(params MethodDef[] constructors)
        {
            var call = Invoke(new Use(result, 64));
            var block = new Block(0) { End = 0x40, Statements = [Allocate(), call, new Return(0x24)] };
            AnalyzeFoldedBlocks(f, entry, [takeEnum, .. constructors], invoke, [block], call,
                out _, out var oracle, out var shapes);
            var resolved = oracle.ResolveWithFoldedTieBreak(call);
            if (resolved.ConstructorInputs.Count > 0)
            {
                var resolution = resolved.At(call.Address, entry, shapes.Of(call).EntryCandidates);
                check.True(resolution.Status == "proof-input" && resolution.Selected is null
                    && resolution.SurvivingIndices is null
                    && resolution.Remaining == resolved.ConstructorInputs.Count
                    && resolution.Remaining + resolution.Rejections.Values.Sum() == resolution.EntryCandidates.Count,
                    "仅剩待证祖先构造时记录 proof-input 且候选计数守恒、不写决胜下标");
            }
            return resolved;
        }
        var tieLater = f.AddMethod(f.AddType("Z.dll", "LaterTarget", TypeAttributes.Public), "Accept", shared, f.Void, 0x06000012,
            f.Param("target", childType));
        var tieEarlier = f.AddMethod(early, "EarlierTarget", shared, f.Void, 0x06000011,
            f.Param("target", childType));
        {
            var call = Invoke(input);
            var block = new Block(0) { End = 0x40, Statements = [call, new Return(0x24)] };
            AnalyzeFoldedBlocks(f, entry, [takeEnum, tieLater, tieEarlier], invoke, [block], call,
                out var pending, out var oracle, out var shapes);
            var final = oracle.ResolveWithFoldedTieBreak(call);
            var candidates = shapes.Of(call).EntryCandidates;
            check.True(pending.Method is null && final.FoldedAmbiguous && final.Method?.Method == tieEarlier
                && final.SurvivingCandidates is [var a, var b] && a.Method == tieEarlier && b.Method == tieLater
                && final.At(call.Address, entry, candidates).SurvivingIndices is [2, 1]
                && final.At(call.Address, entry, candidates, "签名未知").SurvivingIndices is null,
                "仅在多候选决胜成功时按决胜顺序记录入口下标，跳过不相容的首项");
        }
        var indirect = AfterAllocation(parentCtor, rootCtor);
        check.True(indirect is { Method: null, FoldedAmbiguous: false, ConstructorInputs.Count: 2 }
            && indirect.ConstructorInputs.Select(m => m.Method).ToHashSet().SetEquals([rootCtor, parentCtor]),
            "分配后只剩两个祖类时都交给证明，不能按远近或令牌绑定");
        check.True(AfterAllocation(parentCtor, childCtor, rootCtor) is
            { Method.Method: var exact, FoldedAmbiguous: false, ConstructorInputs.Count: 0 } && exact == childCtor,
            "分配类型自己的构造通过核对时只保留它");

        // 由原始 SSA 调用经折叠核对和实际下降进入联合执行。模板里的事件决定哪条祖先假设成立。
        Call? initializer = null;
        var exclude = false;
        ManagedBody? substitute = null;
        MethodRecoveryResult Recover(bool allocation, bool available, params MethodDef[] candidates)
        {
            var caller = new MethodRef(allocation ? invoke : childCtor, [], []);
            var call = Invoke(allocation ? new Use(result, 64) : input);
            var block = new Block(0) { End = 0x40, Statements = [
                .. allocation ? new[] { Allocate() } : [], .. initializer is null ? [] : new[] { initializer }, call, new Return(0x24)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [block] };
            function.Renumber();
            var facts = f.BuildFacts(new() { [entry] = candidates.Select(m => new MethodRef(m, [], [])).ToArray() });
            var env = new MethodEnvironment(caller, facts.Abi.Machine(caller, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
            var values = ValueModel.Build(function, env);
            var oracle = new TypeOracle(f.Types, facts, caller, env.Shape, values);
            var binding = oracle.ResolveWithFoldedTieBreak(call);
            var analysis = new MethodAnalysis(caller, 0, env.Signature, function, new(), new([]), values)
            {
                Environment = env,
                FoldedCalls = new Dictionary<CallSite, CallBinding> { [call.Site] = binding },
            };
            MethodRecoveryResult? Template(MethodRef method)
            {
                if (!available || method.Method != (allocation ? childCtor : parentCtor)) return null;
                var self = new ArgumentValue(-1, method.DeclaringType, 64);
                var target = new MethodRef(allocation ? parentCtor : rootCtor, [], []);
                var initialize = new ManagedCall(0, new(target, self, [], false), null);
                return new(method, 0, new(method, [new(0, [initialize, new ManagedReturn(4, null)])]), []);
            }
            var method = MethodRef.Open(allocation ? childCtor : parentCtor);
            var replaced = exclude || substitute is not null
                ? new Dictionary<MethodRef, ReplacedTemplate> { [method] = new(Template(method)!.Body!, substitute) } : null;
            return MethodDecompiler.Lower(analysis, f.Types, facts, Template, Template, replaced);
        }

        var chained = Recover(false, true, takeEnum, rootCtor);
        check.True(chained.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().SingleOrDefault()
            is { Inlined: true, Invocation.Method.Method: var direct } && direct == parentCtor
            && chained.Calls is [{ Selected: null, Status: "proof-input" }], "越级调用按直接基类自己的模板证回基类构造");
        foreach (var candidates in new[] { new[] { rootCtor, parentCtor }, new[] { parentCtor, rootCtor } })
        {
            var created = Recover(true, true, candidates);
            check.True(created.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>()
                .Any(a => a.Value is NewObjectValue { Transparent: true } value && value.Constructor.Method == childCtor) == true
                && !created.HasAmbiguousFoldedCall, "祖先顺序不影响分配类型自身的 newobj 证明");
        }
        foreach (var failed in new[] { Recover(false, false, rootCtor, takeEnum), Recover(true, false, rootCtor, parentCtor) })
            check.True(failed.Body is null && failed.Holes.Count > 0 && failed.Partial?.Blocks.SelectMany(b => b.Statements)
                .Any(s => s is ManagedCall or ManagedAssignment { Value: NewObjectValue }) == false,
                "没有构造模板时留洞，部分体也不保留祖先构造");

        exclude = true;
        foreach (var failed in new[] { Recover(false, true, takeEnum, rootCtor), Recover(true, true, rootCtor, parentCtor) })
            check.True(failed.Body is null && failed.Holes.Count > 0 && failed.Partial?.Blocks.SelectMany(b => b.Statements)
                .Any(s => s is ManagedCall or ManagedAssignment { Value: NewObjectValue }) == false,
                "发布核对排除构造模板后，祖先调用仍只作证明输入");
        exclude = false;

        var parentMethod = MethodRef.Open(parentCtor);
        var baseCall = new ManagedCall(0, new(MethodRef.Open(rootCtor), new ArgumentValue(-1, parentMethod.DeclaringType, 64), [], false), null);
        substitute = new(parentMethod, [new(0, [baseCall, new ManagedJump(4, new(8, []))]), new(8, [new ManagedReturn(8, null)])]);
        check.True(Recover(false, true, takeEnum, rootCtor).Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().SingleOrDefault()
            is { Inlined: true, ProofBody: { } used, Invocation.Method.Method: var folded } && folded == parentCtor && ReferenceEquals(used, substitute),
            "换用的发布体结构不同但行为相同时，以它为依据折回");
        substitute = new(parentMethod, [new(0, [new ManagedReturn(0, null)])]);
        check.True(Recover(false, true, takeEnum, rootCtor).Body is null, "换用的发布体行为不同时证明不成立，不退回原来的模板");
        substitute = null;

        var parentString = f.AddMethod(parent, ".ctor", ctor, f.Void, 0x0600000c, f.Param("s", f.Types.String));
        var rootInt = f.AddMethod(root, ".ctor", ctor, f.Void, 0x0600000d, f.Param("i", f.Int32));
        check.True(environment.ConstructorSignature(new(null, "待证") { ConstructorInputs = [new(rootCtor, [], []), new(rootInt, [], [])] }) is null,
            "各祖先机器签名不同时不能缩减栈读范围");
        var withNumber = new Call(0x20, CallKind.Direct, Expr.C(entry, 64))
        {
            Sources = [first, Storage.Gpr(1), Storage.Gpr(2)], Arguments = [new Use(result, 64), Expr.C(1, 64), Expr.C(0, 64)],
        };
        AnalyzeFolded(f, entry, [parentString, rootInt], invoke,
            [Allocate(), withNumber, new Return(0x24)], out var numeric, out _);
        check.True(numeric is { Method: null, FoldedAmbiguous: false, ConstructorInputs: [var integer] } && integer.Method == rootInt,
            "非零常量排除直接基类的字符串构造，祖类的整数构造只供证明");
        var childString = f.AddMethod(child, ".ctor", ctor, f.Void, 0x0600000e, f.Param("s", f.Types.String));
        AnalyzeFolded(f, entry, [childString, rootInt], invoke,
            [Allocate(), withNumber, new Return(0x24)], out var rejectedExact, out _);
        check.True(rejectedExact is { Method: null, ConstructorInputs: [var remaining] } && remaining.Method == rootInt,
            "过不了实参核对的分配类型构造不能排除相容祖先");

        var later = Invoke(new Use(result, 64)) with { Address = 0x28 };
        var both = new Block(0) { End = 0x40, Statements = [Allocate(), withNumber, later, new Return(0x30)] };
        AnalyzeFoldedBlocks(f, entry, [childString, parentString, childCtor], invoke, [both], later,
            out var afterRejected, out _, out _);
        check.True(afterRejected.Method?.Method == childCtor, "先前调用中实参不符的构造不能当作对象已初始化");

        AnalyzeFolded(f, entry, [takeInt, instance], invoke, [Invoke(input), new Return(0x24)], out var reference, out _);
        check.True(reference.Method?.Method == instance, "普通托管引用实参不可切成整数抢占实例调用");
        AnalyzeFolded(f, entry, [takeInt, instance], convert, [Invoke(input), new Return(0x24)], out var truncated, out _);
        check.True(truncated.Method?.Method == takeInt, "长整数低位仍可传给整型参数");

        DefinitionRef Struct(string name, TypeRef element, int width, int count)
        {
            var type = f.AddType("Z.dll", name, TypeAttributes.Public, valueType: true);
            type.Size = width * count;
            type.Fields = Enumerable.Range(0, count).Select(i => new FieldDef
            {
                Index = i, Owner = type, Name = $"Field{i}", Type = element, Attributes = FieldAttributes.Public, Offset = i * width,
            }).ToArray();
            return new DefinitionRef(type, []);
        }

        var pair = Struct("Pair", f.Int32, 4, 2);
        var wrapper = Struct("Wrapper", childType, 8, 1);
        var read = f.AddMethod(child, "Read", shared, f.Void, 0x06000009, f.Param("pair", pair));
        var unwrap = f.AddMethod(child, "Unwrap", shared, f.Void, 0x0600000a, f.Param("wrapper", wrapper));
        AnalyzeFolded(f, entry, [takeInt, takeEnum], unwrap, [Invoke(input), new Return(0x24)], out var wrapped, out _);
        check.True(wrapped.SurvivingCandidates is null, "单字段包装的引用不能窄化为整数或枚举");
        AnalyzeFolded(f, entry, [takeInt, instance], read, [Invoke(input), new Return(0x24)], out var field, out _);
        check.True(field.Method?.Method == takeInt, "多字段结构体的低位整数字段可以按值传递");

        var wide = Struct("Wide", f.Int64, 8, 2);
        var takeWide = f.AddMethod(early, "Wide", shared, f.Void, 0x0600000b, f.Param("wide", wide));
        Call Multi(Expr last) => new(0x20, CallKind.Direct, Expr.C(entry, 64))
        {
            Sources = [first, Storage.Gpr(1), Storage.Gpr(2)], Arguments = [Expr.C(1, 64), last, Expr.C(0, 64)],
        };
        AnalyzeFolded(f, entry, [takeWide, takeInt], childCtor, [Multi(input), new Return(0x24)], out var multiThis, out _);
        check.True(multiThis.SurvivingCandidates is null, "多片实参的后续片也不能使用未初始化的接收者");
        AnalyzeFolded(f, entry, [takeWide, takeInt], invoke,
            [Allocate(), Multi(new Use(result, 64)), new Return(0x24)], out var multiObject, out _);
        check.True(multiObject.SurvivingCandidates is null, "多片实参的后续片也不能使用未构造的分配结果");

        f.AddMethod(root, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
            f.Void, 0x0600000f);
        check.True(Recover(false, true, takeEnum, rootCtor).Body is null,
            "待证祖先需要类初始化时，不能用证明假设充当支配证据");
        initializer = new Call(0x18, CallKind.Direct, Expr.C(0, 64))
            { Op = new RuntimeOp(OpKind.RunClassConstructor, new DefinitionRef(root, [])) };
        var initialized = Recover(false, true, takeEnum, rootCtor);
        check.True(initialized.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().SingleOrDefault()
            is { Inlined: true, Invocation.Method.Method: var target } && target == parentCtor
            && initialized.Calls.Any(c => c is { Selected: null, Status: "proof-input" }),
            "已支配的同类初始化由待证构造触发，不能在直接基类模板之外重复生成初始化");
    }

    private static void ClassInitStrictDominance(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4100;
        var needsInit = f.AddType("Tests.dll", "NeedsInit", TypeAttributes.Public);
        f.AddMethod(needsInit, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
            f.Void, 0x06000010);
        var noInit = f.AddType("Tests.dll", "NoInit", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var callerOwner = f.AddType("Tests.dll", "InitCaller", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);

        // 让需要类初始化的候选拥有更靠前的 token，验证即便按决胜序靠前也会在未支配时被类初始化规则淘汰。
        var candNeeds = f.AddMethod(needsInit, "Work", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000011);
        var candClean = f.AddMethod(noInit, "Work", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000012);
        var extCaller = f.AddMethod(callerOwner, "External", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000013);
        var sameOwnerCaller = f.AddMethod(needsInit, "Inside", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000014);

        var needsRef = new DefinitionRef(needsInit, []);
        Call MakeCall(ulong addr) => new(addr, CallKind.Direct, Expr.C(entry, 64))
        {
            Arguments = [Expr.C(0, 64)],
            Sources = [Storage.Gpr(0)],
        };

        // 1) 仅有纯 Class 元数据符号引用（不触发类初始化）-> 第一层排除缺少初始化依据的 NeedsInit，剩余 NoInit 为唯一且不封顶。
        var metaV = new Variable(Storage.Gpr(10), 1);
        var pureMetaCall = MakeCall(0x20);
        AnalyzeFoldedBlocks(f, entry, [candNeeds, candClean], extCaller,
            [new Block(0) { End = 0x40, Statements = [new Define(0x10, metaV, new Symbol(SymbolKind.Class, needsRef)), pureMetaCall, new Return(0x24)] }],
            pureMetaCall, out var pureMetaBinding, out var oracleMeta, out var metaShapes);
        var metaFinal = oracleMeta.ResolveWithFoldedTieBreak(pureMetaCall);
        var metaRes = metaFinal.At(0x20, entry, metaShapes.Of(pureMetaCall).EntryCandidates);
        check.True(pureMetaBinding.Method?.Method == candClean && !pureMetaBinding.FoldedAmbiguous
            && metaFinal.Method?.Method == candClean && !metaFinal.FoldedAmbiguous
            && metaFinal.Tier == "唯一" && metaRes.Tier == "唯一" && metaRes.Layer2Rule is null
            && metaRes.Layer1Eliminated is not null && metaRes.Layer1Eliminated["缺少类初始化依据"].SequenceEqual([0]),
            "纯 Class 元数据引用不构成类初始化证据，缺依据候选被第一层排除后剩余唯一项不封顶");

        // 2) RunClassConstructor 出现在折叠调用之后 -> 不严格支配，NeedsInit 仍被第一层排除，剩余 NoInit 唯一且不封顶。
        var postInitCall = MakeCall(0x10);
        AnalyzeFoldedBlocks(f, entry, [candNeeds, candClean], extCaller,
            [new Block(0) { End = 0x40, Statements = [postInitCall, new Call(0x20, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.RunClassConstructor, needsRef) }, new Return(0x24)] }],
            postInitCall, out var postInitBinding, out var oraclePost, out var postShapes);
        var postFinal = oraclePost.ResolveWithFoldedTieBreak(postInitCall);
        var postRes = postFinal.At(0x10, entry, postShapes.Of(postInitCall).EntryCandidates);
        check.True(postInitBinding.Method?.Method == candClean && postFinal.Method?.Method == candClean
            && !postFinal.FoldedAmbiguous && postFinal.Tier == "唯一"
            && postRes.Layer1Eliminated is not null && postRes.Layer1Eliminated["缺少类初始化依据"].SequenceEqual([0]),
            "折叠调用之后的 RunClassConstructor 不满足严格支配，缺依据候选被第一层排除");

        // 3) RunClassConstructor 在前置支配块内 -> NeedsInit 与 NoInit 均存活，按 token 决胜选 NeedsInit。
        var domCall = MakeCall(0x30);
        var b0 = new Block(0) { End = 0x20, Statements = [
            new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.RunClassConstructor, needsRef) },
            new Jump(0x18, 1),
        ] };
        var b1 = new Block(1) { End = 0x40, Statements = [domCall, new Return(0x34)] };
        MachineFunction.AddEdge(b0, b1);
        AnalyzeFoldedBlocks(f, entry, [candNeeds, candClean], extCaller, [b0, b1], domCall, out var domBinding, out var oracleDom, out _);
        var tieBroken = oracleDom.ResolveWithFoldedTieBreak(domCall);
        check.True(domBinding.Method is null && domBinding.SurvivingCandidates?.Count == 2
            && tieBroken.Method?.Method == candNeeds && tieBroken.FoldedAmbiguous
            && tieBroken.Layer2Rule == "程序集与token" && tieBroken.Layer1Eliminated is null,
            "前驱块严格支配的 RunClassConstructor 使有静态构造的候选保留并在同档内按序胜出");

        // 4) 调用者本身属于 NeedsInit：入口即完成自身类初始化 -> NeedsInit 保留。
        var insideCall = MakeCall(0x20);
        AnalyzeFoldedBlocks(f, entry, [candNeeds, candClean], sameOwnerCaller,
            [new Block(0) { End = 0x40, Statements = [insideCall, new Return(0x24)] }],
            insideCall, out var insideBinding, out var oracleInside, out _);
        var insideFinal = oracleInside.ResolveWithFoldedTieBreak(insideCall);
        check.True(insideBinding.Method is null && insideBinding.SurvivingCandidates?.Count == 2
            && insideFinal.Method?.Method == candNeeds && insideFinal.Layer2Rule == "程序集与token"
            && insideFinal.Layer1Eliminated is null,
            "调用者隶属精确初始化同一类型时入口即已完成类初始化，该类型候选保留");

        // 5) 全部候选均缺类初始化依据时没有保底，直接留洞并记录淘汰下标。
        var candNeeds2 = f.AddMethod(needsInit, "Work2", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000015);
        var blockedCall = MakeCall(0x20);
        AnalyzeFoldedBlocks(f, entry, [candNeeds, candNeeds2], extCaller,
            [new Block(0) { End = 0x40, Statements = [blockedCall, new Return(0x24)] }],
            blockedCall, out var blockedBinding, out _, out var blockedShapes);
        var blockedRes = blockedBinding.At(0x20, entry, blockedShapes.Of(blockedCall).EntryCandidates);
        check.True(blockedBinding.Method is null && blockedBinding.SurvivingCandidates is null
            && blockedRes.Status == "blocked" && blockedRes.Layer1Fallbacks is null
            && blockedRes.Layer1Eliminated is not null && blockedRes.Layer1Eliminated["缺少类初始化依据"].SequenceEqual([0, 1]),
            "全部候选都缺少类初始化依据时不设保底，直接阻塞并记录淘汰下标");
    }

    private static void NarrowReturnAndPointerDereference(Assertions check)
    {
        var f = BuildFixture();
        var t = f.AddType("Tests.dll", "Returns", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var caller = f.AddMethod(t, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000020);

        // A) 窄返回（Byte）与宽返回（Int32）：宽读取淘汰 Byte，显式 8 位截断/掩码允许 Byte 存活。
        const ulong retEntry = 0x4200;
        var retByte = f.AddMethod(t, "RetByte", MethodAttributes.Public | MethodAttributes.Static, f.Byte, 0x06000021);
        var retInt = f.AddMethod(t, "RetInt", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000022);
        var r0 = new Variable(Storage.Gpr(0), 1);

        Call MakeRetCall() => new(0x10, CallKind.Direct, Expr.C(retEntry, 64))
        {
            Arguments = [Expr.C(0, 64)],
            Sources = [Storage.Gpr(0)],
            Results = [Storage.Gpr(0)],
            Defines = [r0],
        };

        var wideUseCall = MakeRetCall();
        var wideOut = new Variable(Storage.Gpr(1), 1);
        AnalyzeFolded(f, retEntry, [retByte, retInt], caller,
            [wideUseCall, new Define(0x14, wideOut, new Ir.Convert(ConvKind.ZeroExtend, new Binary(BinOp.Add, new Ir.Convert(ConvKind.Truncate, new Use(r0, 64), 32), Expr.C(1, 32), 32), 64)), new Return(0x18) { Value = new Use(wideOut, 64) }],
            out var wideBinding, out _);
        check.True(wideBinding.Method?.Method == retInt && wideBinding.SurvivingCandidates?.Count == 1,
            "32 位算术读取折叠返回值时淘汰窄返回候选 Byte，保留 Int32");

        check.True(wideBinding.Rejections.GetValueOrDefault("返回值用途或位宽不符") == 1, "返回值核对单独计数");
        var maskedCall = MakeRetCall();
        var maskedOut = new Variable(Storage.Gpr(1), 1);
        AnalyzeFolded(f, retEntry, [retByte, retInt], caller,
            [maskedCall, new Define(0x14, maskedOut, new Binary(BinOp.And, new Use(r0, 64), Expr.C(0xff, 64), 64)), new Return(0x18) { Value = new Use(maskedOut, 64) }],
            out var maskedBinding, out _);
        check.True(maskedBinding.Method is null && maskedBinding.SurvivingCandidates?.Count == 2,
            "仅按 8 位掩码读取折叠返回值时窄返回候选 Byte 保留存活");

        // B) 返回值被指针解引用：Int32 候选被淘汰，Object 候选唯一存活。
        const ulong ptrEntry = 0x4300;
        var retIntPtr = f.AddMethod(t, "RetIntPtr", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000023);
        var retObj = f.AddMethod(t, "RetObj", MethodAttributes.Public | MethodAttributes.Static, f.Object, 0x06000024);
        var p0 = new Variable(Storage.Gpr(0), 2);
        var pOut = new Variable(Storage.Gpr(1), 2);
        var derefCall = new Call(0x10, CallKind.Direct, Expr.C(ptrEntry, 64))
        {
            Arguments = [Expr.C(0, 64)],
            Sources = [Storage.Gpr(0)],
            Results = [Storage.Gpr(0)],
            Defines = [p0],
        };
        AnalyzeFolded(f, ptrEntry, [retIntPtr, retObj], caller,
            [derefCall, new Define(0x14, pOut, new Load(new Use(p0, 64), 64)), new Return(0x18) { Value = new Use(pOut, 64) }],
            out var derefBinding, out _);
        check.True(derefBinding.Method?.Method == retObj && derefBinding.SurvivingCandidates?.Count == 1,
            "返回值参与内存解引用时淘汰标量 Int32 候选，保留引用类型候选");
    }

    private static void MultiPendingChainAndTieBreak(Assertions check)
    {
        var f = BuildFixture();
        var tA = f.AddType("A.dll", "Alpha", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var tZ = f.AddType("Z.dll", "Zeta", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var caller = f.AddMethod(tA, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000001);

        const ulong e1 = 0x4400;
        const ulong e2 = 0x4500;
        // c1 返回值流向 c2 的 64 位参数：即使 A.dll 的 RetByte token 更靠前，c2 按寄存器全宽读取会在决胜时跳过 RetByte（仅留 Z.dll 的 RetInt64）。
        var c1Byte = f.AddMethod(tA, "GetByte", MethodAttributes.Public | MethodAttributes.Static, f.Byte, 0x06000002);
        var c1Long = f.AddMethod(tZ, "GetInt64", MethodAttributes.Public | MethodAttributes.Static, f.Int64, 0x06000003);

        var c2Z = f.AddMethod(tZ, "UseZ", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000004, f.Param("x", f.Int64));
        var c2AHigh = f.AddMethod(tA, "UseHigh", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000020, f.Param("x", f.Int64));
        var c2ALow = f.AddMethod(tA, "UseLow", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000010, f.Param("x", f.Int64));

        var v1 = new Variable(Storage.Gpr(0), 1);
        var c1 = new Call(0x10, CallKind.Direct, Expr.C(e1, 64))
        {
            Arguments = [Expr.C(0, 64)],
            Sources = [Storage.Gpr(0)],
            Results = [Storage.Gpr(0)],
            Defines = [v1],
        };
        var c2 = new Call(0x20, CallKind.Direct, Expr.C(e2, 64))
        {
            Arguments = [new Use(v1, 64), Expr.C(0, 64)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        };
        var block = new Block(0) { End = 0x30, Statements = [c1, c2, new Return(0x24)] };
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default), Blocks = [block] };
        var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]>
        {
            [e1] = [new(c1Byte, [], []), new(c1Long, [], [])],
            [e2] = [new(c2Z, [], []), new(c2AHigh, [], []), new(c2ALow, [], [])],
        });
        var values = ValueModel.Build(function, new TestValueEnv());
        var shapes = new CallShapes(facts, facts.Abi, (_, _) => false);
        var oracle = new TypeOracle(f.Types, facts, new MethodRef(caller, [], []), shapes.Of, values);

        var b1 = oracle.Binding(c1);
        var tie1 = oracle.ResolveWithFoldedTieBreak(c1);
        var b2 = oracle.Binding(c2);
        var tie2 = oracle.ResolveWithFoldedTieBreak(c2);
        check.True(b1.Method is null && b1.SurvivingCandidates?.Count == 2
            && tie1.Method?.Method == c1Long && tie1.FoldedAmbiguous,
            "待决链路决胜时按后继未决折叠调用的实参全宽读取约束跳过上游窄返回候选，避免决胜错选");
        check.True(tie1.Rejections.GetValueOrDefault("待决调用读取的返回位宽不足") == 1
            && b1.Rejections.Count == 0 && tie2.Rejections.Count == 0, "仅统计决胜时实际跳过的候选，不改先前的诊断");
        check.True(b2.Method is null && b2.SurvivingCandidates?.Count == 3
            && tie2.Method?.Method == c2ALow && tie2.FoldedAmbiguous,
            "收敛后仍存在多候选时按 (assembly, token) 升序决胜并保留模糊标记");
    }

    private static void AccessAndFallback(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4a00;
        var baseType = f.AddType("A.dll", "AccessBase", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var derived = f.AddType("A.dll", "AccessDerived", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        derived.BaseType = new DefinitionRef(baseType, []);
        var other = f.AddType("Z.dll", "AccessOther", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var priv = f.AddMethod(baseType, "Hidden", MethodAttributes.Private | MethodAttributes.Static, f.Void, 0x06000001);
        var pub = f.AddMethod(other, "Visible", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000002);
        var caller = f.AddMethod(derived, "Run", MethodAttributes.Public, f.Void, 0x06000003,
            f.Param("other", new DefinitionRef(baseType, [])),
            f.Param("selfLike", new DefinitionRef(derived, [])));
        Call MakeCall(ulong addr, params Expr[] args) => new(addr, CallKind.Direct, Expr.C(entry, 64))
        {
            Arguments = [.. args, Expr.C(0, 64)],
            Sources = Enumerable.Range(0, args.Length + 1).Select(Storage.Gpr).ToArray(),
        };

        // 1) 私有静态候选排在前面，访问权限过滤淘汰私有项，仅留公共项且不封顶。
        AnalyzeFolded(f, entry, [priv, pub], caller, [MakeCall(0x10), new Return(0x14)], out var privOut, out var privShapes);
        var privRes = privOut.At(0x10, entry, privShapes.EntryCandidates);
        check.True(privOut.Method?.Method == pub && !privOut.FoldedAmbiguous && privOut.Tier == "唯一"
            && privRes.Layer1Eliminated is not null && privRes.Layer1Eliminated["访问权限"].SequenceEqual([0]),
            "访问权限排除不可访问的私有候选并记录下标，剩余唯一项不封顶");

        // 2) 受保护实例方法对非派生接收者不可访问：排掉基类 protected，保留公共静态。
        var prot = f.AddMethod(baseType, "Prot", MethodAttributes.Family, f.Void, 0x06000004);
        var pubTakesBase = f.AddMethod(other, "PubBase", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000005,
            f.Param("b", new DefinitionRef(baseType, [])));
        var argBase = new Use(new Variable(Storage.Gpr(1), 0), 64);
        AnalyzeFolded(f, entry, [prot, pubTakesBase], caller, [MakeCall(0x10, argBase), new Return(0x14)], out var protBad, out _);
        check.True(protBad.Method?.Method == pubTakesBase && !protBad.FoldedAmbiguous && protBad.Tier == "唯一",
            "受保护成员在非派生接收者上被访问权限规则排除");

        // 3) 接收者类型满足派生关系时，受保护成员保持可访问并参与封顶。
        var argDerived = new Use(new Variable(Storage.Gpr(2), 0), 64);
        AnalyzeFolded(f, entry, [prot, pubTakesBase], caller, [MakeCall(0x10, argDerived), new Return(0x14)], out var protOk, out _);
        check.True(protOk.Method is null && protOk.SurvivingCandidates?.Count == 2 && protOk.Tier == "封顶",
            "受保护成员在派生接收者上保持可访问");

        // 4) 全部候选均不可访问时保底生效：不排光候选，记录保底名称。
        var priv2 = f.AddMethod(baseType, "Hidden2", MethodAttributes.Private | MethodAttributes.Static, f.Void, 0x06000006);
        AnalyzeFolded(f, entry, [priv, priv2], caller, [MakeCall(0x10), new Return(0x14)], out var fbBinding, out var fbShapes);
        var fbRes = fbBinding.At(0x10, entry, fbShapes.EntryCandidates);
        check.True(fbBinding.Method is null && fbBinding.SurvivingCandidates?.Count == 2
            && fbRes.Layer1Fallbacks is not null && fbRes.Layer1Fallbacks.Contains("访问权限"),
            "全部候选都不可访问时访问权限保底生效而不排光候选");
    }

    private static void DispatchAndFallback(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4b00;
        var openType = f.AddType("A.dll", "OpenBase", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var sealedType = f.AddType("A.dll", "SealedSub", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
        sealedType.BaseType = new DefinitionRef(openType, []);
        var virt = f.AddMethod(openType, "Over", MethodAttributes.Public | MethodAttributes.Virtual, f.Void, 0x06000001);
        var virt2 = f.AddMethod(openType, "Over2", MethodAttributes.Public | MethodAttributes.Virtual, f.Void, 0x06000002);
        var nonVirt = f.AddMethod(openType, "Direct", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000003,
            f.Param("x", new DefinitionRef(openType, [])));
        var caller = f.AddMethod(sealedType, "Call", MethodAttributes.Public, f.Void, 0x06000004,
            f.Param("x", new DefinitionRef(openType, [])));
        virt = new MethodDef { Index = virt.Index, Owner = openType, Name = "Over", Token = 0x06000001,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0, ReturnType = f.Void };
        virt2 = new MethodDef { Index = virt2.Index, Owner = openType, Name = "Over2", Token = 0x06000002,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 1, ReturnType = f.Void };
        openType.Methods = [virt, virt2, nonVirt];
        openType.VTable = [MethodRef.Open(virt), MethodRef.Open(virt2)];
        sealedType.VTable = [MethodRef.Open(virt), MethodRef.Open(virt2)];

        Call MakeCall(Expr recv) => new(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Arguments = [recv, Expr.C(0, 64)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        };

        // 1) 非 this 且接收者为开放类型参数：排除可重写虚方法，保留静态直调且不封顶。
        var paramOpen = new Use(new Variable(Storage.Gpr(1), 0), 64);
        AnalyzeFolded(f, entry, [virt, nonVirt], caller, [MakeCall(paramOpen), new Return(0x14)], out var openOut, out var openShapes);
        var openRes = openOut.At(0x10, entry, openShapes.EntryCandidates);
        check.True(openOut.Method?.Method == nonVirt && openOut.Tier == "唯一"
            && openRes.Layer1Eliminated is not null && openRes.Layer1Eliminated["派发方式"].SequenceEqual([0]),
            "非 this 开放接收者的直接调用排除可重写虚候选");

        // 2) 接收者为当前实例 this（base.X() 形态）：不排除可重写候选，保留封顶。
        var selfArg = new Use(new Variable(Storage.Gpr(0), 0), 64);
        AnalyzeFolded(f, entry, [virt, nonVirt], caller, [MakeCall(selfArg), new Return(0x14)], out var thisOut, out _);
        check.True(thisOut.Method is null && thisOut.SurvivingCandidates?.Count == 2 && thisOut.Tier == "封顶",
            "当前实例接收者的直接调用保留可重写候选");

        // 3) 接收者为已构造的精确分配对象（NewObject）：槽位匹配时保留可重写候选。
        var openCtor = f.AddMethod(openType, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000005);
        var allocVar = new Variable(Storage.Gpr(0), 1);
        var alloc = new Call(0x08, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new RuntimeOp(OpKind.NewObject, new DefinitionRef(openType, [])),
            Results = [Storage.Gpr(0)], Defines = [allocVar],
        };
        var initAlloc = new Call(0x0c, CallKind.Direct, Expr.C(0x5000, 64))
        {
            Resolved = new(openCtor, [], []),
            Arguments = [new Use(allocVar, 64)],
            Sources = [Storage.Gpr(0)],
        };
        var exactCall = MakeCall(new Use(allocVar, 64));
        AnalyzeFoldedBlocks(f, entry, [virt, nonVirt], caller,
            [new Block(0) { End = 0x20, Statements = [alloc, initAlloc, exactCall, new Return(0x14)] }], exactCall, out var exactOut, out _, out _);
        check.True(exactOut.Method is null && exactOut.SurvivingCandidates?.Count == 2 && exactOut.Tier == "封顶",
            "精确分配对象的接收者保留虚表槽匹配的可重写候选");

        // 4) 全部候选均会被派发方式排除时保底生效。
        AnalyzeFolded(f, entry, [virt, virt2], caller, [MakeCall(paramOpen), new Return(0x14)], out var dispFb, out var dispFbShapes);
        var dispFbRes = dispFb.At(0x10, entry, dispFbShapes.EntryCandidates);
        check.True(dispFb.Method is null && dispFb.SurvivingCandidates?.Count == 2
            && dispFbRes.Layer1Fallbacks is not null && dispFbRes.Layer1Fallbacks.Contains("派发方式"),
            "全部候选均会被派发规则排空时保底生效");
    }

    private static void ReturnFlowThroughPhi(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4c00;
        var host = f.AddType("A.dll", "PhiHost", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var strRef = f.Types.String;
        var retObj = f.AddMethod(host, "RetObj", MethodAttributes.Public | MethodAttributes.Static, f.Object, 0x06000001);
        var retStr = f.AddMethod(host, "RetStr", MethodAttributes.Public | MethodAttributes.Static, strRef, 0x06000002);
        var caller = f.AddMethod(host, "Caller", MethodAttributes.Public | MethodAttributes.Static, strRef, 0x06000003,
            f.Param("flag", f.Types.Boolean));

        var vCall = new Variable(Storage.Gpr(0), 1);
        var vOther = new Variable(Storage.Gpr(0), 2);
        var vPhi = new Variable(Storage.Gpr(0), 3);
        var call = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Arguments = [Expr.C(0, 64)], Sources = [Storage.Gpr(0)],
            Results = [Storage.Gpr(0)], Defines = [vCall],
        };
        var b0 = new Block(0) { End = 0x08, Statements = [new Branch(0x04, new Use(new Variable(Storage.Gpr(0), 0), 32), 1, 2)] };
        var b1 = new Block(1) { End = 0x18, Statements = [call, new Jump(0x14, 3)] };
        var b2 = new Block(2) { End = 0x28, Statements = [new Define(0x20, vOther, Expr.C(0, 64)), new Jump(0x24, 3)] };
        var b3 = new Block(3) { End = 0x38, Statements = [
            new Phi(0x30, vPhi, [vCall, vOther]),
            new Return(0x34) { Value = new Use(vPhi, 64), Pieces = [new ReturnPiece(0, new Use(vPhi, 64))] },
        ] };
        MachineFunction.AddEdge(b0, b1);
        MachineFunction.AddEdge(b0, b2);
        MachineFunction.AddEdge(b1, b3);
        MachineFunction.AddEdge(b2, b3);
        AnalyzeFoldedBlocks(f, entry, [retObj, retStr], caller, [b0, b1, b2, b3], call, out var binding, out _, out _);
        check.True(binding.Method?.Method == retStr && binding.Tier == "唯一",
            "返回值类型要求穿透合流节点，淘汰宽返回类型 object 候选");
    }

    private static void ConstructedCopyReferenceAndUnpromoted(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4d00;
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const MethodAttributes ctor = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        MethodDef StructCtor(string name, uint token)
        {
            var owner = f.AddType("Types.dll", name, TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
            owner.Size = 8;
            owner.Fields = [new FieldDef { Index = 0, Owner = owner, Name = "Handle", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = 0 }];
            return f.AddMethod(owner, ".ctor", ctor, f.Void, token, f.Param("h", f.Int64));
        }
        var first = StructCtor("HandleA", 0x06000001);
        var second = StructCtor("HandleB", 0x06000002);
        var getB = f.AddMethod(second.Owner, "Read", MethodAttributes.Public, f.Int64, 0x06000003);
        var host = f.AddType("Types.dll", "HandleHost", TypeAttributes.Public);
        var caller = f.AddMethod(host, "Use", shared, f.Int64, 0x06000004);

        // 1) 已提升帧槽通过 Transfer.Reference（this 引用）传给已知结构体方法。
        var cell = new Cell(0, LocalSpace.Frame, -8, 8, null);
        var output = new Variable(cell.Storage, 1);
        var createPromoted = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)],
            Arguments = [new FrameAddress(-8), Expr.C(1, 64), Expr.C(0, 64)],
            Results = [cell.Storage], Defines = [output],
            Memory = [new(cell.Storage, -1, 64, 0, 0, 64, true)],
        };
        var readPromoted = new Call(0x20, CallKind.Direct, Expr.C(0x5000, 64))
        {
            Resolved = new(getB, [], []),
            Sources = [Storage.Gpr(0), cell.Storage],
            Arguments = [new FrameAddress(-8), new Use(output, 64)],
            Memory = [new(cell.Storage, -1, 64, 0, 0, 64, false)],
        };
        AnalyzeFoldedBlocks(f, entry, [first, second], caller,
            [new Block(0) { End = 0x30, Statements = [createPromoted, readPromoted, new Return(0x28)] }],
            createPromoted, out var promOut, out _, out _, new([cell]));
        check.True(promOut.Method?.Method == second && promOut.Tier == "唯一",
            "已提升的值类型构造通过按引用传参追到下一个已知调用并排除冲突候选");

        // 2) 未提升帧槽：同块无重叠写与重解释时，按后续已知调用参数类型排除冲突候选。
        var createUnprom = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)],
            Arguments = [new FrameAddress(-16), Expr.C(1, 64), Expr.C(0, 64)],
        };
        var readUnprom = new Call(0x20, CallKind.Direct, Expr.C(0x5000, 64))
        {
            Resolved = new(getB, [], []),
            Sources = [Storage.Gpr(0)],
            Arguments = [new FrameAddress(-16)],
        };
        AnalyzeFoldedBlocks(f, entry, [first, second], caller,
            [new Block(0) { End = 0x30, Statements = [createUnprom, readUnprom, new Return(0x28)] }],
            createUnprom, out var unpromOk, out _, out _);
        check.True(unpromOk.Method?.Method == second && unpromOk.Tier == "唯一",
            "未提升整槽等宽且无重解释时可从后继已知调用确定值类型构造");

        // 3) 反例：中间存在重叠写入时不得推断未提升帧槽类型。
        var clobber = new Store(0x18, new FrameAddress(-16), Expr.C(0, 32));
        AnalyzeFoldedBlocks(f, entry, [first, second], caller,
            [new Block(0) { End = 0x30, Statements = [createUnprom, clobber, readUnprom, new Return(0x28)] }],
            createUnprom, out var unpromBad, out _, out _);
        check.True(unpromBad.Method is null && unpromBad.SurvivingCandidates?.Count == 2,
            "未提升帧槽在被重叠写入后不得再据此排除值类型构造候选");

        // 4) 反例：中间未知调用收到槽区之前（更小偏移）的帧地址时，宽度未知按可能碰到槽区末尾处理，不得推断。
        var unknownBefore = new Call(0x18, CallKind.Indirect, new Use(new Variable(Storage.Gpr(7), 0), 64))
        {
            Sources = [Storage.Gpr(0)],
            Arguments = [new FrameAddress(-20)],
        };
        AnalyzeFoldedBlocks(f, entry, [first, second], caller,
            [new Block(0) { End = 0x30, Statements = [createUnprom, unknownBefore, readUnprom, new Return(0x28)] }],
            createUnprom, out var unpromUnknown, out _, out _);
        check.True(unpromUnknown.Method is null && unpromUnknown.SurvivingCandidates?.Count == 2,
            "未知调用收到更低帧偏移地址时不得按 1 字节宽度假设未触及目标槽");
    }

    private static void ParameterTightnessAndTiers(Assertions check)
    {
        var f = BuildFixture();
        const ulong entry = 0x4e00;
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        var baseType = f.AddType("A.dll", "ParamBase", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var midType = f.AddType("Z.dll", "ParamMid", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        midType.BaseType = new DefinitionRef(baseType, []);
        var otherClass = f.AddType("Z.dll", "OtherClass", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var caller = f.AddMethod(baseType, "Caller", shared, f.Void, 0x06000001,
            f.Param("x", new DefinitionRef(midType, [])));

        // 1) 形参贴合：Z.dll 的窄形参 (ParamMid) 排在 A.dll 的宽形参 (ParamBase) 前面，但仍封顶。
        var wide = f.AddMethod(baseType, "Wide", shared, f.Void, 0x06000002, f.Param("p", new DefinitionRef(baseType, [])));
        var narrow = f.AddMethod(midType, "Narrow", shared, f.Void, 0x06000003, f.Param("p", new DefinitionRef(midType, [])));
        var call1 = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        };
        AnalyzeFoldedBlocks(f, entry, [wide, narrow], caller,
            [new Block(0) { End = 0x20, Statements = [call1, new Return(0x14)] }], call1, out _, out var tightOracle, out var tightShapes);
        var tightFinal = tightOracle.ResolveWithFoldedTieBreak(call1);
        var tightRes = tightFinal.At(0x10, entry, tightShapes.Of(call1).EntryCandidates);
        check.True(tightFinal.Method?.Method == narrow && tightFinal.FoldedAmbiguous
            && tightFinal.Tier == "封顶" && tightRes.Tier == "封顶" && tightRes.Layer2Rule == "形参贴合",
            "形参声明类型更贴合的候选排在前面并保持跨类封顶");

        // 2) 纯别名：同声明类型、同静态性、同签名、均不可重写、均可访问 -> 不封顶。
        var aliasA = f.AddMethod(otherClass, "AliasA", shared, f.Void, 0x06000010, f.Param("p", new DefinitionRef(midType, [])));
        var aliasB = f.AddMethod(otherClass, "AliasB", shared, f.Void, 0x06000011, f.Param("p", new DefinitionRef(midType, [])));
        AnalyzeFoldedBlocks(f, entry, [aliasB, aliasA], caller,
            [new Block(0) { End = 0x20, Statements = [call1, new Return(0x14)] }], call1, out var aliasBase, out var aliasOracle, out var aliasShapes);
        var aliasFinal = aliasOracle.ResolveWithFoldedTieBreak(call1);
        var aliasRes = aliasFinal.At(0x10, entry, aliasShapes.Of(call1).EntryCandidates);
        check.True(aliasBase.Tier == "纯别名" && aliasFinal.Method?.Method == aliasA
            && !aliasFinal.FoldedAmbiguous && aliasRes.Tier == "纯别名" && aliasRes.Layer2Rule == "程序集与token",
            "纯别名候选不封顶，挑中项由第二层次序决定");

        // 2b) 纯别名反例：ref/out/in 修饰不同或泛型方法实参不同，均不得视为纯别名（保持封顶）。
        var isReadOnlyType = new TypeDef
        {
            Index = -1, Assembly = "mscorlib.dll", Namespace = "System.Runtime.CompilerServices",
            Name = "IsReadOnlyAttribute", Token = 0x02009999,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = false, IsEnum = false,
        };
        var isReadOnlyCtor = new MethodDef
        {
            Index = -1, Owner = isReadOnlyType, Name = ".ctor", Token = 0x06009999,
            Attributes = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
            ImplAttributes = 0, Slot = -1,
        };
        var isReadOnlyAttr = new CustomAttributeDef(isReadOnlyCtor, [], [], []);
        var byRefInt = new ByRefRef(f.Int32);
        var byRefCaller = f.AddMethod(otherClass, "ByRefCaller", shared, f.Void, 0x06000012,
            new ParameterDef("p", byRefInt, ParameterAttributes.None, null, false));
        var refMethod = f.AddMethod(otherClass, "ByRefRef", shared, f.Void, 0x06000013,
            new ParameterDef("p", byRefInt, ParameterAttributes.None, null, false));
        var outMethod = f.AddMethod(otherClass, "ByRefOut", shared, f.Void, 0x06000014,
            new ParameterDef("p", byRefInt, ParameterAttributes.Out, null, false));
        var inMethod = f.AddMethod(otherClass, "ByRefIn", shared, f.Void, 0x06000015,
            new ParameterDef("p", byRefInt, ParameterAttributes.In, null, false) { CustomAttributes = [isReadOnlyAttr] });
        var refCall = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        };
        AnalyzeFoldedBlocks(f, entry, [refMethod, outMethod], byRefCaller,
            [new Block(0) { End = 0x20, Statements = [refCall, new Return(0x14)] }], refCall, out var refOutBase, out _, out _);
        check.True(refOutBase.Tier == "封顶",
            "ref 与 out 形参不同时不得视为纯别名");
        AnalyzeFoldedBlocks(f, entry, [refMethod, inMethod], byRefCaller,
            [new Block(0) { End = 0x20, Statements = [refCall, new Return(0x14)] }], refCall, out var refInBase, out _, out _);
        check.True(refInBase.Tier == "封顶",
            "ref 与 in 形参不同时不得视为纯别名");

        var genMethodA = f.AddMethod(otherClass, "GenA", shared, f.Void, 0x06000016, f.Param("p", new DefinitionRef(midType, [])));
        genMethodA.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None }];
        var genMethodB = f.AddMethod(otherClass, "GenB", shared, f.Void, 0x06000017, f.Param("p", new DefinitionRef(midType, [])));
        genMethodB.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None }];
        AnalyzeFoldedMethodRefs(f, entry, [new(genMethodA, [], [f.Int32]), new(genMethodB, [], [f.Int64])], caller,
            [new Block(0) { End = 0x20, Statements = [call1, new Return(0x14)] }], call1, out var genAliasBase, out _, out _);
        check.True(genAliasBase.Tier == "封顶",
            "泛型方法实参不同时不得视为纯别名");

        // 3) 跨类同签名仍然封顶。
        var crossA = f.AddMethod(baseType, "SameSig", shared, f.Void, 0x06000020, f.Param("p", new DefinitionRef(midType, [])));
        var crossB = f.AddMethod(otherClass, "SameSig", shared, f.Void, 0x06000021, f.Param("p", new DefinitionRef(midType, [])));
        AnalyzeFoldedBlocks(f, entry, [crossA, crossB], caller,
            [new Block(0) { End = 0x20, Statements = [call1, new Return(0x14)] }], call1, out _, out var crossOracle, out _);
        var crossFinal = crossOracle.ResolveWithFoldedTieBreak(call1);
        check.True(crossFinal.FoldedAmbiguous && crossFinal.Tier == "封顶",
            "跨类同签名候选仍然封顶");

        // 4) 静态与实例混杂仍然封顶（接收者为 this 时双方均通过派发过滤）。
        var inst = f.AddMethod(midType, "SameInstance", MethodAttributes.Public, f.Void, 0x06000030);
        var stat = f.AddMethod(midType, "SameStatic", shared, f.Void, 0x06000031, f.Param("p", new DefinitionRef(midType, [])));
        var instCaller = f.AddMethod(midType, "SelfCaller", MethodAttributes.Public, f.Void, 0x06000032);
        var selfCall = call1 with { Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64)] };
        AnalyzeFoldedBlocks(f, entry, [inst, stat], instCaller,
            [new Block(0) { End = 0x20, Statements = [selfCall, new Return(0x14)] }], selfCall, out _, out var mixOracle, out _);
        var mixFinal = mixOracle.ResolveWithFoldedTieBreak(selfCall);
        check.True(mixFinal.FoldedAmbiguous && mixFinal.Tier == "封顶",
            "静态与实例候选混杂仍然封顶");

        // 5) 一个方法两处折叠：一处纯别名 + 一处封顶 -> 整个方法封顶；两处均为纯别名 -> 整个方法不封顶。
        const ulong eAlias = 0x4f00;
        const ulong eCross = 0x4f10;
        var cFirst = new Call(0x10, CallKind.Direct, Expr.C(eAlias, 64))
        {
            Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        };
        var cSecond = new Call(0x20, CallKind.Direct, Expr.C(eCross, 64))
        {
            Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        };
        var fn = new MachineFunction
        {
            Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default),
            Blocks = [new Block(0) { End = 0x30, Statements = [cFirst, cSecond, new Return(0x24)] }],
        };
        fn.Renumber();
        var mixedFacts = f.BuildFacts(new()
        {
            [eAlias] = [new(aliasA, [], []), new(aliasB, [], [])],
            [eCross] = [new(crossA, [], []), new(crossB, [], [])],
        });
        var callerRef = new MethodRef(caller, [], []);
        var env = new MethodEnvironment(callerRef, mixedFacts.Abi.Machine(callerRef, out _)!, new CallShapes(mixedFacts, mixedFacts.Abi, (_, _) => false));
        var values = ValueModel.Build(fn, env);
        var oracle = new TypeOracle(f.Types, mixedFacts, callerRef, env.Shape, values);
        var b1 = oracle.ResolveWithFoldedTieBreak(cFirst);
        var b2 = oracle.ResolveWithFoldedTieBreak(cSecond);
        var fnMixed = new MachineFunction
        {
            Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default),
            Blocks = [new Block(0) { End = 0x30, Statements = [cFirst with { Resolved = b1.Method }, cSecond with { Resolved = b2.Method }, new Return(0x24)] }],
        };
        fnMixed.Renumber();
        var valuesMixed = ValueModel.Build(fnMixed, env);
        var analysisMixed = new MethodAnalysis(callerRef, 0, env.Signature, fnMixed, new(), new([]), valuesMixed)
        {
            Environment = env,
            FoldedCalls = new Dictionary<CallSite, CallBinding> { [cFirst.Site] = b1, [cSecond.Site] = b2 },
        };
        var loweredMixed = MethodDecompiler.Lower(analysisMixed, f.Types, mixedFacts, _ => null, _ => null);
        check.True(loweredMixed.HasAmbiguousFoldedCall && !b1.FoldedAmbiguous && b2.FoldedAmbiguous,
            "一个方法内有一处纯别名和一处封顶时整个方法封顶");

        var aliasOnlyFacts = f.BuildFacts(new()
        {
            [eAlias] = [new(aliasA, [], []), new(aliasB, [], [])],
            [eCross] = [new(aliasA, [], []), new(aliasB, [], [])],
        });
        var envAlias = new MethodEnvironment(callerRef, aliasOnlyFacts.Abi.Machine(callerRef, out _)!, new CallShapes(aliasOnlyFacts, aliasOnlyFacts.Abi, (_, _) => false));
        var oracleAlias = new TypeOracle(f.Types, aliasOnlyFacts, callerRef, envAlias.Shape, values);
        var ab1 = oracleAlias.ResolveWithFoldedTieBreak(cFirst);
        var ab2 = oracleAlias.ResolveWithFoldedTieBreak(cSecond);
        var fnAlias = new MachineFunction
        {
            Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default),
            Blocks = [new Block(0) { End = 0x30, Statements = [cFirst with { Resolved = ab1.Method }, cSecond with { Resolved = ab2.Method }, new Return(0x24)] }],
        };
        fnAlias.Renumber();
        var valuesAlias = ValueModel.Build(fnAlias, envAlias);
        var analysisAlias = new MethodAnalysis(callerRef, 0, envAlias.Signature, fnAlias, new(), new([]), valuesAlias)
        {
            Environment = envAlias,
            FoldedCalls = new Dictionary<CallSite, CallBinding>
            {
                [cFirst.Site] = ab1,
                [cSecond.Site] = ab2,
            },
        };
        var loweredAlias = MethodDecompiler.Lower(analysisAlias, f.Types, aliasOnlyFacts, _ => null, _ => null);
        check.True(!loweredAlias.HasAmbiguousFoldedCall && !ab1.FoldedAmbiguous && !ab2.FoldedAmbiguous,
            "一个方法内所有折叠调用点均为纯别名时整个方法不封顶");
    }

    /// <summary>共享泛型的构造只登记了共享实例：分配的是另一个实例时，它同样完成对象初始化，之后的调用才能把这个对象当实参。</summary>
    private static void SharedConstructorInitializes(Assertions check)
    {
        const MethodAttributes ctor = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        const MethodAttributes instance = MethodAttributes.Public;
        const ulong constructor = 0x5000, entry = 0x5100;
        var f = BuildFixture();
        TypeDef Generic(string name, TypeRef? baseType = null)
        {
            var type = f.AddType("Z.dll", name, TypeAttributes.Public);
            type.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
            if (baseType is not null) type.BaseType = baseType;
            return type;
        }
        var element = new DefinitionRef(f.AddType("Z.dll", "Element", TypeAttributes.Public), []);
        var box = Generic("Box");
        var other = Generic("Other");
        TypeRef Box(TypeRef argument) => new DefinitionRef(box, [argument]);
        var derived = new DefinitionRef(f.AddType("Z.dll", "DerivedBox", TypeAttributes.Public), []);
        derived.Definition.BaseType = Box(element);
        var boxCtor = f.AddMethod(box, ".ctor", ctor, f.Void, 0x06000001);
        var otherCtor = f.AddMethod(other, ".ctor", ctor, f.Void, 0x06000002);
        // 两个不同定义共用一个入口：都要求接收者已经构造完成。
        var clear = f.AddMethod(box, "Clear", instance, f.Void, 0x06000003);
        var reset = f.AddMethod(f.AddType("Z.dll", "Unrelated", TypeAttributes.Public), "Reset", instance, f.Void, 0x06000004);
        var caller = f.AddMethod(reset.Owner, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000005);

        CallBinding After(TypeRef allocated, MethodRef registered, MethodRef? named = null, bool construct = true, TypeRef? used = null)
        {
            var result = new Variable(Storage.Gpr(0), 1);
            Call Invoke(ulong address, ulong target, Expr info) => new(address, CallKind.Direct, Expr.C(target, 64))
            {
                Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(result, 64), info],
            };
            var allocate = new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.NewObject, allocated), Results = [Storage.Gpr(0)], Defines = [result] };
            var use = Invoke(0x28, entry, Expr.C(0, 64));
            var block = new Block(0) { End = 0x40, Statements = [allocate,
                .. construct ? new Stmt[] { Invoke(0x20, constructor, named is null ? Expr.C(0, 64) : new Symbol(SymbolKind.Method, named)) } : [], use, new Return(0x2c)] };
            AnalyzeFoldedMethodRefs(f, entry, [new(clear, [used ?? f.Object], []), new(reset, [], [])], caller, [block], use, out var binding, out _, out _,
                others: new() { [constructor] = [registered] });
            return binding;
        }
        bool Initialized(CallBinding binding) => binding.Method?.Method == clear;
        var shared = new MethodRef(boxCtor, [f.Object], []);

        check.True(Initialized(After(Box(f.Object), shared)), "分配类型与登记实例相同时构造完成初始化");
        check.True(Initialized(After(Box(element), shared)), "分配的是引用类型的另一个实例，登记的是共享实例：同一定义的构造完成初始化");
        check.True(Initialized(After(derived, shared)), "分配类型的基类是同一定义的另一个实例时，基类构造也算初始化");
        check.True(Initialized(After(Box(element), shared, named: new(boxCtor, [element], []))), "MethodInfo 指名的实例就是分配类型时完成初始化");
        check.True(!Initialized(After(Box(element), shared, construct: false)), "反例：没有构造调用时对象未初始化");
        check.True(Initialized(After(Box(f.Int32), new(boxCtor, [f.Int32], []), used: f.Int32)), "值类型实例有自己登记的构造时完成初始化");
        var placeholder = new DefinitionRef(f.AddType("mscorlib.dll", "__Il2CppFullySharedGenericType", TypeAttributes.Public, ns: "Unity.IL2CPP.Metadata"), []);
        check.True(Initialized(After(Box(f.Int32), new(boxCtor, [placeholder], []), used: f.Int32)), "完全共享的构造以占位类型登记，值类型实例也由它初始化");
        check.True(!Initialized(After(Box(f.Int32), shared, used: f.Int32)), "反例：值类型实例不能执行引用类型的共享代码，构造不成立");
        check.True(!Initialized(After(Box(element), shared, named: new(boxCtor, [f.Types.String], []))), "反例：MethodInfo 指名了别的实例时以指名的为准，不是这个对象的构造");
        check.True(!Initialized(After(Box(element), new(otherCtor, [f.Object], []))), "反例：不在继承链上的定义不算初始化");
    }

    /// <summary>返回值只用到一段：放在寄存器里的小结构体按布局取那一段比较；经缓冲区返回时，经返回的指针读出的内容按偏移处的字段比较。</summary>
    private static void ReturnedPieces(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const ulong entry = 0x5200, integers = 0x5300, floats = 0x5400, longs = 0x5500, objects = 0x5600;
        var f = BuildFixture();
        var single = new DefinitionRef(f.Model.Types.First(t => t.Name == "Single"), []);
        var owner = f.AddType("Tests.dll", "Source", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        uint token = 0x06000100;
        DefinitionRef Struct(string name, params (TypeRef Type, int Size)[] fields)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
            var at = 0;
            var list = new List<FieldDef>();
            foreach (var (field, size) in fields) { list.Add(new FieldDef { Index = list.Count, Owner = type, Name = $"F{list.Count}", Type = field, Attributes = FieldAttributes.Public, Offset = at }); at += size; }
            type.Size = at;
            type.Fields = [.. list];
            return new DefinitionRef(type, []);
        }
        MethodDef Method(string name, TypeRef returned, params ParameterDef[] parameters) => f.AddMethod(owner, name, shared, returned, token++, parameters);
        var caller = Method("Caller", f.Void);
        var others = new Dictionary<ulong, MethodRef[]>
        {
            [integers] = [new(Method("TakeInteger", f.Void, f.Param("value", f.Int32)), [], [])], [floats] = [new(Method("TakeFloat", f.Void, f.Param("value", single)), [], [])],
            [longs] = [new(Method("TakeLong", f.Void, f.Param("value", f.Int64)), [], [])], [objects] = [new(Method("TakeObject", f.Void, f.Param("value", f.Object)), [], [])],
        };
        var win64 = new Win64ManagedAbi(new TestLayouts(), TargetDataLayout.PeX64, X64Machine.CreateWin64Convention());

        // 目标返回后，把返回寄存器（或经它读出的内容）的 [low, low + width) 位交给参数类型已知的方法。
        MethodDef? Chosen(MethodDef[] candidates, IManagedAbi? abi, int low, int width, ulong consumer, long? offset = null, int? loaded = null, Func<Variable, Stmt>? extra = null)
        {
            var convention = (abi ?? f.BuildFacts([]).Abi).Convention;
            var result = new Variable(convention.IntegerResults[0], 1);
            var call = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
            {
                Sources = [convention.IntegerArguments[0], convention.IntegerArguments[1]],
                Arguments = [offset is null ? Expr.C(0, 64) : new FrameAddress(-64), Expr.C(0, 64)], Results = [convention.IntegerResults[0]], Defines = [result],
            };
            var statements = new List<Stmt> { call };
            var value = result;
            if (extra is not null) statements.Add(extra(result));
            if (offset is { } at)
            {
                value = new Variable(Storage.Temp(5) with { StackWidth = loaded ?? 64 }, 1);
                statements.Add(new Define(0x14, value, new Load(at == 0 ? new Use(result, 64) : new Binary(BinOp.Add, new Use(result, 64), Expr.C((ulong)at, 64), 64), loaded ?? 64)));
            }
            Expr piece = low == 0 && width == value.Width ? new Use(value, value.Width) : new Extract(new Use(value, value.Width), low, width);
            if (consumer == 0) statements.Add(new Store(0x18, new FrameAddress(-128), piece));
            var target = consumer == floats ? convention.FloatArguments[0] : convention.IntegerArguments[0];
            var info = convention.IntegerArguments[consumer == floats && !convention.PositionalSlots ? 0 : 1];
            if (consumer != 0) statements.Add(new Call(0x18, CallKind.Direct, Expr.C(consumer, 64)) { Sources = [target, info], Arguments = [piece.Width < 64 ? new Ir.Convert(ConvKind.ZeroExtend, piece, 64) : piece, Expr.C(0, 64)] });
            statements.Add(new Return(0x1c));
            var block = new Block(0) { End = 0x40, Statements = [.. statements] };
            AnalyzeFoldedMethodRefs(f, entry, candidates.Select(c => new MethodRef(c, [], [])).ToArray(), caller, [block], call, out var binding, out _, out _, others: others, abi: abi);
            return binding.Method?.Method;
        }

        var pair = Method("Pair", Struct("IntPair", (f.Int32, 4), (f.Int32, 4)));
        var mixed = Method("Mixed", Struct("IntFloat", (f.Int32, 4), (single, 4)));
        var packed = Method("Packed", Struct("Packed", (f.Int64, 8)));
        check.True(Chosen([pair, packed], null, 0, 32, integers) == pair, "小结构体在一个寄存器里返回，只取低 32 位时与第一个字段比较");
        check.True(Chosen([pair, mixed], null, 32, 32, integers) == pair, "取高 32 位时与第二个字段比较");
        check.True(Chosen([packed, mixed], null, 32, 32, integers) is null, "反例：取到字段的一部分或类型不同的字段时不相容");
        check.True(Chosen([pair, mixed], null, 0, 64, longs) is null, "反例：整个结构体当作整数使用时按原来的规则比较");

        var small = Method("Small", Struct("TwoLongs", (f.Int64, 8), (f.Int64, 8)));
        var large = Method("Large", Struct("ThreeLongs", (f.Int64, 8), (f.Int64, 8), (f.Int64, 8)));
        var text = Method("Text", Struct("LongObjects", (f.Int64, 8), (f.Object, 8), (f.Object, 8)));
        check.True(Chosen([small, large], win64, 0, 64, longs, offset: 16) == large, "经缓冲区返回后从返回的指针读取：读取范围须在返回值之内");
        check.True(Chosen([small, large], win64, 0, 64, 0, offset: 16) == large, "读出的内容去向没有类型时，读取范围仍须在返回值之内");
        check.True(Chosen([large, text], win64, 0, 64, longs, offset: 8) == large && Chosen([large, text], win64, 0, 64, objects, offset: 8) == text, "从缓冲区读出的内容按偏移处的字段类型比较");
        Stmt NullCheck(Variable result) => new Call(0x12, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.NullCheck, null), Sources = [Storage.Temp(9)], Arguments = [new Use(result, 64)] };
        check.True(Chosen([small, large], win64, 0, 64, longs, offset: 16, extra: NullCheck) is null, "反例：返回的指针被当作对象引用使用时，经缓冲区返回的方法不相容");
    }

    private static bool AnalyzeFolded(
        Fixture f,
        ulong entry,
        MethodDef[] candidates,
        MethodDef caller,
        Stmt[] statements,
        out CallBinding binding,
        out CallShape shape)
    {
        var call = statements.OfType<Call>().First(c => c.Target is Const { Value: var v } && v == entry);
        var block = new Block(0) { End = 0x40, Statements = [.. statements] };
        var ok = AnalyzeFoldedBlocks(f, entry, candidates, caller, [block], call, out binding, out _, out var shapes);
        shape = shapes.Of(call);
        return ok;
    }

    private static bool AnalyzeFoldedBlocks(
        Fixture f,
        ulong entry,
        MethodDef[] candidates,
        MethodDef caller,
        Block[] blocks,
        Call call,
        out CallBinding binding,
        out TypeOracle oracle,
        out CallShapes shapes,
        MemoryLayout? memory = null) =>
        AnalyzeFoldedMethodRefs(f, entry, candidates.Select(c => new MethodRef(c, [], [])).ToArray(), caller, blocks, call, out binding, out oracle, out shapes, memory);

    private static bool AnalyzeFoldedMethodRefs(
        Fixture f,
        ulong entry,
        MethodRef[] candidates,
        MethodDef caller,
        Block[] blocks,
        Call call,
        out CallBinding binding,
        out TypeOracle oracle,
        out CallShapes shapes,
        MemoryLayout? memory = null,
        Dictionary<ulong, MethodRef[]>? others = null,
        IManagedAbi? abi = null)
    {
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Renumber();
        var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]>(others ?? [])
        {
            [entry] = candidates,
        }, abi);
        shapes = new CallShapes(facts, facts.Abi, (_, _) => false);
        var callerRef = new MethodRef(caller, [], []);
        var env = new MethodEnvironment(callerRef, facts.Abi.Machine(callerRef, out _)!, shapes);
        if (memory is not null) env.Layout = memory;
        var values = ValueModel.Build(function, env);
        oracle = new TypeOracle(f.Types, facts, callerRef, shapes.Of, values, memory);
        binding = oracle.Binding(call);
        return binding.Method is not null;
    }

    private static Fixture BuildFixture() => new();

    private sealed class TestValueEnv : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => null;
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    internal sealed class TestLayouts : ITypeLayouts
    {
        private readonly Dictionary<string, (int Size, int Alignment)> sizes = new(StringComparer.Ordinal)
        {
            ["Void"] = (0, 1), ["Boolean"] = (1, 1), ["Char"] = (2, 2), ["SByte"] = (1, 1), ["Byte"] = (1, 1),
            ["Int16"] = (2, 2), ["UInt16"] = (2, 2), ["Int32"] = (4, 4), ["UInt32"] = (4, 4),
            ["Int64"] = (8, 8), ["UInt64"] = (8, 8), ["Single"] = (4, 4), ["Double"] = (8, 8),
            ["IntPtr"] = (8, 8), ["UIntPtr"] = (8, 8),
        };

        public TypeLayout? Of(DefinitionRef type)
        {
            if (type.Definition.Size <= 0) return null;
            var size = TypeLayout.ObjectHeaderSize + type.Definition.Size;
            return new TypeLayout
            {
                Type = type, InstanceSize = size, ActualSize = size, MinimumAlignment = SizeAndAlignment(type).Alignment,
                Fields = type.Definition.Fields.Where(f => !f.IsStatic).Select(f => new FieldSlot(f, f.Type, TypeLayout.ObjectHeaderSize + f.Offset)).ToArray(),
                HasReferences = type.Definition.Fields.Any(f => ManagedTypes.IsReferenceType(f.Type)),
                Statics = type.Definition.Fields.Where(f => f.IsStatic).Select(f => new FieldSlot(f, f.Type, f.Offset)).ToArray(),
                StaticSize = type.Definition.Fields.Where(f => f.IsStatic).Sum(f => SizeAndAlignment(f.Type).Size), ThreadStatics = [], FromMetadata = true,
            };
        }

        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => TrySizeAndAlignment(type) ?? (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) =>
            type is DefinitionRef { Definition.IsEnum: true } ? (4, 4) :
            type is DefinitionRef { Definition: { IsValueType: true, Size: > 0 } t } ? (t.Size, SizeAndAlignment(t.Fields[0].Type).Alignment) :
            type is DefinitionRef d && sizes.TryGetValue(d.Definition.Name, out var s) ? s : (8, 8);
    }

    internal sealed class Fixture
    {
        private readonly ProgramModel baseModel;
        private readonly List<TypeDef> types;
        private readonly List<MethodDef> methods;
        private readonly Dictionary<string, AssemblyDef> assemblies;

        public Fixture()
        {
            var built = RuleCheckModel.Build(false);
            baseModel = built.Model;
            types = baseModel.Types.ToList();
            methods = baseModel.Methods.ToList();
            assemblies = baseModel.Assemblies.ToDictionary(a => a.Name, StringComparer.Ordinal);
            Void = new PrimitiveRef("void");
            Byte = new DefinitionRef(types.First(t => t.Name == "Byte"), []);
            Int32 = new DefinitionRef(types.First(t => t.Name == "Int32"), []);
            Int64 = new DefinitionRef(types.First(t => t.Name == "Int64"), []);
            Object = new DefinitionRef(types.First(t => t.Name == "Object"), []);
            Model = baseModel;
            Types = new ManagedTypes(Model, new TestLayouts());
        }

        public TypeRef Void { get; }
        public TypeRef Byte { get; }
        public TypeRef Int32 { get; }
        public TypeRef Int64 { get; }
        public TypeRef Object { get; }
        public ProgramModel Model { get; private set; }
        public ManagedTypes Types { get; private set; }

        public TypeDef AddType(string assembly, string name, TypeAttributes attributes, bool isEnum = false, bool valueType = false, string ns = "Tests", bool sized = false)
        {
            if (!assemblies.TryGetValue(assembly, out var asm))
            {
                asm = new AssemblyDef
                {
                    Name = assembly, AssemblyName = Path.GetFileNameWithoutExtension(assembly),
                    Version = new Version(1, 0, 0, 0), Culture = "", PublicKey = [], Types = [],
                };
                assemblies[assembly] = asm;
            }
            var type = new TypeDef
            {
                Index = types.Count, Assembly = assembly, Namespace = ns, Name = name, Token = 0x02000001u + (uint)types.Count,
                Attributes = attributes, IsValueType = isEnum || valueType, IsEnum = isEnum,
                BaseType = Object, ClassSizeIsDefault = sized ? false : null,
            };
            types.Add(type);
            asm.Types = [.. asm.Types, type];
            RebuildModel();
            return type;
        }

        public MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes, TypeRef returnType, uint token, params ParameterDef[] parameters)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = token,
                Attributes = attributes, ImplAttributes = 0, Slot = -1, ReturnType = returnType, Parameters = parameters,
            };
            methods.Add(method);
            owner.Methods = [.. owner.Methods, method];
            RebuildModel();
            return method;
        }

        public ParameterDef Param(string name, TypeRef type) => new(name, type, 0, null, false);

        public ProgramFacts BuildFacts(Dictionary<ulong, MethodRef[]> entriesByAddress, IManagedAbi? abi = null)
        {
            var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
            var byAddress = entriesByAddress.ToDictionary(
                kv => kv.Key,
                kv => kv.Value.Select((m, i) => new CodeEntry(kv.Key, EntryKind.Method, m, i, null)).ToArray());
            var allEntries = byAddress.Values.SelectMany(x => x).ToArray();
            return new ProgramFacts(new BaseFacts
            {
                Model = Model,
                RuntimeLayout = layout,
                Abi = abi ?? new ManagedAbi(new TestLayouts(), layout),
                Registrations = new Registrations
                {
                    CodeRegistration = 0, MetadataRegistration = 0,
                    Entries = allEntries, ByAddress = byAddress,
                    Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(),
                    MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
                },
            });
        }

        private void RebuildModel()
        {
            Model = new ProgramModel
            {
                Image = baseModel.Image, MetadataVersion = baseModel.MetadataVersion,
                Assemblies = assemblies.Values.ToArray(), Types = types, Methods = methods, Fields = baseModel.Fields,
                RuntimeTypes = baseModel.RuntimeTypes, MethodSpecs = baseModel.MethodSpecs,
                FieldRefs = baseModel.FieldRefs, StringLiterals = baseModel.StringLiterals, Code = baseModel.Code,
            };
            Types = new ManagedTypes(Model, new TestLayouts());
        }
    }
}

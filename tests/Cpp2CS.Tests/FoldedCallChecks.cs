using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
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
            var rejected = exclude ? new Dictionary<MethodRef, ManagedBody> { [method] = Template(method)!.Body! } : null;
            return MethodDecompiler.Lower(analysis, f.Types, facts, Template, Template, rejected);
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

        // 1) 仅有纯 Class 元数据符号引用（不触发类初始化）-> NeedsInit 被淘汰，选 NoInit。
        var metaV = new Variable(Storage.Gpr(10), 1);
        var pureMetaCall = MakeCall(0x20);
        AnalyzeFolded(f, entry, [candNeeds, candClean], extCaller,
            [new Define(0x10, metaV, new Symbol(SymbolKind.Class, needsRef)), pureMetaCall, new Return(0x24)],
            out var pureMetaBinding, out _);
        check.True(pureMetaBinding.Method?.Method == candClean && pureMetaBinding.SurvivingCandidates?.Count == 1,
            "纯 Class 元数据引用不构成类初始化证据，需要类初始化的候选被淘汰");

        // 2) RunClassConstructor 出现在折叠调用之后 -> 不严格支配，NeedsInit 仍被淘汰。
        var postInitCall = MakeCall(0x10);
        AnalyzeFolded(f, entry, [candNeeds, candClean], extCaller,
            [postInitCall, new Call(0x20, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.RunClassConstructor, needsRef) }, new Return(0x24)],
            out var postInitBinding, out _);
        check.True(postInitBinding.Method?.Method == candClean && postInitBinding.SurvivingCandidates?.Count == 1,
            "折叠调用之后的 RunClassConstructor 不满足严格支配，不作为类初始化依据");

        // 3) RunClassConstructor 在前置支配块内 -> NeedsInit 与 NoInit 同时存活，按 token 决胜选 NeedsInit。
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
            && tieBroken.Method?.Method == candNeeds && tieBroken.FoldedAmbiguous,
            "前驱块严格支配的 RunClassConstructor 使有静态构造的候选存活并在决胜时按序胜出");

        // 4) 调用者本身属于 NeedsInit：入口即完成自身类初始化 -> NeedsInit 存活。
        var insideCall = MakeCall(0x20);
        AnalyzeFolded(f, entry, [candNeeds, candClean], sameOwnerCaller,
            [insideCall, new Return(0x24)], out var insideBinding, out _);
        check.True(insideBinding.Method is null && insideBinding.SurvivingCandidates?.Count == 2,
            "调用者隶属精确初始化同一类型时入口即已完成类初始化，该类型候选存活");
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
        MemoryLayout? memory = null)
    {
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Renumber();
        var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]>
        {
            [entry] = candidates.Select(c => new MethodRef(c, [], [])).ToArray(),
        });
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

    private sealed class TestLayouts : ITypeLayouts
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
            type is DefinitionRef { Definition: { Size: > 0 } t } ? (t.Size, SizeAndAlignment(t.Fields[0].Type).Alignment) :
            type is DefinitionRef d && sizes.TryGetValue(d.Definition.Name, out var s) ? s : (8, 8);
    }

    private sealed class Fixture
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

        public TypeDef AddType(string assembly, string name, TypeAttributes attributes, bool isEnum = false, bool valueType = false)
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
                Index = types.Count, Assembly = assembly, Namespace = "Tests", Name = name, Token = 0x02000001u + (uint)types.Count,
                Attributes = attributes, IsValueType = isEnum || valueType, IsEnum = isEnum,
                BaseType = Object,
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

        public ProgramFacts BuildFacts(Dictionary<ulong, MethodRef[]> entriesByAddress)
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
                Abi = new ManagedAbi(new TestLayouts(), layout),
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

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
        StackMethodInfos(check);
        MixedAbiFiltering(check);
        NarrowArgumentIdentity(check);
        NativeWordArguments(check);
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
        AddressedArguments(check);
        SlotValues(check);
        ContentOnlyRanks(check);
        NamedEntries(check);
        InstanceMethodInfo(check);
        BoxedReceivers(check);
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

    /// <summary>寄存器放不下时 MethodInfo 经栈传递：签名未知的调用由到达它的那条写入指名。</summary>
    private static void StackMethodInfos(Assertions check)
    {
        var f = BuildFixture();
        var owner = f.AddType("Tests.dll", "Stacked", TypeAttributes.Public);
        var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 };
        var type = new GenericParameterRef("T", true, 0) { Parameter = parameter };
        MethodDef Generic(string name, uint token, int plain)
        {
            var method = f.AddMethod(owner, name, MethodAttributes.Public | MethodAttributes.Static, f.Void, token,
                [f.Param("value", type), .. Enumerable.Range(0, plain).Select(i => f.Param($"p{i}", f.Int32))]);
            method.GenericParameters = [parameter];
            return method;
        }
        var (wide, twin, narrow) = (Generic("Wide", 0x06000001, 3), Generic("Twin", 0x06000002, 3), Generic("Narrow", 0x06000003, 1));
        MethodRef Of(MethodDef method, TypeRef argument) => new(method, [], [argument]);
        var (small, large) = (Of(wide, f.Int32), Of(wide, f.Int64));
        var facts = f.BuildFacts(new() { [0x4000] = [small, large], [0x4100] = [small], [0x4200] = [Of(narrow, f.Int32), Of(narrow, f.Int64)] });
        var abi = new Win64ManagedAbi(new TestLayouts(), TargetDataLayout.PeX64, X64Machine.CreateWin64Convention());
        var shapes = new CallShapes(facts, abi, (_, _) => false, _ => 0);
        const long sp = -0x68;
        var home = sp + abi.Machine(small, out _)!.MethodInfo!.Register.Index;
        Store Keep(MethodRef method, long at = 0) => new(1, new FrameAddress(home + at), new Symbol(SymbolKind.Method, method));
        Call Site(ulong target = 0x4000, Expr? pointer = null) => new(2, CallKind.Direct, Expr.C(target, 64))
        {
            Sources = [.. abi.Convention.IntegerArguments[..4]], Arguments = [.. Enumerable.Range(0, 4).Select(i => Expr.C((ulong)i, 64))], StackPointer = pointer ?? new FrameAddress(sp),
        };
        // 头块之后分两路，各自执行 left、right，再合流到调用。
        CallShape? Attached(Stmt[] head, Stmt[]? left, Stmt[]? right, Call call, bool exceptional = false, bool consumed = true)
        {
            Block Make(ulong at, Stmt[] statements) => new(at) { End = at + 16, Statements = [.. statements] };
            var last = Make(0x30, [call, new Return(0x38)]);
            List<Block> blocks = left is null || right is null ? [Make(0, head), last] : [Make(0, head), Make(0x10, left), Make(0x20, right), last];
            for (var i = 0; i + 1 < blocks.Count; i++)
                if (exceptional) MachineFunction.AttachHandler(blocks[i], last);
                else if (blocks.Count == 2 || i > 0) MachineFunction.AddEdge(blocks[i], last);
                else foreach (var arm in blocks.Skip(1).Take(2)) MachineFunction.AddEdge(blocks[0], arm);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = blocks };
            return StackMethodInfo.Attach(function, shapes.Of, abi, (entry, offset) => consumed && entry == 0x5000 && offset == home - sp) ? shapes.Of(last.Statements.OfType<Call>().Last()) : null;
        }
        CallShape? Straight(Call call, params Stmt[] head) => Attached(head, null, null, call);
        bool Names(CallShape? shape, MethodRef method) => shape is { Signature: { } signature } && CallShapes.SameShape(signature, abi.Machine(method, out _)!)
            && shape.Call.Arguments[^1] is Symbol { Value: MethodRef named } && named == method && shape.Call.Arguments.Length == 5 && shape.Call.Sources[^1].Bank == Bank.Stack;

        check.True(shapes.Of(Site()).Signature is null && Names(Straight(Site(), Keep(small)), small) && Names(Straight(Site(), Keep(large)), large),
            "共享实例宽度不同时，由栈上的 MethodInfo 指名实例并得到签名");
        check.True(Names(Attached([], [Keep(large)], [Keep(large)], Site()), large) && Names(Straight(Site(), Keep(small), Keep(large)), large), "各路径存入同一个方法，或后一次覆盖前一次时，按到达的那一个指名");
        check.True(Straight(Site(), Keep(small, at: 8)) is null, "反例：方法实体不在 MethodInfo 的位置上");
        check.True(Straight(Site(), Keep(small), new Store(1, new FrameAddress(home), Expr.C(0, 64))) is null, "反例：调用之前已被覆盖");
        check.True(Attached([], [Keep(small)], [], Site()) is null && Attached([], [Keep(small)], [Keep(large)], Site()) is null, "反例：只有一条路径存入，或两条路径存入不同的方法");
        check.True(Straight(Site(), Keep(Of(twin, f.Int32))) is null, "反例：方法实体不是这个入口登记的定义");
        var inRegister = Of(narrow, f.Int32);
        check.True(new[] { home, sp + abi.Machine(inRegister, out _)!.MethodInfo!.Register.Index }.All(at =>
            Straight(Site(0x4200), new Store(1, new FrameAddress(at), new Symbol(SymbolKind.Method, inRegister))) is null), "反例：这个方法的 MethodInfo 经寄存器传递");
        check.True(Straight(Site(0x4100), Keep(small)) is null, "签名已知的调用不改动");
        check.True(Straight(Site(pointer: new Use(new Variable(Storage.Gpr(4), 9), 64)), Keep(small)) is null, "反例：调用处的栈指针不明");
        check.True(Names(Straight(Site(0x5000), Keep(small)), small), "入口没有登记方法时，同样由 MethodInfo 指名");

        // 传出实参区由各次调用共用：留在里面的可能是给上一次调用的 MethodInfo。0x4100 的签名已知，不会改写这个槽。
        foreach (var target in new ulong[] { 0x4000, 0x5000 })
        {
            check.True(Straight(Site(target), Keep(small), Site(0x4100)) is null, "反例：写入之后先有一次已解析的调用");
            check.True(Attached([Keep(small)], [Site(0x4100)], [], Site(target)) is null, "反例：写入之后只在一臂上有别的调用，再合流到这次调用");
            check.True(Attached([Keep(small)], null, null, Site(target), exceptional: true) is null, "反例：经异常边进入，写入之后是没有正常返回的调用");
            check.True(Names(Straight(Site(target), Keep(small), Site(0x4100), Keep(small)), small)
                && Names(Attached([Keep(small), Site(0x4100)], [Keep(small)], [Keep(small)], Site(target)), small), "上一次调用之后重新写入时照常指名");
        }
        // 没有候选可核对时，方法实体可能只是普通实参（方法句柄），须由被调方的机器码证明它当作 MethodInfo 使用。
        check.True(Attached([Keep(small)], null, null, Site(0x5000), consumed: false) is null && Names(Attached([Keep(small)], null, null, Site(), consumed: false), small),
            "反例：入口没有登记方法，被调方也没有把这个输入当作 MethodInfo 使用");
        var layout = facts.RuntimeLayout;
        bool Consumes(params Stmt[] statements)
        {
            var body = new Block(0) { End = 0x40, Statements = [.. statements, new Return(0x38)] };
            return StackMethodInfo.Dereferences(new() { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [body] }, 0x28, layout, new CallMemoryEffects(shapes.Of, abi));
        }
        Variable Value(int n) => new(Storage.Temp(60 + n), 1);
        Define Input(long at = 0x28, int width = 64) => new(1, Value(0), new Load(new Binary(BinOp.Add, new FrameAddress(-0x48), Expr.C((ulong)(at + 0x48), 64), 64), width));
        Define Field(int offset, int width = 64) => new(2, Value(1), new Load(new Binary(BinOp.Add, new Use(Value(0), 64), Expr.C((ulong)offset, 64), 64), width));
        check.True(Consumes(Input(), Field(layout.MethodKlass)) && Consumes(Input(), Field(layout.MethodRgctxData)), "被调方从栈上取出 MethodInfo 并读取它的声明类或泛型上下文");
        check.True(!Consumes(Input()) && !Consumes(Input(), Field(layout.MethodName)) && !Consumes(Input(), Field(layout.MethodKlass, 32)), "反例：只取出不解引用，或读的不是这两个字段");
        check.True(!Consumes(Input(0x30), Field(layout.MethodKlass)), "反例：取的是另一个栈实参");
        check.True(!Consumes(new Store(0, new FrameAddress(0x2c), Expr.C(0, 32)), Input(), Field(layout.MethodKlass)), "反例：这个槽在函数里另有写入");
        // 编译器把实参槽复用成取地址的局部变量：读到的是被调用、内存或带下标的指针写进去的内容，不是入口时的实参。
        Expr Home() => new FrameAddress(0x28);
        Call Initialize(Expr address) => new(0, CallKind.Direct, Expr.C(0x4100, 64)) { Sources = [abi.Convention.IntegerArguments[0]], Arguments = [address] };
        Define Address(Expr value) => new(0, Value(2), value);
        Expr Shifted() => new Binary(BinOp.Add, Home(), new Use(new Variable(Storage.Gpr(3), 9), 64), 64);
        foreach (var (reused, how) in new (Stmt[], string)[]
        {
            ([Initialize(Home())], "槽的地址直接传给调用"), ([Address(Home()), Initialize(new Use(Value(2), 64))], "槽的地址经变量传给调用"),
            ([new Store(0, new Use(new Variable(Storage.Gpr(3), 9), 64), Home())], "槽的地址存进内存"), ([new Store(0, Shifted(), Expr.C(1, 64))], "带下标的指针写入"),
            ([new OrderedAccess(0, Home(), 64, MemoryOrder.Release, Expr.C(1, 64), null)], "有序访问写入"),
        })
            check.True(!Consumes([.. reused, Input(), Field(layout.MethodKlass)]), $"反例：{how}之后再读，不是入口时的实参");
        check.True(Consumes(Input(), Field(layout.MethodKlass), new Store(3, Home(), Expr.C(1, 64))), "先读出实参，之后才改写这个槽，不影响");
        check.True(!Consumes(Input(), Field(layout.MethodKlass), Initialize(Home())), "反例：槽的地址另有去处，它是取地址的局部变量");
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
            && site.Rejections.GetValueOrDefault("缺少输入") == 1,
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
        // 布局相同的两种结构体互转就是整块复制：去向的类型只用来排序，另一个构造仍然说得通，因此算证据定下而不是唯一。
        bool Second(params Stmt[] users) => Resolve(users) is { Tier: "证据定下", Layer2Rule: "内容", SurvivingCandidates: [var chosen, _] } && chosen.Method == second;
        check.True(Second(Consume(takeSecond)), "整值复制的形参类型相符的构造排在前面，不排除另一个");
        check.True(Second(Consume(takeSecond), Consume(takeSecond)), "多次整值复制的形参类型一致时照旧排序");
        check.True(Ambiguous(Consume(takeSecond, 128)), "部分复制不能确定构造类型");
        check.True(Resolve(Consume(takeSecond), Consume(takeFirst)) is { FoldedAmbiguous: true, SurvivingCandidates: [var undecided, _] } && undecided.Method == first,
            "同一整值流向相互矛盾的形参时，去向不作证");
        check.True(Second(Consume(takeSecond), Consume(takeFirst, 128)), "部分读不影响已确认的整值复制");
        var unknown = new Store(0x40, Expr.C(256, 64), new Use(output, 192));
        check.True(Second(unknown, Consume(takeSecond)), "未知存储不影响整值形参的证据");
        var copy = Consume(takeSecond);
        check.True(Second(copy, Consume(takeFirst) with { Resolved = null }), "未知签名不影响已知形参的证据");
        check.True(Second(copy with { Memory = [.. copy.Memory, new(cell.Storage, 1, 64, 0, 0, 64, false)] }),
            "同一调用的额外读取不影响整值形参");

        // 整值按 16 + 8 字节两段搬进同一个字段。
        FieldDef[] Members(TypeDef owner, params (TypeRef Type, int Offset)[] members) => [.. members.Select((m, i) => new FieldDef { Index = i, Owner = owner, Name = $"Member{i}", Type = m.Type, Attributes = FieldAttributes.Public, Offset = m.Offset })];
        var overlaid = f.AddType("Types.dll", "Union", TypeAttributes.Public | TypeAttributes.ExplicitLayout, valueType: true);
        overlaid.Size = 32;
        overlaid.Fields = Members(overlaid, (new DefinitionRef(second.Owner, []), 0), (f.Int64, 8), (f.Int64, 24));
        // 两半各 12 字节，按 16 + 8 字节搬时第二半被切开。
        var half = f.AddType("Types.dll", "Half", TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
        half.Size = 12;
        half.Fields = Members(half, (f.Int32, 0), (f.Int32, 4), (f.Int32, 8));
        void Halves(MethodDef constructor) => constructor.Owner.Fields = Members(constructor.Owner, (new DefinitionRef(half, []), 0), (new DefinitionRef(half, []), 12));
        void Thirds(MethodDef constructor) => constructor.Owner.Fields = Members(constructor.Owner, (f.Int64, 0), (f.Int64, 8), (f.Int64, 16));
        Halves(first);
        Halves(second);
        host.Size = 136;
        host.Fields = Members(host, (new DefinitionRef(first.Owner, []), 0), (new DefinitionRef(second.Owner, []), 24), (f.Int64, 48), (new DefinitionRef(overlaid, []), 56), (new DefinitionRef(second.Owner, []), 88), (f.Int64, 96));
        var mover = f.AddMethod(host, "Move", shared, f.Void, 0x06000006, f.Param("target", new DefinitionRef(host, [])), f.Param("other", new DefinitionRef(host, [])));
        const int header = TypeLayout.ObjectHeaderSize;
        static Expr At(int argument, long offset) => new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(argument), 0), 64), Expr.C((ulong)offset, 64), 64);
        Stmt Part(Expr target, int width, int source) => new Store(0x40, target, new Extract(new Use(output, 192), source, width));
        CallBinding Moved(params Stmt[] users)
        {
            var create = Create();
            AnalyzeFoldedBlocks(f, entry, candidates, mover, [new Block(0) { End = 0x80, Statements = [create, .. users, new Return(0x78)] }], create, out _, out var oracle, out _, new([cell]));
            return oracle.ResolveWithFoldedTieBreak(create);
        }
        bool Undecided(params Stmt[] users) => Moved(users) is { FoldedAmbiguous: true, SurvivingCandidates: [var chosen, _] } && chosen.Method == first;
        bool Favoured(bool settled, params Stmt[] users) => Moved(users) is { SurvivingCandidates: [var chosen, _] } moved && moved.FoldedAmbiguous == !settled && chosen.Method == second;
        check.True(Favoured(true, Part(At(0, header + 24), 128, 0), Part(At(0, header + 40), 64, 128)), "整值分两段搬进同一个字段时，声明类型是字段类型的构造排在前面");
        check.True(Undecided(Part(At(0, header + 88), 128, 0), Part(At(0, header + 104), 64, 128)), "反例：对象里有别的字段与它重叠时不提供类型证据");
        Thirds(second);
        // 每一段都由完整的字段组成时，也可能是逐个字段抄进另一种结构体：别的都分不出先后时才看它。
        Stmt[] whole = [Part(At(0, header + 24), 128, 0), Part(At(0, header + 40), 64, 128)], fields = [Part(At(0, header + 24), 64, 0), Part(At(0, header + 32), 64, 64), Part(At(0, header + 40), 64, 128)];
        check.True(Favoured(false, whole) && Favoured(false, fields), "逐个字段搬进去时，声明类型是字段类型的构造仍排在前面，但不算定下");
        Thirds(first);
        check.True(Resolve(Consume(takeFirst)) is { SurvivingCandidates: [var strong, _] } && strong.Method == first
            && Moved(Part(At(0, header), 64, 0), Part(At(0, header + 8), 64, 64), Part(At(0, header + 16), 64, 128), Consume(takeSecond)) is { SurvivingCandidates: [var passed, _] } && passed.Method == second, "反例：整值传给了形参时以形参的类型为准，逐个字段搬去的地方不算矛盾");
        Halves(first);
        Halves(second);
        check.True(Undecided(Part(At(0, header + 24), 128, 0)), "反例：只搬走一段时不提供类型证据");
        check.True(Undecided(Part(At(0, header + 24), 128, 0), Part(At(1, header + 40), 64, 128)), "反例：两段写进不同的对象时不是一次整值写入");
        check.True(Undecided(Part(At(0, header + 24), 64, 64), Part(At(0, header + 32), 64, 0), Part(At(0, header + 40), 64, 128)), "反例：各段换了次序时写入的不是原来的值");
        check.True(Undecided(Part(At(0, header + 56), 128, 0), Part(At(0, header + 72), 64, 128)), "反例：字段所在的结构体布局重叠时，同一段位另有解释，不提供类型证据");
        check.True(Undecided(Part(At(0, header + 32), 128, 0), Part(At(0, header + 48), 64, 128)), "反例：各段合起来不是一个字段时不提供类型证据");

        // 只包着一个字段的结构体，构造哪一层都是同样的位。
        var wrapper = f.AddType("Types.dll", "Wrapped", TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
        wrapper.Size = 24;
        wrapper.Fields = Members(wrapper, (new DefinitionRef(second.Owner, []), 0));
        candidates = [first, f.AddMethod(wrapper, ".ctor", ctor, f.Void, 0x0600000c, f.Param("n", f.Int32))];
        check.True(Resolve(Consume(takeSecond)) is { SurvivingCandidates: [var wrapped, _] } && wrapped.Method == candidates[1], "去向的类型只被一个字段包着时算相符");
        candidates = [first, second];
        // 栈槽的类型是从用途推断的，写进去不说明构造的类型。
        var spare = new Cell(1, LocalSpace.Frame, -96, 24, "测试");
        var takeReference = f.AddMethod(host, "TakeReference", shared, f.Void, 0x0600000d, f.Param("item", new ByRefRef(new DefinitionRef(second.Owner, []))));
        var stored = Create();
        AnalyzeFoldedBlocks(f, entry, candidates, caller, [new Block(0) { End = 0x80, Statements = [stored, new Store(0x40, new FrameAddress(-96), new Use(output, 192)),
            new Call(0x44, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(takeReference, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new FrameAddress(-96), Expr.C(0, 64)] }, new Return(0x78)] }], stored, out _, out var spared, out _, new([cell, spare]));
        check.True(spared.ResolveWithFoldedTieBreak(stored) is { SurvivingCandidates: [var unproven, _] } && unproven.Method == first, "反例：写进类型由用途推断的栈槽时不提供证据");

        var otherCell = Storage.Local(1, 192);
        var boxedType = new DefinitionRef(second.Owner, []);
        var box = new Call(0x28, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new RuntimeOp(OpKind.Box, boxedType),
            Sources = [Storage.Gpr(0), Storage.Gpr(1), otherCell],
            Arguments = [new Symbol(SymbolKind.Class, boxedType), new FrameAddress(-48), new Use(output, 192)],
            Memory = [new(otherCell, 1, 192, 0, 0, 192, false)],
        };
        check.True(Second(box, unknown), "跨槽整值装箱时，运行时指针输入的类型相符的排在前面");
        check.True(Ambiguous(box with { Memory = [new(otherCell, 1, 192, 0, 0, 128, false)] }),
            "装箱只读到值的一部分时不提供类型证据");
        check.True(Resolve(box, Consume(takeFirst)) is { FoldedAmbiguous: true, SurvivingCandidates: [var split, _] } && split.Method == first,
            "整值装箱和已知形参冲突时，去向不作证");
        check.True(Second(copy with
        {
            Sources = [Storage.Gpr(0), Storage.Gpr(1), otherCell],
            Memory = [new(otherCell, 0, 192, 0, 0, 192, false)],
        }), "原样复制到另一帧槽后仍按实参所用的 SSA 值核对");
        var alias = new Variable(otherCell, 1);
        var pass = copy with { Arguments = [copy.Arguments[0], copy.Arguments[1], new Use(alias, 192)] };
        check.True(Second(new Define(0x18, alias, new Use(output, 192)), pass), "整值经 SSA 复制传给已知形参");
        check.True(Ambiguous(new Define(0x18, alias, new Ir.Convert(ConvKind.Bitcast, new Use(output, 192), 192)), pass),
            "SSA 复制中间有重解释时不作证");
        var returned = new Return(0x74) { Pieces = [new ReturnPiece(0, new Use(output, 192))] };
        caller.ReturnType = new DefinitionRef(second.Owner, []);
        check.True(Second(returned), "原样返回的完整值，返回类型相符的构造排在前面");
        caller.ReturnType = f.Void;
        var target = new FieldDef { Index = 0, Owner = host, Name = "Target", Attributes = FieldAttributes.Public | FieldAttributes.Static,
            Type = new DefinitionRef(second.Owner, []), Offset = 0 };
        host.Size = TypeLayout.ObjectHeaderSize;
        host.Fields = [target];
        var store = new Store(0x30, new Symbol(SymbolKind.StaticFields, new DefinitionRef(host, [])), new Use(output, 192));
        check.True(Second(store), "整值流向有声明类型的字段时，类型相符的构造排在前面");
        check.True(Ambiguous(copy with { Arguments = [copy.Arguments[0], copy.Arguments[1],
            new Ir.Convert(ConvKind.Bitcast, new Use(output, 192), 192)] }), "同宽重解释不能提供构造类型证据");
        // 下游签名到决胜后才可知：去向一致就按它改选构造；去向互相矛盾时留洞，不靠跨类型逐字段复制消除差异。
        var tied = Resolve(copy with { Resolved = null });
        MethodRecoveryResult Late(params Stmt[] users)
        {
            var selected = Create() with { Resolved = tied.Method };
            var consumer = new MethodRef(caller, [], []);
            var function = new MachineFunction
            {
                Entry = 0, Range = new(0, 0x80, CodeRegion.Managed, default),
                Blocks = [new Block(0) { End = 0x80, Statements = [selected, .. users, new Return(0x78)] }],
            };
            function.Renumber();
            var facts = f.BuildFacts(new() { [entry] = candidates.Select(m => new MethodRef(m, [], [])).ToArray() });
            var env = new MethodEnvironment(consumer, facts.Abi.Machine(consumer, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false))
                { Layout = new([cell]) };
            var analysis = new MethodAnalysis(consumer, 0, env.Signature, function, new(), env.Layout, ValueModel.Build(function, env))
            {
                Environment = env, FoldedCalls = new Dictionary<CallSite, CallBinding> { [selected.Site] = tied },
            };
            return MethodDecompiler.Lower(analysis, f.Types, facts, _ => null, _ => null);
        }
        check.True(tied is { FoldedAmbiguous: true, Method.Method: var guessed } && guessed == first
            && Late(copy) is { HasAmbiguousFoldedCall: false, Body: not null, Calls: [{ Tier: "证据定下", Selected.Method: var reselected }] } && reselected == second, "下降时才看得出去向的，按去向改选构造");
        check.True(Late(copy, Consume(takeFirst)) is { Body: null } late && late.Holes.Any(h => h.Reason.Contains("折叠决胜后的")), "反例：去向互相矛盾时留洞");

        var union = Constructor("Union", 0x06000006, overlap: true);
        candidates = [first, union];
        var takeUnion = f.AddMethod(host, "TakeUnion", shared, f.Void, 0x06000007, f.Param("value", new DefinitionRef(union.Owner, [])));
        check.True(Ambiguous(Consume(takeUnion)), "整值复制涉及重叠布局时保留构造歧义");
        check.True(Ambiguous(Consume(takeFirst), Consume(takeSecond)), "已知用途矛盾时不能单独留下布局不明的候选");
        var alternate = f.AddMethod(second.Owner, ".ctor", ctor, f.Void, 0x06000008, f.Param("n", f.Types.UInt32));
        candidates = [first, second, alternate];
        check.True(Resolve(Consume(takeSecond)) is { FoldedAmbiguous: true, SurvivingCandidates: [var a, var b, var c] }
            && a.Method == second && b.Method == alternate && c.Method == first, "整值用途相符的有几个时按固定次序选");
        var third = Constructor("Third", 0x06000009);
        var takeThird = f.AddMethod(host, "TakeThird", shared, f.Void, 0x0600000a, f.Param("item", new DefinitionRef(third.Owner, [])));
        check.True(Resolve(Consume(takeThird)) is { FoldedAmbiguous: true, SurvivingCandidates.Count: 3 },
            "整值用途与所有候选都不同时，说明中间转换过类型，仍按固定次序选");
        // 只剩一个构造时，去向的类型不否决它。
        candidates = [first, f.AddMethod(host, "Unrelated", shared, f.Void, 0x0600000b, f.Param("item", f.Object), f.Param("n", f.Int32))];
        check.True(Resolve(Consume(takeSecond)) is { FoldedAmbiguous: false, Method.Method: var only } && only == first, "去向的类型不否决唯一的构造");
    }

    /// <summary>整数、IntPtr 和指针互转不留下机器码：没有原样相符的候选时才考虑，排在包成结构体的前面，但不算唯一。</summary>
    private static void NativeWordArguments(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const ulong entry = 0x4c00;
        var f = BuildFixture();
        TypeRef native = new DefinitionRef(f.Model.Types.First(t => t.Name == "IntPtr"), []);
        var host = f.AddType("A.dll", "Host", TypeAttributes.Public);
        var span = f.AddType("A.dll", "Span", TypeAttributes.Public | TypeAttributes.BeforeFieldInit, valueType: true);
        span.Size = 8;
        span.Fields = [new FieldDef { Index = 0, Owner = span, Name = "ticks", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = 0 }];
        uint token = 0x06000001;
        MethodDef Take(string name, TypeRef type) => f.AddMethod(host, name, shared, f.Void, token++, f.Param("value", type));
        var (wrapped, handle, pointer, number, item) = (Take("Wrapped", new DefinitionRef(span, [])), Take("Handle", native), Take("Pointer", new PointerRef(f.Void)), Take("Number", f.Int64), Take("Item", f.Object));
        var caller = f.AddMethod(host, "Caller", shared, f.Void, token++, f.Param("number", f.Int64), f.Param("handle", native), f.Param("place", new ByRefRef(f.Int64)));
        (MethodDef? Only, MethodDef[] Kept) Pick(int argument, params MethodDef[] candidates)
        {
            var call = new Call(0x20, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(new Variable(Storage.Gpr(argument), 0), 64), Expr.C(0, 64)] };
            AnalyzeFolded(f, entry, candidates, caller, [call, new Return(0x24)], out var binding, out _);
            return (binding.Method?.Method, [.. (binding.SurvivingCandidates ?? []).Select(c => c.Method)]);
        }
        check.True(Pick(0, wrapped, number, handle, pointer) is { Only: null, Kept: [var a, var b] } && a == wrapped && b == number, "有原样相符的候选时，不考虑要与 IntPtr 或指针互转的");
        check.True(Pick(0, wrapped, handle) is { Only: null, Kept: [var direct, var boxed] } && direct == handle && boxed == wrapped && Pick(1, number, item) is { Only: null, Kept: [var back] } && back == number,
            "没有原样相符的候选时，同宽整数与 IntPtr 互转，排在包成结构体的前面；两种都留下，都不算唯一");
        // 原样相符的候选因为缺少类初始化依据出局：说明目标可能就是它，不能改认互转的。
        var lazy = f.AddType("A.dll", "Lazy", TypeAttributes.Public);
        f.AddMethod(lazy, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, token++);
        var guarded = f.AddMethod(lazy, "Guarded", shared, f.Void, token++, f.Param("value", f.Int64));
        check.True(Pick(0, guarded, handle, wrapped) is { Only: null, Kept: [var kept] } && kept == wrapped, "原样相符的候选因为依据不足出局时，也不考虑互转；剩下的只有一个也不算唯一");
        check.True(Pick(2, number, handle, item) is { Only: null, Kept: [] }, "反例：ref 不当作整数或 IntPtr");
        var (pinned, narrower) = (Take("Pinned", new PointerRef(f.Int64)), Take("Narrower", new PointerRef(f.Int32)));
        check.True(Pick(2, pinned, item) is { Only: null, Kept: [var same] } && same == pinned && Pick(2, pointer, item) is { Only: null, Kept: [var untyped] } && untyped == pointer,
            "ref T 经 fixed 当作 T* 或 void*，留下但不算唯一");
        check.True(Pick(2, narrower, item) is { Only: null, Kept: [] }, "反例：ref T 不当作别的元素的指针");
        check.True(Pick(2, pinned, Take("Reference", new ByRefRef(f.Int64))).Only is { Name: "Reference" }, "有 ref T 的候选时，不考虑 T* 的");
        check.True(Pick(0, wrapped, item).Only == wrapped, "只能包成结构体时照旧");
        check.True(Pick(1, item, Take("Other", new DefinitionRef(host, []))) is { Only: null, Kept: [] }, "反例：IntPtr 不当作对象引用");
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

        // 乘 8 写成左移：移位后只用低 32 位时，移位前只用低 29 位。
        (int Kept, bool Wide) Shifted(BinOp op, ulong by, int used)
        {
            var shiftedCall = MakeRetCall();
            var shiftedOut = new Variable(Storage.Gpr(1), 1);
            AnalyzeFolded(f, retEntry, [retByte, retInt], caller, [shiftedCall, new Define(0x14, shiftedOut, new Ir.Convert(ConvKind.ZeroExtend, new Ir.Convert(ConvKind.Truncate, new Binary(op, new Use(r0, 64), Expr.C(by, 64), 64), used), 64)),
                new Return(0x18) { Value = new Use(shiftedOut, 64) }], out var shiftedBinding, out _);
            return (shiftedBinding.SurvivingCandidates?.Count ?? 0, (shiftedBinding.SurvivingCandidates ?? []).Any(c => c.Method == retInt));
        }
        check.Equal(((1, true), (1, true), (0, false)), (Shifted(BinOp.Shl, 3, 32), Shifted(BinOp.Shl, 32, 64), Shifted(BinOp.LShr, 3, 32)), "移位前后用到的位数相应换算：左移少用高位，右移多用高位");

        // 返回值写进结构体单元里的一个字段，单元超出 128 位：只算写进去的那几位。
        MethodDef[] Stored(int cell, int bits)
        {
            var storedCall = MakeRetCall();
            var whole = new Variable(new Storage(Bank.Local, 0, cell), 1);
            Expr part = bits == 64 ? new Use(r0, 64) : new Ir.Convert(ConvKind.Truncate, new Use(r0, 64), bits);
            AnalyzeFolded(f, retEntry, [retByte, retInt], caller, [storedCall, new Define(0x14, whole, new Insert(new Unknown("原来的内容", cell, UnknownKind.Undefined), part, 64)),
                new Store(0x18, new FrameAddress(-0x100), new Use(whole, cell)), new Return(0x1c)], out var storedBinding, out _);
            return [.. (storedBinding.SurvivingCandidates ?? []).Select(c => c.Method)];
        }
        check.True(Stored(256, 8).Length == 2, "单元 256 位、写进 8 位：窄返回候选 Byte 保留存活");
        check.True(Stored(160, 32) is [var ofField] && ofField == retInt, "单元 160 位、写进 32 位：Int32 保留存活，Byte 淘汰");
        check.True(Stored(256, 64) is [], "反例：写进去的是全部 64 位");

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
        // 5) 同名而形参更贴合本来算证据；自己也不可访问、只因别的都不可访问才留下的，不算。
        CallBinding Overloads(MethodAttributes access, uint token)
        {
            var wide = f.AddMethod(baseType, "Overload", access | MethodAttributes.Static, f.Void, token, f.Param("p", new DefinitionRef(baseType, [])));
            var narrow = f.AddMethod(baseType, "Overload", access | MethodAttributes.Static, f.Void, token + 1, f.Param("p", new DefinitionRef(derived, [])));
            AnalyzeFolded(f, entry, [wide, narrow], caller, [MakeCall(0x10, argDerived), new Return(0x14)], out var binding, out _);
            return binding with { SurvivingCandidates = binding.SurvivingCandidates is [var first, ..] && first.Method == narrow ? binding.SurvivingCandidates : null };
        }
        check.True(Overloads(MethodAttributes.Public, 0x06000021) is { Tier: "证据定下", SurvivingCandidates: not null }, "可以访问的两个重载，形参更贴合的算证据定下");
        check.True(Overloads(MethodAttributes.Private, 0x06000023) is { Tier: "封顶", SurvivingCandidates: not null }, "反例：靠访问权限保底留下的一律封顶");

        // 6) 值类型显式实现的接口方法是私有的，源码经接口调用：按接口方法看可访问。没有实现接口的私有方法照旧排除。
        foreach (var implements in new[] { true, false })
        {
            var contract = f.AddType("A.dll", "ICursor" + implements, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
            f.AddMethod(contract, "Close", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, f.Void, 0x06000031, 0, 0, []);
            var cursor = f.AddType("A.dll", "Cursor" + implements, TypeAttributes.Public, valueType: true);
            var close = f.AddMethod(cursor, "ICursor.Close", MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final, f.Void, 0x06000032);
            cursor.VTable = [new MethodRef(close, [], [])];
            if (implements) cursor.InterfaceOffsets = [(new DefinitionRef(contract, []), 0)];
            var reference = new ByRefRef(new DefinitionRef(cursor, []));
            var secret = f.AddMethod(baseType, "Secret" + implements, MethodAttributes.Private | MethodAttributes.Static, f.Void, 0x06000033, f.Param("c", reference));
            var user = f.AddMethod(other, "Use" + implements, MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000034, f.Param("c", reference));
            AnalyzeFolded(f, entry, [secret, close], user, [MakeCall(0x10, new Use(new Variable(Storage.Gpr(0), 0), 64)), new Return(0x14)], out var closed, out _);
            check.Equal(implements, closed.Method?.Method == close && closed.Tier == "唯一", implements ? "显式实现的接口方法按接口方法看可访问" : "反例：没有实现接口的私有方法照旧不可访问");
        }
        // 经接口调用还要写出值类型自己（受约束调用的约束）：它引用不到时写不出，不能凭接口挤掉可以访问的候选。
        {
            var contract = f.AddType("A.dll", "ICursorOpen", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
            f.AddMethod(contract, "Close", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, f.Void, 0x06000041, 0, 0, []);
            var cursor = f.AddType("A.dll", "HiddenCursor", TypeAttributes.NotPublic, valueType: true);
            var close = f.AddMethod(cursor, "ICursorOpen.Close", MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final, f.Void, 0x06000042);
            cursor.VTable = [new MethodRef(close, [], [])];
            cursor.InterfaceOffsets = [(new DefinitionRef(contract, []), 0)];
            var reference = new ByRefRef(new DefinitionRef(cursor, []));
            var visible = f.AddMethod(other, "VisibleCursor", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000043, f.Param("c", reference));
            var user = f.AddMethod(other, "UseHidden", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000044, f.Param("c", reference));
            AnalyzeFolded(f, entry, [close, visible], user, [MakeCall(0x10, new Use(new Variable(Storage.Gpr(0), 0), 64)), new Return(0x14)], out var hidden, out _);
            check.True(hidden.Method?.Method == visible && hidden.Tier == "唯一", "反例：值类型自己引用不到时，接口方法访问得到也没有用");
        }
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
        // 5) 同名而接收者更窄的，派发方式保底时也不算证据。
        var midType = f.AddType("A.dll", "OpenMid", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        midType.BaseType = new DefinitionRef(openType, []);
        var hiding = f.AddMethod(midType, virt.Name, MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot, f.Void, 0x06000011, 0, 2, []);
        midType.VTable = [MethodRef.Open(virt), MethodRef.Open(virt2), MethodRef.Open(hiding)];
        var midCaller = f.AddMethod(sealedType, "CallMid", MethodAttributes.Public, f.Void, 0x06000012, f.Param("x", new DefinitionRef(midType, [])));
        AnalyzeFolded(f, entry, [virt, hiding], midCaller, [MakeCall(paramOpen), new Return(0x14)], out var midFb, out var midFbShapes);
        check.True(midFb is { Tier: "封顶", SurvivingCandidates: [{ Method: var lead }, _] } && lead == hiding && midFb.At(0x10, entry, midFbShapes.EntryCandidates).Layer1Fallbacks is ["派发方式"],
            "反例：靠派发方式保底留下的一律封顶");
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
        check.True(promOut is { Method: null, SurvivingCandidates: [var promoted, _] } && promoted.Method == second,
            "已提升的值类型构造通过按引用传参追到下一个已知调用，类型相符的排在前面");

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
        check.True(unpromOk is { Method: null, SurvivingCandidates: [var unpromoted, _] } && unpromoted.Method == second,
            "未提升整槽等宽且无重解释时，后继已知调用的形参类型相符的排在前面");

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

        // 1) 形参贴合：Z.dll 的窄形参 (ParamMid) 比 A.dll 的宽形参 (ParamBase) 贴合，排在前面；两个同名时才算证据。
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
            "反例：形参更贴合而不同名，只用来排次序");
        var sameName = f.AddMethod(midType, wide.Name, shared, f.Void, 0x06000005, f.Param("p", new DefinitionRef(midType, [])));
        AnalyzeFoldedBlocks(f, entry, [wide, sameName], caller,
            [new Block(0) { End = 0x20, Statements = [call1, new Return(0x14)] }], call1, out _, out var namedOracle, out _);
        check.True(namedOracle.ResolveWithFoldedTieBreak(call1) is { Method.Method: var named, FoldedAmbiguous: false, Tier: "证据定下", Layer2Rule: "形参贴合" } && named == sameName,
            "同名而形参比其余候选都贴合时按证据定下");
        // 1a) 相等运算符与按 object 比较的方法折叠在一起：形参更贴合算证据。
        var pairCaller = f.AddMethod(baseType, "PairCaller", shared, f.Void, 0x06000040, f.Param("x", new DefinitionRef(midType, [])), f.Param("y", new DefinitionRef(midType, [])));
        MethodDef Pair(TypeDef owner, string name, uint token, TypeRef type, MethodAttributes extra = 0) => f.AddMethod(owner, name, shared | extra, f.Void, token, f.Param("a", type), f.Param("b", type));
        var pairCall = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
        {
            Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), new Use(new Variable(Storage.Gpr(1), 0), 64), Expr.C(0, 64)],
            Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)],
        };
        string? Compared(MethodDef expected, params MethodDef[] candidates)
        {
            AnalyzeFoldedBlocks(f, entry, candidates, pairCaller,
                [new Block(0) { End = 0x20, Statements = [pairCall, new Return(0x14)] }], pairCall, out _, out var pairOracle, out _);
            return pairOracle.ResolveWithFoldedTieBreak(pairCall) is { Method.Method: var chosen } binding && chosen == expected ? binding.Tier : null;
        }
        var midRef = new DefinitionRef(midType, []);
        var (equality, sameReference, equals) = (Pair(midType, "op_Equality", 0x06000041, midRef, MethodAttributes.SpecialName), Pair(baseType, "ReferenceEquals", 0x06000042, f.Object), Pair(baseType, "Equals", 0x06000043, f.Object));
        check.True(Compared(equality, sameReference, equals, equality) == "证据定下", "相等运算符比按 object 比较的方法贴合，按证据定下");
        var alike = Pair(midType, "AreSame", 0x06000044, midRef);
        check.True(Compared(alike, sameReference, alike) == "封顶", "反例：选中的不是运算符");
        var unmarked = Pair(midType, "op_Inequality", 0x06000045, midRef);
        check.True(Compared(unmarked, sameReference, unmarked) == "封顶", "反例：名字像运算符而没有特殊名字标志");
        check.True(Compared(equality, Pair(baseType, "Combine", 0x06000046, f.Object), equality) == "封顶", "反例：对方收 object 而不是比较方法");
        check.True(Compared(equality, Pair(baseType, "ReferenceEquals", 0x06000047, new DefinitionRef(baseType, [])), equality) == "封顶", "反例：对方的形参不是 object");
        check.True(Compared(equality, sameReference, Pair(otherClass, "op_Equality", 0x06000048, midRef, MethodAttributes.SpecialName), equality) == "封顶", "反例：另有一个同样贴合的运算符");
        // 1b) 反例：再多一个同样贴合的候选，形参只能淘汰宽的那个，剩下两个仍靠次序。
        var twin = f.AddMethod(otherClass, "Twin", shared, f.Void, 0x06000004, f.Param("p", new DefinitionRef(midType, [])));
        AnalyzeFoldedBlocks(f, entry, [wide, twin, narrow], caller,
            [new Block(0) { End = 0x20, Statements = [call1, new Return(0x14)] }], call1, out _, out var twinOracle, out _);
        check.True(twinOracle.ResolveWithFoldedTieBreak(call1) is { Method.Method: var ofTwins, FoldedAmbiguous: true, Tier: "封顶", Layer2Rule: "形参贴合>程序集与token" }
            && ofTwins == narrow, "同样贴合的不止一个时仍封顶，依据写明最后靠次序");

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
        var op = f.AddMethod(otherClass, "op_Alias", shared | MethodAttributes.SpecialName, f.Void, 0x06000018, f.Param("p", new DefinitionRef(midType, [])));
        AnalyzeFoldedBlocks(f, entry, [aliasA, aliasB, op], caller,
            [new Block(0) { End = 0x20, Statements = [call1, new Return(0x14)] }], call1, out _, out var opOracle, out _);
        check.True(opOracle.ResolveWithFoldedTieBreak(call1) is { Method.Method: var spelled, Tier: "纯别名", Layer2Rule: "别名写法" } && spelled == op,
            "同一行为的几个名字里优先写成运算符");
        var wideAlias = f.AddMethod(baseType, aliasA.Name, shared, f.Void, 0x06000019, f.Param("p", new DefinitionRef(baseType, [])));
        CallBinding Rest(MethodDef beaten)
        {
            AnalyzeFoldedBlocks(f, entry, [beaten, aliasB, aliasA], caller,
                [new Block(0) { End = 0x20, Statements = [call1, new Return(0x14)] }], call1, out _, out var restOracle, out _);
            return restOracle.ResolveWithFoldedTieBreak(call1);
        }
        check.True(Rest(wideAlias) is { Method.Method: var ofRest, FoldedAmbiguous: false, Tier: "证据定下" } && ofRest == aliasA,
            "别名之外的候选都有证据淘汰时不封顶，把握按证据算");
        check.True(Rest(wide) is { Method.Method: var ofOther, FoldedAmbiguous: true, Tier: "封顶" } && ofOther == aliasA, "反例：别名之外的候选只是不如它贴合，不同名");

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
        var genericCall = new Call(0x10, CallKind.Direct, Expr.C(entry, 64)) { Arguments = [call1.Arguments[0], UnknownInfo], Sources = call1.Sources };
        AnalyzeFoldedMethodRefs(f, entry, [new(genMethodA, [], [f.Int32]), new(genMethodB, [], [f.Int64])], caller,
            [new Block(0) { End = 0x20, Statements = [genericCall, new Return(0x14)] }], genericCall, out var genAliasBase, out _, out _);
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

        // 4b) 重写里对 this 直接调用同一个虚槽的上层实现；同类里别的虚方法、同样贴合而次序靠前，也不选它。
        const MethodAttributes overriding = MethodAttributes.Public | MethodAttributes.Virtual;
        var opened = f.AddMethod(baseType, "OnOpen", overriding | MethodAttributes.NewSlot, f.Void, 0x06000033, 0, 4, []);
        var closed = f.AddMethod(baseType, "OnClose", overriding | MethodAttributes.NewSlot, f.Void, 0x06000034, 0, 5, []);
        var closing = f.AddMethod(midType, "OnClose", overriding, f.Void, 0x06000035, 0, 5, []);
        var plain = f.AddMethod(midType, "Plain", MethodAttributes.Public, f.Void, 0x06000036);
        CallBinding Upper(MethodDef from, params MethodDef[] candidates)
        {
            AnalyzeFoldedBlocks(f, entry, candidates, from,
                [new Block(0) { End = 0x20, Statements = [selfCall, new Return(0x14)] }], selfCall, out _, out var upperOracle, out _);
            return upperOracle.ResolveWithFoldedTieBreak(selfCall);
        }
        check.True(Upper(closing, opened, closed) is { Method.Method: var upper, FoldedAmbiguous: false, Tier: "证据定下", Layer2Rule: "同槽" } && upper == closed,
            "重写里直接调用同一个虚槽的上层实现算证据定下");
        check.True(Upper(plain, opened, closed) is not { FoldedAmbiguous: false, Method: not null }, "反例：调用方不是重写时没有同槽可比");
        var leaving = f.AddMethod(midType, "OnLeave", overriding | MethodAttributes.NewSlot, f.Void, 0x06000037, 0, 6, []);
        check.True(Upper(closing, leaving, closed) is { Method.Method: var kept, FoldedAmbiguous: false, Tier: "证据定下", Layer2Rule: "同槽" } && kept == closed,
            "本类另一个方法的声明类型更窄，仍取重写的上层实现");
        var hiding = f.AddMethod(midType, closed.Name, MethodAttributes.Public, f.Void, 0x06000038);
        check.True(Upper(closing, hiding, closed) is { Method.Method: var disputed, FoldedAmbiguous: true, Tier: "封顶" } && disputed == closed,
            "反例：同名而更贴合的也在候选里，两条证据互相矛盾，封顶");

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
            var use = Invoke(0x28, entry, UnknownInfo);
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

        // 派生类的构造函数里先调用基类构造，再在 this 上调用；基类是泛型实例，入口同样只登记共享实例。
        var derivedCtor = f.AddMethod(derived.Definition, ".ctor", ctor, f.Void, 0x06000006);
        bool Within(MethodRef registered, MethodRef? named = null, bool construct = true)
        {
            Call Invoke(ulong address, ulong target, Expr info) => new(address, CallKind.Direct, Expr.C(target, 64)) { Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), info] };
            var use = Invoke(0x28, entry, UnknownInfo);
            var block = new Block(0) { End = 0x40, Statements = [.. construct ? new Stmt[] { Invoke(0x20, constructor, named is null ? Expr.C(0, 64) : new Symbol(SymbolKind.Method, named)) } : [], use, new Return(0x2c)] };
            AnalyzeFoldedMethodRefs(f, entry, [new(clear, [f.Object], []), new(reset, [], [])], derivedCtor, [block], use, out var binding, out _, out _, others: new() { [constructor] = [registered] });
            return Initialized(binding);
        }
        check.True(Within(shared) && Within(shared, named: new(boxCtor, [element], [])), "基类是泛型的另一个实例：调用登记的共享构造之后，this 已经初始化");
        check.True(!Within(shared, construct: false), "反例：没有调用基类构造，this 还没有初始化");
        check.True(!Within(shared, named: new(boxCtor, [f.Types.String], [])), "反例：MethodInfo 指名了别的实例，不是这个类的基类构造");
        check.True(!Within(new(otherCtor, [f.Object], [])), "反例：不是基类的构造");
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

    /// <summary>实参是地址时，按这次调用时地址处放着的内容核对：引用加偏移指向字段，栈槽看最后写入的值，结果缓冲区不看调用前的内容。</summary>
    private static void AddressedArguments(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static, instance = MethodAttributes.Public;
        const MethodAttributes ctor = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        const ulong entry = 0x5800, known = 0x5900, make = 0x5a00, unknown = 0x5b00, takeObject = 0x5c00;
        const long slot = -64;
        var f = BuildFixture();
        uint token = 0x06000200;
        TypeDef Struct(string name, params (TypeRef Type, int Size)[] fields)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public | TypeAttributes.BeforeFieldInit, valueType: true);
            var at = 0;
            var list = new List<FieldDef>();
            foreach (var (field, size) in fields) { list.Add(new FieldDef { Index = list.Count, Owner = type, Name = $"F{list.Count}", Type = field, Attributes = FieldAttributes.Public, Offset = at }); at += size; }
            type.Size = at;
            type.Fields = [.. list];
            return type;
        }
        static TypeRef Ref(TypeDef type) => new DefinitionRef(type, []);
        MethodDef Method(TypeDef owner, string name, TypeRef? returned = null, MethodAttributes attributes = instance, params ParameterDef[] parameters) =>
            f.AddMethod(owner, name, attributes, returned ?? f.Void, token++, parameters);
        var longs = Struct("Longs", (f.Int64, 8), (f.Int64, 8));
        var objects = Struct("Objects", (f.Object, 8), (f.Object, 8));
        var half = Struct("Half", (f.Int64, 8));
        var outer = Struct("Outer", (f.Int64, 8), (Ref(longs), 16));
        var checkedType = Struct("Checked", (f.Int64, 8), (f.Int64, 8));
        var checkedOuter = Struct("CheckedOuter", (f.Int64, 8), (Ref(checkedType), 16), (Ref(Struct("CheckedWrapper", (Ref(checkedType), 16))), 16));
        var (useLongs, useObjects, useHalf, useOuter) = (Method(longs, "Use"), Method(objects, "Use"), Method(half, "Use"), Method(outer, "Use"));
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var caller = Method(host, "Caller", null, shared, f.Param("outer", new ByRefRef(Ref(outer))), f.Param("number", f.Int64), f.Param("item", f.Object),
            f.Param("longs", new ByRefRef(Ref(longs))), f.Param("pointer", new PointerRef(f.Void)), f.Param("holder", Ref(host)), f.Param("checked", new ByRefRef(Ref(checkedOuter))));
        var takeLongsRef = Method(host, "TakeLongs", null, shared, f.Param("value", new ByRefRef(Ref(longs))));
        var takeObjectsRef = Method(host, "TakeObjects", null, shared, f.Param("value", new ByRefRef(Ref(objects))));
        var outLongs = Method(host, "OutLongs", null, shared, new ParameterDef("value", new ByRefRef(Ref(longs)), ParameterAttributes.Out, null, false));
        var others = new Dictionary<ulong, MethodRef[]> { [known] = [new(takeObjectsRef, [], [])], [takeObject] = [new(Method(host, "TakeObject", null, shared, f.Param("value", f.Object)), [], [])] };
        static Expr Argument(int index) => new Use(new Variable(Storage.Gpr(index), 0), 64);
        static Expr Plus(Expr e, long offset) => new Binary(BinOp.Add, e, Expr.C(unchecked((ulong)offset), 64), 64);
        static Call Invoke(ulong at, ulong target, params Expr[] arguments) => new(at, CallKind.Direct, Expr.C(target, 64)) { Sources = [.. arguments.Select((_, i) => Storage.Gpr(i))], Arguments = arguments };
        static Stmt Write(long offset, Expr value) => new Store(0x20, new FrameAddress(offset), value);
        var layout = new MemoryLayout([new Cell(0, LocalSpace.Frame, slot, 16, "测试")]);
        MethodDef? Pick(MethodDef[] candidates, Block[] blocks, Call call, MemoryLayout? memory = null)
        {
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], caller, blocks, call, out var binding, out _, out _, memory ?? layout, others);
            return binding.Method?.Method;
        }
        MethodDef? Straight(MethodDef[] candidates, Expr address, params Stmt[] before)
        {
            var call = Invoke(0x30, entry, address, Expr.C(0, 64));
            return Pick(candidates, [new Block(0) { End = 0x40, Statements = [.. before, call, new Return(0x34)] }], call);
        }
        var frame = new FrameAddress(slot);
        // 分不出唯一的目标时，说得通的候选按把握大小排列。
        MethodDef[] Ranked(MethodDef[] candidates, Expr address, params Stmt[] before)
        {
            var call = Invoke(0x30, entry, address, Expr.C(0, 64));
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], caller, [new Block(0) { End = 0x40, Statements = [.. before, call, new Return(0x34)] }], call, out var binding, out _, out _, layout, others);
            return binding is { Method: null, Tier: "封顶", SurvivingCandidates: { } kept } ? [.. kept.Select(c => c.Method)] : [];
        }

        check.True(Straight([useLongs, useObjects], Plus(Argument(0), 8)) == useLongs, "引用加偏移指向结构体的字段时按字段的类型核对");
        check.True(Straight([useOuter, useObjects], Plus(Argument(0), 8)) is null, "反例：偏移不为零的地址不是原来引用的那个结构体");
        check.True(Straight([takeLongsRef, takeObjectsRef], Plus(Argument(0), 8)) == takeLongsRef, "传给 ref 形参的字段地址同样按字段的类型核对");

        check.True(Straight([useLongs, useObjects], frame, Write(slot, Argument(1)), Write(slot + 8, Argument(1))) == useLongs, "栈槽没有统一类型时按最后写入的各段核对字段");
        check.True(Ranked([useLongs, useHalf], frame, Write(slot, Argument(1))).SequenceEqual([useHalf, useLongs]), "有字段还没有写过的结构体排在后面");
        // 只有一个候选的入口不经过筛选，配一个按值接收整数、不可能接受地址的候选。
        var never = Method(host, "TakeNumber", null, shared, f.Param("value", f.Int64));
        check.True(Straight([takeLongsRef, never], frame, Write(slot, Argument(1))) is null && Straight([outLongs, never], frame) == outLongs, "ref 实参要有内容，out 实参不用");
        var construct = Method(longs, ".ctor", null, ctor);
        check.True(Straight([construct, never], frame) == construct, "构造写入 this，调用前可以没有内容");
        check.True(Straight([useLongs, useObjects], frame, Write(slot, Argument(1)), Write(slot + 8, Argument(1)), Write(slot, Expr.C(0, 64)), Write(slot + 8, Argument(2))) == useObjects, "反例：以最后写入的值为准，先前写入的不算");
        check.True(Straight([useLongs, useObjects], frame, Write(slot, Argument(1)), Write(slot + 8, Argument(1)), Invoke(0x28, unknown, frame)) is null, "反例：地址交给来历不明的调用之后内容不明");
        check.True(Straight([useLongs, useObjects], frame, Write(slot, Argument(1)), Write(slot + 8, Argument(1)), new Store(0x28, Argument(4), Expr.C(0, 64))) is null, "反例：经指针的写入可能落在槽里，内容不明");
        check.True(Straight([useLongs, useObjects], frame, Write(slot, Argument(1)), Write(slot + 8, Argument(1)), new Store(0x28, Plus(Argument(5), 16), Expr.C(0, 64))) == useLongs, "写到对象里不改动栈槽");
        var indexed = new Binary(BinOp.Add, frame, new Binary(BinOp.Mul, Argument(1), Expr.C(8, 64), 64), 64);
        check.True(Straight([useLongs, useObjects], frame, Write(slot, Argument(1)), Write(slot + 8, Argument(1)), new Store(0x28, indexed, Expr.C(0, 64))) is null, "反例：同一帧内下标未知的写入之后内容不明");

        var value = new Variable(Storage.Vec(0), 1);
        Stmt[] copied = [new Define(0x18, value, new Load(Argument(3), 128)), new Store(0x1c, frame, new Use(value, 128))];
        check.True(Straight([useLongs, never], frame, [Invoke(0x10, known, frame), .. copied]) == useLongs, "同一个槽先后放过不同类型的值：以调用时整个写入的值的类型为准");
        check.True(Straight([useObjects, never], frame, [Invoke(0x10, known, frame), .. copied]) is null, "反例：别处按另一种类型用过这个槽，不说明现在放着那种值");
        check.True(Straight([useLongs, never], frame, Invoke(0x10, known, frame), Write(slot, Argument(1)), Write(slot + 8, Argument(1))) is null, "反例：没有整个写入的类型时沿用单元的类型");
        var early = Invoke(0x30, entry, frame, Expr.C(0, 64));
        others[known + 0x30] = [new(takeLongsRef, [], [])];
        check.True(Pick([useLongs, never], [new Block(0) { End = 0x40, Statements = [Write(slot, Argument(1)), early, Invoke(0x34, known + 0x30, frame), new Return(0x38)] }], early) == useLongs, "单元的类型相符而看不全内容时，以单元的类型为准");

        // 唯一前驱里的写入继续有效；合流处与落地块之前的内容不明。
        MethodDef? Flow(bool merge = false, bool landing = false)
        {
            var call = Invoke(0x30, entry, frame, Expr.C(0, 64));
            var first = new Block(0) { End = 0x20, Statements = [Write(slot, Argument(1)), Write(slot + 8, Argument(1)), landing ? Invoke(0x1c, unknown) : merge ? new Branch(0x1c, new Compare(Cond.Eq, Argument(1), Expr.C(0, 64)), 0x24, 0x28) : new Jump(0x1c, 0x28)] };
            var middle = new Block(0x24) { End = 0x28, Statements = [new Jump(0x24, 0x28)] };
            var last = new Block(0x28) { End = 0x40, IsLandingPad = landing, Statements = [call, new Return(0x34)] };
            var after = new Block(0x20) { End = 0x24, Statements = [new Return(0x20)] };
            if (landing) { MachineFunction.AddEdge(first, after); MachineFunction.AttachHandler(first, last); }
            else { if (merge) { MachineFunction.AddEdge(first, middle); MachineFunction.AddEdge(middle, last); } MachineFunction.AddEdge(first, last); }
            return Pick([useLongs, useObjects], merge ? [first, middle, last] : landing ? [first, after, last] : [first, last], call);
        }
        check.True(Flow() == useLongs, "唯一前驱里的写入在后继中仍有效");
        check.True(Flow(merge: true) is null && Flow(landing: true) is null, "反例：合流处与落地块之前的内容不明");

        check.True(Straight([useLongs, useObjects], frame, Write(slot, Expr.C(0, 32)), Write(slot + 4, Expr.C(0, 32)), Write(slot + 8, Argument(1))) == useLongs, "一个字段分两段写入时算写过，不逐段比较类型");
        check.True(Ranked([useLongs, useHalf], frame, Write(slot, Argument(1)), Write(slot + 8, Argument(9))).SequenceEqual([useHalf, useLongs]), "反例：写入的是没有定义的寄存器残值，不算有内容");
        check.True(Straight([useLongs, useObjects], frame, Write(slot, Argument(1)), Write(slot + 8, Argument(1)), new OrderedAccess(0x28, Argument(4), 64, MemoryOrder.Release, Expr.C(0, 64), null)) is null, "反例：原子访问之后内容不明");

        // 指针实参可以是数组元素的地址：下标乘宽度写在前面时也是地址，不是整数。
        var arrayCaller = Method(host, "ArrayCaller", null, shared, f.Param("items", new ArrayRef(f.Int64, 1) { IsVector = true }), f.Param("index", f.Int64));
        var (takePointer, takeItem) = (Method(host, "TakePointer", null, shared, f.Param("value", new PointerRef(f.Int64))), Method(host, "TakeItem", null, shared, f.Param("value", f.Object)));
        MethodDef? Pointer(Expr address)
        {
            var call = Invoke(0x30, entry, address, Expr.C(0, 64));
            AnalyzeFoldedMethodRefs(f, entry, [new(takePointer, [], []), new(takeItem, [], [])], arrayCaller, [new Block(0) { End = 0x40, Statements = [call, new Return(0x34)] }], call, out var binding, out _, out _, others: others);
            return binding.Method?.Method;
        }
        var scaled = new Binary(BinOp.Mul, Argument(1), Expr.C(8, 64), 64);
        check.True(Pointer(new Binary(BinOp.Add, scaled, Plus(Argument(0), 32), 64)) == takePointer, "数组元素的地址可以作指针实参，与下标相加的次序无关");
        check.True(Pointer(new Binary(BinOp.Add, scaled, Expr.C(32, 64), 64)) is null, "反例：没有地址参与的整数运算结果不能作指针实参");

        // 大结构体按值传递时传副本的地址，核对方法相同。
        var big = Struct("Big", (f.Int64, 8), (f.Int64, 8), (f.Int64, 8));
        var bigObjects = Struct("BigObjects", (f.Object, 8), (f.Object, 8), (f.Object, 8));
        var bigOuter = Struct("BigOuter", (f.Int64, 8), (Ref(big), 24), (f.Int64, 8));
        var (takeBig, takeBigObjects, takeBigOuter) = (Method(host, "TakeBig", null, shared, f.Param("value", Ref(big))), Method(host, "TakeBigObjects", null, shared, f.Param("value", Ref(bigObjects))),
            Method(host, "TakeBigOuter", null, shared, f.Param("value", Ref(bigOuter))));
        var bigCaller = Method(host, "BigCaller", null, shared, f.Param("outer", new ByRefRef(Ref(bigOuter))), f.Param("number", f.Int64), f.Param("big", new ByRefRef(Ref(big))));
        var bigLayout = new MemoryLayout([new Cell(0, LocalSpace.Frame, slot, 24, "测试")]);
        MethodDef? Copied(MethodDef[] candidates, Expr address, params Stmt[] before)
        {
            var call = Invoke(0x30, entry, address, Expr.C(0, 64));
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], bigCaller, [new Block(0) { End = 0x40, Statements = [.. before, call, new Return(0x34)] }], call, out var binding, out _, out _, bigLayout, others);
            return binding.Method?.Method;
        }
        Stmt[] numbers = [Write(slot, Argument(1)), Write(slot + 8, Argument(1)), Write(slot + 16, Argument(1))];
        check.True(Copied([takeBig, takeBigObjects], Plus(Argument(0), 8)) == takeBig, "按值传递的结构体取自字段时按字段的类型核对");
        check.True(Copied([takeBigOuter, takeBigObjects], Plus(Argument(0), 8)) is null, "反例：副本地址落在所引用的值中间时不是整个值");
        check.True(Copied([takeBig, never], Plus(Argument(2), 24)) == takeBig, "偏移是值大小的整数倍时可能是相邻的元素");
        check.True(Copied([takeBig, takeBigObjects], frame, numbers) == takeBig && Copied([takeBig, never], frame, numbers[..2]) is null, "按值传递的栈槽同样核对每个字段的内容");

        // 经缓冲区返回：Win64 上结果指针在 rax 里返回。
        var abi = new Win64ManagedAbi(new TestLayouts(), TargetDataLayout.PeX64, X64Machine.CreateWin64Convention());
        var (rcx, rdx, rax) = (abi.Convention.IntegerArguments[0], abi.Convention.IntegerArguments[1], abi.Convention.IntegerResults[0]);
        var (makeBig, makeBigObjects) = (Method(host, "MakeBig", Ref(big), shared), Method(host, "MakeBigObjects", Ref(bigObjects), shared));
        var makeLongs = Method(host, "MakeLongs", Ref(longs), shared);
        others[known + 0x10] = [new(makeBig, [], [])];
        others[known + 0x20] = [new(makeLongs, [], [])];
        var windows = Method(host, "WindowsCaller", null, shared, f.Param("big", new ByRefRef(Ref(big))));
        Call Native(ulong at, ulong target, Expr first, int version) => new(at, CallKind.Direct, Expr.C(target, 64)) { Sources = [rcx, rdx], Arguments = [first, Expr.C(0, 64)], Results = [rax], Defines = [new Variable(rax, version)] };
        MethodDef? Windows(MethodDef[] candidates, Call call, MemoryLayout memory, params Stmt[] statements)
        {
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], windows, [new Block(0) { End = 0x60, Statements = [.. statements, new Return(0x50)] }], call, out var binding, out _, out _, memory, others, abi);
            return binding.Method?.Method;
        }
        MethodDef? Returned(MethodDef[] candidates, Expr buffer, bool taken)
        {
            var call = Native(0x20, entry, buffer, 2);
            var item = new Variable(Storage.Temp(5), 1);
            Stmt[] use = taken ? [new Define(0x24, item, new Load(Plus(new Use(new Variable(rax, 2), 64), 8), 64)), Native(0x28, takeObject, new Use(item, 64), 3)] : [];
            return Windows(candidates, call, bigLayout, [Native(0x10, known + 0x10, frame, 1), call, .. use]);
        }
        check.True(Returned([makeBigObjects, makeBig], frame, taken: true) == makeBigObjects, "结果从返回的指针取走时，缓冲区在别处放过别的类型不排除候选");
        check.True(Returned([makeBigObjects, never], frame, taken: false) is null, "反例：结果留在槽里时仍按单元的类型核对");
        check.True(Returned([makeBigObjects, never], new Use(new Variable(rcx, 0), 64), taken: true) is null, "反例：缓冲区不是栈上的临时槽时，所指的类型仍要相符");
        var afterReturn = Native(0x30, entry, frame, 3);
        check.True(Windows([useLongs, useObjects], afterReturn, layout, Native(0x10, known, frame, 1), Native(0x20, known + 0x20, frame, 2), afterReturn) == useLongs, "结果缓冲区的内容就是返回值，按返回类型核对");

        // 已提升的槽由调用带着内容。
        var cell = new Cell(0, LocalSpace.Frame, slot, 16, null);
        MethodDef? Promoted(Expr content)
        {
            var held = new Variable(cell.Storage, 1);
            var call = Invoke(0x30, entry, frame, Expr.C(0, 64)) with
            {
                Sources = [Storage.Gpr(0), Storage.Gpr(1), cell.Storage], Arguments = [frame, Expr.C(0, 64), new Use(held, 128)], Memory = [new(cell.Storage, -1, 128, 0, 0, 128, false)],
            };
            return Pick([useLongs, useObjects], [new Block(0) { End = 0x40, Statements = [new Define(0x20, held, content), call, new Return(0x34)] }], call, new([cell]));
        }
        check.True(Promoted(new Load(Argument(3), 128)) == useLongs, "已提升的槽按调用带着的内容核对");

        // 类初始化：接收者的类型确定时，不插检查的生成器版本也能选中值类型的实例方法。
        Method(checkedType, ".cctor", null, MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        var useChecked = Method(checkedType, "Use");
        var makeChecked = Method(host, "TakeChecked", null, shared, f.Param("value", new ByRefRef(Ref(checkedType))));
        others[make] = [new(makeChecked, [], [])];
        check.True(Straight([useChecked, useObjects], frame, Invoke(0x10, make, frame)) == useChecked, "接收者的类型已经确定时，调用前没有类初始化检查不排除值类型的实例方法");
        check.True(Straight([useChecked, useObjects], Plus(Argument(6), 8)) == useChecked, "接收者是字段的地址时，按字段的类型认定接收者");
        check.True(Straight([useChecked, useObjects], Plus(Argument(6), 24)) == useChecked, "字段只包着一个值类型时，接收者可以是里面的那个值");
        var precise = f.AddType("Tests.dll", "Precise", TypeAttributes.Public, valueType: true);
        precise.Size = 16;
        precise.Fields = [new FieldDef { Index = 0, Owner = precise, Name = "F0", Type = Ref(longs), Attributes = FieldAttributes.Public, Offset = 0 }];
        Method(precise, ".cctor", null, MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        var (constructPrecise, takePrecise) = (Method(precise, ".ctor", null, ctor), Method(host, "TakePrecise", null, shared, f.Param("value", new ByRefRef(Ref(precise)))));
        check.True(Straight([constructPrecise, never], frame, new Call(0x10, CallKind.Indirect, Argument(4)) { Resolved = new(takePrecise, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [frame, Expr.C(0, 64)] }) is null, "反例：精确初始化的值类型构造仍要有类初始化依据");
        check.True(Straight([useChecked, never], frame, new Call(0x10, CallKind.Indirect, Argument(4)) { Sources = [Storage.Gpr(0)], Arguments = [frame] }) is null, "反例：接收者类型不明时仍要有类初始化依据");
    }

    /// <summary>栈槽里的值分几段搬进来、只有开头被用到、或在合流之前写过时，按真正放着的那个结构体选择候选。</summary>
    private static void SlotValues(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const ulong entry = 0x5800, passLongs = 0x5900, passHalf = 0x5a00, unknown = 0x5b00, passObjects = 0x5c00;
        const long slot = -64;
        var f = BuildFixture();
        uint token = 0x06000400;
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        (TypeRef Type, MethodDef Use) Struct(string name, params TypeRef[] fields)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public | TypeAttributes.BeforeFieldInit, valueType: true);
            type.Size = fields.Length * 8;
            type.Fields = [.. fields.Select((t, i) => new FieldDef { Index = i, Owner = type, Name = $"F{i}", Type = t, Attributes = FieldAttributes.Public, Offset = i * 8 })];
            return (new DefinitionRef(type, []), f.AddMethod(type, "Use", MethodAttributes.Public, f.Void, token++));
        }
        MethodRef Pass(TypeRef type) => new(f.AddMethod(host, "Pass", shared, f.Void, token++, f.Param("value", new ByRefRef(type))), [], []);
        var (_, useEarly) = Struct("Early", f.Int64);
        var (longsType, useLongs) = Struct("Longs", f.Int64, f.Int64);
        var (twinType, useTwin) = Struct("Twin", f.Int64, f.Int64);
        var (objectsType, useObjects) = Struct("Objects", f.Object, f.Object);
        var (halfType, useHalf) = Struct("Half", f.Int64);
        var (_, useMixed) = Struct("Mixed", f.Int64, f.Object);
        var caller = f.AddMethod(host, "Caller", shared, f.Void, token++, f.Param("longs", new ByRefRef(longsType)), f.Param("number", f.Int64), f.Param("item", f.Object), f.Param("pointer", new PointerRef(f.Void)), f.Param("twins", new ByRefRef(twinType)));
        var never = f.AddMethod(host, "TakeNumber", shared, f.Void, token++, f.Param("value", f.Int64));
        var others = new Dictionary<ulong, MethodRef[]> { [passLongs] = [Pass(longsType)], [passHalf] = [Pass(halfType)], [passObjects] = [Pass(objectsType)] };
        var frame = new FrameAddress(slot);
        static Expr Argument(int index) => new Use(new Variable(Storage.Gpr(index), 0), 64);
        static Call Invoke(ulong at, ulong target, params Expr[] arguments) => new(at, CallKind.Direct, Expr.C(target, 64)) { Sources = [.. arguments.Select((_, i) => Storage.Gpr(i))], Arguments = arguments };
        static Stmt Write(ulong at, long offset, Expr value) => new Store(at, new FrameAddress(offset), value);
        var layout = new MemoryLayout([new Cell(0, LocalSpace.Frame, slot, 16, "测试")]);
        MethodDef? Pick(MethodDef[] candidates, Block[] blocks, Call call, MemoryLayout? memory = null, (Block, Define)[]? dead = null)
        {
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], caller, blocks, call, out var binding, out _, out _, memory ?? layout, others, dead: dead);
            return binding.Method?.Method;
        }
        MethodDef? Straight(MethodDef[] candidates, params Stmt[] before)
        {
            var call = Invoke(0x30, entry, frame, Expr.C(0, 64));
            return Pick(candidates, [new Block(0) { End = 0x40, Statements = [.. before, call, new Return(0x34)] }], call);
        }
        // 分不出唯一的目标时，相容的候选按把握大小排列。
        MethodDef[] Ranked(MethodDef[] candidates, params Stmt[] before)
        {
            var call = Invoke(0x30, entry, frame, Expr.C(0, 64));
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], caller, [new Block(0) { End = 0x40, Statements = [.. before, call, new Return(0x34)] }], call, out var binding, out _, out _, layout, others);
            return binding is { Method: null, Tier: "封顶" or "证据定下", SurvivingCandidates: { } kept } ? [.. kept.Select(c => c.Method)] : [];
        }

        // 编译器用一个寄存器搬前半段，另一个寄存器搬后半段。
        var value = new Variable(Storage.Vec(0), 1);
        var load = new Define(0x10, value, new Load(Argument(0), 128));
        Expr Half(int low) => new Extract(new Use(value, 128), low, 64);
        Stmt[] pieces = [load, Write(0x20, slot, Half(0)), Write(0x24, slot + 8, Half(64))];
        check.True(Ranked([useTwin, useLongs], pieces).SequenceEqual([useLongs, useTwin]) && Ranked([useLongs, useTwin], pieces).SequenceEqual([useLongs, useTwin]), "分两段搬进来的完整结构体按来源的类型认定，来源类型的候选排在字段相同的另一个前面");
        check.True(Straight([useTwin, useLongs], pieces) is null, "反例：布局相同的结构体互转就是整块复制，来源类型不同不能把候选排除成唯一");
        check.True(Ranked([useTwin, never], pieces).SequenceEqual([useTwin]) && Ranked([useObjects, never], pieces).Length == 0, "内容来自另一种布局相同的结构体时，只剩一个候选也不算唯一；对象引用与整数冲突的不留");
        check.True(Straight([useTwin, useLongs], load, Write(0x20, slot, Half(64)), Write(0x24, slot + 8, Half(0))) is null, "反例：两段的次序与来源不同时不是那个结构体");
        check.True(Straight([useTwin, useLongs], load, Write(0x20, slot, Half(0)), Write(0x24, slot + 8, Argument(1))) is null, "反例：后一段来自别处时不是那个结构体");
        check.True(Ranked([useHalf, useLongs], pieces).SequenceEqual([useLongs, useHalf]), "槽里放着更大的完整结构体时，它的候选排在只用到开头一段的前面");
        // 对第一个字段调用时地址与整个结构体相同。
        var (outerType, useOuter) = Struct("Outer", halfType, f.Int64);
        var (wrapperType, useWrapper) = Struct("Wrapper", halfType);
        TypeRef[] sources = [outerType, wrapperType, halfType];
        var fill = sources.ToDictionary(t => t, t => new MethodRef(f.AddMethod(host, "Fill", shared, f.Void, token++, f.Param("value", new ByRefRef(t))), [], []));
        foreach (var (type, at) in sources.Select((t, i) => (t, 0x6000UL + (ulong)i * 0x10))) others[at] = [fill[type]];
        MethodDef[] After(int source, params MethodDef[] candidates) => Ranked(candidates, Write(0x10, slot, Argument(1)), Write(0x14, slot + 8, Argument(1)), Invoke(0x20, 0x6000UL + (ulong)source * 0x10, frame));
        check.True(After(0, useHalf, useOuter).SequenceEqual([useOuter, useHalf]), "槽里是外层结构体时，对它第一个字段的调用同样说得通");
        check.True(After(1, useHalf, useWrapper).SequenceEqual([useWrapper, useHalf]) && After(2, useWrapper, useHalf).SequenceEqual([useHalf, useWrapper]), "只包着一个字段的结构体，内外两层都不能凭来源类型排除");

        // 前一次选定之后，槽里的内容与另一个候选硬冲突：后一次只剩一个，把握仍不比前一次大。
        var (guess, follow) = (Invoke(0x30, entry, frame, Expr.C(0, 64)), Invoke(0x38, entry, frame, Expr.C(0, 64)));
        AnalyzeFoldedMethodRefs(f, entry, [new(useLongs, [], []), new(useObjects, [], [])], caller, [new Block(0) { End = 0x40, Statements = [new Store(0x20, Argument(3), Expr.C(0, 64)), guess, follow, new Return(0x3c)] }], guess, out _, out var guessing, out _, layout, others);
        check.True(guessing.ResolveFoldedTieBreaks([guess, follow]).All(b => b.Binding is { FoldedAmbiguous: true, Method.Method: var guessed } && guessed == useLongs) && guessing.Binding(follow) is { SurvivingCandidates: [_] }, "靠猜测作证才缩到一个的调用同样标成不唯一");
        Stmt[] Filled(int source) => [Write(0x10, slot, Argument(1)), Write(0x14, slot + 8, Argument(1)), Invoke(0x20, 0x6000UL + (ulong)source * 0x10, frame)];
        check.True(Straight([useHalf, never], Filled(0)) == useHalf && Straight([useWrapper, never], Filled(2)) == useWrapper && Straight([useHalf, never], Filled(1)) == useHalf, "分不出是外层还是它的第一个字段时，不算内容不同");
        // 声明在同一类型上、签名相同的两个方法是纯别名，内容却是别的类型时不能这么说。
        var again = f.AddMethod(useTwin.Owner, "Again", MethodAttributes.Public, f.Void, token++);
        var alias = Invoke(0x30, entry, frame, Expr.C(0, 64));
        AnalyzeFoldedMethodRefs(f, entry, [new(useTwin, [], []), new(again, [], [])], caller, [new Block(0) { End = 0x40, Statements = [.. pieces, alias, new Return(0x34)] }], alias, out var foreign, out _, out _, layout, others);
        check.True(foreign.Tier == "封顶", "反例：内容是别的类型时，同名同签名的候选也不算确定");

        // 静态方法按地址收结构体时同样按内容排。
        var (takeTwin, takeLongs) = (f.AddMethod(host, "TakeTwin", shared, f.Void, token++, f.Param("value", new ByRefRef(Struct("OtherTwin", f.Int64, f.Int64).Type))), f.AddMethod(host, "TakeLongs", shared, f.Void, token++, f.Param("value", new ByRefRef(longsType))));
        check.True(Ranked([takeTwin, takeLongs], pieces).SequenceEqual([takeLongs, takeTwin]), "按地址传的实参同样把内容相符的候选排前面");
        // 同一个槽上有几次分不清的调用：前一次选定之后，后一次按它给出的类型核对。
        CallBinding[] Settle(MethodDef other, bool swapped)
        {
            Stmt[] twins = [new Define(0x10, value, new Load(Argument(4), 128)), new Store(0x20, frame, new Use(value, 128))];
            var (one, two) = (Invoke(0x30, entry, frame, Expr.C(0, 64)), Invoke(0x48, entry, frame, Expr.C(0, 64)));
            // 合流之后看不出槽里是什么，写在前面的那次调用看得出。
            var head = new Block(0) { End = 0x40, Statements = [.. twins, one, new Branch(0x38, new Compare(Cond.Eq, Argument(1), Expr.C(0, 64)), 0x40, 0x44)] };
            var (side, tail) = (new Block(0x40) { End = 0x44, Statements = [new Jump(0x40, 0x44)] }, new Block(0x44) { End = 0x50, Statements = [two, new Return(0x4c)] });
            MachineFunction.AddEdge(head, side); MachineFunction.AddEdge(side, tail); MachineFunction.AddEdge(head, tail);
            AnalyzeFoldedMethodRefs(f, entry, [new(other, [], []), new(useTwin, [], [])], caller, [head, side, tail], two, out _, out var oracle, out _, layout, others);
            var settled = oracle.ResolveFoldedTieBreaks(swapped ? [two, one] : [one, two]).ToDictionary(b => b.Call, b => b.Binding);
            return [settled[one], settled[two]];
        }
        // 大小不同的候选没有公共签名，选定之后的签名取自选定的那一个。
        foreach (var (other, swapped) in new[] { (useLongs, false), (useLongs, true), (useEarly, false), (useEarly, true) })
            check.True(Settle(other, swapped) is [{ Method.Method: var early, Tier: "证据定下" }, { Method.Method: var late, Tier: "证据定下" }] && early == useTwin && late == useTwin,
                "同一个槽上几次分不清的调用：看得出内容的先定，其余按它给出的类型核对，把握与它相同");

        // 已知的方法按 ref 拿走地址，那里仍是一个该类型的值。
        check.True(Ranked([useTwin, useLongs], Write(0x10, slot, Argument(1)), Write(0x14, slot + 8, Argument(1)), Invoke(0x18, passObjects, frame), Invoke(0x20, passLongs, frame)).SequenceEqual([useLongs, useTwin]), "交给 ref 形参之后，槽里的值就是形参的类型");
        check.True(Straight([useMixed, useLongs], Write(0x10, slot + 8, Argument(2)), Write(0x14, slot, Argument(1)), Invoke(0x20, passHalf, frame)) == useMixed, "形参只管得到自己那么大的一段，后面仍看最后写入的值");
        check.True(Straight([useMixed, useLongs], Write(0x10, slot + 8, Argument(2)), Write(0x14, slot, Argument(1)), Invoke(0x20, unknown, frame)) is null, "反例：交给来历不明的调用之后，整个槽的内容都不明");

        // Span 之类的结构体用 ByReference<T> 存引用，字段本身声明成 IntPtr。
        var reference = f.AddType("mscorlib.dll", "ByReference`1", TypeAttributes.Public, valueType: true, ns: "System");
        reference.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        reference.Size = 8;
        reference.Fields = [new FieldDef { Index = 0, Owner = reference, Name = "_value", Type = new DefinitionRef(f.Model.Types.First(t => t.Name == "IntPtr"), []), Attributes = FieldAttributes.Private, Offset = 0 }];
        MethodDef View(string name, TypeRef element) => Struct(name, new DefinitionRef(reference, [element]), f.Int64).Use;
        var (viewLongs, viewObjects) = (View("ViewLongs", longsType), View("ViewObjects", objectsType));
        Stmt[] viewed = [Write(0x10, slot, Argument(0)), Write(0x14, slot + 8, Argument(1))];
        check.True(Ranked([viewObjects, viewLongs], viewed).SequenceEqual([viewLongs, viewObjects]) && Straight([viewLongs, never], viewed) == viewLongs, "ref T 存进 ByReference<T> 时，所指类型相符的排前面");
        check.True(Ranked([viewObjects, never], viewed).SequenceEqual([viewObjects]), "反例：所指类型不符时可能经过 Unsafe.As，只剩它也不算唯一");

        // 有字段没有写过的候选排在后面，内容不明时按固定次序。
        MethodDef[] unwritten = [useHalf, useLongs], unclear = [useLongs, useHalf];
        // 标量的引用带着个数时指向一段内存；地址经栈传出、由被调方交还之后，后面的调用也可能写入。
        MethodRef Taking(TypeRef returned, params TypeRef[] parameters) => new(f.AddMethod(host, "Taking", shared, returned, token++, [.. parameters.Select((t, i) => f.Param($"p{i}", t))]), [], []);
        others[0x6100] = [Taking(f.Void, new ByRefRef(f.Int64), f.Int64)];
        others[0x6110] = [Taking(f.Void, new ByRefRef(f.Int64), f.Object)];
        others[0x6120] = [Taking(new ByRefRef(f.Int64), new ByRefRef(halfType))];
        others[0x6130] = [Taking(f.Void, f.Object)];
        Stmt[] mixed = [Write(0x10, slot + 8, Argument(2)), Write(0x14, slot, Argument(1))];
        check.True(Straight([useMixed, useLongs], [.. mixed, Invoke(0x20, 0x6110, frame, Argument(2))]) == useMixed, "标量的 ref 形参只写那么大");
        check.True(Straight([useMixed, useLongs], [.. mixed, Invoke(0x20, 0x6100, frame, Argument(1))]) is null, "反例：标量的引用再带个数时可能写一整段");
        check.True(Straight([useMixed, useLongs], [.. mixed, Invoke(0x20, 0x6130, Argument(2))]) == useMixed, "没有拿到地址的调用不影响槽");
        check.True(Straight([useMixed, useLongs], [new Store(0x0c, new FrameAddress(-0x100), frame), .. mixed, Invoke(0x20, 0x6130, Argument(2))]) is null, "反例：地址存进内存（经栈传出的实参）之后，后面的调用可能写入");
        check.True(Straight([useMixed, useLongs], [.. mixed, Invoke(0x20, 0x6130, Argument(2)), new Store(0x24, new FrameAddress(-0x100), frame)]) == useMixed, "地址在那次调用之后才存进内存，不影响它");
        MethodRef Moving(params TypeRef[] rest)
        {
            var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 };
            var method = f.AddMethod(host, "Moving", shared, f.Void, token++, [f.Param("value", new ByRefRef(new GenericParameterRef("T", true, 0) { Parameter = parameter })), .. rest.Select((t, i) => f.Param($"p{i}", t))]);
            method.GenericParameters = [parameter];
            return new(method, [], [halfType]);
        }
        others[0x6140] = [Moving(f.Int64)];
        others[0x6150] = [Moving()];
        check.True(Straight([useMixed, useLongs], [.. mixed, Invoke(0x20, 0x6140, frame, Argument(1))]) is null && Straight([useMixed, useLongs], [.. mixed, Invoke(0x20, 0x6150, frame)]) == useMixed, "反例：形参是方法自己的类型参数又带个数时可能写一整段");
        // 前面的块里地址已经存进内存。
        var (stash, resumed) = (new Block(0) { End = 0x10, Statements = [new Store(0x04, new FrameAddress(-0x100), frame), new Jump(0x08, 0x10)] }, Invoke(0x30, entry, frame, Expr.C(0, 64)));
        var rest = new Block(0x10) { End = 0x40, Statements = [Write(0x14, slot + 8, Argument(2)), Write(0x18, slot, Argument(1)), Invoke(0x20, 0x6130, Argument(2)), resumed, new Return(0x34)] };
        MachineFunction.AddEdge(stash, rest);
        check.True(Pick([useMixed, useLongs], [stash, rest], resumed) is null, "反例：地址在前面的块里存进内存之后，后面的调用可能写入");
        check.True(Straight([useMixed, useLongs], [Invoke(0x0c, 0x6120, frame), .. mixed, Invoke(0x20, 0x6130, Argument(2))]) is null, "反例：被调方交还地址之后，后面的调用可能写入");
        check.True(Ranked([useLongs, useHalf], new Store(0x0c, new FrameAddress(-0x100), frame), Invoke(0x10, 0x6130, Argument(2)), Write(0x14, slot, Argument(1))).SequenceEqual(unclear), "反例：地址经栈传出之后，没有直接写入的部分也可能写过");

        // 合流处之前：哪条路径上都没写过的部分照旧算没有写过。
        MethodDef[] Merge(Stmt? early, bool landing = false, Func<Block, (Block, Define)[]>? dead = null, MemoryLayout? cells = null)
        {
            var call = Invoke(0x34, entry, frame, Expr.C(0, 64));
            var first = new Block(0) { End = 0x20, Statements = [.. early is null ? Array.Empty<Stmt>() : [early], landing ? Invoke(0x1c, unknown) : new Branch(0x1c, new Compare(Cond.Eq, Argument(1), Expr.C(0, 64)), 0x24, 0x28)] };
            var middle = new Block(0x24) { End = 0x28, Statements = [new Jump(0x24, 0x28)] };
            var last = new Block(0x28) { End = 0x40, IsLandingPad = landing, Statements = [Write(0x30, slot, Argument(1)), call, new Return(0x38)] };
            if (landing) { MachineFunction.AddEdge(first, middle); MachineFunction.AttachHandler(first, last); middle.Statements = [new Return(0x24)]; }
            else { MachineFunction.AddEdge(first, middle); MachineFunction.AddEdge(middle, last); MachineFunction.AddEdge(first, last); }
            AnalyzeFoldedMethodRefs(f, entry, [new(useLongs, [], []), new(useHalf, [], [])], caller, [first, middle, last], call, out var binding, out _, out _, cells ?? layout, others, dead: dead?.Invoke(first));
            return binding is { Method: null, SurvivingCandidates: { } kept } ? [.. kept.Select(c => c.Method)] : [];
        }
        check.True(Merge(null).SequenceEqual(unwritten), "合流之前哪条路径上都没有写过的部分，不能当成内容不明的字段");
        check.True(Merge(Write(0x10, slot + 8, Argument(1))).SequenceEqual(unclear), "反例：合流之前可能写过时，内容不明");
        check.True(Merge(Invoke(0x10, unknown, frame)).SequenceEqual(unclear) && Merge(new Store(0x10, Argument(3), Expr.C(0, 64))).SequenceEqual(unclear), "反例：合流之前地址交给过来历不明的调用、或有指向不明的写入时，内容不明");
        check.True(Merge(null, landing: true).SequenceEqual(unclear), "反例：落地块之前的内容不明");

        // 槽的后一部分单独提升成了 SSA 值，写入只剩一条没有人用的赋值。
        var split = new MemoryLayout([new Cell(0, LocalSpace.Frame, slot, 8, "测试"), new Cell(1, LocalSpace.Frame, slot + 8, 8, null)]);
        var (tail, older) = (new Variable(split.Cells[1].Storage, 2), new Variable(split.Cells[1].Storage, 1));
        MethodDef[] Removed(MethodDef[] candidates, Define[] dead, bool merged = false, bool earlier = false, params Stmt[] between)
        {
            var call = Invoke(0x30, entry, frame, Expr.C(0, 64));
            var block = new Block(0) { End = 0x40, Statements = [load, .. earlier ? [new Define(0x14, older, Argument(2))] : Array.Empty<Stmt>(), Write(0x20, slot, Half(0)), .. between, call, new Return(0x34)] };
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], caller, [block], call, out var binding, out _, out _, split, others, dead: [.. dead.Select(d => (merged ? new Block(0x80) : block, d))]);
            return binding.Method is { } only ? [only.Method] : [.. binding.SurvivingCandidates?.Select(c => c.Method) ?? []];
        }
        check.True(Removed([useTwin, useLongs], [new(0x24, tail, Half(64))]).SequenceEqual([useLongs, useTwin]), "删去的赋值仍说明后一部分写过什么");
        var through = new Variable(Storage.Gpr(6), 1);
        check.True(Removed([useTwin, useLongs], [new(0x1c, through, Half(64)), new(0x24, tail, new Use(through, 64))]).SequenceEqual([useLongs, useTwin]), "删去的赋值取自另一条删去的赋值时一并追溯");
        check.True(Removed([useLongs, useHalf], [new(0x38, tail, Half(64))]).SequenceEqual(unwritten), "反例：调用之后的赋值不算");
        check.True(Removed([useMixed, useLongs], [new(0x24, tail, Half(64))], earlier: true).SequenceEqual([useLongs]) && Removed([useMixed, useLongs], [new(0x12, tail, Half(64))], earlier: true).SequenceEqual([useMixed]), "删去的赋值按地址排在其余写入之间");
        check.True(Removed([useMixed, useLongs], [new(0x24, tail, Half(64))], earlier: true, between: [new Nop(0x08, ""), new Nop(0x28, "")]).Length == 2, "反例：块内地址不单调时，不知道删去的赋值排在哪里");
        check.True(Removed([useMixed, useLongs], [new(0x28, tail, Half(64))], earlier: true, between: Invoke(0x28, 0x6130, Argument(2))).Length == 2, "反例：与可能写槽的语句同一地址时先后不明");
        check.True(Removed([useHalf, useLongs], [new(0x24, tail, Half(64))], merged: true).Length == 2, "反例：赋值所在的块已经并入别处时，内容不明");
        check.True(Removed([useMixed, useLongs], [new(0x24, tail, new Load(Argument(3), 64))]).Length == 2, "反例：删去的赋值读过内存时，内容不明");
        check.True(Merge(null, cells: split).SequenceEqual(unwritten) && Merge(null, dead: first => [(first, new(0x10, tail, Argument(1)))], cells: split).SequenceEqual(unclear), "反例：删去的赋值在合流之前时，内容不明");
    }

    /// <summary>槽里放着什么、地址指向什么只用来排序：来源的类型不等于变量的类型，对的候选不能因此出局，让错的那个成为唯一。</summary>
    private static void ContentOnlyRanks(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const ulong entry = 0x5800, make = 0x5900, pending = 0x5a00, later = 0x5b00;
        const long slot = -64;
        var f = BuildFixture();
        uint token = 0x06000500;
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        MethodDef Static(string name, TypeRef returned, params TypeRef[] parameters) => f.AddMethod(host, name, shared, returned, token++, [.. parameters.Select((t, i) => f.Param($"p{i}", t))]);
        (TypeRef Type, MethodDef Use) Struct(string name, int width, params (TypeRef Type, int Offset)[] fields)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public | TypeAttributes.BeforeFieldInit | (fields.Skip(1).Any(x => x.Offset == 0) ? TypeAttributes.ExplicitLayout : 0), valueType: true);
            type.Size = width;
            type.Fields = [.. fields.Select((x, i) => new FieldDef { Index = i, Owner = type, Name = $"F{i}", Type = x.Type, Attributes = FieldAttributes.Public, Offset = x.Offset })];
            return (new DefinitionRef(type, []), f.AddMethod(type, "Use", MethodAttributes.Public, f.Void, token++));
        }
        (TypeRef, int)[] Four(TypeRef type) => [.. Enumerable.Range(0, 4).Select(i => (type, i * 4))];
        TypeRef native = new DefinitionRef(f.Model.Types.First(t => t.Name == "IntPtr"), []);
        var color = f.AddType("Tests.dll", "Color", TypeAttributes.Public, isEnum: true);
        color.Size = 4;
        color.Fields = [new FieldDef { Index = 0, Owner = color, Name = "value__", Type = f.Int32, Attributes = FieldAttributes.Public, Offset = 0 }];
        var (longs, useLongs) = Struct("Longs", 16, (f.Int64, 0), (f.Int64, 8));
        var (_, useHalf) = Struct("Half", 8, (f.Int64, 0));
        var (floats, useFloats) = Struct("Floats", 16, Four(f.Types.Single));
        var (_, useUints) = Struct("Uints", 16, Four(f.Types.UInt32));
        var (objects, _) = Struct("Objects", 16, (f.Object, 0), (f.Object, 8));
        var never = Static("TakeNumber", f.Void, f.Int64);
        var caller = Static("Caller", f.Void, new ByRefRef(floats), f.Int64, f.Object, new ByRefRef(longs), new PointerRef(f.Void), f.Types.Double, native, f.Types.String);
        var frame = new FrameAddress(slot);
        static Expr Argument(int index) => new Use(new Variable(Storage.Gpr(index), 0), 64);
        static Expr Plus(Expr e, long offset) => new Binary(BinOp.Add, e, Expr.C((ulong)offset, 64), 64);
        static Call Invoke(ulong at, ulong target, params Expr[] arguments) => new(at, CallKind.Direct, Expr.C(target, 64)) { Sources = [.. arguments.Select((_, i) => Storage.Gpr(i))], Arguments = arguments };
        static Stmt Write(long offset, Expr value) => new Store(0x20, new FrameAddress(slot + offset), value);
        var others = new Dictionary<ulong, MethodRef[]>();
        var layout = new MemoryLayout([new Cell(0, LocalSpace.Frame, slot, 16, "测试")]);
        // 说得通的候选按把握大小排列；unique 为 true 时没有别的可能。
        (bool Unique, MethodDef[] Kept) Resolve(MethodDef[] candidates, Expr address, params Stmt[] before)
        {
            var call = Invoke(0x30, entry, address, Expr.C(0, 64));
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], caller, [new Block(0) { End = 0x40, Statements = [.. before, call, new Return(0x34)] }], call, out var binding, out _, out _, layout, others);
            return binding.Method is { } only ? (true, [only.Method]) : (false, [.. binding.SurvivingCandidates?.Select(c => c.Method) ?? []]);
        }
        void Kept(string name, MethodDef[] expected, MethodDef[] candidates, params Stmt[] before) => check.True(Resolve(candidates, frame, before) is (false, var kept) && kept.SequenceEqual(expected), name);
        void Alone(string name, MethodDef expected, params Stmt[] before) => check.True(Resolve([expected, never], frame, before) is (true, [var only]) && only == expected, name);

        // 同宽重解释。
        var value = new Variable(Storage.Vec(0), 1);
        Stmt[] copied = [new Define(0x10, value, new Load(Argument(0), 128)), Write(0, new Use(value, 128))];
        Kept("四个浮点数整块复制之后按四个整数用：来源类型的候选排前面，整数的那个不出局", [useFloats, useUints], [useUints, useFloats], copied);
        Kept("反例：只剩类型不同的那个候选时不算唯一", [useUints], [useUints, never], copied);

        // 指针、IntPtr、ref 与 64 位整数互转没有机器码；枚举就是整数。
        var words = new (string Name, TypeRef Type, int Argument)[] { ("void*", new PointerRef(f.Void), 4), ("ref", new ByRefRef(longs), 3), ("IntPtr", native, 5), ("long", f.Int64, 1) };
        foreach (var (name, type, _) in words.Where(w => w.Name != "ref"))
        {
            var use = Struct($"Of{name}", 16, (type, 0), (f.Int64, 8)).Use;
            foreach (var source in words) Alone($"{source.Name} 的值写进 {name} 字段不是反证", use, Write(0, Argument(source.Argument)), Write(8, Argument(1)));
        }
        var useColors = Struct("Colors", 8, (new DefinitionRef(color, []), 0), (f.Int32, 4)).Use;
        // 对象引用可以当 IntPtr、指针用。
        foreach (var (name, type, _) in words.Where(w => w.Name is "void*" or "IntPtr")) Alone($"对象引用写进 {name} 字段不是硬冲突", Struct($"Hold{name}", 16, (type, 0), (f.Int64, 8)).Use, Write(0, Argument(2)), Write(8, Argument(1)));
        Alone("枚举字段里写的是同宽的整数", useColors, Write(0, new Ir.Convert(ConvKind.Truncate, Argument(1), 32)), Write(4, new Ir.Convert(ConvKind.Truncate, Argument(1), 32)));
        // 硬冲突：对象引用与整数、浮点数。
        var useNamed = Struct("Named", 16, (f.Types.String, 0), (f.Int64, 8)).Use;
        check.True(Resolve([useNamed, never], frame, Write(0, Argument(1)), Write(8, Argument(1))) is (false, []) && Resolve([useLongs, never], frame, Write(0, Argument(2)), Write(8, Argument(1))) is (false, []), "整数写进引用字段、对象引用写进整数字段是硬冲突");
        check.True(Resolve([useFloats, never], frame, Write(0, Argument(2)), Write(8, Argument(1))) is (false, []), "对象引用的一半当浮点数用也是硬冲突");
        others[make + 0x10] = [new(Static("FillLongs", f.Void, new ByRefRef(longs)), [], [])];
        check.True(Resolve([useNamed, never], frame, copied) is (false, []) && Resolve([useNamed, never], frame, Write(0, Argument(1)), Write(8, Argument(1)), Invoke(0x28, make + 0x10, frame)) is (false, []), "整块写入的值、已知方法写过的值与引用字段同样是硬冲突");

        // 联合体：同一段字节有几个字段，写入的值只像其中一个。
        var useUnion = Struct("Union", 16, (f.Int64, 0), (f.Types.Double, 0), (f.Int64, 8)).Use;
        Alone("联合体里共用一段字节的字段有一个相符就说得通", useUnion, Write(0, new Use(new Variable(Storage.Vec(0), 0), 64)), Write(8, Argument(1)));

        // 两条路径上不同的引用类型合流之后只剩 object。
        var useBoxes = Struct("Boxes", 16, (f.Object, 0), (f.Int64, 8)).Use;
        (bool Unique, MethodDef[] Kept) Merged(params MethodDef[] candidates)
        {
            var (left, right, merged) = (new Variable(Storage.Gpr(8), 1), new Variable(Storage.Gpr(8), 2), new Variable(Storage.Gpr(8), 3));
            var call = Invoke(0x40, entry, frame, Expr.C(0, 64));
            var head = new Block(0) { End = 0x10, Statements = [new Branch(0xc, new Compare(Cond.Eq, Argument(1), Expr.C(0, 64)), 0x10, 0x20)] };
            var (yes, no) = (new Block(0x10) { End = 0x20, Statements = [new Define(0x10, left, Argument(6)), new Jump(0x14, 0x30)] }, new Block(0x20) { End = 0x30, Statements = [new Define(0x20, right, Argument(2)), new Jump(0x24, 0x30)] });
            var join = new Block(0x30) { End = 0x50, Statements = [new Phi(0x30, merged, [left, right]), new Store(0x34, frame, new Use(merged, 64)), new Store(0x38, Plus(frame, 8), Argument(1)), call, new Return(0x44)] };
            MachineFunction.AddEdge(head, yes); MachineFunction.AddEdge(head, no); MachineFunction.AddEdge(yes, join); MachineFunction.AddEdge(no, join);
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], caller, [head, yes, no, join], call, out var binding, out _, out _, layout, others);
            return binding.Method is { } only ? (true, [only.Method]) : (false, [.. binding.SurvivingCandidates?.Select(c => c.Method) ?? []]);
        }
        check.True(Merged(useNamed, useBoxes) is (false, [_, _]) && Merged(useNamed, never) is (true, [var typed]) && typed == useNamed, "合流后的类型退成 object 时，声明成更具体类型的字段仍说得通");

        // 同一轮里还没定下来的调用，结果的类型不明。
        others[pending] = [new(Static("Number", f.Int64), [], []), new(Static("Item", f.Object), [], [])];
        var produced = new Variable(Storage.Gpr(0), 1);
        var undecided = new Call(0x10, CallKind.Direct, Expr.C(pending, 64)) { Results = [Storage.Gpr(0)], Defines = [produced] };
        check.True(Resolve([useNamed, useLongs], frame, undecided, Write(0, new Use(produced, 64)), Write(8, Argument(1))) is (false, [_, _]), "还没定下来的调用给出的结果不作反证");

        // 引用加偏移落在值中间：固定缓冲区、Unsafe.As 之后都会这样。
        var (takeLongs, takePointer) = (Static("TakeLongs", f.Void, new ByRefRef(longs)), Static("TakePointer", f.Void, new PointerRef(f.Void)));
        check.True(Resolve([takePointer, takeLongs], Plus(Argument(0), 4)) is (false, [_, _]), "引用加偏移落在所引用的值中间时，不能只留下指针形参的候选");

        // 类型参数的值只能经约束调用；枚举字段上可以调用整数的方法。
        var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 };
        var generic = f.AddMethod(host, "Generic", shared, f.Void, token++, f.Param("value", new ByRefRef(new GenericParameterRef("T", true, 0) { Parameter = parameter })), f.Param("tagged", new ByRefRef(Struct("Tagged", 16, (new DefinitionRef(color, []), 0), (f.Int32, 4), (f.Int64, 8)).Type)), f.Param("identity", new ByRefRef(Struct("Identity", 4, (f.Types.UInt32, 0)).Type)));
        generic.GenericParameters = [parameter];
        var hash = f.AddMethod(((DefinitionRef)f.Int32).Definition, "GetHashCode", MethodAttributes.Public, f.Int32, token++);
        var unsignedHash = f.AddMethod(((DefinitionRef)f.Types.UInt32).Definition, "GetHashCode", MethodAttributes.Public, f.Int32, token++);
        MethodDef[] Referred(Expr address, params MethodDef[] candidates)
        {
            var call = Invoke(0x30, entry, address, Expr.C(0, 64));
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], generic, [new Block(0) { End = 0x40, Statements = [call, new Return(0x34)] }], call, out var binding, out _, out _, layout, others);
            return [.. binding.SurvivingCandidates?.Select(c => c.Method) ?? []];
        }
        check.True(Referred(Argument(0), useHalf, hash).Length == 0, "反例：值的类型是类型参数时，具体类型的方法都不成立，留洞");
        check.True(Referred(Argument(1), useHalf, hash).SequenceEqual([hash, useHalf]) && Referred(Plus(Argument(1), 4), useHalf, hash) is [var second, ..] && second == hash
            && Referred(Argument(2), hash, unsignedHash).SequenceEqual([unsignedHash, hash]), "枚举字段的地址可以交给整数的方法，排在不相干的结构体前面");

        // 返回引用的方法：返回的指针不一定指向结果缓冲区。
        var abi = new Win64ManagedAbi(new TestLayouts(), TargetDataLayout.PeX64, X64Machine.CreateWin64Convention());
        var (rcx, rdx, rax) = (abi.Convention.IntegerArguments[0], abi.Convention.IntegerArguments[1], abi.Convention.IntegerResults[0]);
        var (pick, build) = (Static("Pick", new ByRefRef(f.Object), new ByRefRef(longs)), Static("Build", objects));
        others[later] = [new(Static("TakeObject", f.Void, f.Object), [], [])];
        var windows = Static("WindowsCaller", f.Void, new ByRefRef(floats));
        var (result, item) = (new Variable(rax, 2), new Variable(Storage.Temp(5), 1));
        var returning = new Call(0x20, CallKind.Direct, Expr.C(entry, 64)) { Sources = [rcx, rdx], Arguments = [frame, Expr.C(0, 64)], Results = [rax], Defines = [result] };
        Stmt[] through = [new Define(0x10, value, new Load(new Use(new Variable(rcx, 0), 64), 128)), Write(0, new Use(value, 128)), returning, new Define(0x24, item, new Load(Plus(new Use(result, 64), 8), 64)),
            new Call(0x28, CallKind.Direct, Expr.C(later, 64)) { Sources = [rcx, rdx], Arguments = [new Use(item, 64), Expr.C(0, 64)] }, new Return(0x34)];
        AnalyzeFoldedMethodRefs(f, entry, [new(build, [], []), new(pick, [], [])], windows, [new Block(0) { End = 0x40, Statements = [.. through] }], returning, out var referenced, out _, out _, layout, others, abi);
        check.True(referenced is { Method: null, SurvivingCandidates: [_, _] }, "返回引用的方法不能因为实参的内容不像就出局，让经缓冲区返回的那个成为唯一");

        // 类初始化依据：整个方法共用的单元类型说不准这次调用时槽里是什么。
        var (guarded, useGuarded) = Struct("Guarded", 16, (f.Int64, 0), (f.Int64, 8));
        f.AddMethod(((DefinitionRef)guarded).Definition, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, token++);
        others[make] = [new(Static("TakeGuarded", f.Void, new ByRefRef(guarded)), [], [])];
        CallBinding Guarded(bool settled, params MethodDef[] candidates)
        {
            var call = Invoke(0x30, entry, frame, Expr.C(0, 64));
            Stmt[] body = settled ? [Invoke(0x28, make, frame), call] : [Write(0, Argument(1)), Write(8, Argument(1)), call, Invoke(0x34, make, frame)];
            AnalyzeFoldedMethodRefs(f, entry, [.. candidates.Select(c => new MethodRef(c, [], []))], caller, [new Block(0) { End = 0x40, Statements = [.. body, new Return(0x38)] }], call, out var binding, out _, out _, layout, others);
            return binding;
        }
        check.True(Guarded(settled: true, useGuarded, never).Method?.Method == useGuarded, "这次调用时槽里整个写入的就是接收者的类型时，免去类初始化依据");
        check.True(Guarded(settled: false, useGuarded, never) is { Method: null, SurvivingCandidates: [var waived] } && waived.Method == useGuarded
            && Guarded(settled: false, useHalf, useGuarded) is { Method: null, SurvivingCandidates: [var likely, _] } && likely.Method == useGuarded, "反例：只有整个方法共用的单元类型作证时，既不能算唯一，也不能把它排除、留下错的那个");

        // 候选大小不同时没有公共签名，提升只知道槽的第一个字节被取走，后一半单独成了 SSA 值，写入被当作死赋值删去。
        MethodDef[] Split(MethodDef[] candidates, Stmt[] writes, params Stmt[] after)
        {
            var call = Invoke(0x30, entry, frame, Expr.C(0, 64)) with { StackPointer = new FrameAddress(-0x80) };
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [new Block(0) { End = 0x40, Statements = [.. writes, call, .. after, new Return(0x3c)] }] };
            function.Renumber();
            var facts = f.BuildFacts(new() { [entry] = [.. candidates.Select(c => new MethodRef(c, [], []))] });
            var shapes = new CallShapes(facts, facts.Abi, (_, _) => false);
            var method = new MethodRef(caller, [], []);
            var signature = facts.Abi.Machine(method, out _)!;
            if (!MemoryPromotion.Run(function, signature, shapes.Of, facts.Abi, new Cpp2CS.Machine.Ssa.ConservativeCallModel(facts.Abi.Convention), facts.Abi.Convention.StackPointer).TryGet(out var cells, out _)) return [];
            call = function.EntryBlock.Statements.OfType<Call>().Single();
            check.True(cells.Cells.Any(c => c.Start == slot + 8 && c.Promoted) && function.EntryBlock.Statements.OfType<Store>().Count(s => s.Address < 0x30) == 1, "提升把槽的后一半切成单独的单元，写入成了死赋值");
            var environment = new MethodEnvironment(method, signature, shapes) { Layout = cells };
            var binding = new TypeOracle(f.Types, facts, method, shapes.Of, ValueModel.Build(function, environment), cells).Binding(call);
            return binding.Method is { } only ? [only.Method] : [.. binding.SurvivingCandidates?.Select(c => c.Method) ?? []];
        }
        Stmt At(ulong address, long offset, Expr value) => new Store(address, new FrameAddress(slot + offset), value);
        check.True(Split([useHalf, useLongs], [At(0x20, 0, Argument(1)), At(0x24, 8, Argument(1))]).SequenceEqual([useLongs, useHalf]), "两个字段都写过的结构体排在只有首字段的小结构体前面，小结构体不能成为唯一");
        // 尾部 16 字节是一个单元：先整个清零，再分两次写入。后两次没有人读，追溯时仍要看到它们写入的值，不能是写入之前的零。
        var (_, useNumbers) = Struct("Numbers", 24, (f.Int64, 0), (f.Int64, 8), (f.Int64, 16));
        var (_, useReferring) = Struct("Named", 24, (f.Int64, 0), (f.Int64, 8), (f.Object, 16));
        Stmt[] cleared = [At(0x14, 8, Fold.Convert(ConvKind.ZeroExtend, Expr.C(0, 64), 128)), At(0x20, 0, Argument(1)), At(0x24, 8, Argument(1)), At(0x28, 16, Argument(2))];
        check.True(Split([useHalf, useNumbers], cleared).SequenceEqual([useHalf]), "尾部单元里 +10h 处写的是引用，那里是整数的结构体出局");
        check.True(Split([useHalf, useReferring], cleared).SequenceEqual([useReferring, useHalf]), "尾部单元里 +10h 处写的是引用，那里是引用的结构体留下");
        // 调用之后只读尾部单元的低半：单元的最后一次写入是高半，它写入的值调用时在槽里，不能当作没有人读。
        var (reread, wide, low) = (new Variable(Storage.Temp(40), 1), new Variable(Storage.Vec(1), 1), new Variable(Storage.Vec(2), 0));
        check.True(Split([useHalf, useNumbers], cleared, new Define(0x34, reread, new Load(new FrameAddress(slot + 8), 64)), new Store(0x38, Argument(0), new Use(reread, 64))).SequenceEqual([useHalf]), "尾部单元的高半只在调用时在槽里：之后只读低半，写入的引用仍看得到");
        // 尾部由一个 128 位寄存器整个写入，引用在它的高半；寄存器另有一处只读低半的使用。整个写入是死赋值，它读过高半。
        Stmt[] packed = [new Define(0x10, wide, new Insert(new Use(low, 128), Argument(2), 64)), At(0x20, 0, Argument(1)), At(0x24, 8, new Use(wide, 128))];
        check.True(Split([useHalf, useNumbers], packed, new Store(0x34, Argument(0), new Use(wide, 64))).SequenceEqual([useHalf]), "寄存器整个存进尾部单元之后只有低半的活使用：存进去的引用仍看得到");
        check.True(Split([useHalf, useNumbers], packed, new Define(0x34, reread, new Load(new FrameAddress(slot + 8), 64)), new Store(0x38, Argument(0), new Use(reread, 64))).SequenceEqual([useHalf]), "寄存器整个存进尾部单元，之后只读单元的低半：存进去的引用仍看得到");
    }

    /// <summary>入口的各候选签名不同时，调用带着的 MethodInfo 指名其中一个，签名随之确定；MethodInfo 在栈上时留给逐候选核对。</summary>
    private static void NamedEntries(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const ulong entry = 0x5e00;

        var f = BuildFixture();
        var abi = new Win64ManagedAbi(new TestLayouts(), TargetDataLayout.PeX64, X64Machine.CreateWin64Convention());
        var registers = abi.Convention.IntegerArguments;
        var owner = f.AddType("Tests.dll", "Owner", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var token = 0x06000600u;
        (MethodDef Method, TypeRef Parameter) Generic(string name, params TypeRef[] before)
        {
            var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 };
            var type = new GenericParameterRef("T", true, 0) { Parameter = parameter };
            var method = f.AddMethod(owner, name, shared, f.Void, token++, [.. before.Select((t, i) => f.Param($"a{i}", t)), f.Param("value", type)]);
            method.GenericParameters = [parameter];
            return (method, type);
        }
        var prior = new MethodRef(f.AddMethod(owner, "Prior", shared, f.Int64, token++, f.Param("a", f.Int64), f.Param("b", f.Object)), [], []);
        var generic = Generic("Take", f.Int64).Method;
        var (named, foreign) = (new MethodRef(generic, [], [f.Object]), new MethodRef(Generic("Foreign", f.Int64).Method, [], [f.Object]));
        var longer = new MethodRef(f.AddMethod(owner, "Longer", shared, f.Void, token++, f.Param("a", f.Int64), f.Param("b", f.Object), f.Param("c", f.Object), f.Param("d", f.Object)), [], []);
        var caller = f.AddMethod(owner, "Caller", shared, f.Void, token++, f.Param("number", f.Int64), f.Param("item", f.Object), f.Param("rest", f.Object));
        Expr Argument(int index) => new Use(new Variable(registers[index], 0), 64);
        Func<ulong, Storage, bool>? ignores = null;
        CallBinding Resolve(MethodRef[] candidates, Expr[] arguments, out CallShape shape, params Stmt[] before)
        {
            var call = new Call(0x20, CallKind.Direct, Expr.C(entry, 64)) { Sources = [.. arguments.Select((_, i) => abi.Convention.IntegerArgument(i))], Arguments = arguments };
            AnalyzeFoldedMethodRefs(f, entry, candidates, caller, [new Block(0) { End = 0x40, Statements = [.. before, call, new Return(0x24)] }], call, out var binding, out _, out var shapes, abi: abi, unused: ignores);
            shape = shapes.Of(call);
            return binding;
        }
        static Expr Info(MethodRef method) => new Symbol(SymbolKind.Method, method);
        MethodRef[] folded = [longer, named];
        check.True(Resolve(folded, [Argument(0), Argument(1), Info(named)], out var known).Method?.Method == generic
            && known is { IsFolded: true, HasMixedAbi: false, Signature.MethodInfo: { } info } && info.Register == registers[2], "MethodInfo 指名折叠入口的一个候选时，签名随之确定");
        // 只有返回值不同时，各候选的 MethodInfo 在同一个寄存器里。
        var returning = new MethodRef(f.AddMethod(owner, "Returning", shared, f.Int64, token++, f.Param("a", f.Int64), f.Param("b", f.Object)), [], []);
        check.True(Resolve([returning, named], [Argument(0), Argument(1), Info(named)], out _).Method?.Method == generic, "候选只差返回值时，指名之后不再因签名不一致而放弃");
        check.True(Resolve(folded, [Argument(0), Info(named), Argument(1)], out var misplaced).Method is null && misplaced.Signature is null, "反例：MethodInfo 不在被指名方法接收它的寄存器里");
        Resolve(folded, [Argument(0), Argument(1), Info(foreign)], out var elsewhere);
        check.True(elsewhere.Signature is null, "反例：被指名的方法不在这个入口上");
        check.True(Resolve(folded, [Argument(1), Argument(1), Info(named)], out _).Method is null, "反例：指名之后实参的类型仍要相符");

        // 内联的委托构造把 MethodInfo 当数据写进对象，寄存器里留着它；被调方不读这个寄存器时，紧跟的调用可能是折叠在一起的另一个方法。
        ignores = (_, register) => register == registers[2];
        var residue = Resolve([prior, named], [Argument(0), Argument(1), Info(named)], out var leftover);
        check.True(residue is { Method: null, Tier: "封顶", SurvivingCandidates: [var likely, _] } && likely.Method == generic && leftover.Signature is null, "反例：被调方不读这个寄存器、另一个候选同样说得通时，寄存器里的 MethodInfo 不能指名");
        check.True(Resolve(folded, [Argument(0), Argument(1), Info(named)], out var alone).Method?.Method == generic && alone.Signature is not null, "另一个候选缺少实参时，被调方不读的 MethodInfo 仍然指名");
        // 另一个候选要把整数当 IntPtr 才说得通时，不足以怀疑 MethodInfo；被指名的那个要互转时，不因为别的候选原样相符就出局。
        TypeRef handle = new DefinitionRef(f.Model.Types.First(t => t.Name == "IntPtr"), []);
        var converted = new MethodRef(f.AddMethod(owner, "Converted", shared, f.Int64, token++, f.Param("a", handle), f.Param("b", f.Object)), [], []);
        var taking = new MethodRef(Generic("Taking", handle).Method, [], [f.Object]);
        check.True(Resolve([converted, taking], [Argument(0), Argument(1), Info(taking)], out _).Method?.Method == taking.Method, "另一个候选只有靠互转才说得通时，MethodInfo 仍然指名");
        check.True(Resolve([prior, converted, taking], [Argument(0), Argument(1), Info(taking)], out _) is { Method: null, SurvivingCandidates: [var pointed, var exact] } && pointed.Method == taking.Method && exact.Method == prior.Method,
            "有原样相符的候选时，寄存器里放着自己的 MethodInfo 的候选要互转也留下");
        var plain = new MethodRef(f.AddMethod(owner, "Plain", shared, f.Void, token++, f.Param("a", f.Int64), f.Param("b", f.Object)), [], []);
        check.True(Resolve([prior, plain], [Argument(0), Argument(1), Info(plain)], out var direct) is { Method: null, SurvivingCandidates: [var unnamed, _] } && unnamed.Method == prior.Method && direct.Signature is null, "反例：直接调用不是泛型实例的方法时不传它的 MethodInfo，寄存器里的只能是残值");
        ignores = null;
        check.True(Resolve([named, converted], [Argument(0), Argument(1), Expr.C(0, 64)], out _) is { Method: null, SurvivingCandidates: [var remaining] } && remaining.Method == converted.Method,
            "实参原样相符、但寄存器里没有它要的 MethodInfo 的候选不是目标，不妨碍考虑互转");

        // 同一定义的几个实例只差参数宽度，MethodInfo 又在栈上：逐个候选核对，不整体放弃。
        var wide = Generic("Wide", f.Int64, f.Int64, f.Int64).Method;
        MethodRef[] instances = [new(wide, [], [f.Byte]), new(wide, [], [f.Object])];
        Expr[] four = [Argument(0), Argument(0), Argument(0), Argument(1)];
        check.True(Resolve(instances, [.. four, Info(instances[1])], out var mixed).Method is { MethodArguments: [var argument] } && argument == f.Object
            && mixed is { HasMixedAbi: false, Signature.MethodInfo.Register.Bank: Bank.Stack }, "同一定义的几个实例签名不同时，由 MethodInfo 指名并得到签名，它在栈上也一样");
        // 登记的只有共享实例，实际调用的可能是共用它的另一个实例。
        check.True(Resolve(instances, four, out _) is { Method: null, SurvivingCandidates: null }
            && Resolve(instances, [.. four, new Load(Argument(2), 64)], out _) is { Method: null, SurvivingCandidates: null }, "反例：栈上的 MethodInfo 取不到确定值时，分不出是哪个实例");
        // MethodInfo 在寄存器里也一样。
        var pair = Generic("Pair").Method;
        MethodRef[] pairs = [new(pair, [], [f.Byte]), new(pair, [], [f.Object])];
        check.True(Resolve(pairs, [Argument(1), Info(pairs[1])], out _).Method is { MethodArguments: [var one] } && one == f.Object
            && Resolve(pairs, [Argument(1), new Load(Argument(2), 64)], out _) is { Method: null, SurvivingCandidates: null }, "反例：寄存器里的 MethodInfo 取不到确定值时，分不出是哪个实例");
        ignores = (_, register) => register == registers[1];
        check.True(Resolve(pairs, [Argument(1), new Load(Argument(2), 64)], out _).Method is { MethodArguments: [var shareable] } && shareable == f.Object, "被调方不读 MethodInfo 时，共用它的各实例行为相同，按共享实例写");
        ignores = null;

        // 没有实现的内部调用都指向同一个桩，签名各不相同。无参的那个跟任何现场都相容，只剩它也不说明就是它。
        MethodDef Internal(string name, params TypeRef[] parameters) => f.AddMethod(owner, name, shared, f.Void, token++, MethodImplAttributes.InternalCall, [.. parameters.Select((t, i) => f.Param($"a{i}", t))]);
        var (notify, close) = (Internal("Notify"), Internal("Close", f.Object));
        var native = new Call(0x20, CallKind.Direct, Expr.C(entry, 64)) { Sources = [registers[0]], Arguments = [Argument(0)] };
        AnalyzeFoldedMethodRefs(f, entry, [new(notify, [], []), new(close, [], [])], caller, [new Block(0) { End = 0x40, Statements = [native, new Return(0x24)] }], native, out _, out _, out var stubs, abi: abi, native: true);
        check.True(stubs.Of(native) is { IsFolded: false, Signature: null }, "反例：几个内部调用共用一个桩时不逐个候选猜测，没有签名就留洞");
    }

    /// <summary>接收者刚装箱：按装箱的类型在折叠的候选里选，不止当作 object。</summary>
    private static void BoxedReceivers(Assertions check)
    {
        const ulong entry = 0x5d80;
        var f = BuildFixture();
        var root = f.AddType("Tests.dll", "Valued", TypeAttributes.Public);
        var branch = f.AddType("Tests.dll", "Enumerated", TypeAttributes.Public);
        branch.BaseType = new DefinitionRef(root, []);
        MethodDef Same(TypeDef owner, uint token) => f.AddMethod(owner, "Same", MethodAttributes.Public, f.Void, token, f.Param("other", f.Object));
        var (rooted, branched) = (Same(root, 0x06000320), Same(branch, 0x06000321));
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000322, f.Param("other", f.Object));
        MethodDef? Pick(string name, TypeRef? baseType)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
            type.BaseType = baseType;
            var boxed = new Variable(Storage.Gpr(0), 1);
            var box = new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.Box, new DefinitionRef(type, [])), Results = [Storage.Gpr(0)], Defines = [boxed],
                Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Symbol(SymbolKind.Class, new DefinitionRef(type, [])), new FrameAddress(-0x20)] };
            var call = new Call(0x14, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)], Arguments = [new Use(boxed, 64), new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64)] };
            AnalyzeFoldedMethodRefs(f, entry, [new(branched, [], []), new(rooted, [], [])], caller, [new Block(0) { End = 0x20, Statements = [box, call, new Return(0x18)] }], call, out var binding, out _, out _);
            return binding.Method?.Method;
        }
        check.True(Pick("Pair", new DefinitionRef(root, [])) == rooted, "装箱的类型只从一个候选的声明类型派生：选它");
        check.True(Pick("Stranger", f.Object) is null, "反例：装箱的类型不从任何一个候选的声明类型派生");
    }

    /// <summary>泛型实例的调用传自己的 MethodInfo，空的 MethodInfo 说明目标不是泛型实例；委托的构造例外。</summary>
    private static void InstanceMethodInfo(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const ulong entry = 0x5d00;
        var f = BuildFixture();
        var owner = f.AddType("Tests.dll", "Owner", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var caller = f.AddMethod(owner, "Caller", shared, f.Void, 0x06000300, f.Param("item", f.Object));
        var generic = f.AddMethod(owner, "Generic", shared, f.Void, 0x06000301, f.Param("item", f.Object));
        generic.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var plain = f.AddMethod(owner, "Plain", shared, f.Void, 0x06000302, f.Param("item", f.Object));
        MethodDef? Pick(Expr info, bool unused = false)
        {
            var call = new Call(0x10, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), info] };
            AnalyzeFoldedMethodRefs(f, entry, [new(generic, [], [f.Object]), new(plain, [], [])], caller, [new Block(0) { End = 0x20, Statements = [call, new Return(0x14)] }], call, out var binding, out _, out _, unused: (_, register) => unused && register == Storage.Gpr(1));
            return binding.Method?.Method;
        }
        check.True(Pick(Expr.C(0, 64), unused: true) is null, "反例：目标不读 MethodInfo 时，空的 MethodInfo 不排除泛型实例");
        check.True(Pick(Expr.C(0, 64)) == plain, "MethodInfo 为空时排除泛型实例");
        check.True(Pick(UnknownInfo) is null, "反例：MethodInfo 来历不明时两者都可能");

        // 委托的构造由运行时实现：泛型委托也不传 MethodInfo。
        var multicast = f.AddType("mscorlib.dll", "MulticastDelegate", TypeAttributes.Public, ns: "System");
        var handler = f.AddType("Tests.dll", "Handler", TypeAttributes.Public | TypeAttributes.Sealed);
        handler.BaseType = new DefinitionRef(multicast, []);
        handler.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        const MethodImplAttributes runtime = MethodImplAttributes.Runtime;
        var nothing = new DefinitionRef(f.Model.Types.FirstOrDefault(t => t is { Name: "Void", Namespace: "System" }) ?? f.AddType("mscorlib.dll", "Void", TypeAttributes.Public, valueType: true, ns: "System"), []);
        f.AddMethod(handler, "Invoke", MethodAttributes.Public | MethodAttributes.Virtual, nothing, 0x06000303, runtime);
        var construct = f.AddMethod(handler, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, nothing, 0x06000304, runtime,
            f.Param("object", f.Object), f.Param("method", new DefinitionRef(f.Model.Types.First(t => t.Name == "IntPtr"), [])));
        var created = new Variable(Storage.Gpr(0), 1);
        var allocate = new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.NewObject, new DefinitionRef(handler, [f.Object])), Results = [Storage.Gpr(0)], Defines = [created] };
        var call = new Call(0x18, CallKind.Direct, Expr.C(entry, 64))
        {
            Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2), Storage.Gpr(3)],
            Arguments = [new Use(created, 64), new Use(new Variable(Storage.Gpr(0), 0), 64), new Symbol(SymbolKind.Method, new MethodRef(plain, [], [])), Expr.C(0, 64)],
        };
        AnalyzeFoldedMethodRefs(f, entry, [new(construct, [f.Object], []), new(plain, [], [])], caller, [new Block(0) { End = 0x20, Statements = [allocate, call, new Return(0x1c)] }], call, out var made, out _, out _);
        check.True(made.Method?.Method == construct, "泛型委托的构造不传 MethodInfo，为空时仍可选中");
    }

    /// <summary>有内容但认不出是什么的 MethodInfo 实参。</summary>
    private static readonly Expr UnknownInfo = new Load(new FrameAddress(-0x200), 64);

    internal static bool AnalyzeFolded(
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

    internal static bool AnalyzeFoldedMethodRefs(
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
        IManagedAbi? abi = null,
        Func<ulong, Storage, bool>? unused = null,
        (Block Block, Define Define)[]? dead = null,
        bool native = false)
    {
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Dead.AddRange(dead ?? []);
        function.Renumber();
        var facts = native ? f.BuildFacts(others ?? [], abi, new InternalCallImplementations(new Dictionary<ulong, MethodDef[]> { [entry] = [.. candidates.Select(c => c.Method)] }, new HashSet<ulong> { entry }))
            : f.BuildFacts(new Dictionary<ulong, MethodRef[]>(others ?? []) { [entry] = candidates }, abi);
        shapes = new CallShapes(facts, facts.Abi, unused ?? ((_, _) => false));
        var callerRef = new MethodRef(caller, [], []);
        var env = new MethodEnvironment(callerRef, facts.Abi.Machine(callerRef, out _)!, shapes);
        if (memory is not null) env.Layout = memory;
        var values = ValueModel.Build(function, env);
        oracle = new TypeOracle(f.Types, facts, callerRef, env.Shape, values, memory);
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
            ["Void"] = (1, 1), ["Boolean"] = (1, 1), ["Char"] = (2, 2), ["SByte"] = (1, 1), ["Byte"] = (1, 1),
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
                Fields = type.Definition.Fields.Where(f => !f.IsStatic).Select(f => new FieldSlot(f, f.Type.Substitute(type.Arguments, []), TypeLayout.ObjectHeaderSize + f.Offset)).ToArray(),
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

        public MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes, TypeRef returnType, uint token, params ParameterDef[] parameters) =>
            AddMethod(owner, name, attributes, returnType, token, 0, parameters);

        public MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes, TypeRef returnType, uint token, MethodImplAttributes implementation, params ParameterDef[] parameters) =>
            AddMethod(owner, name, attributes, returnType, token, implementation, -1, parameters);

        public MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes, TypeRef returnType, uint token, MethodImplAttributes implementation, int slot, ParameterDef[] parameters)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = token,
                Attributes = attributes, ImplAttributes = implementation, Slot = slot, ReturnType = returnType, Parameters = parameters,
            };
            methods.Add(method);
            owner.Methods = [.. owner.Methods, method];
            RebuildModel();
            return method;
        }

        public ParameterDef Param(string name, TypeRef type) => new(name, type, 0, null, false);

        public ProgramFacts BuildFacts(Dictionary<ulong, MethodRef[]> entriesByAddress, IManagedAbi? abi = null, InternalCallImplementations? internalCalls = null)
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
                InternalCalls = internalCalls ?? InternalCallImplementations.Empty,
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

using System.Reflection;
using Cpp2CS.Calls;
using Cpp2CS.Facts;
using Cpp2CS.Input;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Algebra;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Output;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;
using Cecil = Mono.Cecil;
using Cil = Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>用匹配输入提供类型与运行时定义；证明边界使用独立的小型托管方法体。</summary>
internal static class ArchitectureChecks
{
    public static int Run(string binary, string metadata, string cache)
    {
        var facts = FactsBuilder.Build(binary, metadata, options: new RecoveryOptions { FactCacheFile = Path.GetFullPath(cache) }, derived: KernelDerivedFactsBuilder.Instance);
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var checks = new Assertions();
        var sharedReference = facts.Model.RuntimeTypes.OfType<DefinitionRef>().First(d => !d.Definition.IsValueType && FieldLayouts.IsFullyShared(d));
        var referenceShape = new Aapcs64Classifier(facts.Layouts, facts.RuntimeLayout).Describe(sharedReference);
        checks.True(referenceShape.Kind == Aapcs64Classifier.Kind.Pointer && referenceShape.Size == 8,
            "含共享类型参数的引用仍按 AAPCS64 指针传递");
        // 环境变量 CHECKS_ONLY 给出逗号分隔的检查方法名时只运行这些检查（定向验证用）。
        if (Environment.GetEnvironmentVariable("CHECKS_ONLY") is { Length: > 0 } only)
        {
            foreach (var name in only.Split(','))
            {
                var method = typeof(ArchitectureChecks).GetMethod(name, BindingFlags.NonPublic | BindingFlags.Static)
                    ?? throw new ArgumentException($"没有检查 {name}");
                method.Invoke(null, method.GetParameters().Select(p => p.ParameterType == typeof(Assertions) ? checks
                    : p.ParameterType == typeof(ManagedTypes) ? (object)types : facts).ToArray());
            }
            return checks.Finish("架构边界");
        }
        Convergence(checks, types);
        Identities(checks, types);
        CallIdentities(checks);
        TailCallIdentities(checks, facts, types);
        PackedFieldAlignment(checks, facts, types);
        MethodPointers(checks, facts, types);
        SharedInterfacePartitions(checks);
        SharedInterfaceContinuations(checks);
        LowHalfArithmetic(checks);
        InvokerArguments(checks, facts, types);
        DispatchedInvokers(checks, facts, types);
        VariableSizedStorage(checks, facts, types);
        SharedValueModel(checks, facts, types);
        FrameForwards(checks, facts);
        ExceptionShapes(checks, types);
        ExternCallChecks.PlatformInvokeDescriptors(checks, facts);
        RuleSwitchChecks.Run(checks, facts);
        PlatformInvokePublicationChecks.Run(checks, facts, binary, metadata);
        ControlFlowChecks.Run(checks, types);
        StackBoxes(checks, facts, types);
        TypeTestResults(checks, facts, types);
        ExceptionStacks(checks, facts);
        FieldAvailability(checks, types);
        PartialScalarCells(checks, facts, types);
        UnusedCallStacks(checks, facts, types);
        EntryKinds(checks, facts, types);
        Templates(checks, types);
        RepeatedExitCopies(checks, types);
        CallerArgumentsAtExit(checks, types);
        PriorExitLocals(checks, types);
        DuplicatedInlineSuffix(checks, types);
        Accessors(checks, types);
        ClosedGenericAccess(checks, types);
        StaticAccessorReferences(checks, types);
        StaticGenericLocations(checks, facts, types);
        ReturnedTemplates(checks, types);
        ReturnedPredicates(checks, types);
        ReturnedFields(checks, types);
        NestedEnumStack(checks);
        InterfaceSlots(checks, types);
        RepresentationCopies(checks, facts, types);
        ExplicitLayoutViews(checks, types);
        ConstructorStoreOrder(checks, types);
        ConstructorPreludeStores(checks, types);
        ConstructorContracts(checks, types);
        Effects(checks, types);
        TypeUses(checks, facts, types);
        LowBitArithmetic(checks);
        PackedPhiSlices(checks);
        JoinedPhiSlices(checks);
        AssembledPieces(checks);
        CleanupDispatch(checks);
        PromotedDelegates(checks, facts, types);
        MathImports(checks, types);
        ConstantMemoryCopies(checks, facts, types);
        ThrowObservedCells(checks, facts, types);
        AddressableCellTypes(checks, facts, types);
        ArrayIndices(checks);
        Barriers(checks, types);
        UnchangedBarriers(checks, facts);
        CardMarkingBarriers(checks);
        OutlinedExchanges(checks);
        ForwardingWrappers(checks);
        EmptyBarriers(checks);
        CheckedByteArrays(checks, facts);
        ArrayElementTypes(checks, facts, types);
        PhiLoadWidths(checks, facts);
        FloatingOperands(checks, facts, types);
        StackGuards(checks, facts);
        ClassLayoutGuards(checks, facts);
        CompleteArmChecks.Run(checks, facts);
        CheckEdgeChecks.Run(checks, facts);
        CompleteArmChecks.MergedReferenceCast(checks, facts);
        return checks.Finish("架构边界");
    }

    /// <summary>
    /// 声明了 packing 的值类型作别的类型的字段：2022.2 之前，packing 使它的对齐不到 4 时按它里面字段自己的对齐排，之后一律照 packing 之后的对齐排。
    /// 泛型实例的静态字段偏移只能算出来，System.Numerics.Vector&lt;T&gt; 的 Register 就是这样一个字段。
    /// </summary>
    private static void PackedFieldAlignment(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        FieldDef Field(TypeDef owner, int index, string name, TypeRef type, FieldAttributes attributes = FieldAttributes.Public) =>
            new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = attributes, Offset = -1 };
        string Statics(string version, int packing)
        {
            var packed = new TypeDef
            {
                Index = 880, Name = "Packed", Namespace = "Tests", Assembly = "Tests.dll", Token = 0, Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout,
                IsValueType = true, IsEnum = false, PackingSize = packing, BaseType = new DefinitionRef(facts.Model.Types.First(t => t.FullName == "System.ValueType"), []),
            };
            packed.Fields = [Field(packed, 880, "Tag", types.Byte), Field(packed, 881, "Value", types.Int64)];
            var holder = Type("PackedHolder", 881);
            holder.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
            holder.Fields = [Field(holder, 882, "Count", types.Int32, FieldAttributes.Public | FieldAttributes.Static),
                Field(holder, 883, "Value", new DefinitionRef(packed, []), FieldAttributes.Public | FieldAttributes.Static)];
            var layout = new FieldLayouts(facts.Model, RuntimeLayoutTable.Get(facts.Model.TargetAbi, version)).Of(new(holder, [types.Int32]))!;
            return string.Join(" ", layout.Statics.Select(f => $"{f.Field.Name}+{f.Offset}"));
        }
        check.Equal("Count+0 Value+8", Statics("2021.3", 1), "packing 为 1 的值类型作字段，按里面字段自己的对齐排");
        check.Equal("Count+0 Value+4", Statics("2021.3", 4), "packing 之后的对齐到了 4，照它排");
        check.Equal("Count+0 Value+4", Statics("2022.3", 1), "没有 naturalAligment 的版本，照 packing 之后的对齐排");
    }

    private static void MethodPointers(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var owner = Type("PointerTargets", 820);
        var first = MethodRef.Open(Method(owner, "First", 820));
        var second = MethodRef.Open(Method(owner, "Second", 821));
        Call Pointer(MethodRef method, int width = 64, int offset = 0) => new(4, CallKind.Indirect,
            new Load(offset == 0 ? new Symbol(SymbolKind.Method, method)
                : new Binary(BinOp.Add, new Symbol(SymbolKind.Method, method), Expr.C((ulong)offset, 64), 64), width))
            { Op = new(OpKind.CallMethodPointer, null) };
        var a = Pointer(first);
        var b = Pointer(second);
        var narrow = Pointer(first, 32);
        var invoker = Pointer(first, 64, facts.RuntimeLayout.MethodInvoker);
        // virtualMethodPointer：没有接收者转换的方法与 methodPointer 同一入口。
        var viaVirtual = facts.RuntimeLayout.MethodVirtualPointer;
        var structure = new TypeDef
        {
            Index = 821, Name = "PointerStruct", Namespace = "Tests", Assembly = "Tests.dll", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        };
        var boxed = Pointer(MethodRef.Open(Method(structure, "Instance", 822)), offset: viaVirtual);
        var unboxed = Pointer(MethodRef.Open(Method(structure, "Instance", 822)));
        var shared = MethodRef.Open(Method(structure, "Static", 823, MethodAttributes.Public | MethodAttributes.Static));
        var statics = Pointer(shared, offset: viaVirtual);
        var reference = Pointer(first, offset: viaVirtual);
        var generic = Method(owner, "Generic", 824);
        generic.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        MethodRef Instance(TypeRef argument) => new(generic, [], [argument]);
        Call Passing(MethodRef other) => Pointer(Instance(types.Object), offset: viaVirtual) with { Arguments = [new Symbol(SymbolKind.Method, other)], Sources = [Storage.Gpr(0)] };
        var (same, different) = (Passing(Instance(types.Object)), Passing(Instance(types.String)));
        var block = new Block(0) { Statements = [a, b, narrow, invoker, boxed, unboxed, statics, reference, same, different, new Return(8)] };
        var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] };
        var values = ValueModel.Build(function, new EmptyEnvironment());
        var oracle = new TypeOracle(types, facts, first, c => new(c, [], null), values);
        var targets = DispatchResolution.Find(function, values, oracle);
        check.True(targets.GetValueOrDefault(a.Site).Method == first && targets.GetValueOrDefault(b.Site).Method == second,
            "符号求值后的同地址调用按各自 MethodInfo 解析");
        check.True(!targets.ContainsKey(narrow.Site) && !targets.ContainsKey(invoker.Site),
            "非完整方法指针与 invoker 入口不使用普通调用签名");
        check.True(targets.GetValueOrDefault(reference.Site).Method == first && targets.GetValueOrDefault(statics.Site).Method == shared,
            "引用类型的方法与静态方法：virtualMethodPointer 就是该方法的入口");
        check.True(!targets.ContainsKey(boxed.Site) && targets.ContainsKey(unboxed.Site), "值类型的实例方法：virtualMethodPointer 可能是转接函数，只认 methodPointer");
        check.True(targets.GetValueOrDefault(same.Site).Method == Instance(types.Object) && !targets.ContainsKey(different.Site),
            "实参传入同一定义的其他实例时，不按指针所在的 MethodInfo 解析");
        check.True(targets.Values.All(t => t.Exact) && targets[a.Site].Apply(a).ExactEntry, "经 MethodInfo 取出的方法指针直接进入该方法体，不是分派");
    }

    private static void PartialScalarCells(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var owner = Type("ScalarStorage", 810);
        var method = MethodRef.Open(Method(owner, "Fill", 810, MethodAttributes.Public | MethodAttributes.Static));
        method.Method.ReturnType = types.Int32;
        var sink = MethodRef.Open(Method(owner, "Consume", 811, MethodAttributes.Public | MethodAttributes.Static));
        sink.Method.Parameters = [new("bytes", new PointerRef(types.Byte), 0, null, false)];
        sink.Method.ReturnType = types.Int32;
        var abi = new ManagedAbi(facts.Layouts, facts.RuntimeLayout);
        var shapes = new CallShapes(facts, abi, (_, _) => false);
        var cell = new Cell(0, LocalSpace.Frame, -8, 8, "调用实参");
        TypeOracle Analyze(bool initialize, bool late = false)
        {
            var store = new Store(4, new FrameAddress(-7), Expr.C(0xab, 8));
            var call = new Call(12, CallKind.Direct, Expr.C(1, 64))
                { Resolved = sink, Arguments = [new FrameAddress(-8)], Sources = [Storage.Gpr(0)] };
            var block = new Block(0) { Statements = [store, call, new Return(16)] };
            if (initialize) block.Statements.Insert(late ? 1 : 0, new Store(0, new FrameAddress(-8), Expr.C(0, 64)));
            var function = new MachineFunction { Entry = 0, Range = new(0, 20, CodeRegion.Managed, default), Blocks = [block] };
            function.Renumber();
            var environment = new MethodEnvironment(method, abi.Machine(method, out _)!, shapes);
            return new(types, facts, method, environment.Shape, ValueModel.Build(function, environment), new([cell]));
        }
        var initialized = Analyze(true);
        var start = new LocalSym(LocalSpace.Frame, -8);
        check.True(initialized.CellType(cell) == types.UInt64, "完整初始化后的字节写入保留共同标量存储");
        check.True(initialized.Locate(start, 8) is null && initialized.Split(start, 8) is [{ FieldBit: 0, Width: 8 }],
            "首字节写入仍是部分更新，不能覆盖整个标量");
        check.True(initialized.Split(new LocalSym(LocalSpace.Frame, -7), 8) is [{ FieldBit: 8, Width: 8 }],
            "内部字节更新保留相邻位");
        check.True(Analyze(false).CellType(cell) is null && Analyze(true, true).CellType(cell) is null,
            "部分写入前没有完整初始化时不引入读改写");
    }

    private static void StackBoxes(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var definition = new TypeDef { Index = 800, Assembly = "Tests.dll", Namespace = "Tests", Name = "State", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = true, IsEnum = true, BaseType = new DefinitionRef(types.CorlibDefinition("System.Enum")!, []) };
        var type = new DefinitionRef(definition, []);
        var method = new MethodRef(types.CorlibDefinition("System.Enum")!.Methods.Single(m => m.Name == "ToString" && m.Parameters.Count == 0), [], []);
        var abi = new ManagedAbi(facts.Layouts, facts.RuntimeLayout);
        var stranger = new MethodRef(types.CorlibDefinition("System.Text.StringBuilder")!.Methods.First(m => !m.IsStatic), [], []);
        bool Run(string? variant = null)
        {
            var entry = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
            var left = new Block(4) { Statements = variant == "fragment" ? [new Store(4, new FrameAddress(-15), Expr.C(1, 8)), new Jump(4, 12)]
                : [new Store(4, new FrameAddress(-16), Expr.C(1, 32)), new Jump(4, 12)] };
            var right = new Block(8) { Statements = variant == "missing" ? [new Jump(8, 12)]
                : [new Store(8, new FrameAddress(-16), Expr.C(2, 32)), new Jump(8, 12)] };
            var call = new Call(24, CallKind.Direct, Expr.C(1, 64))
                { Arguments = [new FrameAddress(-32), Expr.C(0, 64)], Sources = [Storage.Gpr(0), Storage.Gpr(1)] };
            var last = new Block(12) { Statements = [
                new Store(12, new FrameAddress(-32), new Symbol(SymbolKind.Class, type)),
                new Store(16, new FrameAddress(-24), Expr.C(variant == "monitor" ? 0 : ulong.MaxValue, 64)), call, new Return(28)] };
            if (variant is "alias" or "unrelated") last.Statements.Insert(2, new Call(20, CallKind.Indirect, Expr.C(2, 64))
                { Arguments = variant == "alias" ? [new FrameAddress(-32)] : [], Sources = variant == "alias" ? [Storage.Gpr(0)] : [] });
            if (variant == "partial") last.Statements.Insert(2, new Store(20, new FrameAddress(-15), Expr.C(0, 8)));
            MachineFunction.AddEdge(entry, left); MachineFunction.AddEdge(entry, right);
            MachineFunction.AddEdge(left, last); MachineFunction.AddEdge(right, last);
            var function = new MachineFunction { Entry = 0, Range = new(0, 32, CodeRegion.Managed, default), Blocks = [entry, left, right, last] };
            MethodRef[] registered = variant switch { "folded" => [stranger, method], "strangers" => [stranger, stranger], _ => [method] };
            CallShape Shape(Call c) => new(c, ReferenceEquals(c, call) ? registered : [], ReferenceEquals(c, call) ? abi.Machine(method, out _) : null);
            var changed = StackBoxingPass.Run(function, new CallMemoryEffects(Shape, abi), Shape, _ => 4, () => new(Storage.Temp(800), 1), facts.RuntimeLayout, facts.Abi.Convention);
            return changed && last.Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.Box
                && c.Arguments[1] == new FrameAddress(-16)) && last.Statements.OfType<Store>().Count() >= 2;
        }
        check.True(Run(), "栈上枚举装箱保留两条路径的有效载荷，以原存储作为装箱来源");
        check.True(Run("unrelated"), "未取得栈对象地址的调用不破坏对象头证明");
        check.True(!Run("monitor"), "栈对象标志不匹配时拒绝装箱归一");
        check.True(!Run("missing"), "任一路径缺少有效载荷写入时拒绝装箱归一");
        check.True(!Run("alias"), "取得栈对象地址的未知调用阻断装箱证明");
        check.True(Run("partial"), "载荷可以由完整写入与之后的部分改写拼成");
        check.True(!Run("fragment"), "任一路径只写了载荷的部分字节时拒绝装箱归一");
        check.True(Run("folded") && !Run("strangers"), "折叠的入口上有一个是基类的方法就够；反例：一个也不是");
    }

    private static void FieldAvailability(Assertions check, ManagedTypes types)
    {
        var method = new MethodRef(types.Corlib("System.Object").Definition.Methods.First(), [], []);
        var owner = types.Corlib("System.Text.StringBuilder");
        var instance = owner.Definition.Fields.Where(f => !f.IsStatic).Take(2).Select(f => new FieldRef(f, owner)).ToArray();
        ManagedValue Field(int index) => new FieldValue(new ArgumentValue(-1, owner, 64), instance[index], types.Int32, 32);
        LocalValue Local(int id) => new(new Variable(Storage.Temp(960 + id), 1), types.Int32, 32);
        var (saved, copied) = (Local(0), Local(1));
        ManagedStatement Read(ulong at, int field = 0) => new ManagedAssignment(at, saved, Field(field));
        ManagedBlock To(ulong at, ulong to, params ManagedStatement[] statements) => new(at, [.. statements, new ManagedJump(at, new ManagedEdge(to, []))]);
        ManagedBlock End(ulong at) => new(at, [new ManagedReturn(at, null)]);
        var evidence = new InlineEvidence(types, method, _ => null);
        bool Holds(ManagedBody body, Variable variable, ulong at, int field = 0) =>
            RegionProver.SameAtEntry(types, evidence, body, at, 0, variable == saved.Variable ? saved : copied, Field(field));
        ManagedBody Body(params ManagedBlock[] blocks) => new(method, blocks);

        check.True(Holds(Body(To(1, 2, Read(1)), End(2)), saved.Variable, 2), "读入局部之后，它就是字段的内容");
        var other = new ManagedStore(1, Field(1), new ConstantValue(0, types.Int32, 32));
        check.True(Holds(Body(To(1, 2, Read(1), other), End(2)), saved.Variable, 2), "写别的字段不影响");
        var same = new ManagedStore(1, Field(0), new ConstantValue(0, types.Int32, 32));
        check.True(!Holds(Body(To(1, 2, Read(1), same), End(2)), saved.Variable, 2), "写这个字段之后不再相等");
        var call = new ManagedCall(1, new ManagedInvocation(method, null, [], false), null);
        check.True(!Holds(Body(To(1, 2, Read(1), call), End(2)), saved.Variable, 2), "调用可能写任何字段");
        var branch = new ManagedBranch(1, new ConstantValue(1, types.Boolean, 8), new ManagedEdge(2, []), new ManagedEdge(3, []));
        check.True(Holds(Body(new(1, [branch]), To(2, 4, Read(2)), To(3, 4, Read(3)), End(4)), saved.Variable, 4), "每条入边都读同一个字段时，合流后仍相等");
        check.True(!Holds(Body(new(1, [branch]), To(2, 4, Read(2)), To(3, 4, Read(3, 1)), End(4)), saved.Variable, 4), "入边读不同的字段时，合流后不知道");
        check.True(!Holds(Body(new(1, [branch]), To(2, 4, Read(2)), To(3, 4), End(4)), saved.Variable, 4), "只有一条入边读过时，合流后不知道");
        var copy = new ManagedJump(1, new ManagedEdge(2, [new ManagedCopy(copied, saved)]));
        check.True(Holds(Body(new(1, [Read(1), copy]), End(2)), copied.Variable, 2), "边上的复制传递事实");
        var loop = Body(To(1, 2, Read(1)), new(2, [new ManagedBranch(2, new ConstantValue(1, types.Boolean, 8), new ManagedEdge(3, []), new ManagedEdge(4, []))]), To(3, 2, same), End(4));
        check.True(!Holds(loop, saved.Variable, 2), "回边上写过字段时，循环头不再相等");
        // 写入常量之后，被赋予同一常量的局部就是这个字段的当前值；与读取汇合时仍相等，写别的值或调用后失效。
        ManagedStatement Zero(ManagedValue field) => new ManagedStore(1, field, new ConstantValue(0, types.Int32, 32));
        ManagedStatement Const(ulong at) => new ManagedAssignment(at, saved, new ConstantValue(0, types.Int32, 32));
        check.True(Holds(Body(To(1, 2, Zero(Field(0)), Const(1)), End(2)), saved.Variable, 2), "写入常量之后，同一常量的局部等于该字段");
        check.True(!Holds(Body(To(1, 2, Zero(Field(0)), new ManagedStore(1, Field(0), new ConstantValue(1, types.Int32, 32)), Const(1)), End(2)), saved.Variable, 2), "字段已改写成别的常量时不相等");
        check.True(!Holds(Body(To(1, 2, Zero(Field(0)), call, Const(1)), End(2)), saved.Variable, 2), "调用之后不再知道字段的内容");
        check.True(Holds(Body(new(1, [branch]), To(2, 4, Read(2)), To(3, 4, Zero(Field(0)), Const(3)), End(4)), saved.Variable, 4), "读取与常量写入汇合后仍等于该字段");
    }

    private static void ExceptionStacks(Assertions check, ProgramFacts facts)
    {
        static Variable V(int id) => new(Storage.Temp(900 + id), 1);
        static Expr Slot(long buffer, Expr index) => new Binary(BinOp.Add, new FrameAddress(buffer), new Binary(BinOp.Shl, index, Expr.C(3, 64), 64), 64);

        // 下标写入之后读固定偏移：写入不是 top() 的来源。catch 路径上是异常栈的 push，其他路径上是普通的栈上数组。
        // 读取的位置在数组上方时，只有它是长度槽（下标读自这里）才能确定数组止于它；否则可能就是数组的一个元素。
        bool PushKept(bool inCatch, long readAt = -48, bool length = false)
        {
            var push = new Store(8, Slot(-32, length ? new Load(new FrameAddress(readAt), 64) : new Use(V(0), 64)), new Use(V(1), 64));
            var read = new Define(12, V(2), new Load(new FrameAddress(readAt), 64));
            var entry = new Block(0) { Statements = [new Jump(0, 8)] };
            var body = new Block(8) { IsLandingPad = inCatch, Statements = [push, read, new Return(16)] };
            MachineFunction.AddEdge(entry, body);
            var function = new MachineFunction { Entry = 0, Range = new(0, 20, CodeRegion.Managed, default), Blocks = [entry, body] };
            ExceptionStackValues.Run(function);
            return body.Statements.OfType<Store>().Any();
        }
        check.True(PushKept(inCatch: false), "不在 catch 路径上的下标写入是普通数组，内容可能被固定偏移读取，不能删");
        check.True(!PushKept(inCatch: true), "catch 路径上的 push 没有 top() 读取时删去");
        check.True(!PushKept(inCatch: true, readAt: -16, length: true) && PushKept(inCatch: true, readAt: -16), "数组上方读取的是长度槽时删去；不能确定时保留");

        // 栈深是 φ，两条入边上栈顶已写入；variant 在 φ 之后、读取之前又写一次，入边上的内容就不再是栈顶。
        bool TopReplaced(bool pushedAfterMerge)
        {
            var (first, second) = (V(0), V(1));
            var left = new Block(4) { Statements = [new Define(4, V(2), Expr.C(0, 64)), new Define(4, first, Expr.C(0x11, 64)),
                new Store(4, new FrameAddress(-24), new Use(first, 64)), new Jump(4, 12)] };
            var right = new Block(8) { Statements = [new Define(8, V(3), Expr.C(0, 64)), new Define(8, second, Expr.C(0x22, 64)),
                new Store(8, new FrameAddress(-24), new Use(second, 64)), new Jump(8, 12)] };
            var entry = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
            var next = new Binary(BinOp.Add, new Use(V(4), 64), Expr.C(1, 64), 64);
            var load = new Define(20, V(5), new Load(Slot(-32, next), 64));
            var merge = new Block(12) { Statements = [new Phi(12, V(4), [V(2), V(3)]), load, new Return(24)] };
            if (pushedAfterMerge) merge.Statements.Insert(1, new Store(16, Slot(-32, next), new Use(V(6), 64)));
            MachineFunction.AddEdge(entry, left); MachineFunction.AddEdge(entry, right);
            MachineFunction.AddEdge(left, merge); MachineFunction.AddEdge(right, merge);
            var function = new MachineFunction { Entry = 0, Range = new(0, 28, CodeRegion.Managed, default), Blocks = [entry, left, right, merge] };
            function.Renumber();
            var fresh = 950;
            CallShape Shape(Call c) => new(c, [], null);
            ExceptionStackValues.TopValues(function, new CallMemoryEffects(Shape, new ManagedAbi(facts.Layouts, facts.RuntimeLayout)), () => new(Storage.Temp(fresh++), 1));
            return !merge.Statements.OfType<Define>().Any(d => d.Target == V(5) && d.Value is Load);
        }
        check.True(TopReplaced(pushedAfterMerge: false), "栈深是 φ 时栈顶按入边取到达的写入");
        check.True(!TopReplaced(pushedAfterMerge: true), "φ 之后又写了数组时不按入边取栈顶");
    }

    private static void CallIdentities(Assertions check)
    {
        var call = new Call(0, CallKind.Direct, Expr.C(4, 64));
        var other = new Call(0, CallKind.Direct, Expr.C(4, 64));
        check.True(!ReferenceEquals(call.Site, other.Site), "来源地址和操作数相同不代表同一次调用");
        check.True(ReferenceEquals(call.Site, (call with { Kind = CallKind.Indirect }).Site), "原调用的改写保留调用点身份");
        var copy = call.Duplicate();
        check.True(!ReferenceEquals(call.Site, copy.Site) && ReferenceEquals(copy.Site.Origin, call.Site),
            "路径复制有独立身份并保留来源");
        var syms = new SymTable();
        check.True(!ReferenceEquals(syms.Result(call, 0, 64), syms.Result(other, 0, 64)),
            "同地址的不同调用不能共享结果原子");
        var first = new Block(0) { Statements = [call, new Jump(0, 4)] };
        var variable = new Variable(Storage.Gpr(0), 1);
        var last = new Block(4) { Statements = [new Phi(4, variable, [variable]), new Return(4)] };
        MachineFunction.AddEdge(first, last);
        var original = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [first, last] };
        var analysis = original.Copy();
        ((Phi)analysis.Blocks[1].Statements[0]).Sources[0] = new(Storage.Gpr(1), 0);
        analysis.Blocks[0].Statements.RemoveAt(0);
        check.True(first.Statements[0] == call && ((Phi)last.Statements[0]).Sources[0] == variable,
            "分析副本的语句和合流来源不修改稳定输入");
        check.True(analysis.Blocks[0].Successors[0] == analysis.Blocks[1] && analysis.Blocks[1].Predecessors[0] == analysis.Blocks[0],
            "分析副本的控制边只引用副本块");
        check.True(ReferenceEquals(((Call)original.Copy().Blocks[0].Statements[0]).Site, call.Site),
            "同一调用在不同分析版本中保留逻辑身份");
    }

    private static void TailCallIdentities(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var owner = Type("TailTargets", 700);
        var first = new MethodRef(Method(owner, "First", 700), [], []);
        var second = new MethodRef(Method(owner, "Second", 701), [], []);
        foreach (var tail in new[] { false, true })
        foreach (var sameTarget in new[] { false, true })
        {
            var leftTarget = new Variable(Storage.Gpr(9), 1);
            var rightTarget = new Variable(Storage.Gpr(9), 2);
            var mergedTarget = new Variable(Storage.Gpr(9), 3);
            var head = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
            var left = new Block(4) { Statements = [new Define(4, leftTarget, new Symbol(SymbolKind.Method, first)), new Jump(4, 12)] };
            var right = new Block(8) { Statements = [new Define(8, rightTarget, new Symbol(SymbolKind.Method, sameTarget ? first : second)), new Jump(8, 12)] };
            var call = new Call(12, tail ? CallKind.TailIndirect : CallKind.Indirect, new Use(mergedTarget, 64));
            var merge = new Block(12) { Statements = [new Phi(12, mergedTarget, [leftTarget, rightTarget]), call] };
            if (!tail) merge.Statements.Add(new Return(16));
            MachineFunction.AddEdge(head, left);
            MachineFunction.AddEdge(head, right);
            MachineFunction.AddEdge(left, merge);
            MachineFunction.AddEdge(right, merge);
            var function = new MachineFunction { Entry = 0, Range = new(0, 20, CodeRegion.Managed, default), Blocks = [head, left, right, merge] };
            check.True(tail ? MergedIndirectTails.Run(function) : Cpp2CS.Machine.Ssa.TailDuplication.Run(function, b => b == merge),
                "共享调用尾部可拆回两条入边");
            var copies = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
            check.True(copies.Length == 2 && copies.Select(c => c.Site).Distinct().Count() == 2,
                "尾部拆分后的调用点身份互不相同");
            check.True(copies.All(c => ReferenceEquals(c.Site.Origin, call.Site)), "尾部调用副本保留来源身份");
            if (copies.Select(c => c.Site).Distinct().Count() != 2) continue;
            var values = ValueModel.Build(function, new EmptyEnvironment());
            var oracle = new TypeOracle(types, facts, first, _ => throw new NotSupportedException(), values);
            var targets = DispatchResolution.Find(function, values, oracle);
            check.Equal(first, targets[left.Statements.OfType<Call>().Single().Site].Method, "左路径保留自身分派目标");
            check.Equal(sameTarget ? first : second, targets[right.Statements.OfType<Call>().Single().Site].Method,
                "相同或不同的分派目标均按各自调用点登记");
        }
    }

    private static void InvokerArguments(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var owner = Type("InvokerOwner", 770);
        var definition = Method(owner, "Invoke", 770, MethodAttributes.Public | MethodAttributes.Static);
        definition.Parameters = [new("number", types.Int32, 0, null, false), new("reference", types.Object, 0, null, false), new("output", new ByRefRef(types.Single), ParameterAttributes.Out, null, false)];
        definition.ReturnType = types.String;
        var method = new MethodRef(definition, [], []);
        var abi = new ManagedAbi(facts.Layouts, facts.RuntimeLayout);
        var signature = abi.Invoker(method);
        check.True(signature.Arguments[0] is { Transfer: Transfer.Copy, Size: 4, Access: MemoryAccess.Read }
            && signature.Arguments[1] is { Transfer: Transfer.Value, Size: 8 }
            && signature.Arguments[2] is { Transfer: Transfer.Reference, Size: 4, Access: MemoryAccess.Write },
            "invoker 分别保留标量指针、对象引用和 out 存储");
        check.True(signature.Return is { Transfer: Transfer.ResultBuffer, Size: 8, Access: MemoryAccess.Write },
            "invoker 的引用返回值同样写入返回存储");
        var entity = new Symbol(SymbolKind.Method, method);
        foreach (var samePointer in new[] { true, false })
        {
            var call = new Call(0, CallKind.Indirect, new Load(new Binary(BinOp.Add, entity, Expr.C((ulong)facts.RuntimeLayout.MethodInvoker, 64), 64), 64))
            {
                Arguments = [samePointer ? new Load(entity, 64) : Expr.C(16, 64), entity, Expr.C(0, 64), new FrameAddress(-32), new FrameAddress(-8)],
                Sources = Enumerable.Range(0, 5).Select(Storage.Gpr).ToArray(),
                Defines = [new(Storage.Gpr(0), 1)], Results = [Storage.Gpr(0)],
            };
            var block = new Block(0) { End = 4, Statements = [call, new Return(4)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [block] };
            var state = new IdiomState(new IdiomRewriter(facts), function);
            check.Equal(samePointer, state.InvokerCalls(), "invoker 入口、MethodInfo 与实际方法指针须同源");
            if (!samePointer) continue;
            var normalized = block.Statements.OfType<Call>().Single();
            check.True(normalized.Op is { Kind: OpKind.InvokeGeneric, Operand: MethodRef } && normalized.Defines.Length == 0
                && normalized.Arguments.Take(3).All(a => a is Load { Width: 64 }), "拆包读取参数槽，不提前读取标量内容或伪造返回寄存器");
        }
        var instance = MethodRef.Open(Method(owner, "Instance", 772));
        instance.Method.Parameters = definition.Parameters;
        instance.Method.ReturnType = definition.ReturnType;
        var instanceEntity = new Symbol(SymbolKind.Method, instance);
        var receiver = new Variable(Storage.Gpr(20), 1);
        var invocation = new Call(8, CallKind.Indirect, new Load(new Binary(BinOp.Add, instanceEntity, Expr.C((ulong)facts.RuntimeLayout.MethodInvoker, 64), 64), 64))
        {
            Arguments = [new Load(instanceEntity, 64), instanceEntity, new Use(receiver, 64), new FrameAddress(-32), new FrameAddress(-8)],
            Sources = Enumerable.Range(0, 5).Select(Storage.Gpr).ToArray(),
        };
        var retained = new Block(0) { Statements = [new Define(0, receiver, new Load(Expr.C(128, 64), 64)),
            new Call(4, CallKind.Direct, Expr.C(256, 64)), invocation, new Return(12)] };
        var receiverFunction = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [retained] };
        var receiverState = new IdiomState(new IdiomRewriter(facts), receiverFunction);
        check.True(receiverState.InvokerCalls() && retained.Statements.OfType<Call>().Single(c => c.Op?.Kind == OpKind.InvokeGeneric)
            .Arguments[0] == new Use(receiver, 64), "invoker 接收者保留原值，不能跨调用重新读取字段");
    }

    /// <summary>分派查找得到 MethodInfo 的 invoker 是对接收者的 callvirt；查找的对象不是接收者时不成立。</summary>
    private static void DispatchedInvokers(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var contract = Type("InvokerContract", 771);
        var declared = new MethodDef
        {
            Index = 771, Owner = contract, Name = "Run", Token = 0, Slot = 1, ImplAttributes = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract,
        };
        declared.Parameters = [new("value", types.Int32, 0, null, false)];
        declared.ReturnType = types.Int32;
        contract.Methods = [declared];
        var type = new DefinitionRef(contract, []);
        foreach (var sameReceiver in new[] { true, false })
        {
            var receiver = new Variable(Storage.Gpr(19), 0);
            var other = new Variable(Storage.Gpr(20), 0);
            var data = new Variable(Storage.Temp(880), 1);
            var slot = new Binary(BinOp.Add, new Use(data, 64), Expr.C((ulong)facts.RuntimeLayout.VirtualInvokeDataMethod, 64), 64);
            var entity = new Load(slot, 64);
            var lookup = new Call(0, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.InterfaceInvokeData, ((object?)type, 1)),
                Arguments = [new Use(receiver, 64), new Symbol(SymbolKind.Class, type), Expr.C(1, 64)],
                Results = [data.Storage], Defines = [data],
            };
            var invocation = new Call(4, CallKind.Indirect, new Load(new Binary(BinOp.Add, entity, Expr.C((ulong)facts.RuntimeLayout.MethodInvoker, 64), 64), 64))
            {
                Arguments = [new Load(new Binary(BinOp.Add, entity, Expr.C((ulong)facts.RuntimeLayout.MethodVirtualPointer, 64), 64), 64), entity,
                    new Use(sameReceiver ? receiver : other, 64), new FrameAddress(-32), new FrameAddress(-8)],
                Sources = Enumerable.Range(0, 5).Select(Storage.Gpr).ToArray(),
            };
            var block = new Block(0) { End = 8, Statements = [lookup, invocation, new Return(8)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] };
            var state = new IdiomState(new IdiomRewriter(facts), function);
            check.Equal(sameReceiver, state.InvokerCalls(), "invoker 的接收者必须是分派查找的对象");
            if (!sameReceiver) continue;
            var normalized = block.Statements.OfType<Call>().Single(c => c.Op?.Kind == OpKind.InvokeVirtualGeneric);
            check.True(normalized.Op!.Operand is MethodRef { Method: var method } && method == declared, "接口槽按接口与槽号确定声明方法");
            check.True(new CallShapes(facts, new ManagedAbi(facts.Layouts, facts.RuntimeLayout), (_, _) => false).Of(normalized) is { IsDispatch: true, IsRuntime: false, Signature.Return.Transfer: Transfer.ResultBuffer },
                "分派的 invoker 按拆包后的签名以 callvirt 调用");
        }
    }

    /// <summary>布局依赖完全共享类型参数的值类型是可变大小存储；只含数组或引用的实例布局固定。受约束调用与 unbox.any 的 helper 按完整指令证据识别。</summary>
    private static void VariableSizedStorage(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var open = new GenericParameterRef("T", false, 0);
        var shared = open with { Binding = new(NativeBindingKind.Shared, types.Object, 0) };
        var reference = open with { Binding = new(NativeBindingKind.Reference, types.Object, 0) };
        TypeDef Struct(string name, int index, params (string Name, TypeRef Type, FieldAttributes Attributes)[] fields)
        {
            var type = new TypeDef { Index = index, Name = name, Namespace = "Tests", Assembly = "Tests.dll", Token = 0, Attributes = TypeAttributes.Public, IsValueType = true, IsEnum = false };
            type.Fields = fields.Select((f, i) => new FieldDef { Index = index * 10 + i, Owner = type, Name = f.Name, Type = f.Type, Attributes = f.Attributes, Offset = 16 + i * 8 }).ToArray();
            return type;
        }
        var variable = Struct("VariableValue", 772, ("value", open, FieldAttributes.Private), ("count", types.Int32, FieldAttributes.Private));
        var nested = Struct("VariableOuter", 773, ("inner", new DefinitionRef(variable, [open]), FieldAttributes.Private));
        var fixedLayout = Struct("FixedValue", 774, ("items", new ArrayRef(open, 1), FieldAttributes.Private), ("count", types.Int32, FieldAttributes.Private));
        var onlyStatic = Struct("StaticValue", 775, ("cached", open, FieldAttributes.Static));
        check.True(SharedTypes.IsVariableSized(new DefinitionRef(variable, [shared])), "直接含共享类型参数的值类型可变大小");
        check.True(SharedTypes.IsVariableSized(new DefinitionRef(nested, [shared])), "沿值类型字段递归");
        check.True(!SharedTypes.IsVariableSized(new DefinitionRef(fixedLayout, [shared])), "只含数组的实例布局固定");
        check.True(!SharedTypes.IsVariableSized(new DefinitionRef(onlyStatic, [shared])), "静态字段不影响实例布局");
        check.True(!SharedTypes.IsVariableSized(new DefinitionRef(variable, [reference])) && !SharedTypes.IsVariableSized(new DefinitionRef(variable, [types.Int32])),
            "引用共享和具体实例布局固定");
        var holder = Type("VariableHolder", 776);
        var returns = Method(holder, "Make", 776, MethodAttributes.Public | MethodAttributes.Static);
        returns.Parameters = [new("value", types.Int32, 0, null, false)];
        returns.ReturnType = new DefinitionRef(variable, [open]);
        var signature = new ManagedAbi(facts.Layouts, facts.RuntimeLayout).Classify(new MethodRef(returns, [shared], []), out _);
        check.True(signature is { Return: { Passing: Passing.Indirect, Pieces: [{ Register: var buffer }] }, MethodInfo.Register: var info } && buffer == Storage.Gpr(1) && info == Storage.Gpr(2),
            "可变大小的返回缓冲区在显式参数之后、MethodInfo 之前");

        uint[] constrained = [0xa9bd5ffe, 0xa90157f6, 0xa9024ff4, 0xb9402808, 0xaa0503f3, 0xaa0403f4, 0xaa0303f6, 0xaa0103f5, 0x37f80148, 0xf94002d6,
            0xb4000736, 0xaa1603e0, 0xaa1503e1, 0x9400b9d9, 0xaa0003e1, 0xa9409400, 0xaa1603e2, 0x14000012, 0xf94012a8, 0xeb00011f,
            0x540002a0, 0x39446109, 0x372800c9, 0x3940a908, 0x7100791f, 0x54000060, 0x71004d1f, 0x540002a1, 0xaa1603e1, 0x9400b949,
            0xf94002a8, 0xf9400aa5, 0xaa0003e2, 0xaa1503e1, 0xaa0803e0, 0xaa1403e3, 0xaa1303e4, 0xa9424ff4, 0xa94157f6, 0xa8c35ffe,
            0xd61f00a0, 0xb940e008, 0x35000048, 0x97ffed51, 0xf9400aa5, 0xf94002a0, 0xaa1503e1, 0x17ffffe1, 0xf9403008, 0xaa0203f7,
            0xb40000c8, 0x3944d408, 0x36180088, 0x394002c8, 0x340001a8, 0xf9402000, 0x92800008, 0xa90022e0, 0xb940fc02, 0x910042e0,
            0xaa1603e1, 0x959b4047, 0xf9400aa5, 0xf94002a0, 0xaa1503e1, 0xaa1703e2, 0x17ffffe1];
        check.True(RuntimeHelpers.ConstrainedCallBody(constrained, facts.RuntimeLayout), "受约束调用的完整指令证据");
        // 缺失字段的偏移为 -1，除以指令的四字节单位后也会得到零。
        var missing = RuntimeLayoutTable.Get("2021.3", TargetAbi.Itanium);
        var zeroOffset = constrained.ToArray();
        zeroOffset[58] = 0xb9400002;
        check.True(RuntimeHelpers.ConstrainedCallBody(zeroOffset, missing with { ClassStackSlotSize = 0 }),
            "其余指令匹配时零偏移可读取确实存在的栈槽大小");
        check.True(!RuntimeHelpers.ConstrainedCallBody(zeroOffset, missing),
            "旧布局缺少栈槽大小时零偏移加载不能匹配受约束调用");
        var skipsBox = constrained.ToArray();
        skipsBox[57] = 0xd503201f; // nop：不写盒头
        check.True(!RuntimeHelpers.ConstrainedCallBody(skipsBox, facts.RuntimeLayout), "不写盒头的实现不是受约束调用");
        uint[] unbox = [0xa9be57fe, 0xa9014ff4, 0xb9402828, 0xaa0203f5, 0xaa0103f3, 0xaa0003f4, 0x37f800e8, 0xb4000294, 0xaa1403e0, 0xaa1303e1,
            0x9400bc8d, 0xb5000220, 0x1400001f, 0xf9403268, 0xb4000068, 0x3944d668, 0x37180228, 0xb40003b4, 0xf9400288, 0xf9402269,
            0xf9402108, 0xeb09011f, 0x540002a1, 0xaa1403e0, 0xa9414ff4, 0xa8c257fe, 0x1400bd11, 0xaa1f03e0, 0xf90002a0, 0xa9414ff4,
            0xaa1503e0, 0xa8c257fe, 0xd65f03c0, 0xb40000b4, 0xf9400288, 0xf9402261, 0xeb01011f, 0x54000141, 0xaa1403e0, 0xaa1303e1,
            0xaa1503e2, 0x9400bd04, 0x17fffff3, 0xaa1403e0, 0xaa1303e1, 0x940000fd, 0x94000015, 0xaa1403e0, 0x940000fa];
        check.True(RuntimeHelpers.UnboxAnyBody(unbox, facts.RuntimeLayout), "unbox.any 的完整指令证据");
        var unchecked_ = unbox.ToArray();
        unchecked_[21] = 0xd503201f; // nop：不比较 element_class
        check.True(!RuntimeHelpers.UnboxAnyBody(unchecked_, facts.RuntimeLayout), "不检查类型的实现不是 unbox.any");
    }

    /// <summary>完全共享泛型的不透明值：表示转换归一为句柄，按 sizeof(T) 的复制成为位置操作。</summary>
    private static void SharedValueModel(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var type = new GenericParameterRef("T", false, 0);
        var klass = new Symbol(SymbolKind.Class, type);
        Expr Field(int offset, int width) => new Load(new Binary(BinOp.Add, klass, Expr.C((ulong)offset, 64), 64), width);
        Expr ReadSize(RuntimeStructLayout layout, int offset)
        {
            var block = new Block(0) { Statements = [new Return(0) { Value = Field(offset, 32) }] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 4, CodeRegion.Managed, default), Blocks = [block] };
            var runtime = new ProgramFacts(facts.Base with { RuntimeLayout = layout });
            new IdiomState(new IdiomRewriter(runtime), function).SharedValues();
            return ((Return)block.Statements.Single()).Value!;
        }
        var old = RuntimeLayoutTable.Get("2021.3", TargetAbi.Itanium);
        check.True(ReadSize(facts.RuntimeLayout, old.ClassActualSize) is ClassProperty { Kind: ClassPropertyKind.StackSlotSize },
            "新布局将同偏移读取解释为栈槽大小");
        check.True(ReadSize(old, old.ClassActualSize) is Load && ReadSize(old, old.ClassStackSlotSize) is Load,
            "旧布局的实际大小和缺字段偏移都不能命名为栈槽大小");
        var flag = new Compare(Cond.Slt, Field(facts.RuntimeLayout.ClassByvalArg + 8, 32), Expr.C(0, 32));
        var input = new Use(new Variable(Storage.Gpr(1), 0), 64);
        var size = new Variable(Storage.Temp(900), 1);
        var aligned = new Variable(Storage.Temp(901), 1);
        var local = new Variable(Storage.Temp(902), 1);
        var picked = new Variable(Storage.Temp(903), 1);
        (Block Block, MachineFunction Function) Build(string variant)
        {
            Expr saved = new FrameAddress(-16);
            var other = new Use(new Variable(Storage.Gpr(2), 0), 64);
            var block = new Block(0) { Statements = [
                new Store(0, saved, variant == "other-saved" ? other : input),
                new Define(4, size, new Ir.Convert(ConvKind.ZeroExtend, Field(facts.RuntimeLayout.ClassStackSlotSize, 32), 64)),
                new Define(8, aligned, new Binary(BinOp.And, new Binary(BinOp.Add, new Use(size, 64), Expr.C(15, 64), 64), Expr.C(0x1fffffff0, 64), 64)),
                new Define(12, local, new Binary(BinOp.Sub, new FrameAddress(-64), new Use(aligned, 64), 64)),
                new Define(16, picked, new Select(flag, input, saved, 64)),
                new Call(20, CallKind.Direct, Expr.C(128, 64)) { Op = new(OpKind.Import, "memcpy"),
                    Arguments = [new Use(local, 64), new Use(picked, 64), variant == "wrong-size" ? Expr.C(8, 64) : new Use(size, 64)] },
                new Return(24)] };
            return (block, new MachineFunction { Entry = 0, Range = new(0, 28, CodeRegion.Managed, default), Blocks = [block] });
        }
        // 大小先存在栈上、提升之后才认得出的复制。
        foreach (var variant in new[] { "copy", "wrong-size" })
        {
            var (block, function) = Build("wrong-size");
            var saved = new Variable(Storage.Temp(904), 1);
            var copy = block.Statements.FindIndex(s => s is Call);
            var import = (Call)block.Statements[copy];
            block.Statements[copy] = import with { Arguments = [import.Arguments[0], import.Arguments[1], new Use(saved, 64)] };
            block.Statements.Insert(copy, new Define(18, saved, new Load(new FrameAddress(-8), 64)));
            new IdiomState(new IdiomRewriter(facts), function).SharedValues();
            var before = block.Statements.OfType<Call>().Single().Op?.Kind;
            block.Statements[block.Statements.FindIndex(s => s is Define d && d.Target == saved)] = new Define(18, saved, variant == "copy" ? new Use(size, 64) : Expr.C(8, 64));
            var recognized = new IdiomRewriter(facts).RecognizePromotedCopies(function, []);
            check.True(before == OpKind.Import && recognized == (variant == "copy") && block.Statements.OfType<Call>().Single().Op?.Kind == (variant == "copy" ? OpKind.CopyGenericValue : OpKind.Import),
                $"大小从栈上读回来，提升之后才认得出是按 sizeof(T) 复制 {variant}");
        }
        // 核对字段大小的调用在发布版里是空函数；同一个地址上登记着别的空方法，它们不会收到 FieldInfo。
        var nothing = facts.Code.Functions.First(f => f.Size == 4 && facts.Code.Word(f.Start) == 0xd65f03c0).Start;
        var something = facts.Code.Functions.First(f => f.Size > 0x40).Start;
        var checkedField = types.CorlibDefinition("System.String")!.Fields.First(f => !f.IsStatic);
        bool Removed(ulong target, Expr first)
        {
            var block = new Block(0) { Statements = [new Call(0, CallKind.Direct, Expr.C(target, 64)) { Arguments = [first, Expr.C(8, 64)], Sources = [Storage.Gpr(0), Storage.Gpr(1)] }, new Return(4)] };
            new IdiomState(new IdiomRewriter(facts), new() { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [block] }).Calls();
            return block.Statements[0] is Nop;
        }
        var fieldInfo = new Symbol(SymbolKind.Field, new FieldRef(checkedField, types.String));
        check.True(Removed(nothing, fieldInfo) && !Removed(nothing, new Use(new Variable(Storage.Gpr(9), 1), 64)) && !Removed(something, fieldInfo),
            "收到 FieldInfo 的空函数是字段大小核对，去掉；反例：收到的不是 FieldInfo，或函数体不空");
        foreach (var variant in new[] { "copy", "other-saved", "wrong-size" })
        {
            var (block, function) = Build(variant);
            var state = new IdiomState(new IdiomRewriter(facts), function);
            check.True(state.SharedValues(), $"不透明值归一 {variant}");
            var copy = block.Statements.OfType<Call>().Single();
            check.Equal(variant != "wrong-size", copy.Op?.Kind == OpKind.CopyGenericValue, $"按 sizeof(T) 的复制成为位置操作 {variant}");
            check.True(block.Statements.OfType<Define>().Any(d => d.Target == local && d.Value is StackAllocation), $"T 大小的动态分配是 T 的局部 {variant}");
            var selection = block.Statements.OfType<Define>().Single(d => d.Target == picked).Value;
            check.Equal(variant != "other-saved", selection == input, $"形参地址归一为句柄 {variant}");
        }
        {
            // 带溢出夹紧选择 (size + 15) 的动态分配与含偏移的帧指针基址
            var clampSize = new Variable(Storage.Temp(904), 1);
            var clamped = new Variable(Storage.Temp(905), 1);
            var clampAligned = new Variable(Storage.Temp(906), 1);
            var clampLocal = new Variable(Storage.Temp(907), 1);
            var secondLocal = new Variable(Storage.Temp(908), 1);
            var clampBlock = new Block(0)
            {
                Statements =
                [
                    new Define(4, clampSize, new Ir.Convert(ConvKind.ZeroExtend, Field(facts.RuntimeLayout.ClassStackSlotSize, 32), 64)),
                    new Define(8, clamped, new Select(
                        new Compare(Cond.Ugt, new Binary(BinOp.Add, new Use(clampSize, 64), Expr.C(15, 64), 64), new Use(clampSize, 64)),
                        new Binary(BinOp.Add, new Use(clampSize, 64), Expr.C(15, 64), 64),
                        Expr.C(0x0ffffffffffffff0, 64), 64)),
                    new Define(12, clampAligned, new Binary(BinOp.And, new Use(clamped, 64), Expr.C(0xfffffffffffffff0, 64), 64)),
                    new Define(16, clampLocal, new Binary(BinOp.Sub, new Binary(BinOp.Add, new FrameAddress(0), Expr.C(unchecked((ulong)-120L), 64), 64), new Use(clampAligned, 64), 64)),
                    new Define(20, secondLocal, new Binary(BinOp.Sub, new Use(clampLocal, 64), new Use(clampAligned, 64), 64)),
                    new Return(24),
                ],
            };
            var clampFn = new MachineFunction { Entry = 0, Range = new(0, 28, CodeRegion.Managed, default), Blocks = [clampBlock] };
            var clampState = new IdiomState(new IdiomRewriter(facts), clampFn);
            check.True(clampState.SharedValues()
                && clampBlock.Statements.OfType<Define>().Any(d => d.Target == clampLocal && d.Value is StackAllocation)
                && clampBlock.Statements.OfType<Define>().Any(d => d.Target == secondLocal && d.Value is StackAllocation),
                "带溢出夹紧与链式动态栈基址的 stackslot_size 分配均归一为 StackAllocation");
        }
        // invoker 槽的两种表示合流：isValue(T) ? a : *a。
        foreach (var variant in new[] { "repr", "different" })
        {
            var head = new Block(0);
            var arm = new Block(4);
            var join = new Block(8);
            var loaded = new Variable(Storage.Temp(910), 1);
            var slot = new Variable(Storage.Temp(911), 1);
            head.Statements = [new Branch(0, flag, 8, 4)];
            arm.Statements = [new Define(4, loaded, variant == "repr" ? new Load(input, 64) : new Load(new Binary(BinOp.Add, input, Expr.C(8, 64), 64), 64)), new Jump(4, 8)];
            join.Statements = [new Phi(8, slot, [input.Variable, loaded]), new Return(12) { Pieces = [new(0, new Use(slot, 64))] }];
            var function = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [head, arm, join] };
            MachineFunction.AddEdge(head, join);
            MachineFunction.AddEdge(head, arm);
            MachineFunction.AddEdge(arm, join);
            function.Renumber();
            var state = new IdiomState(new IdiomRewriter(facts), function);
            state.SharedValues();
            check.Equal(variant == "repr", head.Statements[^1] is Jump, $"值类型分支的两种表示 {variant}");
        }
    }

    /// <summary>异常区域的规范形：多入口 try 收拢到分派块，分派只改写从外部进入的边。</summary>
    private static void ExceptionShapes(Assertions check, ManagedTypes types)
    {
        var method = new MethodRef(types.Corlib("System.Object").Definition.Methods.First(), [], []);
        ManagedBlock Goto(ulong at, ulong to) => new(at, [new ManagedJump(at, new ManagedEdge(to, []))]);
        ManagedBlock Return(ulong at) => new(at, [new ManagedReturn(at, null)]);
        var next = 0;
        LocalValue NewLocal() => new(new Variable(Storage.Temp(next++), 1), types.Int32, 32);
        ManagedBranch Choose(ulong at, ulong a, ulong b) => new(at, new ConstantValue(1, types.Boolean, 8), new ManagedEdge(a, []), new ManagedEdge(b, []));

        // 入口 1 经 2 进入 try 开头，入口 1 也经 3 直接跳到 try 中间。
        var entered = new ManagedBody(method, [new(1, [Choose(1, 2, 3)]), Goto(2, 4), Goto(3, 5), Goto(4, 5), Goto(5, 7), new(6, [new ManagedEndFault(6)]), Return(7)])
        {
            Regions = [new ManagedRegion([4, 5], 6, [6], null, ManagedRegionKind.Fault)],
        };
        var dispatched = ExceptionEntries.Run(entered, NewLocal);
        var region = dispatched.Regions.Single();
        var head = dispatched.Blocks.Single(b => b.Address == region.Try[0]);
        check.True(head.Statements is [ManagedSwitch { Cases.Count: 2 }] && region.Try.Count == 3, "多入口 try 以分派块开头");
        check.True(dispatched.Blocks.TakeWhile(b => b.Address != 4).Last().Address == head.Address, "分派块紧接在原来的 try 开头之前");
        ManagedEdge Exit(ulong at) => ManagedValues.Edges(dispatched.Blocks.Single(b => b.Address == at).Statements[^1]).Single();
        check.True(Exit(2).Target == head.Address && Exit(3).Target == head.Address && Exit(2).Copies.Count == 1 && Exit(3).Copies.Count == 1,
            "从外部进入的边写入口序号后跳到分派块");
        check.True(Exit(4).Target == 5 && Exit(4).Copies.Count == 0, "try 内部的边不变");

        // 只有一个入口且位于开头时没有分派块。
        var single = new ManagedBody(method, [Goto(1, 4), Goto(4, 5), Goto(5, 7), new(6, [new ManagedEndFault(6)]), Return(7)])
        {
            Regions = [new ManagedRegion([4, 5], 6, [6], null, ManagedRegionKind.Fault)],
        };
        check.True(ReferenceEquals(ExceptionEntries.Run(single, NewLocal), single), "单入口 try 不变");

        // 内层入口被写进外层 try 时，分派块同时属于外层。
        var nested = new ManagedBody(method, [new(1, [Choose(1, 3, 4)]), Goto(3, 4), new(4, [Choose(4, 5, 6)]), Goto(5, 6), Goto(6, 9), new(7, [new ManagedEndFault(7)]), new(8, [new ManagedEndFault(8)]), Return(9)])
        {
            Regions = [new ManagedRegion([5, 6], 7, [7], null, ManagedRegionKind.Fault), new ManagedRegion([3, 4, 5, 6, 7], 8, [8], null, ManagedRegionKind.Fault)],
        };
        var inner = ExceptionEntries.Run(nested, NewLocal).Regions;
        check.True(inner[1].Try.Contains(inner[0].Try[0]), "内层的分派块属于外层 try");
    }

    private static void FrameForwards(Assertions check, ProgramFacts facts)
    {
        var effects = new CallMemoryEffects(new CallShapes(facts, new ManagedAbi(facts.Layouts, facts.RuntimeLayout), (_, _) => false).Of, new ManagedAbi(facts.Layouts, facts.RuntimeLayout));
        foreach (var variant in new[] { "private", "mutable-field", "overwritten", "escaped", "before-save" })
        {
            var input = new Use(new Variable(Storage.Gpr(3), 0), 64);
            var slot = new FrameAddress(-16);
            var loaded = new Variable(Storage.Temp(870), 1);
            Expr initial = variant == "mutable-field" ? new Load(new Binary(BinOp.Add, input, Expr.C(16, 64), 64), 64) : input;
            var saved = new Store(0, slot, initial);
            var read = new Define(8, loaded, new Load(slot, 64));
            var statements = new List<Stmt> { saved, read, new Return(12) { Pieces = [new(0, new Use(loaded, 64))] } };
            if (variant == "overwritten") statements.Insert(1, new Store(4, slot, Expr.C(0, 64)));
            if (variant == "escaped") statements.Insert(1, new Store(4, new Use(new Variable(Storage.Gpr(1), 0), 64), slot));
            if (variant == "before-save") (statements[0], statements[1]) = (read, saved);
            var function = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [new(0) { Statements = statements }] };
            var forwarded = FrameForwarding.Run(function, effects)
                && function.Blocks[0].Statements.OfType<Define>().Any(d => d.Target == loaded && d.Value is not Load);
            check.Equal(variant is "private" or "overwritten" ? 1 : 0, forwarded ? 1 : 0, $"私有栈槽转发 {variant}");
            if (variant == "overwritten")
                check.True(function.Blocks[0].Statements.OfType<Define>().Any(d => d.Target == loaded && d.Value is Const { Value: 0 }), "转发取到达读取的写入");
        }
        // 实参经私有栈槽转发后，语句换了对象但仍是同一次调用：它读取的另一个栈槽不能当作无人观察。
        var box = new Call(8, CallKind.Direct, Expr.C(64, 64))
        {
            Op = new(OpKind.Box, null), Arguments = [Expr.C(0, 64), new Load(new FrameAddress(-32), 64)],
        };
        var viaSlot = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [new(0) { Statements = [
            new Store(0, new FrameAddress(-16), Expr.C(7, 32)), new Store(4, new FrameAddress(-32), new FrameAddress(-16)), box, new Return(12)] }] };
        FrameForwarding.Run(viaSlot, effects);
        check.True(viaSlot.Blocks[0].Statements.OfType<Call>().Single() is { Arguments: [_, FrameAddress { Offset: -16 }] }
            && viaSlot.Blocks[0].Statements.OfType<Store>().Any(s => s.Target is FrameAddress { Offset: -16 }), "转发改写实参后保留调用读取的写入");
        // 类操作数尚未确定的装箱仍会读取实参指向的栈槽，写入不能删除。
        var value = new FrameAddress(-16);
        var unresolved = new Variable(Storage.Temp(871), 1);
        var boxing = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [new(0) { Statements = [
            new Store(0, value, Expr.C(7, 32)),
            new Call(4, CallKind.Direct, Expr.C(64, 64)) { Op = new(OpKind.Box, null), Arguments = [new Use(unresolved, 64), value] },
            new Return(8)] }] };
        FrameForwarding.Run(boxing, effects);
        check.True(boxing.Blocks[0].Statements.OfType<Store>().Any(), "类操作数未确定的装箱保留它读取的栈写入");
        foreach (var variant in new[] { "conditional", "unknown-call", "escaped" })
        {
            var head = new Block(0);
            var initialize = new Block(8);
            var merge = new Block(16);
            var input = new Variable(Storage.Vec(0), 0);
            var result = new Variable(Storage.Vec(1), 1);
            var frame = new FrameAddress(-32);
            head.Statements = [new Store(0, frame, new Use(input, 128)), new Branch(4, Expr.C(1, 1), 8, 16)];
            initialize.Statements = [new Call(8, CallKind.Direct, Expr.C(64, 64))
            { Op = variant == "unknown-call" ? null : new(OpKind.RunClassConstructor, null), StackPointer = frame,
                Arguments = variant == "escaped" ? [frame] : [] }, new Jump(12, 16)];
            merge.Statements = [new Define(16, result, new Ir.Convert(ConvKind.ZeroExtend, new Load(frame, 32), 128)),
                new Return(20) { Value = new Use(result, 32) }];
            var function = new MachineFunction { Entry = 0, Range = new(0, 24, CodeRegion.Managed, default), Blocks = [head, initialize, merge] };
            MachineFunction.AddEdge(head, initialize);
            MachineFunction.AddEdge(head, merge);
            MachineFunction.AddEdge(initialize, merge);
            function.Renumber();
            var forwarded = FrameForwarding.Run(function, effects);
            // 栈地址没有传给调用时，未解析的调用也看不到私有槽。
            check.Equal(variant != "escaped", forwarded, $"私有向量保存跨调用 {variant}");
        }
    }

    private static void SharedInterfacePartitions(Assertions check)
    {
        foreach (var count in new[] { 2, 4 })
        foreach (var consistent in new[] { true, false })
        foreach (var withResult in new[] { true, false })
        {
            var version = 0;
            Variable Fresh(int width = 64) => new(Storage.Gpr(20), ++version);
            var receiver = new Use(new(Storage.Gpr(0), 0), 64);
            var head = new Block(0);
            var slow = new Block(1000) { End = 1008 };
            var hit = new Block(1020) { End = 1028 };
            var merge = new Block(1040) { End = 1048 };
            var function = new MachineFunction { Entry = 0, Range = new(0, 1052, CodeRegion.Managed, default), Blocks = [head, slow, hit, merge] };
            var slots = new List<Variable>();
            var offsets = new List<Variable>();
            for (var i = 0; i < count; i++)
            {
                var slot = Fresh(); slots.Add(slot);
                var offset = Fresh(); offsets.Add(offset);
                var branch = new Block((ulong)(4 + i * 12));
                var left = new Block(branch.Start + 4) { Statements = [new Define(0, slot, Expr.C((ulong)i + 1, 64)), new Jump(0, slow.Start)] };
                var right = new Block(branch.Start + 8) { Statements = [new Define(0, offset,
                    new Ir.Convert(ConvKind.ZeroExtend, new Binary(BinOp.Add, new Use(new(Storage.Gpr(1), 0), 32), Expr.C((ulong)(consistent || i != count - 1 ? i + 1 : count + 1), 32), 32), 64)), new Jump(0, hit.Start)] };
                branch.Statements.Add(new Branch(0, Expr.C(1, 1), left.Start, right.Start));
                MachineFunction.AddEdge(head, branch);
                MachineFunction.AddEdge(branch, left); MachineFunction.AddEdge(branch, right);
                MachineFunction.AddEdge(left, slow); MachineFunction.AddEdge(right, hit);
                function.Blocks.AddRange([branch, left, right]);
            }
            var slotPhi = Fresh();
            var offsetPhi = Fresh();
            var slowResult = Fresh();
            var fastResult = Fresh();
            var mergedResult = Fresh();
            var lookup = new Call(1004, CallKind.Direct, Expr.C(2000, 64))
                { Arguments = [receiver, Expr.C(3000, 64), new Use(slotPhi, 64)], Defines = [slowResult], Results = [Storage.Gpr(0)] };
            slow.Statements = [new Phi(1000, slotPhi, slots.ToArray()), lookup, new Jump(1008, merge.Start)];
            hit.Statements = [new Phi(1020, offsetPhi, offsets.ToArray()), new Define(1024, fastResult, new Use(offsetPhi, 64)), new Jump(1028, merge.Start)];
            var callResult = Fresh();
            var invocation = new Call(1044, withResult ? CallKind.Indirect : CallKind.TailIndirect, new Use(mergedResult, 64))
                { Defines = withResult ? [callResult] : [], Results = withResult ? [Storage.Gpr(0)] : [] };
            merge.Statements = [new Phi(1040, mergedResult, [slowResult, fastResult]), invocation];
            MachineFunction.AddEdge(slow, merge); MachineFunction.AddEdge(hit, merge);
            if (withResult)
            {
                var returned = Fresh();
                var exit = new Block(1060) { End = 1064, Statements = [new Phi(1060, returned, [callResult]), new Return(1064) { Value = new Use(returned, 64) }] };
                merge.Statements.Add(new Jump(1048, exit.Start));
                MachineFunction.AddEdge(merge, exit);
                function.Blocks.Add(exit);
            }
            function.Renumber();
            var changed = SharedInterfaceTails.Run(function, c => ReferenceEquals(c, lookup), Fresh);
            check.Equal(consistent, changed, "接口尾部逐一配对所有快慢路径槽位，缺少对应槽时拒绝拆分");
            if (changed) check.Equal(count, function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Count(c => c.Kind is CallKind.Indirect or CallKind.TailIndirect),
                "每个接口槽保留一个独立调用");
            if (changed && withResult)
            {
                var results = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Where(c => c.Kind == CallKind.Indirect).SelectMany(c => c.Defines).ToHashSet();
                var exit = function.Blocks.Single(b => b.Start == 1060);
                check.True(exit.Statements.OfType<Phi>().Single().Sources.All(results.Contains) && exit.Predecessors.Count == count,
                    "各分支调用结果经新入边汇合，出口不引用被删除的调用结果");
            }
        }
    }

    /// <summary>查找尾部只复制到消费查找结果的调用；之后的语句保留一份，命中计算可以各占一块。</summary>
    private static void SharedInterfaceContinuations(Assertions check)
    {
        foreach (var separateHits in new[] { false, true })
        foreach (var consumed in new[] { true, false })
        {
            const int count = 2;
            var version = 0;
            Variable Fresh(int width = 64) => new(Storage.Gpr(20), ++version);
            var receiver = new Use(new(Storage.Gpr(0), 0), 64);
            var head = new Block(0);
            var slow = new Block(1000) { End = 1008 };
            var merge = new Block(1040) { End = 1048 };
            var after = new Block(1080) { End = 1084 };
            var function = new MachineFunction { Entry = 0, Range = new(0, 1100, CodeRegion.Managed, default), Blocks = [head, slow, merge, after] };
            var shared = separateHits ? null : new Block(1020) { End = 1028 };
            if (shared is not null) function.Blocks.Add(shared);
            var slowResult = Fresh();
            var mergedResult = Fresh();
            var unrelated = Fresh();
            // φ 来源与合流块前驱同序：各自的命中块先接入，再接入慢路径和合成的命中块。
            var mergeSources = new List<Variable>();
            var sharedSources = new List<Variable>();
            for (var i = 0; i < count; i++)
            {
                var branch = new Block((ulong)(4 + i * 12));
                var left = new Block(branch.Start + 4) { Statements = [new Jump(0, slow.Start)] };
                var hitValue = Fresh();
                var right = new Block(branch.Start + 8) { Statements = [new Define(0, hitValue, Expr.C((ulong)i + 16, 64)),
                    new Jump(0, separateHits ? merge.Start : shared!.Start)] };
                branch.Statements.Add(new Branch(0, Expr.C(1, 1), left.Start, right.Start));
                MachineFunction.AddEdge(head, branch);
                MachineFunction.AddEdge(branch, left); MachineFunction.AddEdge(branch, right);
                MachineFunction.AddEdge(left, slow); MachineFunction.AddEdge(right, separateHits ? merge : shared!);
                function.Blocks.AddRange([branch, left, right]);
                if (separateHits) mergeSources.Add(hitValue); else sharedSources.Add(hitValue);
            }
            var lookup = new Call(1004, CallKind.Direct, Expr.C(2000, 64))
                { Arguments = [receiver, Expr.C(3000, 64), Expr.C(1, 64)], Defines = [slowResult], Results = [Storage.Gpr(0)] };
            slow.Statements = [lookup, new Jump(1008, merge.Start)];
            MachineFunction.AddEdge(slow, merge);
            mergeSources.Add(slowResult);
            if (shared is not null)
            {
                var sharedPhi = Fresh();
                var fastResult = Fresh();
                shared.Statements = [new Phi(1020, sharedPhi, sharedSources.ToArray()), new Define(1024, fastResult, new Use(sharedPhi, 64)), new Jump(1028, merge.Start)];
                MachineFunction.AddEdge(shared, merge);
                mergeSources.Add(fastResult);
            }
            var callResult = Fresh();
            var later = Fresh();
            var returned = new Call(1064, CallKind.Direct, Expr.C(2100, 64)) { Arguments = [new Use(callResult, 64)], Defines = [later], Results = [Storage.Gpr(0)] };
            // 调用之后的直接调用与分支都不属于查找尾部。
            merge.Statements = [new Phi(1040, mergedResult, mergeSources.ToArray()), new Define(1042, unrelated, Expr.C(7, 64)),
                new Call(1044, CallKind.Indirect, consumed ? new Use(mergedResult, 64) : new Use(unrelated, 64)) { Defines = [callResult], Results = [Storage.Gpr(0)] },
                returned, new Jump(1048, after.Start)];
            MachineFunction.AddEdge(merge, after);
            after.Statements = [new Return(1084) { Value = new Use(later, 64) }];
            function.Renumber();
            var changed = SharedInterfaceTails.Run(function, c => ReferenceEquals(c, lookup), Fresh);
            check.Equal(consumed, changed, $"接口尾部 hits={separateHits}：只有调用目标消费查找结果时才拆分");
            if (!changed) continue;
            var calls = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
            check.Equal(count, calls.Count(c => c.Kind == CallKind.Indirect), "每次查找保留一个独立调用");
            check.Equal(count, calls.Count(c => c.Target is Const { Value: 2000 }), "每次查找保留一个独立慢路径");
            check.Equal(1, calls.Count(c => c.Target is Const { Value: 2100 }), "调用之后的语句不复制");
            var results = calls.Where(c => c.Kind == CallKind.Indirect).SelectMany(c => c.Defines).ToHashSet();
            check.True(function.Blocks.SelectMany(b => b.Statements).OfType<Phi>().Any(p => p.Target == callResult && p.Sources.All(results.Contains)),
                "调用结果在续接块入口按路径汇合，后续使用不改写");
            check.True(SsaCheck.Verify(function, Dominators.Compute(function)).Count == 0, "拆分后 SSA 保持合法");
        }
    }

    private static void AssembledPieces(Assertions check)
    {
        var syms = new SymTable();
        var whole = syms.Arg(0, 64);
        check.True(ReferenceEquals(whole, syms.Assemble(64, [(32, syms.Slice(whole, 32, 32)), (0, syms.Slice(whole, 0, 32))])),
            "ABI 位片按偏移重组，与枚举次序无关");
        check.True(ReferenceEquals(whole, syms.Assemble(64, [(0, syms.Slice(whole, 0, 48)), (32, syms.Slice(whole, 32, 32))])),
            "一致的重叠来源可以组成完整值");
        check.True(syms.Assemble(64, [(0, whole), (32, syms.Arg(1, 32))]) is UnknownSym,
            "重叠来源不一致时拒绝按次序覆盖");
        var missing = syms.Assemble(64, [(32, syms.Slice(whole, 32, 32))]);
        check.True(syms.Slice(missing, 0, 32) is UndefSym, "缺少的 ABI 位片保留未定义");
        check.True(ReferenceEquals(syms.Slice(whole, 16, 32), syms.Assemble(32, [(-16, whole)])),
            "组成值只观察目标范围内的位");
    }

    /// <summary>低半部分全零的加减只作用于高半部分，((x &lt;&lt; 32) + (c &lt;&lt; 32)) asr 29 与 sext(x + c) &lt;&lt; 3 同形。</summary>
    private static void LowHalfArithmetic(Assertions check)
    {
        var syms = new SymTable();
        var x = syms.Arg(0, 32);
        var shifted = syms.Binary(BinOp.Shl, syms.Concat(x, syms.Zero(32)), syms.Const(32, 64), 64);
        var added = syms.Binary(BinOp.Add, shifted, syms.Const(0xffffffff00000000, 64), 64);
        var decremented = syms.Binary(BinOp.Add, x, syms.Const(0xffffffff, 32), 32);
        check.True(ReferenceEquals(added, syms.Concat(syms.Zero(32), decremented)), "低半部分全零的加法下推到高半部分");
        check.True(ReferenceEquals(syms.Binary(BinOp.AShr, added, syms.Const(29, 64), 64),
            syms.Binary(BinOp.Shl, syms.Convert(ConvKind.SignExtend, decremented, 64), syms.Const(3, 64), 64)), "移位写法与 sext(x + c) << k 同形");
        // 进位可能越过低半部分的加法和普通的比例下标加偏移保持原形。
        var whole = syms.Arg(1, 64);
        check.True(syms.Binary(BinOp.Add, whole, syms.Const(0xffffffff00000000, 64), 64) is OpSym, "低半部分未知时不下推");
        var scaled = syms.Binary(BinOp.Shl, whole, syms.Const(3, 64), 64);
        check.True(syms.Binary(BinOp.Add, scaled, syms.Const(0x20, 64), 64) is OpSym, "比例下标加常量偏移保持原形");
    }

    /// <summary>类布局的守卫：快路径复用守卫之前读到的值，初始化一臂重新读取。</summary>
    private static void ClassLayoutGuards(Assertions check, ProgramFacts facts)
    {
        var type = new GenericParameterRef("T", true, 0);
        var klass = new Symbol(SymbolKind.Class, type);
        Expr Flag() => new Binary(BinOp.And, new Load(new Binary(BinOp.Add, klass, Expr.C((ulong)facts.RuntimeLayout.ClassBitflags1, 64), 64), 8), Expr.C(1, 8), 8);
        var result = new Variable(Storage.Gpr(0), 1);
        Call Initialize() => new(16, CallKind.Direct, Expr.C(128, 64))
            { Op = new(OpKind.InitClass, type), Arguments = [klass], Defines = [result], Results = [Storage.Gpr(0)] };
        bool Fold(Block head, Block initialize, Block? skip, Block merge)
        {
            var blocks = skip is null ? new List<Block> { head, initialize, merge } : [head, initialize, skip, merge];
            MachineFunction.AddEdge(head, skip ?? merge);
            MachineFunction.AddEdge(head, initialize);
            if (skip is not null) MachineFunction.AddEdge(skip, merge);
            MachineFunction.AddEdge(initialize, merge);
            var function = new MachineFunction { Entry = 0, Range = new(0, 56, CodeRegion.Managed, default), Blocks = blocks };
            function.Renumber();
            return new IdiomState(new IdiomRewriter(facts), function).CompleteArms();
        }
        foreach (var variant in new[] { "diamond", "triangle", "side-effect" })
        {
            var head = new Block(0);
            var initialize = new Block(16);
            var skip = new Block(32);
            var merge = new Block(48);
            var triangle = variant != "diamond";
            var before = new Variable(Storage.Gpr(20), 1);
            var after = new Variable(Storage.Gpr(21), 1);
            var joined = new Variable(Storage.Gpr(22), 1);
            Expr Size(Expr subject) => new Ir.Convert(ConvKind.ZeroExtend,
                new Load(new Binary(BinOp.Add, subject, Expr.C((ulong)facts.RuntimeLayout.ClassStackSlotSize, 64), 64), 32), 64);
            var read = new Define(0, before, Size(klass));
            head.Statements = [new Branch(4, new Compare(Cond.Ne, Flag(), Expr.C(0, 8)), triangle ? merge.Start : skip.Start, initialize.Start)];
            if (triangle) head.Statements.Insert(0, read);
            else skip.Statements = [read, new Jump(36, merge.Start)];
            initialize.Statements = [Initialize(), new Define(20, after, Size(new Use(result, 64))), new Jump(24, merge.Start)];
            if (variant == "side-effect") initialize.Statements.Insert(2, new Store(22, Expr.C(32, 64), Expr.C(1, 64)));
            merge.Statements = [new Phi(48, joined, [before, after]), new Return(52) { Value = new Use(joined, 64) }];
            check.Equal(variant is "diamond" or "triangle", Fold(head, initialize, triangle ? null : skip, merge), $"类布局重读的合流路径 {variant}");
        }
    }

    private static void StackGuards(Assertions check, ProgramFacts facts)
    {
        foreach (var variant in new[] { "paired", "different-slot", "modified-save", "other-failure" })
        {
            Expr Guard(ulong slot) => new Load(new Binary(BinOp.Add,
                new Intrinsic("sysreg_tpidr_el0", [], 64), Expr.C(slot, 64), 64), 64);
            var saved = variant == "modified-save" ? new Binary(BinOp.Add, Guard(40), Expr.C(1, 64), 64) : Guard(40);
            var test = new Block(0);
            var normal = new Block(4);
            var failure = new Block(8);
            test.Statements = [new Branch(0, new Compare(Cond.Ne, Guard(variant == "different-slot" ? 48UL : 40UL), saved), 8, 4)];
            normal.Statements = [new Return(4)];
            failure.Statements = [new Call(8, CallKind.Direct, Expr.C(0, 64))
                { Op = new(OpKind.Import, variant == "other-failure" ? "abort" : "__stack_chk_fail") }];
            var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [test, normal, failure] };
            MachineFunction.AddEdge(test, failure);
            MachineFunction.AddEdge(test, normal);
            check.Equal(variant == "paired", StackGuardNormalizer.Run(function, facts.RuntimeLayout, facts.Machine.StackGuard), $"栈保护配对 {variant}");
        }
        // 抛异常之前先核对保护值：不合成条件抛出，留给栈保护归一。
        var thrower = facts.Helpers.Helpers.Values.First(h => h is { Kind: HelperKind.Throw, Detail: not null });
        foreach (var import in new[] { "__stack_chk_fail", "abort" })
        {
            var (test, raise, other) = (new Block(0), new Block(4), new Block(8));
            test.Statements = [new Branch(0, new Compare(Cond.Ne, new Read(Storage.Gpr(8), 64), new Read(Storage.Gpr(9), 64)), 8, 4)];
            raise.Statements = [new Call(4, CallKind.Direct, Expr.C(thrower.Address, 64))];
            other.Statements = [new Call(8, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Import, import) }];
            var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [test, raise, other] };
            MachineFunction.AddEdge(test, other);
            MachineFunction.AddEdge(test, raise);
            check.Equal(import == "abort", new IdiomState(new IdiomRewriter(facts), function).Checks(), $"另一侧是 {import} 的条件抛出");
        }
        // 帧里有缓冲区时，保存保护值和线程指针的槽都没有提升成变量。
        foreach (var variant in new[] { "unpromoted", "slot-rewritten", "slot-overlapped", "slot-read-elsewhere" })
        {
            var (thread, pointer, guard) = (new FrameAddress(-0x98), new FrameAddress(-0x68), new Variable(Storage.Gpr(8), 1));
            Expr Guard(Expr from) => new Load(new Binary(BinOp.Add, from, Expr.C(40, 64), 64), 64);
            var (test, normal, failure) = (new Block(0), new Block(4), new Block(8));
            test.Statements = [new Store(0, thread, new Intrinsic("sysreg_tpidr_el0", [], 64)), new Define(0, guard, Guard(new Intrinsic("sysreg_tpidr_el0", [], 64))), new Store(0, pointer, new Use(guard, 64)),
                new Branch(0, new Compare(Cond.Ne, Guard(new Load(thread, 64)), new Load(pointer, 64)), 8, 4)];
            if (variant == "slot-rewritten") test.Statements.Insert(3, new Store(0, pointer, Expr.C(0, 64)));
            if (variant == "slot-overlapped") test.Statements.Insert(3, new Store(0, new FrameAddress(-0x64), Expr.C(0, 32)));
            normal.Statements = [new Return(4) { Value = variant == "slot-read-elsewhere" ? new Load(pointer, 64) : Expr.C(0, 64) }];
            failure.Statements = [new Call(8, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Import, "__stack_chk_fail") }];
            var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [test, normal, failure] };
            MachineFunction.AddEdge(test, failure);
            MachineFunction.AddEdge(test, normal);
            var removed = StackGuardNormalizer.Run(function, facts.RuntimeLayout, facts.Machine.StackGuard);
            check.Equal(variant is "unpromoted" or "slot-read-elsewhere", removed, $"没有提升的栈保护槽 {variant}");
            check.Equal(variant switch { "unpromoted" => 0, "slot-read-elsewhere" => 1, _ => 2 }, test.Statements.OfType<Store>().Count(s => s.Target == thread || s.Target == pointer) - (variant == "slot-rewritten" ? 1 : 0),
                $"没有再读的保存值一并去掉 {variant}");
        }
    }

    private static void PhiLoadWidths(Assertions check, ProgramFacts facts)
    {
        foreach (var pass in new[] { "address", "guarded" })
        {
            var first = new Block(0);
            var second = new Block(4);
            var merge = new Block(8);
            var pointer = new Variable(Storage.Gpr(0), 1);
            var result = new Variable(Storage.Vec(0), 1);
            first.Statements = [new Jump(0, 8)];
            second.Statements = [new Jump(4, 8)];
            merge.Statements = [new Phi(8, pointer, [new(Storage.Gpr(1), 0), new(Storage.Gpr(2), 0)])];
            if (pass == "guarded")
                merge.Statements.Add(new Call(8, CallKind.Direct, Expr.C(0, 64))
                { Op = new RuntimeOp(OpKind.NullCheck, null), Arguments = [new Use(pointer, 64)] });
            merge.Statements.Add(new Define(12, result, new Load(new Use(pointer, 64), 128)));
            var function = new MachineFunction
            { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [first, second, merge] };
            MachineFunction.AddEdge(first, merge);
            MachineFunction.AddEdge(second, merge);
            var state = new IdiomState(new IdiomRewriter(facts), function);
            var changed = AddressPhiLoads.Run(function, state.Fresh, state.facts.RuntimeLayout);
            check.True(changed, $"{pass} 拆分向量读取");
            var reads = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().Where(d => d.Value is Load).ToArray();
            check.True(reads.Length == 2 && reads.All(d => d.Target.Width == 128 && d.Value.Width == 128), $"{pass} 入边保留完整向量");
            var phi = merge.Statements.OfType<Phi>().Single(p => p.Target.Width == 128);
            check.True(phi.Sources.All(s => s.Width == phi.Target.Width), $"{pass} 合流来源位宽一致");
            if (pass == "guarded")
            {
                var checks = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
                check.True(checks.Length == 2 && checks.Select(c => c.Site).Distinct().Count() == 2,
                    "检查随读取拆到入边后，各路径拥有独立调用点身份");
            }
        }
    }

    private static void FloatingOperands(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var owner = Type("Numeric", 20);
        var definition = Method(owner, "Convert", 20);
        definition.Parameters = [new ParameterDef("value", types.Single, 0, null, false)];
        var method = new MethodRef(definition, [], []);
        var structure = new DefinitionRef(new TypeDef { Index = 22, Name = "FloatStorage", Namespace = "Tests", Assembly = "Tests.dll",
            Token = 0, Attributes = TypeAttributes.Public, IsValueType = true, IsEnum = false }, []);
        EmissionProblem? Validate(ManagedValue value)
        {
            var body = new ManagedBody(method, [new(0, [new ManagedReturn(0, value)])]);
            return new BodyValidation(types, EmissionPolicy.Recovered, method).Check(body, true);
        }
        var unresolved = new ArgumentValue(0, structure, 0);
        check.True(Validate(new ConversionValue(ConvKind.FloatToFloat, unresolved, types.Double, 64)) is
            { Kind: EmissionProblemKind.Unsupported, Address: 0 }, "未解析结构体的浮点转换在写出前报错");
        var wrongScalar = new ArgumentValue(0, structure, 32);
        check.True(Validate(new UnaryValue(UnOp.FNeg, wrongScalar, types.Single, 32)) is not null, "相同位宽不能把结构体当作浮点标量");
        check.True(Validate(new ComparisonValue(Cond.FEq, wrongScalar, wrongScalar, types.Boolean)) is not null, "浮点比较检查隐含位重解释");
        var bits = new ConstantValue(0x3f800000, types.Int32, 32);
        var conversion = Validate(new ConversionValue(ConvKind.FloatToFloat, bits, types.Double, 64));
        if (types.CorlibMethod("System.BitConverter", "Int32BitsToSingle", types.Int32) is { Method.IsStatic: true } convert
            && convert.Method.ReturnType.Equals(types.Single))
            check.True(conversion is null, "核心库提供同宽位重解释时允许转换浮点");
        else
            check.True(conversion is { Kind: EmissionProblemKind.Unsupported, Address: 0 },
                "缺少整数到浮点的位重解释方法时拒绝转换");
        check.True(Validate(new ConversionValue(ConvKind.FloatToFloat, new ArgumentValue(0, types.Single, 32), types.Double, 64)) is null,
            "合法浮点扩展保留");
        var integer = new ConstantValue(ulong.MaxValue, types.UInt64, 64);
        check.True(Validate(new BinaryValue(BinOp.MulHighU, integer, integer, types.UInt64, 64)) is null,
            "无符号高位乘法可以展开为半宽分块乘法");
        var open = new GenericParameterRef("T", true, 0) { Binding = new(NativeBindingKind.Scalar, types.Int32, 0) };
        check.True(Validate(new ConstantValue(0, open, 32)) is null && Validate(new ConstantValue(1, open, 32)) is { Kind: EmissionProblemKind.Unsupported },
            "类型是 T 的常量只写得出 default(T)，别的数不能写成它");
        var (one, none, argument) = (new ConstantValue(1, open, 32), new ConstantValue(0, open, 32), new ArgumentValue(0, open, 32));
        check.True(Validate(new ComparisonValue(Cond.Eq, argument, one, types.Boolean)) is not null, "与 T 类型的非零常量比较，同样写不出");
        check.True(Validate(new ConversionValue(ConvKind.Bitcast, one, types.Int32, 32)) is not null, "从 T 类型的非零常量转换，同样写不出");
        check.True(Validate(new ChoiceValue(new ComparisonValue(Cond.Eq, integer, integer, types.Boolean), one, none, open, 32)) is not null, "选出来的一边是 T 类型的非零常量，同样写不出");
        check.True(new BodyValidation(types, EmissionPolicy.Recovered, method).Check(new(method, [new(0, [new ManagedJump(0, new ManagedEdge(1, [new ManagedCopy(new LocalValue(new Variable(Storage.Temp(1), 1), open, 32), one)]))]), new(1, [new ManagedReturn(1, null)])]), true) is not null, "边上复制 T 类型的非零常量，同样写不出");
        var narrow = new ConstantValue(1, types.UInt16, 16);
        check.True(Validate(new BinaryValue(BinOp.MulHighU, narrow, narrow, types.UInt16, 16)) is
            { Kind: EmissionProblemKind.Unsupported }, "高位乘法不能按 16 位展开");
        check.True(Validate(new UnaryValue(UnOp.Clz, integer, types.UInt64, 64)) is
            { Kind: EmissionProblemKind.Unsupported }, "未实现的一元运算不能被写成取负");
        check.True(Validate(new UnaryValue(UnOp.Neg, integer, types.UInt64, 64)) is null, "合法一元运算保留");
        check.True(Validate(new ArgumentValue(1, types.Single, 32)) is not null, "不存在的参数在写出前报错");
        var staticDefinition = new MethodDef
        {
            Index = 21, Owner = owner, Name = "Static", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Static,
            ImplAttributes = 0, Slot = -1,
        };
        var staticMethod = new MethodRef(staticDefinition, [], []);
        var invalidThis = new ManagedBody(staticMethod, [new(0, [new ManagedReturn(0, new ArgumentValue(-1, types.Object, 64))])]);
        check.True(new BodyValidation(types, EmissionPolicy.Partial, staticMethod).Check(invalidThis, true) is
            { Kind: EmissionProblemKind.Unsupported }, "静态方法的部分恢复体不能引用 this");
    }

    private static void Convergence(Assertions check, ManagedTypes types)
    {
        var phi = new PhiSym(new Block(0), new object(), 32);
        var solution = new TypeSolution();
        check.Equal(TypeSolveState.Changed, solution.Accept(new() { [phi] = types.Int32 }), "第一次类型解");
        check.Equal(TypeSolveState.Stable, solution.Accept(new() { [phi] = types.Int32 }), "相同类型解收敛");
        check.Equal(TypeSolveState.Changed, solution.Accept(new() { [phi] = types.Int64 }), "类型变化继续求解");
        check.Equal(TypeSolveState.Cycle, solution.Accept(new() { [phi] = types.Int32 }), "类型循环不能当成稳定");
        var growing = new TypeSolution();
        var state = new Dictionary<PhiSym, TypeRef?>();
        TypeSolveState result = default;
        for (var i = 0; i < 65; i++)
        {
            state[new PhiSym(new Block((ulong)i), new object(), 32)] = types.Int32;
            result = growing.Accept(state);
            if (i == 3) check.Equal(TypeSolveState.Changed, result, "超过两轮仍继续求解");
        }
        check.Equal(TypeSolveState.BudgetExceeded, result, "预算耗尽不能当成收敛");
    }

    private static void Identities(Assertions check, ManagedTypes types)
    {
        var owner = Type("Generic", 1);
        owner.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var definition = Method(owner, ".ctor", 1);
        var reference = new GenericParameterRef("T", false, 0) { Binding = new(NativeBindingKind.Reference, types.Object, 1) };
        var scalar = reference with { Binding = new(NativeBindingKind.Scalar, types.Int32, 1) };
        var a = new MethodRef(definition, [reference], []);
        var b = new MethodRef(definition, [scalar], []);
        check.Equal(a, b, "托管泛型身份不包含原生布局");
        check.True(new MethodRequest(a, 1) != new MethodRequest(b, 1), "分析缓存区分原生布局");
        var entries = new NativeMethodEntry[]
        {
            new(new(definition, [types.Int32], []), 1),
            new(new(definition, [types.String], []), 3),
            new(new(definition, [types.Object], []), 2),
        };
        check.Equal(entries[2], MethodEntries.SelectDefinition(entries), "定义选择引用共享见证");
        check.Equal(MethodEntries.SelectDefinition(entries), MethodEntries.SelectDefinition(entries.Reverse()), "定义选择不受枚举顺序影响");
        var local = new LocalValue(new Variable(Storage.Temp(1), 1), types.Object, 64);
        var rootMethod = new MethodRef(Method(Type("Caller", 2), "Run", 2), [], []);
        var edge = new ManagedEdge(4, [new(local, new NewObjectValue(entries[0].Instance, []) { Transparent = true })]);
        var body = new ManagedBody(rootMethod, [new(0, [new ManagedJump(0, edge)]), new(4, [new ManagedReturn(4, null)])]);
        var root = new MethodRecoveryResult(rootMethod, 0, body, []);
        var dependencies = new List<MethodRecoveryResult>();
        var provider = new MissingDefinitions();
        DependencyClosure.Complete([root], dependencies, new() { [rootMethod.Method] = root }, provider);
        check.Equal(definition, provider.Requests.Single(), "边复制中的实例依赖转为定义请求");
        var problems = new Dictionary<ManagedBody, EmissionProblem>();
        DependencyClosure.Validate([root, .. dependencies], problems);
        check.True(problems.ContainsKey(body), "未写出的透明依赖阻止调用方发布");
    }

    /// <summary>
    /// 内联证明的规范形：尾调用即调用加返回；调用之后被复制到各路径的代码按内存现状比较；路径事实使常量折叠后的代码仍能比较；
    /// 显式判空等于模板随后的隐式解引用。
    /// </summary>
    private static void DuplicatedInlineSuffix(Assertions check, ManagedTypes types)
    {
        var owner = Type("Bag", 860);
        var ownerRef = new DefinitionRef(owner, []);
        FieldDef Field(string name, TypeRef type, int index) => new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = FieldAttributes.Private, Offset = 16 + index % 8 * 8 };
        var arrayType = new ArrayRef(types.Int32, 1);
        var (versionField, sizeField, itemsField) = (Field("version", types.Int32, 860), Field("size", types.Int32, 861), Field("items", arrayType, 862));
        owner.Fields = [versionField, sizeField, itemsField];
        var grow = Method(owner, "Grow", 860, MethodAttributes.Public);
        grow.Parameters = [new("value", types.Int32, 0, null, false)];
        var add = Method(owner, "Add", 861);
        add.Parameters = [new("value", types.Int32, 0, null, false)];
        owner.Methods = [grow, add];
        var (growRef, addRef) = (new MethodRef(grow, [], []), new MethodRef(add, [], []));
        var nullConstructor = new MethodRef(types.Corlib("System.NullReferenceException").Definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0), [], []);
        var nextLocal = 860;
        LocalValue Local(TypeRef type) => new(new Variable(Storage.Temp(nextLocal++), 1), type, types.ValueWidth(type));
        var one = new ConstantValue(1, types.Int32, 32);
        var zero = new ConstantValue(0, types.Int32, 32);
        FieldValue Read(ManagedValue receiver, FieldDef field, bool pending = false) => new(receiver, new(field, ownerRef), field.Type, types.ValueWidth(field.Type))
        {
            Pending = pending ? new PendingAccess(1, "待证字段", false) : null,
        };
        ManagedValue Plus(ManagedValue left, ManagedValue right) => new BinaryValue(BinOp.Add, left, right, types.Int32, 32);
        ManagedValue Length(ManagedValue array) => new ArrayLengthValue(array, types.Int32, 32);
        ManagedValue Compare(Cond condition, ManagedValue left, ManagedValue right) => new ComparisonValue(condition, left, right, types.Boolean);
        ManagedValue Element(ManagedValue array, ManagedValue index) => new ArrayElementValue(array, index, types.Int32, 32);
        ManagedStatement Grow(ManagedValue receiver, ManagedValue value) => new ManagedCall(9, new(growRef, receiver, [value], false), null);

        var self = new ArgumentValue(-1, ownerRef, 64);
        var input = new ArgumentValue(0, types.Int32, 32);
        var (tv, ti, ts, tl) = (Local(types.Int32), Local(arrayType), Local(types.Int32), Local(types.Int32));
        var template = new ManagedBody(addRef, [
            new(0, [new ManagedAssignment(0, tv, Read(self, versionField)), new ManagedAssignment(0, ti, Read(self, itemsField)),
                new ManagedStore(0, Read(self, versionField), Plus(tv, one)), new ManagedAssignment(0, ts, Read(self, sizeField)), new ManagedAssignment(0, tl, Length(ti)),
                new ManagedBranch(0, Compare(Cond.Uge, ts, tl), new(32, []), new(16, []))]),
            new(16, [new ManagedStore(16, Read(self, sizeField), Plus(ts, one)), new ManagedStore(16, Element(ti, ts), input), new ManagedReturn(16, null)]),
            new(32, [Grow(self, input), new ManagedReturn(32, null)])]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested.Method == add ? new(addRef, 0, template, []) : null;

        var callerDefinition = Method(Type("BagUser", 861, CallerAssembly), "Fill", 862);
        var caller = new MethodRef(callerDefinition, [], []);
        var list = new ArgumentValue(0, ownerRef, 64);
        var (first, second) = (new ArgumentValue(1, types.Int32, 32), new ArgumentValue(2, types.Int32, 32));
        TemplateResult Run(IReadOnlyList<ManagedBlock> blocks)
        {
            var evidence = new InlineEvidence(types, caller, Summary);
            return new InlineProof(types, caller, Summary, evidence).Run(Declared(new(caller, blocks)), new Dictionary<Variable, PendingConstruction>(), 0);
        }
        int Inlined(TemplateResult result) => result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Count(c => c.Inlined && c.Invocation.Method == addRef);

        // 尾调用路径与落到共享返回块的路径：都是调用后返回。
        {
            var (v, i, z, l) = (Local(types.Int32), Local(arrayType), Local(types.Int32), Local(types.Int32));
            var result = Run([
                new(0, [new ManagedAssignment(0, v, Read(list, versionField, true)), new ManagedAssignment(0, i, Read(list, itemsField, true)),
                    new ManagedStore(0, Read(list, versionField, true), Plus(v, one)), new ManagedAssignment(0, z, Read(list, sizeField, true)), new ManagedAssignment(0, l, Length(i)),
                    new ManagedBranch(0, Compare(Cond.Uge, z, l), new(32, []), new(16, []))]),
                new(16, [new ManagedStore(16, Read(list, sizeField, true), Plus(z, one)), new ManagedStore(16, Element(i, z), first), new ManagedJump(16, new(48, []))]),
                new(32, [Grow(list, first), new ManagedReturn(32, null)]),
                new(48, [new ManagedReturn(48, null)])]);
            check.True(result.Holes.Count == 0 && Inlined(result) == 1, "尾调用路径与共享返回块是同一个返回");
        }

        // 连续两次内联，第一次之后的代码被复制到两条路径：快路径沿用读过的数组，慢路径在调用之后重新读取并判空。
        foreach (var different in new[] { false, true })
        {
            var (v, i, z, l, v2, v3, z2, l2) = (Local(types.Int32), Local(arrayType), Local(types.Int32), Local(types.Int32), Local(types.Int32), Local(types.Int32), Local(types.Int32), Local(types.Int32));
            var result = Run([
                new(0, [new ManagedAssignment(0, v, Read(list, versionField, true)), new ManagedAssignment(0, i, Read(list, itemsField, true)),
                    new ManagedStore(0, Read(list, versionField, true), Plus(v, one)), new ManagedAssignment(0, z, Read(list, sizeField, true)), new ManagedAssignment(0, l, Length(i)),
                    new ManagedBranch(0, Compare(Cond.Uge, z, l), new(32, []), new(16, []))]),
                new(16, [new ManagedStore(16, Read(list, sizeField, true), Plus(z, one)), new ManagedStore(16, Element(i, z), first),
                    new ManagedAssignment(16, v2, Read(list, versionField, true)), new ManagedStore(16, Read(list, versionField, true), Plus(v2, one)), new ManagedJump(16, new(48, []))]),
                new(32, [Grow(list, first), new ManagedAssignment(32, v3, Read(list, versionField, true)), new ManagedAssignment(32, i, Read(list, itemsField, true)),
                    new ManagedStore(32, Read(list, versionField, true), Plus(v3, different ? zero : one)),
                    new ManagedCheck(32, Compare(Cond.Eq, i, new ConstantValue(0, arrayType, 64)), nullConstructor), new ManagedJump(32, new(48, []))]),
                new(48, [new ManagedAssignment(48, z2, Read(list, sizeField, true)), new ManagedAssignment(48, l2, Length(i)),
                    new ManagedBranch(48, Compare(Cond.Uge, z2, l2), new(72, []), new(56, []))]),
                new(56, [new ManagedStore(56, Read(list, sizeField, true), Plus(z2, one)), new ManagedStore(56, Element(i, z2), second), new ManagedJump(56, new(88, []))]),
                new(72, [Grow(list, second), new ManagedJump(72, new(88, []))]),
                new(88, [new ManagedReturn(88, null)])]);
            if (different) check.True(result.Holes.Count > 0, "复制到各路径的代码不同时不能合并");
            else check.True(result.Holes.Count == 0 && Inlined(result) == 2, "调用之后被复制到各路径的代码只保留一份");
        }

        // 调用方判过 size == 0：内联后的代码按 0 折叠，长度比较也换了写法。
        {
            var (z, v, i, l) = (Local(types.Int32), Local(types.Int32), Local(arrayType), Local(types.Int32));
            var result = Run([
                new(0, [new ManagedAssignment(0, z, Read(list, sizeField, true)), new ManagedBranch(0, Compare(Cond.Eq, z, zero), new(8, []), new(96, []))]),
                new(8, [new ManagedAssignment(8, v, Read(list, versionField, true)), new ManagedAssignment(8, i, Read(list, itemsField, true)),
                    new ManagedStore(8, Read(list, versionField, true), Plus(v, one)), new ManagedAssignment(8, l, Length(i)),
                    new ManagedBranch(8, Compare(Cond.Eq, l, zero), new(40, []), new(24, []))]),
                new(24, [new ManagedStore(24, Read(list, sizeField, true), one), new ManagedStore(24, Element(i, zero), first), new ManagedJump(24, new(96, []))]),
                new(40, [Grow(list, first), new ManagedJump(40, new(96, []))]),
                new(96, [new ManagedReturn(96, null)])]);
            check.True(Inlined(result) == 1 && !result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedStore>().Any(), "路径事实折叠后的内联仍可证明");
        }
    }

    private static void RepeatedExitCopies(Assertions check, ManagedTypes types)
    {
        var owner = Type("ExitStorage", 840);
        var ownerRef = new DefinitionRef(owner, []);
        var field = new FieldDef { Index = 840, Owner = owner, Name = "value", Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 16 };
        owner.Fields = [field];
        var definition = Method(owner, "Set", 840);
        definition.Parameters = [new("value", types.Int32, 0, null, false)];
        owner.Methods = [definition];
        var method = new MethodRef(definition, [], []);
        var input = new ArgumentValue(0, types.Int32, 32);
        var zero = new ConstantValue(0, types.Int32, 32);
        FieldValue Field(ManagedValue receiver) => new(receiver, new(field, ownerRef), types.Int32, 32);
        var self = new ArgumentValue(-1, ownerRef, 64);
        ManagedBranch Branch(ManagedValue value) => new(4, new ComparisonValue(Cond.Eq, value, zero, types.Boolean), new(16, []), new(32, []));
        var template = new ManagedBody(method, [new(0, [new ManagedStore(0, Field(self), input), Branch(input)]),
            new(16, [new ManagedStore(16, Field(self), zero), new ManagedReturn(20, null)]),
            new(32, [new ManagedStore(32, Field(self), input), new ManagedReturn(36, null)])]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested.Method == definition ? new(method, 0, template, []) : null;
        var callerDefinition = Method(Type("ExitConsumer", 841, CallerAssembly), "Run", 841);
        callerDefinition.ReturnType = types.Int32;
        var caller = new MethodRef(callerDefinition, [], []);
        var receiver = new ArgumentValue(0, ownerRef, 64);
        var argument = new ArgumentValue(1, types.Int32, 32);
        var saved = new LocalValue(new(Storage.Temp(840), 1), types.Int32, 32);
        foreach (var variant in new[] { "same", "different", "addressed", "shared" })
        {
            var start = new List<ManagedStatement> { new ManagedAssignment(0, saved, argument) };
            if (variant == "addressed") start.Add(new ManagedAssignment(0,
                new(new(Storage.Temp(841), 1), new ByRefRef(types.Int32), 64), new AddressValue(saved)));
            start.Add(new ManagedStore(0, Field(receiver) with { Pending = new(0, "待证字段", true) }, argument));
            start.Add(Branch(argument));
            var body = new ManagedBody(caller, [new(0, start),
                new(16, [new ManagedStore(16, Field(receiver) with { Pending = new(16, "待证字段", true) }, zero), new ManagedJump(20, new(48, []))]),
                new(32, variant == "shared"
                    ? [new ManagedAssignment(32, saved, zero), new ManagedStore(32, Field(receiver) with { Pending = new(32, "待证字段", true) }, argument), new ManagedJump(36, new(48, []))]
                    : [new ManagedStore(32, Field(receiver) with { Pending = new(32, "待证字段", true) }, argument), new ManagedJump(36, new(64, []))]),
                // different：argument 为 0 的这条路径上保存 1，与 argument 真正不同。
                new(48, [new ManagedAssignment(48, saved, variant == "different" ? new ConstantValue(1, types.Int32, 32) : argument), new ManagedJump(52, new(64, []))]),
                new(64, [new ManagedReturn(64, saved)])]);
            var evidence = new InlineEvidence(types, caller, Summary);
            var recovered = new InlineProof(types, caller, Summary, evidence).Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0);
            // 出口处局部的值在各路径相同（取址的局部按单元内容比较）时续接只有一份；不同时调用后按调用方自己的条件分派，
            // 保存不同值的赋值留在分派后的一臂。
            var statements = recovered.Body.Blocks.SelectMany(b => b.Statements).ToArray();
            var calls = statements.OfType<ManagedCall>().Count(c => c.Inlined);
            check.True(recovered.Holes.Count == 0 && calls == 1, $"出口重复局部赋值 {variant}");
            // 赋值可以是语句，也可以是分派边上的复制。
            var assignments = statements.SelectMany(s => s is ManagedAssignment a ? [(a.Target, a.Value)]
                : ManagedValues.Edges(s).SelectMany(e => e.Copies).Select(c => ((ManagedValue)c.Target, c.Value)));
            if (variant == "different")
                check.True(statements.OfType<ManagedBranch>().Any(b => ManagedValues.Walk(b.Condition).Contains(argument))
                    && assignments.Any(a => a.Item1 == saved && a.Item2 is ConstantValue { Bits: 1 }),
                    "出口重复局部赋值 different：调用后按调用方的条件分派，各臂保留自己的赋值");
        }
    }

    /// <summary>
    /// 出口复制保存的是调用方自己的实参，序号恰与模板的形参相同、那个形参绑定的是别的值：复制按调用方的项比较，
    /// 不把调用方的实参当作模板形参。
    /// </summary>
    private static void CallerArgumentsAtExit(Assertions check, ManagedTypes types)
    {
        var owner = Type("ExitArguments", 850);
        var ownerRef = new DefinitionRef(owner, []);
        var field = new FieldDef { Index = 850, Owner = owner, Name = "value", Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 16 };
        owner.Fields = [field];
        var definition = Method(owner, "Set", 850);
        definition.Parameters = [new("value", types.Int32, 0, null, false)];
        owner.Methods = [definition];
        var method = new MethodRef(definition, [], []);
        var input = new ArgumentValue(0, types.Int32, 32);
        var zero = new ConstantValue(0, types.Int32, 32);
        FieldValue Field(ManagedValue receiver) => new(receiver, new(field, ownerRef), types.Int32, 32);
        var self = new ArgumentValue(-1, ownerRef, 64);
        ManagedBranch Branch(ManagedValue value) => new(4, new ComparisonValue(Cond.Eq, value, zero, types.Boolean), new(16, []), new(32, []));
        var template = new ManagedBody(method, [new(0, [new ManagedStore(0, Field(self), input), Branch(input)]),
            new(16, [new ManagedStore(16, Field(self), zero), new ManagedReturn(20, null)]),
            new(32, [new ManagedStore(32, Field(self), input), new ManagedReturn(36, null)])]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested.Method == definition ? new(method, 0, template, []) : null;
        var callerDefinition = Method(Type("ExitArgumentUser", 851, CallerAssembly), "Run", 851);
        callerDefinition.ReturnType = ownerRef;
        var caller = new MethodRef(callerDefinition, [], []);
        // 调用方的实参 0 是接收者，模板的形参 0 绑定到调用方的实参 1。
        var receiver = new ArgumentValue(0, ownerRef, 64);
        var argument = new ArgumentValue(1, types.Int32, 32);
        var kept = new LocalValue(new(Storage.Temp(850), 1), ownerRef, 64);
        var other = new ArgumentValue(2, ownerRef, 64);
        foreach (var same in new[] { true, false })
        {
            var body = new ManagedBody(caller, [
                new(0, [new ManagedStore(0, Field(receiver) with { Pending = new(0, "待证字段", true) }, argument), Branch(argument)]),
                new(16, [new ManagedStore(16, Field(receiver) with { Pending = new(16, "待证字段", true) }, zero), new ManagedJump(20, new(64, [new ManagedCopy(kept, receiver)]))]),
                new(32, [new ManagedStore(32, Field(receiver) with { Pending = new(32, "待证字段", true) }, argument), new ManagedJump(36, new(64, [new ManagedCopy(kept, same ? receiver : other)]))]),
                new(64, [new ManagedReturn(64, kept)])]);
            var evidence = new InlineEvidence(types, caller, Summary);
            var recovered = new InlineProof(types, caller, Summary, evidence).Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0);
            // 各路径保存的值不同时调用后按调用方的条件分派，两条边各带自己的复制。
            var statements = recovered.Body.Blocks.SelectMany(b => b.Statements).ToArray();
            var calls = statements.OfType<ManagedCall>().Count(c => c.Inlined);
            check.True(recovered.Holes.Count == 0 && calls == 1, same ? "出口复制保存调用方自己的实参" : "各路径保存的调用方实参不同");
            if (!same) check.True(statements.OfType<ManagedBranch>().Any(b => b.Taken.Copies.Count == 1 && b.Fallthrough.Copies.Count == 1
                && !ManagedStructure.Value(b.Taken.Copies[0].Value, b.Fallthrough.Copies[0].Value)), "各路径保存的调用方实参不同：分派的两条边各带自己的复制");
        }
    }

    /// <summary>
    /// 出口处活跃的局部在区域内读了调用方自己的字段，之后模板的调用是屏障，调用后读到的不再是原来的值：写成调用前的赋值。
    /// </summary>
    private static void PriorExitLocals(Assertions check, ManagedTypes types)
    {
        var owner = Type("Model", 870);
        var ownerRef = new DefinitionRef(owner, []);
        var config = new FieldDef { Index = 870, Owner = owner, Name = "config", Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 16 };
        owner.Fields = [config];
        var notify = Method(owner, "Notify", 870);
        notify.Parameters = [new("value", types.Int32, 0, null, false)];
        var get = Method(owner, "Get", 871);
        get.ReturnType = types.Int32;
        owner.Methods = [notify, get];
        var (notifyRef, getRef) = (new MethodRef(notify, [], []), new MethodRef(get, [], []));
        FieldValue Config(ManagedValue receiver, bool pending) => new(receiver, new(config, ownerRef), types.Int32, 32)
        {
            Pending = pending ? new PendingAccess(0, "待证字段", false) : null,
        };
        var self = new ArgumentValue(-1, ownerRef, 64);
        var kept = new LocalValue(new(Storage.Temp(870), 1), types.Int32, 32);
        var template = new ManagedBody(getRef, [new(0, [new ManagedAssignment(0, kept, Config(self, false)),
            new ManagedCall(4, new(notifyRef, self, [kept], false), null), new ManagedReturn(8, kept)])]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested.Method == get ? new(getRef, 0, template, []) : null;

        var viewer = Type("Viewer", 871, CallerAssembly);
        var viewerRef = new DefinitionRef(viewer, []);
        var view = new FieldDef { Index = 871, Owner = viewer, Name = "view", Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 16 };
        viewer.Fields = [view];
        var callerDefinition = Method(viewer, "Show", 872);
        callerDefinition.ReturnType = types.Int32;
        viewer.Methods = [callerDefinition];
        var caller = new MethodRef(callerDefinition, [], []);
        var model = new ArgumentValue(0, ownerRef, 64);
        var shown = new FieldValue(new ArgumentValue(-1, viewerRef, 64), new(view, viewerRef), types.Int32, 32);
        var (read, saved) = (new LocalValue(new(Storage.Temp(871), 1), types.Int32, 32), new LocalValue(new(Storage.Temp(872), 1), types.Int32, 32));
        var body = new ManagedBody(caller, [new(0, [new ManagedAssignment(0, read, Config(model, true)), new ManagedAssignment(4, saved, shown),
            new ManagedCall(8, new(notifyRef, model, [read], false), null), new ManagedReturn(12, new BinaryValue(BinOp.Add, saved, read, types.Int32, 32))])]);
        var evidence = new InlineEvidence(types, caller, Summary);
        var recovered = new InlineProof(types, caller, Summary, evidence).Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0);
        var statements = recovered.Body.Blocks.SelectMany(b => b.Statements).ToList();
        var call = statements.FindIndex(s => s is ManagedCall { Inlined: true } c && c.Invocation.Method == getRef);
        var assigned = statements.FindIndex(s => s is ManagedAssignment a && a.Target == saved && ManagedStructure.Value(a.Value, shown));
        check.True(recovered.Holes.Count == 0 && call >= 0 && assigned >= 0 && assigned < call, "出口处活跃、调用后读不到的局部在调用前赋值");
    }

    private static void Templates(Assertions check, ManagedTypes types)
    {
        var owner = Type("Storage", 10);
        var ownerRef = new DefinitionRef(owner, []);
        var first = new FieldDef { Index = 10, Owner = owner, Name = "first", Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 16 };
        var second = new FieldDef { Index = 11, Owner = owner, Name = "second", Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 20 };
        owner.Fields = [first, second];
        var definition = Method(owner, "Set", 10);
        definition.Parameters = [new ParameterDef("value", types.Int32, 0, null, false)];
        owner.Methods = [definition];
        var method = new MethodRef(definition, [], []);
        var self = new ArgumentValue(-1, ownerRef, 64);
        FieldValue Field(ManagedValue receiver, FieldDef field) => new(receiver, new FieldRef(field, ownerRef), types.Int32, 32);
        var input = new ArgumentValue(0, types.Int32, 32);
        var template = new ManagedBody(method, [new(0, [new ManagedStore(0, Field(self, first), input),
            new ManagedStore(4, Field(self, second), input), new ManagedReturn(8, null)])]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested.Method == definition ? new(method, 0, template, []) : null;
        var caller = new MethodRef(Method(Type("Consumer", 11, CallerAssembly), "Write", 11), [], []);
        var receiver = new ArgumentValue(0, ownerRef, 64);
        var value = new ArgumentValue(1, types.Int32, 32);
        ManagedBody Body(ManagedValue last) => new(caller, [new(0,
        [
            new ManagedStore(0, Field(receiver, first) with { Pending = new(0, "待证字段", true) }, value),
            new ManagedStore(4, Field(receiver, second) with { Pending = new(4, "待证字段", true) }, last),
            new ManagedReturn(8, null),
        ])]);
        var fields = new InlineEvidence(types, caller, Summary);
        var recovery = new InlineProof(types, caller, Summary, fields);
        var success = recovery.Run(Declared(Body(value)), new Dictionary<Variable, PendingConstruction>(), 0);
        check.Equal(0, success.Holes.Count, "两次字段写入的模板证明成功");
        check.True(success.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Inlined && c.Invocation.Method == method), "证明区域被替换成调用");
        var failure = recovery.Run(Declared(Body(new ConstantValue(7, types.Int32, 32))), new Dictionary<Variable, PendingConstruction>(), 0);
        check.True(failure.Holes.Count > 0, "写入不一致时保留缺口");
        var local = new MethodRef(Method(Type("LocalConsumer", 14), "Write", 14), [], []);
        var unfolded = new InlineProof(types, local, Summary, new InlineEvidence(types, local, Summary)).Run(Declared(
            Body(new ConstantValue(7, types.Int32, 32)) with { Method = local }), new Dictionary<Variable, PendingConstruction>(), 0);
        check.True(unfolded.Holes.Count == 0 && unfolded.Rules.Count(r => r.Rule == InlineProof.UnfoldedRule) == 2
            && unfolded.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedStore>().All(s => s.Target is FieldValue { Unfolded: true, Pending: null }),
            "同程序集的调用方在证明被拒绝时按原生代码写出字段");
        check.True(!failure.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Inlined), "失败的证明不改写成调用");
        var prepare = Method(Type("Preparation", 13), "Run", 13, MethodAttributes.Public | MethodAttributes.Static);
        var prelude = new ManagedCall(0, new(new(prepare, [], []), null, [], false), null);
        template = template with { Blocks = [new(0, new ManagedStatement[] { prelude }.Concat(template.Blocks[0].Statements).ToArray())] };
        var nullConstructor = new MethodRef(types.Corlib("System.NullReferenceException").Definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0), [], []);
        // 实例调用点先对接收者判空（callvirt），内联后模板开头的前导调用在判空之后。
        ManagedBody Split(bool changed) => new(caller,
        [
            new(0, [new ManagedCheck(0, new ComparisonValue(Cond.Eq, receiver, new ConstantValue(0, ownerRef, 64), types.Boolean), nullConstructor),
                changed ? new ManagedCall(0, prelude.Invocation with { Arguments = [value] }, null) : prelude,
                new ManagedJump(0, new(4, []))]),
            new(4, [new ManagedJump(4, new(8, []))]),
            new(8, Body(value).Blocks[0].Statements),
        ]);
        var split = new InlineProof(types, caller, Summary, fields).Run(Declared(Split(false)), new Dictionary<Variable, PendingConstruction>(), 0);
        check.Equal(0, split.Holes.Count, "沿唯一前驱纳入模板的前导调用");
        var changedPrelude = new InlineProof(types, caller, Summary, fields).Run(Declared(Split(true)), new Dictionary<Variable, PendingConstruction>(), 0);
        check.True(changedPrelude.Holes.Count > 0, "前导调用不一致时不能跳过该效果");
        var inaccessible = new TypeDef { Index = 12, Name = "Hidden", Namespace = "Tests", Assembly = "Other.dll", Token = 0,
            Attributes = TypeAttributes.NotPublic, IsValueType = false, IsEnum = false };
        var exposed = new FieldDef { Index = 12, Owner = inaccessible, Name = "value", Type = types.Int32, Offset = 16, Attributes = FieldAttributes.Public };
        check.True(!fields.Accessible(new(exposed, new DefinitionRef(inaccessible, [])), null), "公共字段不能绕过声明类型的权限");
    }

    /// <summary>访问器证明在模板层进行；每次以给定依据新建模板层。</summary>
    private static FieldAccessor? Prove(InlineEvidence evidence, FieldRef field, TypeRef type, bool write, TypeRef? receiver) =>
        new InlineProof(evidence.Types, evidence.Caller, evidence.Summary, evidence).Accessor(field, type, write, receiver);

    private static void Accessors(Assertions check, ManagedTypes types)
    {
        var owner = Type("AccessStorage", 30);
        var ownerRef = new DefinitionRef(owner, []);
        var field = new FieldDef { Index = 30, Owner = owner, Name = "value", Type = types.Int32,
            Attributes = FieldAttributes.Private, Offset = 16 };
        owner.Fields = [field];
        var fieldRef = new FieldRef(field, ownerRef);
        var hidden = Method(owner, "HiddenRead", 30, MethodAttributes.Private);
        var visible = Method(owner, "Read", 31);
        var inherited = Method(owner, "InheritedRead", 32, MethodAttributes.Family);
        hidden.ReturnType = visible.ReturnType = inherited.ReturnType = types.Int32;
        MethodRecoveryResult Summary(MethodRef method) => new(method, 0, new ManagedBody(method,
            [new(0, [new ManagedReturn(0, new FieldValue(new ArgumentValue(-1, ownerRef, 64), fieldRef, types.Int32, 32))])]), []);
        var caller = new MethodRef(Method(Type("AccessConsumer", 31, CallerAssembly), "Run", 33), [], []);
        owner.Methods = [hidden];
        var privateOnly = new InlineEvidence(types, caller, Summary);
        check.True(Prove(privateOnly, fieldRef, types.Int32, false, ownerRef) is null, "私有访问器不能证明外部字段读取");
        var receiver = new ArgumentValue(0, ownerRef, 64);
        var pendingRead = new ManagedBody(caller, [new(0, [new ManagedReturn(0,
            new FieldValue(receiver, fieldRef, types.Int32, 32) { Pending = new(0, "待证字段", false) })])]);
        var privateTemplate = new InlineProof(types, caller, Summary, privateOnly)
            .Run(Declared(pendingRead), new Dictionary<Variable, PendingConstruction>(), 0);
        check.True(privateTemplate.Holes.Count > 0, "多语句模板不能重新引入被拒绝的私有访问器");
        var privateCall = new ManagedBody(caller, [new(0, [new ManagedCall(0,
            new ManagedInvocation(new MethodRef(hidden, [], []), receiver, [], false), null) { Inlined = true }, new ManagedReturn(4, null)])]);
        check.True(new BodyValidation(types, EmissionPolicy.Recovered, caller).Check(privateCall, true) is
            { Kind: EmissionProblemKind.AccessDenied }, "内联证明调用在写出策略下仍须满足权限");
        owner.Methods = [hidden, visible];
        var accessible = new InlineEvidence(types, caller, Summary);
        check.True(Prove(accessible, fieldRef, types.Int64, false, ownerRef) is null, "访问器的字段值类型必须相符");
        check.Equal(visible, Prove(accessible, fieldRef, types.Int32, false, ownerRef)!.Method.Method,
            "跳过私有候选并继续寻找公共访问器，类型不匹配缓存不干扰合法证明");
        var derived = Type("DerivedStorage", 32);
        derived.BaseType = ownerRef;
        var derivedRef = new DefinitionRef(derived, []);
        owner.Methods = [inherited];
        var protectedAccess = new InlineEvidence(types, new MethodRef(Method(derived, "Run", 34), [], []), Summary);
        check.True(Prove(protectedAccess, fieldRef, types.Int32, false, ownerRef) is null, "派生类不能通过基类接收者调用受保护访问器");
        check.True(Prove(protectedAccess, fieldRef, types.Int32, false, derivedRef) is not null,
            "相同字段的派生类接收者独立证明受保护访问器");
        var referenceField = new FieldDef { Index = 33, Owner = owner, Name = "text", Type = types.String, Attributes = FieldAttributes.Private, Offset = 24 };
        var reference = new FieldRef(referenceField, ownerRef);
        visible.ReturnType = types.Object;
        owner.Methods = [visible];
        MethodRecoveryResult Upcast(MethodRef method) => new(method, 0, new(method,
            [new(0, [new ManagedReturn(0, new FieldValue(new ArgumentValue(-1, ownerRef, 64), reference, types.String, 64))])]), []);
        var covariance = new InlineEvidence(types, caller, Upcast);
        check.True(Prove(covariance, reference, types.String, false, ownerRef) is not null, "直接返回字段的引用上转型可证明");
        check.True(Prove(covariance, reference, types.Int64, false, ownerRef) is null, "上转型不能把引用解释成整数");
    }

    private static void ClosedGenericAccess(Assertions check, ManagedTypes types)
    {
        var storage = Type("GenericStorage", 120);
        storage.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var hidden = new TypeDef { Index = 121, Name = "Hidden", Namespace = "Tests", Assembly = "Other.dll", Token = 0,
            Attributes = TypeAttributes.NotPublic, IsValueType = false, IsEnum = false };
        var instance = new DefinitionRef(storage, [new DefinitionRef(hidden, [])]);
        var field = new FieldRef(new FieldDef { Index = 120, Owner = storage, Name = "count", Type = types.Int32,
            Attributes = FieldAttributes.Private, Offset = 16 }, instance);
        var caller = new MethodRef(Method(storage, "Read", 120), instance.Arguments, []);
        var outsider = new MethodRef(Method(Type("External", 122), "Read", 122), [], []);
        check.True(!ManagedAccess.Type(types, storage, instance), "封闭实参在声明程序集外不可见");
        check.True(ManagedAccess.Field(types, caller, field, instance), "封闭证据体保留定义内的字段权限");
        check.True(!ManagedAccess.Field(types, outsider, field, instance), "外部调用方仍不能访问私有字段");
    }

    private static void StaticAccessorReferences(Assertions check, ManagedTypes types)
    {
        var storage = Type("CacheStorage", 80);
        storage.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var owner = new DefinitionRef(storage, [types.Int32]);
        var field = new FieldDef { Index = 80, Owner = storage, Name = "value", Type = types.Object,
            Attributes = FieldAttributes.Private | FieldAttributes.Static, Offset = 0 };
        storage.Fields = [field];
        var factory = Type("CacheAccess", 81);
        var getter = Method(factory, "Read", 80, MethodAttributes.Public | MethodAttributes.Static);
        getter.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        getter.ReturnType = types.Object;
        var hidden = Method(factory, "Hidden", 81, MethodAttributes.Private | MethodAttributes.Static);
        hidden.GenericParameters = getter.GenericParameters;
        hidden.ReturnType = types.Object;
        var caller = new MethodRef(Method(Type("CacheConsumer", 82), "Run", 82), [], []);
        var referenced = new MethodRef(getter, [], [types.Int32]);
        var target = new FieldRef(field, owner);
        var extraRead = false;
        MethodRecoveryResult Summary(MethodRef method)
        {
            var value = new StaticFieldValue(new(field, new DefinitionRef(storage, method.MethodArguments)), types.Object, 64);
            var statements = new List<ManagedStatement>();
            if (extraRead) statements.Add(new ManagedAssignment(0, new(new Variable(Storage.Temp(80), 1), types.Object, 64), value));
            statements.Add(new ManagedReturn(4, value));
            return new(method, 0, new(method, [new(0, statements)]), []);
        }
        FieldAccessor? Find(MethodRef[] references, bool write = false) => Prove(new InlineEvidence(types, caller, Summary, references),
            target, types.Object, write, null);
        check.True(Find([]) is null, "没有方法元数据证据时不猜测外部静态入口");
        check.Equal(referenced, Find([referenced])!.Method, "已引用的泛型入口可证明另一类型的静态字段读取");
        check.True(Find([new(getter, [], [types.String])]) is null, "泛型字段定义相同也不能混用不同实例的缓存");
        check.True(Find([new(hidden, [], [types.Int32])]) is null, "外部静态入口仍须满足调用权限");
        check.True(Find([referenced], true) is null, "静态 getter 不能证明字段写入");
        extraRead = true;
        check.Equal(referenced, Find([referenced])?.Method, "访问器按语义判定：不影响返回值的额外读取没有可观察的效果，仍是访问器");
        extraRead = false;
        factory.Methods = [getter, Method(factory, ".cctor", 83, MethodAttributes.Private | MethodAttributes.Static)];
        check.True(Find([referenced]) is null, "纯字段读取体不能证明另一类型的精确静态初始化");
    }

    private static void StaticGenericLocations(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var storage = Type("GenericStatics", 83);
        storage.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        storage.Fields = [new() { Index = 83, Owner = storage, Name = "items",
            Type = new ArrayRef(new GenericParameterRef("T", false, 0), 1),
            Attributes = FieldAttributes.Public | FieldAttributes.Static, Offset = 0 }];
        var definition = Method(Type("StaticConsumer", 84), "Read", 84, MethodAttributes.Public | MethodAttributes.Static);
        definition.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var method = new MethodRef(definition, [], [types.Int32]);
        var function = new MachineFunction { Entry = 0, Range = new(0, 4, CodeRegion.Managed, default), Blocks = [new(0) { Statements = [new Return(0)] }] };
        var values = ValueModel.Build(function, new EmptyEnvironment());
        var oracle = new TypeOracle(types, facts, method, _ => throw new NotSupportedException(), values);
        // 元数据实体以定义的类型参数表达，L2 之后由泛型上下文代入当前实例。
        var symbol = values.Syms.Entity(new Symbol(SymbolKind.StaticFields,
            GenericContext.Instantiate(new DefinitionRef(storage, [new GenericParameterRef("T", true, 0)]), method)!));
        var location = oracle.Locate(symbol, 64);
        check.True(location?.Owner?.Equals(new DefinitionRef(storage, [types.Int32])) == true,
            "静态字段的元数据类型代入当前方法实参");
        check.True(location?.Type.Equals(new ArrayRef(types.Int32, 1)) == true,
            "封闭静态字段读取保留数组元素类型");
    }

    private static void LowBitArithmetic(Assertions check)
    {
        var syms = new SymTable();
        var a = syms.Arg(0, 32);
        var b = syms.Arg(1, 32);
        foreach (var (operation, expected) in new[] { (BinOp.Add, BinOp.Xor), (BinOp.Sub, BinOp.Xor), (BinOp.Mul, BinOp.And) })
        {
            var low = syms.Slice(syms.Binary(operation, a, b, 32), 0, 1);
            check.True(low is OpSym { Width: 1 } op && op.Op.Binary == expected && op.Args.All(v => v.Width == 1),
                $"{operation} 的低位保留模 2 运算与操作数宽度");
        }
    }

    private static void PackedPhiSlices(Assertions check)
    {
        var syms = new SymTable();
        var merge = new Block(8);
        MachineFunction.AddEdge(new Block(0), merge);
        MachineFunction.AddEdge(new Block(4), merge);
        var first = syms.Arg(0, 96);
        var second = syms.Arg(1, 96);
        var phi = syms.Phi(merge, "packed", 128);
        syms.SetSource(phi, 0, syms.Widen(syms.Slice(first, 32, 32), 128));
        syms.SetSource(phi, 1, syms.Widen(syms.Slice(second, 32, 32), 128));
        var projected = syms.Slice(phi, 0, 32);
        check.True(projected is PhiSym { Width: 32 } p && p.Sources.SequenceEqual(new[] { syms.Slice(first, 32, 32), syms.Slice(second, 32, 32) }),
            "合流的寄存器片还原为原结构体字段的同宽合流");
        syms.SetSource(phi, 1, syms.Widen(syms.Slice(second, 64, 32), 128));
        check.True(projected is PhiSym updated && updated.Sources[1] == syms.Slice(second, 64, 32), "后填入的合流来源同步更新片投影");
        var scalar = syms.Phi(merge, "scalar", 64);
        syms.SetSource(scalar, 0, syms.Arg(2, 64));
        syms.SetSource(scalar, 1, syms.Arg(3, 64));
        check.True(syms.Slice(scalar, 0, 16) is SliceSym, "没有搬运片证据时不额外拆分标量合流");
    }

    private static void JoinedPhiSlices(Assertions check)
    {
        foreach (var crossed in new[] { false, true })
        {
            var syms = new SymTable();
            var merge = new Block(8);
            MachineFunction.AddEdge(new Block(0), merge);
            MachineFunction.AddEdge(new Block(4), merge);
            var a = syms.Arg(0, 128);
            var b = syms.Arg(1, 128);
            var low = syms.Phi(merge, "low", 64);
            var high = syms.Phi(merge, "high", 64);
            syms.SetSource(low, 0, syms.Slice(a, 0, 64));
            syms.SetSource(low, 1, syms.Slice(b, 0, 64));
            syms.SetSource(high, 0, syms.Slice(crossed ? b : a, 64, 64));
            syms.SetSource(high, 1, syms.Slice(crossed ? a : b, 64, 64));
            var result = syms.Concat(low, high);
            check.True(crossed ? result is ConcatSym : result is PhiSym phi && phi.Sources.SequenceEqual(new[] { a, b }),
                crossed ? "不同入边的片不能冒充完整返回值" : "分段返回在对应入边上还原为整体合流");
            if (!crossed)
            {
                syms.SetSource(high, 1, syms.Slice(a, 64, 64));
                check.True(result is PhiSym changed && changed.Sources[1] is ConcatSym,
                    "来源变化后整体合流保留真实拼接，不沿用失效的完整值证据");
            }
        }
    }

    private static void MathImports(Assertions check, ManagedTypes types)
    {
        var sine = types.MathImport("sinf")!;
        check.True(sine.Method.NativeImport?.EntryPoint == "sinf" && sine.Method.ReturnType == types.Single
            && sine.Method.Parameters.Select(p => p.Type).SequenceEqual([types.Single]), "单精度导入保留精确入口与签名");
        check.True(ReferenceEquals(sine, types.MathImport("sinf")), "同一数学导入共享方法身份");
        check.True(types.MathImport("atan2")!.Method.Parameters.Select(p => p.Type).SequenceEqual([types.Double, types.Double]), "双精度二元导入不改变精度");
        check.True(types.MathImport("ldexpf")!.Method.Parameters.Select(p => p.Type).SequenceEqual([types.Single, types.Int32]), "整数指数保留独立寄存器类型");
        check.True(types.MathImport("unknown") is null && types.MathImport("sincosf") is null, "未知签名与指针出参不当作标量导入");
        var pair = types.SinCosImport()!;
        check.True(ManagedTypes.IsVoid(pair.Method.ReturnType) && pair.Method.NativeImport?.EntryPoint == "sincosf"
            && pair.Method.Parameters.Select(p => p.Type).SequenceEqual([types.Single, new ByRefRef(types.Single), new ByRefRef(types.Single)]),
            "正余弦保留一个浮点输入和两个独立出参");
        check.True(RuntimeOps.Of(OpKind.ImportOutPair)!.ResultWidths!(new Call(0, CallKind.Direct, Expr.C(0, 64))).SequenceEqual([32, 32]),
            "正余弦结果各占 32 位，不读取寄存器未定义高位");
        var call = new Call(0, CallKind.Direct, Expr.C(100, 64))
        {
            Op = new(OpKind.Import, "ldexpf"), Sources = [Storage.Gpr(0), Storage.Vec(0)],
            Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), new Use(new Variable(Storage.Vec(0), 0), 128)],
        };
        var block = new Block(0) { Statements = [call, new Return(4)] };
        var function = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [block] };
        MathImportNormalizer.Run(function, () => new Variable(Storage.Temp(0), 1), Arm64Machine.CreateConvention());
        var normalized = block.Statements.OfType<Call>().Single();
        check.True(RuntimeOps.Of(OpKind.Import)!.ResultWidths!(normalized).SequenceEqual([32]), "单精度数学调用的结果只有低 32 位有效");
        check.True(normalized.Sources.SequenceEqual([Storage.Vec(0), Storage.Gpr(0)]) && normalized.Arguments.All(a => a.Width == 32),
            "浮点与整数参数按各自寄存器取有效位并恢复声明次序");
    }

    private static void PromotedDelegates(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var type = new DefinitionRef(types.CorlibDefinition("System.Action")!, []);
        var root = new Use(new Variable(Storage.Local(0, 64), 1), 64);
        var other = new Use(new Variable(Storage.Local(1, 64), 1), 64);
        Expr Field(Expr receiver, ulong offset) => new Load(new Binary(BinOp.Add, receiver, Expr.C(offset, 64), 64), 64);
        foreach (var variant in new[] { "proven", "unknown-type", "different-receiver", "different-method", "memory-effects" })
        {
            var call = new Call(4, CallKind.Indirect, Field(root, 0x18))
            {
                Sources = [Storage.Gpr(0), Storage.Gpr(1)],
                Arguments = [Field(variant == "different-receiver" ? other : root, 0x40), Field(variant == "different-method" ? other : root, 0x28)],
                Memory = variant == "memory-effects" ? [new CellAccess(Storage.Local(0, 64), 0, 64, 0, 0, 64, true)] : [],
            };
            var block = new Block(0) { Statements = [call, new Return(8)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] };
            var report = new IdiomResult();
            DelegateCallNormalizer.Run(facts, function, report, e => variant != "unknown-type" && e == root ? type : null);
            var result = block.Statements.OfType<Call>().Single();
            check.Equal(variant == "proven", result.Resolved is not null && result.DelegateReceiver == root,
                $"提升后委托类型仍须满足同根调用证据 {variant}");
        }
    }

    private static void CleanupDispatch(Assertions check)
    {
        StateDispatch? Read(Cond comparison, ulong bound, ulong target = 100)
        {
            var receiver = new Use(new Variable(Storage.Gpr(0), 0), 64);
            var state = new Load(new Binary(BinOp.Add, receiver, Expr.C(16, 64), 64), 32);
            var condition = new Logical(true,
                new Compare(comparison, new Binary(BinOp.Sub, state, Expr.C(1, 32), 32), Expr.C(bound, 32)),
                new Compare(Cond.Ne, new Binary(BinOp.Add, state, Expr.C(3, 32), 32), Expr.C(0, 32)));
            var entry = new Block(0) { Statements = [new Branch(0, condition, 8, 4)] };
            var dispose = new Block(4) { Statements = [new Call(4, CallKind.Tail, Expr.C(target, 64))
                { Arguments = [receiver], StackPointer = new FrameAddress(-32) }] };
            var done = new Block(8) { Statements = [new Return(8)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [entry, dispose, done] };
            return StateDispatch.Read(function, c => c);
        }
        var dispatch = Read(Cond.Uge, 4);
        check.True(dispatch is not null && Read(Cond.Ugt, 3) is { } equivalent && dispatch.Same(equivalent), "有符号状态的无符号范围比较按精确分区证明清理分派等价");
        check.True(dispatch is not null && dispatch.Otherwise.Length == 0 && new uint[] { 1, 4, unchecked((uint)-3) }
            .All(s => dispatch.Cases[s].SequenceEqual(new ulong[] { 100 })), "范围端点及负状态均保留清理调用");
        check.True(dispatch is not null && Read(Cond.Uge, 5) is { } wider && !dispatch.Same(wider), "清理状态范围不同不能视为等价");
        check.True(dispatch is not null && Read(Cond.Uge, 4, 104) is { } other && !dispatch.Same(other), "清理调用目标不同不能视为等价");
    }

    /// <summary>显式布局的重叠字段：主叶子是存储，视图由主叶子按字节拼成（小端）。</summary>
    private static void ExplicitLayoutViews(Assertions check, ManagedTypes types)
    {
        DefinitionRef Structure(string name, int index, int size, params (TypeRef Type, int Offset)[] fields)
        {
            var owner = new TypeDef { Index = index, Name = name, Namespace = "Tests", Assembly = "Tests.dll", Token = 0,
                Attributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout, IsValueType = true, IsEnum = false, Size = size };
            owner.Fields = fields.Select((f, i) => new FieldDef { Index = index * 10 + i, Owner = owner, Name = $"f{i}",
                Type = f.Type, Offset = f.Offset, Attributes = FieldAttributes.Public }).ToArray();
            return new(owner, []);
        }
        // 与 decimal 同形：四个 int，后两个与一个 ulong 重叠。
        var packed = Structure("Packed", 71, 16, (types.Int32, 0), (types.Int32, 4), (types.Int32, 8), (types.Int32, 12), (types.UInt64, 8));
        var terms = new TermTable(types);
        var interpreter = new Interpreter(types, new Solver(terms, types), null!);
        var leaves = interpreter.Leaves(packed);
        int Leaf(string name) => Array.FindIndex(leaves, l => l.Path.Fields[0].Field.Name == name);
        var (lo, hi, wide) = (Leaf("f2"), Leaf("f3"), Leaf("f4"));
        check.True(terms.Overlays?.Invoke(packed)?.View is { } view && view.Count(v => v) == 1 && view[wide], "最细的不重叠划分是主叶子，其余叶子是视图");
        var root = terms.CellRoot(0, new Variable(Storage.Temp(71), 1), FieldPath.Empty);
        Term At(int i) => terms.Append(root, leaves[i].Path);
        Term Low(Term value) => terms.Convert(ConvKind.Truncate, value, 32);
        Term High(Term value) => terms.Convert(ConvKind.Truncate, terms.Binary(BinOp.LShr, value, terms.Constant(32, 64), 64), 32);
        Term Join(Term low, Term high) => terms.Binary(BinOp.Or, terms.Convert(ConvKind.ZeroExtend, low, 64),
            terms.Binary(BinOp.Shl, terms.Convert(ConvKind.ZeroExtend, high, 64), terms.Constant(32, 64), 64), 64);
        var side = new SideState { Frames = [] };
        var whole = terms.Atom(AtomKind.Formal, 0, 64);
        interpreter.Write(side, At(wide), whole, types.UInt64);
        check.True(ReferenceEquals(interpreter.ReadScalar(side, At(lo), leaves[lo], false), Low(whole))
            && ReferenceEquals(interpreter.ReadScalar(side, At(hi), leaves[hi], false), High(whole)), "写入视图即写入与它相交的主叶子");
        var part = terms.Atom(AtomKind.Formal, 1, 32);
        interpreter.Write(side, At(lo), part, types.Int32);
        check.True(ReferenceEquals(interpreter.ReadScalar(side, At(wide), leaves[wide], false), Join(part, High(whole))), "读取视图由主叶子拼成");
        check.True(!interpreter.MayOverlap(side, At(Leaf("f0")), At(wide)) && interpreter.MayOverlap(side, At(hi), At(wide)), "同一显式布局类型内按字节范围判定重叠");
        var a = terms.Atom(AtomKind.Formal, 2, 32);
        var b = terms.Atom(AtomKind.Formal, 3, 32);
        var given = Enumerable.Range(0, leaves.Length).Select(i => i == lo ? a : i == hi ? b : i == wide ? terms.Atom(AtomKind.Formal, 4, 64) : terms.Constant(0, 32)).ToArray();
        var tuple = terms.Tuple(packed, given);
        check.True(ReferenceEquals(tuple.Args[wide], Join(a, b)), "结构体值的视图分量由主叶子拼成，与给出的分量无关");
        check.True(interpreter.Update(tuple, leaves[wide].Path.Fields, whole) is { } updated
            && ReferenceEquals(updated.Args[lo], Low(whole)) && ReferenceEquals(updated.Args[hi], High(whole)), "按视图更新结构体值即更新主叶子");
        // 部分相交：short 视图落在 int 主叶子的高半部分，写入保留主叶子其余的字节。
        var narrow = Structure("Narrow", 72, 4, (types.Int32, 0), (types.Int16, 2));
        var narrowLeaves = interpreter.Leaves(narrow);
        var cell = terms.CellRoot(0, new Variable(Storage.Temp(72), 1), FieldPath.Empty);
        var before = terms.Atom(AtomKind.Formal, 5, 32);
        var half = terms.Atom(AtomKind.Formal, 6, 16);
        var narrowSide = new SideState { Frames = [] };
        interpreter.Write(narrowSide, terms.Append(cell, narrowLeaves[0].Path), before, types.Int32);
        interpreter.Write(narrowSide, terms.Append(cell, narrowLeaves[1].Path), half, types.Int16);
        var expected = terms.Binary(BinOp.Or, terms.Binary(BinOp.And, before, terms.Constant(0xffff, 32), 32),
            terms.Binary(BinOp.Shl, terms.Convert(ConvKind.ZeroExtend, half, 32), terms.Constant(16, 32), 32), 32);
        check.True(ReferenceEquals(interpreter.ReadScalar(narrowSide, terms.Append(cell, narrowLeaves[0].Path), narrowLeaves[0], false), expected),
            "部分相交的写入只改主叶子里视图覆盖的字节");
    }

    private static void RepresentationCopies(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        DefinitionRef Structure(string name, int index, int size, bool explicitLayout, params (TypeRef Type, int Offset)[] fields) => Declared(name, index, size, explicitLayout, null, fields);
        DefinitionRef Declared(string name, int index, int size, bool explicitLayout, bool? defaultSize, params (TypeRef Type, int Offset)[] fields)
        {
            var owner = new TypeDef { Index = index, Name = name, Namespace = "Tests", Assembly = "Tests.dll", Token = 0,
                Attributes = TypeAttributes.Public | (explicitLayout ? TypeAttributes.ExplicitLayout : TypeAttributes.SequentialLayout),
                IsValueType = true, IsEnum = false, Size = size, ClassSizeIsDefault = defaultSize };
            owner.Fields = fields.Select((f, i) => new FieldDef { Index = index * 10 + i, Owner = owner, Name = $"f{i}",
                Type = f.Type, Offset = f.Offset, Attributes = FieldAttributes.Public }).ToArray();
            return new(owner, []);
        }
        var function = new MachineFunction { Entry = 0, Range = new(0, 4, CodeRegion.Managed, default), Blocks = [new(0) { Statements = [new Return(0)] }] };
        var values = ValueModel.Build(function, new EmptyEnvironment());
        var method = new MethodRef(Method(Type("RepresentationConsumer", 60), "Run", 60), [], []);
        var oracle = new TypeOracle(types, facts, method, _ => throw new NotSupportedException(), values);
        var pair = Structure("Pair", 61, 8, false, (types.Single, 0), (types.Single, 4));
        method.Method.Parameters = [new("pair", pair, 0, null, false), new("scalar", types.Int64, 0, null, false)];
        var packed = values.Syms.Arg(0, 64);
        check.True(oracle.EnclosingScalar(new SliceSym(packed, 33, 31)) is { Low: 1, Type: var pieceType } && pieceType == types.Single,
            "结构体字段内部的位片按完整浮点字段的位型解释");
        check.True(oracle.EnclosingScalar(new SliceSym(packed, 24, 16)) is null, "跨字段位片不能假定为一个标量");
        check.True(oracle.EnclosingScalar(new SliceSym(packed, 32, 32)) is null, "完整字段不重复拆成自身的位片");
        var merge = new Block(8);
        MachineFunction.AddEdge(new Block(0), merge);
        var whole = values.Syms.Phi(merge, "typed-whole", 64);
        var integerWhole = values.Syms.Phi(merge, "integer-whole", 64);
        values.Syms.SetSource(integerWhole, 0, values.Syms.Const(1, 64));
        var integerPiece = new PhiSym(merge, "integer-piece", 31) { Projection = (integerWhole, 0) };
        check.True(oracle.ProjectedScalar(integerPiece) is { Low: 0, Type: var carrier } && carrier == types.Int64,
            "非标准位宽的合流投影复用完整整数载体");
        var vectorWhole = values.Syms.Phi(merge, "vector-whole", 128);
        check.True(oracle.ProjectedScalar(new PhiSym(merge, "vector-piece", 31) { Projection = (vectorWhole, 0) }) is null,
            "未知向量的投影不能假定为整数");
        var unknownWhole = values.Syms.Phi(merge, "unknown-whole", 64);
        check.True(oracle.ProjectedScalar(new PhiSym(merge, "unknown-piece", 31) { Projection = (unknownWhole, 0) }) is null,
            "没有完整来源的合流不能借用整数载体");
        values.Syms.SetSource(whole, 0, values.Syms.Arg(0, 64));
        var field = new PhiSym(merge, "field", 32) { Projection = (whole, 32) };
        check.True(oracle.ProjectedField(field) is { } projected && projected.Whole == whole && projected.Type == types.Single
            && projected.Path.Count == 1, "结构体字段投影保留已知类型的整体合流");
        var scalar = values.Syms.Phi(merge, "scalar-whole", 64);
        values.Syms.SetSource(scalar, 0, values.Syms.Arg(1, 64));
        check.True(oracle.ProjectedField(new PhiSym(merge, "scalar-piece", 32) { Projection = (scalar, 0) }) is null,
            "标量投影不借用结构体整体视图");
        var target = Structure("Coordinates", 62, 8, false, (types.Single, 0), (types.Single, 4));
        check.True(oracle.FieldCopy(pair, target)?.Count == 2, "完整同宽字段可复制到另一值类型");
        var overlap = Structure("Overlap", 63, 8, true, (types.Single, 0), (types.Single, 0));
        check.True(oracle.FieldCopy(pair, overlap) is null, "重叠字段不能冒充逐字段复制");
        var padded = Structure("Padded", 64, 8, false, (types.Single, 0));
        check.True(oracle.FieldCopy(padded, padded) is null, "复制证明不猜测尾部填充");
        var reference = Structure("Reference", 65, 8, false, (types.Object, 0));
        var integer = Structure("Integer", 66, 8, false, (types.Int64, 0));
        check.True(oracle.FieldCopy(reference, integer) is null, "引用与整数不能按字段重解释");
        var union = Structure("FloatUnion", 67, 4, true, (types.Single, 0), (types.Byte, 0));
        check.True(oracle.Inside(union, types.Single) is not null && oracle.Inside(union, types.Byte) is null,
            "显式布局只将覆盖全部位的字段视为整体表示");
        var nested = Structure("Nested", 68, 16, false, (types.Int64, 0), (pair, 8));
        var projection = types.Project(nested, 96, 32);
        check.True(projection is { Bit: 96, Width: 32, Path.Count: 2 } && projection.Type.Equals(types.Single),
            "嵌套字段的投影统一使用值起点的位偏移");
        check.True(projection is not null && types.Project(nested, projection.Path) is { } byPath
            && byPath.Bit == projection.Bit && byPath.Width == projection.Width && byPath.Type.Equals(projection.Type),
            "路径投影与位范围投影得到相同字段");
        check.True(types.Project(nested, 88, 16) is null && types.Project(padded, 32, 32) is null,
            "字段投影拒绝跨字段和尾部填充");
        check.True(types.Project(nested, 64, 64) is { Path.Count: 1, Type: var nestedType } && nestedType.Equals(pair),
            "完整嵌套字段保留整体投影");
        check.True(types.IntegerPieces(integer) is { Count: 1 } && types.IntegerPieces(reference) is null,
            "整数打包的覆盖证明不将引用按整数位读取");
        check.True(types.IntegerPieces(padded) is null && types.IntegerPieces(overlap) is null,
            "整数打包拒绝填充与重叠字段");
        var assembled = oracle.Aggregate(values.Syms.Concat([values.Syms.Const(0, 64), values.Syms.Const(0x80000000_3f800000, 64)]), nested);
        check.True(assembled is { Whole: null, Fields.Count: 2 } && assembled.Fields[0].Projection.Bit == 64
            && assembled.Fields[1].Value is ConstSym { Value: 0x80000000 }, "结构体组合计划保留嵌套浮点位型与负零");
        check.True(oracle.Aggregate(values.Syms.Const(1, 32), pair) is null, "不足的位不能组成完整字段");
        var undefined = oracle.Aggregate(values.Syms.Concat([values.Syms.Const(0, 32), values.Syms.Undef(32)]), pair);
        check.True(undefined is { Fields.Count: 1 } && undefined.Fields[0].Value is UndefSym,
            "组合计划只省略已知零，未定义位继续交给下降报洞");
        var pairFields = types.Projections(pair).ToArray();
        var parentField = types.Fields(nested).Last();
        var one = new ConstantValue(0x3f800000, types.Single, 32);
        var two = new ConstantValue(0x40000000, types.Single, 32);
        var innerValue = new ComposedValue(pair, [(pairFields[0].Path, one), (pairFields[1].Path, two)]);
        var nestedValue = new ComposedValue(nested, [(parentField.Path, innerValue)]);
        var selected = ManagedProjections.Project(types, nestedValue, types.Project(nested, 96, 32)!, f => f);
        check.True(selected?.Value == two && selected.Discarded.SequenceEqual([one]),
            "完整嵌套值与叶子组成共享字段投影，并保留其他字段的求值义务");
        var zero = ManagedProjections.Project(types, new ComposedValue(pair, []), pairFields[0], f => f);
        check.True(zero?.Value is ConstantValue { Bits: 0 }, "initobj 未覆盖的字段投影为已知默认值");
        var flat = new ComposedValue(nested, types.Projections(nested).Skip(1).Select((p, i) => (p.Path, (ManagedValue)(i == 0 ? one : two))).ToArray());
        check.True(ManagedProjections.Project(types, flat, parentField, f => f)?.Value is ComposedValue { Leaves.Count: 2 },
            "分散叶子可以投影回嵌套整体");
        var repeated = innerValue with { Leaves = [.. innerValue.Leaves, (pairFields[0].Path, two)] };
        check.True(ManagedProjections.Project(types, repeated, pairFields[0], f => f) is null,
            "重叠写入不能按字段集合推导值");
        // 显式布局：同一段字节的几种看法只写一种。
        var views = Structure("Views", 171, 16, true, (types.Boolean, 0), (types.Int32, 0), (types.Double, 0), (types.UInt64, 0), (types.Int64, 0), (types.Single, 0), (types.Single, 4), (types.Single, 8), (types.Single, 12), (types.Int64, 8));
        // 固定缓冲区只有首元素写得出来：其余字节不为零时不能选它，也不能当作写全了。
        var buffer = Declared("Buffer", 173, 4, false, false, (types.Byte, 0));
        var report = Structure("Report", 174, 4, true, (types.Byte, 0), (types.Byte, 1), (types.Byte, 2), (types.Byte, 3), (buffer, 0));
        check.True(Written(values.Syms.Const(0x10803102, 32), report).SequenceEqual(["f0", "f1", "f2", "f3"]), "固定缓冲区与逐个字段重叠时，内容写进各个字段");
        check.True(Written(values.Syms.Const(0x02, 32), buffer).SequenceEqual(["f0"]) && oracle.Aggregate(values.Syms.Const(0x3102, 32), buffer) is null && oracle.WrittenFields(values.Syms.Const(0x3102, 32), buffer) is null, "固定缓冲区首元素之后不为零时，按字段组成或逐字段写入都写不全");
        var large = Declared("LargeBuffer", 175, 24, false, false, (types.Byte, 0));
        var packet = Structure("Packet", 176, 28, true, (types.Int32, 0), (types.Int32, 24), (large, 0));
        check.True(Written(values.Syms.Concat([values.Syms.Const(0x3102, 32), values.Syms.Const(0, 64), values.Syms.Const(0, 64), values.Syms.Const(0, 32), values.Syms.Const(7, 32)]), packet).SequenceEqual(["f0", "f1"]), "新值里超过 64 位的一段零也可以空着");
        string[] Written(Sym bits, DefinitionRef structure) => [.. oracle.Aggregate(bits, structure)!.Fields.Select(f => f.Projection.Path[0].Field.Name)];
        var number = values.Syms.Arg(1, 64);
        check.True(Written(values.Syms.Concat([number, values.Syms.Const(0, 64)]), views).SequenceEqual(["f4"]), "长整数写进长整数字段，不另写布尔、浮点与无符号的字段");
        var singles = Structure("Singles", 172, 16, false, (types.Single, 0), (types.Single, 4), (types.Single, 8), (types.Single, 12));
        method.Method.Parameters = [.. method.Method.Parameters, new("singles", singles, 0, null, false)];
        var four = values.Syms.Arg(2, 128);
        check.True(Written(values.Syms.Concat([.. Enumerable.Range(0, 4).Select(i => values.Syms.Unary(UnOp.FSqrt, values.Syms.Slice(four, i * 32, 32), 32))]), views).SequenceEqual(["f5", "f6", "f7", "f8"]), "四个浮点数写进四个浮点字段，不拼成长整数");
        var single = values.Syms.Unary(UnOp.FSqrt, values.Syms.Slice(four, 0, 32), 32);
        var tailless = values.Syms.Concat([single, values.Syms.Const(0, 96)]);
        check.True(Written(tailless, views).SequenceEqual(["f5"]), "新值里浮点数后面的字节本来就是零：只写浮点字段，不写成高位补零的长整数");
        var lone = Structure("Lone", 176, 8, true, (types.Int64, 0), (types.Single, 0));
        check.True(Written(values.Syms.Concat([single, values.Syms.Const(0, 32)]), lone).SequenceEqual(["f1"]), "高位没有别的字段能盖住时，也只写浮点字段");
        check.True(oracle.WrittenFields(tailless, views)!.Sum(f => f.Projection.Width) == 128, "反例：写进已有的值时，为零的字节也要写到");
        check.True(Written(values.Syms.Concat([single, values.Syms.Slice(four, 32, 32), values.Syms.Const(0, 64)]), views).SequenceEqual(["f5", "f6"]), "反例：不是零的字节不能空着");
        var uneven = Structure("Uneven", 173, 8, true, (types.Int32, 0), (types.Int32, 2));
        check.True(Written(values.Syms.Const(0x0102030405060708, 64), uneven).SequenceEqual(["f0", "f1"]), "没有一组不重叠的字段恰好铺满时照旧全部列出");
        var guarded = Structure("Guarded", 174, 8, true, (types.Int64, 0), (types.UInt64, 0));
        guarded.Definition.Fields = [new FieldDef { Index = 1740, Owner = guarded.Definition, Name = "f0", Type = types.Int64, Offset = 0, Attributes = FieldAttributes.Public | FieldAttributes.InitOnly }, guarded.Definition.Fields[1]];
        check.True(Written(number, guarded).SequenceEqual(["f1"]), "只读字段与可写字段重叠时写可写的");
        var sealedParts = Structure("SealedParts", 175, 8, true, (types.Int32, 0), (types.Int32, 4), (types.UInt64, 0));
        sealedParts.Definition.Fields = [.. sealedParts.Definition.Fields.Select(f => new FieldDef { Index = f.Index, Owner = f.Owner, Name = f.Name, Type = f.Type, Offset = f.Offset, Attributes = f.Attributes | FieldAttributes.InitOnly })];
        check.True(Written(values.Syms.Concat([values.Syms.Slice(number, 0, 32), values.Syms.Const(0, 32)]), sealedParts).SequenceEqual(["f2"]), "字段都只能由构造函数写时，为零的高位不空着");
        var wide = types.Fields(views).First(f => f.Path[0].Field.Name == "f4");
        var composedView = new ComposedValue(views, [(wide.Path, new ConstantValue(7, types.Int64, 64))]);
        ManagedProjection? Read(string name) => ManagedProjections.Project(types, composedView, types.Fields(views).First(f => f.Path[0].Field.Name == name), f => f);
        check.True(Read("f4")?.Value is ConstantValue { Bits: 7 } && Read("f9")?.Value is ConstantValue { Bits: 0 } && Read("f1") is null && Read("f3") is null,
            "写了一种看法之后，与它重叠的字段不是零，不能由写入推出");

        var unavailable = Structure("UnboundLayout", 169, 8, false);
        unavailable.Definition.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        check.True(oracle.Aggregate(values.Syms.Const(0, 64), unavailable) is null,
            "没有布局的结构体不能因字段枚举为空而组成默认值");
        var empty = Structure("EmptyValue", 170, 1, false);
        check.True(oracle.Aggregate(values.Syms.Undef(8), empty) is { Fields.Count: 0 },
            "已知布局的空结构体不观察填充位");
    }

    private static void ConstructorStoreOrder(Assertions check, ManagedTypes types)
    {
        var parent = Type("BaseStorage", 70);
        parent.BaseType = types.Object;
        var parentRef = new DefinitionRef(parent, []);
        var child = Type("ChildStorage", 71);
        child.BaseType = parentRef;
        var childRef = new DefinitionRef(child, []);
        FieldDef Field(TypeDef owner, int index, int offset) => new() { Index = index, Owner = owner, Name = $"f{index}",
            Type = types.Int32, Offset = offset, Attributes = FieldAttributes.Public };
        var first = Field(parent, 70, 16);
        var second = Field(parent, 71, 20);
        var own = Field(child, 72, 24);
        parent.Fields = [first, second];
        child.Fields = [own];
        var baseCtor = new MethodRef(Method(parent, ".ctor", 70), [], []);
        parent.Methods = [baseCtor.Method];
        var childCtor = new MethodRef(Method(child, ".ctor", 71), [], []);
        child.Methods = [childCtor.Method];
        var objectCtor = new MethodRef(types.Object.Definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0), [], []);
        ManagedCall Initialize(TypeRef owner) => new(0, new(objectCtor, new ArgumentValue(-1, owner, 64), [], false), null);
        ManagedStore Store(TypeRef owner, FieldDef field, int value) => new((ulong)field.Index,
            new FieldValue(new ArgumentValue(-1, owner, 64), new(field, field.Owner == parent ? parentRef : childRef), types.Int32, 32),
            new ConstantValue((ulong)value, types.Int32, 32));
        var template = new ManagedBody(baseCtor, [new(0, [Initialize(parentRef), Store(parentRef, first, 1), Store(parentRef, second, 2), new ManagedReturn(100, null)])]);
        MethodRecoveryResult? Summary(MethodRef method) => method == baseCtor ? new(baseCtor, 0, template, []) : null;
        ManagedBody Recover(bool interveningRead, bool prelude = false)
        {
            var middle = Store(childRef, own, 3);
            if (interveningRead) middle = middle with { Value = new FieldValue(new ArgumentValue(-1, childRef, 64), new(second, parentRef), types.Int32, 32) };
            var body = new ManagedBody(childCtor, [new(0, prelude
                ? [middle, Store(childRef, first, 1), Store(childRef, second, 2), Initialize(childRef), new ManagedReturn(100, null)]
                : [Initialize(childRef), Store(childRef, first, 1), middle, Store(childRef, second, 2), new ManagedReturn(100, null)])]);
            return new InlineProof(types, childCtor, Summary, new(types, childCtor, Summary))
                .Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0).Body;
        }
        bool CallsBase(ManagedBody body) => body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Inlined && c.Invocation.Method == baseCtor);
        check.True(CallsBase(Recover(false)), "独立本类写入可移到完整基类构造之后");
        check.True(!CallsBase(Recover(true)), "依赖字段读取的写入不得重排越过基类赋值");
        template = new(baseCtor, [new(0, [Store(parentRef, first, 1), Store(parentRef, second, 2), Initialize(parentRef), new ManagedReturn(100, null)])]);
        check.True(CallsBase(Recover(false, true)), "基类初始化在父类调用之前时，本类写入留在完整模板之前");
    }

    private static void ConstructorPreludeStores(Assertions check, ManagedTypes types)
    {
        var owner = Type("InitializedStorage", 881);
        owner.BaseType = types.Object;
        var type = new DefinitionRef(owner, []);
        var field = new FieldDef { Index = 881, Owner = owner, Name = "value", Type = types.Int32, Offset = 16, Attributes = FieldAttributes.Public };
        var second = new FieldDef { Index = 882, Owner = owner, Name = "second", Type = types.Int32, Offset = 20, Attributes = FieldAttributes.Public };
        owner.Fields = [field, second];
        var constructor = new MethodRef(Method(owner, ".ctor", 881), [], []);
        owner.Methods = [constructor.Method];
        var parent = new MethodRef(types.Object.Definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0), [], []);
        ManagedStore Store(ManagedValue receiver, ulong value) => new(4, new FieldValue(receiver, new(field, type), types.Int32, 32), new ConstantValue(value, types.Int32, 32));
        ManagedStore Other(ManagedValue receiver) => new(5, new FieldValue(receiver, new(second, type), types.Int32, 32), new ConstantValue(9, types.Int32, 32));
        ManagedCall Initialize(ManagedValue receiver) => new(8, new(parent, receiver, [], false), null);
        var self = new ArgumentValue(-1, type, 64);
        var template = new ManagedBody(constructor, [new(0, [Store(self, 7), Other(self), Initialize(self), new ManagedReturn(12, null)])]);
        MethodRecoveryResult? Summary(MethodRef method) => method == constructor ? new(method, 0, template, []) : null;
        var caller = new MethodRef(Method(Type("InitializedConsumer", 882), "Create", 882), [], []);
        caller.Method.ReturnType = type;
        var local = new LocalValue(new(Storage.Temp(881), 1), type, 64);
        foreach (var correct in new[] { true, false })
        {
            var body = new ManagedBody(caller, [new(0, [Other(local), Store(local, correct ? 7UL : 8UL), Initialize(local), new ManagedReturn(12, local)])]);
            var recovered = new InlineProof(types, caller, Summary, new(types, caller, Summary)).Run(Declared(body),
                new Dictionary<Variable, PendingConstruction> { [local.Variable] = new(8, type, parent) }, 0);
            check.Equal(correct, recovered.Holes.Count == 0 && recovered.Body.Blocks.SelectMany(b => b.Statements)
                .OfType<ManagedAssignment>().Any(a => a.Value is NewObjectValue { Transparent: true }), "基类调用前的字段初始化须与构造模板一致");
            if (!correct) check.True(recovered.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedReturn>()
                .Single().Value is HoleValue, "构造证明失败时接收者保留缺口");
        }
    }

    private static void ConstructorContracts(Assertions check, ManagedTypes types)
    {
        var owner = Type("ConstructorContracts", 180);
        owner.BaseType = types.Object;
        var ownerType = new DefinitionRef(owner, []);
        var ctor = new MethodRef(Method(owner, ".ctor", 180), [], []);
        ctor.Method.Parameters = [new("value", types.Int32, 0, null, false)];
        owner.Methods = [ctor.Method];
        var field = new FieldDef { Index = 180, Owner = owner, Name = "value", Type = types.Int32,
            Offset = 16, Attributes = FieldAttributes.Public };
        owner.Fields = [field];
        var self = new ArgumentValue(-1, ownerType, 64);
        var baseCtor = MethodRef.Open(types.Object.Definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0));
        var initialize = new ManagedCall(4, new(baseCtor, self, [], false), null);
        var ret = new ManagedReturn(8, null);
        ManagedBody Body(ManagedValue value) => new(ctor, [new(0, [
            new ManagedStore(0, new FieldValue(self, new(field, ownerType), types.Int32, 32), value), initialize, ret])]);
        EmissionProblem? Cil(ManagedBody body) => new BodyValidation(types, EmissionPolicy.Recovered, body.Method).Check(body, true);
        var parameter = Body(new ArgumentValue(0, types.Int32, 32));
        check.True(Cil(parameter) is null, "初始化前写本类字段可以依赖参数，CIL 检查不施加字段初始化器限制");
        check.True(SourceSuitability.Check([parameter]).GetValueOrDefault(parameter)?.Kind == EmissionProblemKind.SourceForm,
            "依赖参数的前导写入单独报告为源码形式限制");
        var constant = Body(new ConstantValue(1, types.Int32, 32));
        check.True(Cil(constant) is null && SourceSuitability.Check([constant]).Count == 0,
            "普通字段初始化器同时通过两层检查");
        var uninitialized = new ManagedBody(ctor, [new(0, [ret])]);
        check.True(Cil(uninitialized)?.Kind == EmissionProblemKind.Constructor
            && SourceSuitability.Check([uninitialized])[uninitialized].Kind == EmissionProblemKind.Constructor,
            "分离源码限制不允许未初始化 this 的返回");
        var twice = new ManagedBody(ctor, [new(0, [initialize, initialize, ret])]);
        check.True(Cil(twice)?.Kind == EmissionProblemKind.Constructor, "重复初始化仍是 CIL 写出问题");
        var read = Body(new FieldValue(self, new(field, ownerType), types.Int32, 32));
        check.True(Cil(read)?.Kind == EmissionProblemKind.Constructor, "初始化前读取 this 仍被拒绝");
        var other = new MethodRef(Method(owner, ".ctor", 181), [], []);
        owner.Methods = [ctor.Method, other.Method];
        var different = Body(new ConstantValue(2, types.Int32, 32)) with { Method = other };
        check.True(Cil(constant) is null && Cil(different) is null, "不同构造体的前导写入不影响各自的 CIL 合法性");
        check.True(SourceSuitability.Check([constant, different]).Count == 2, "跨构造函数的字段初始化器一致性属于源码检查");
    }

    private static void Effects(Assertions check, ManagedTypes types)
    {
        check.True(!EffectSummary.Unknown.CanDiscard && EffectSummary.Unknown.InvalidatesMemory,
            "未知效果同时阻止删除并使内存快照失效");
        check.True(EffectSummary.Access(MemoryKind.Local).CanDiscard && !EffectSummary.Access(MemoryKind.Local).CanDuplicate,
            "无异常读取可以丢弃，但不能跨写入重复求值");
        check.True(!RuntimeOps.Of(OpKind.MemoryBarrier)!.Behavior.CanDiscard
            && RuntimeOps.Of(OpKind.MemoryBarrier)!.Behavior.InvalidatesMemory, "内存屏障独立记录顺序效果");
        check.True(RuntimeOps.Of(OpKind.RunClassConstructor)!.Behavior.InvalidatesMemory
            && !RuntimeOps.Of(OpKind.NewObject)!.Behavior.CanDiscard, "初始化与分配不能当作纯操作");
        var zero = new ConstantValue(0, types.Int32, 32);
        var div = new BinaryValue(BinOp.SDiv, zero, zero, types.Int32, 32);
        check.True(ManagedEffects.Value(div).MayThrow, "整数除法的异常参与效果合并");
        var owner = Type("EffectStorage", 190);
        var ownerType = new DefinitionRef(owner, []);
        var field = new FieldDef { Index = 190, Owner = owner, Name = "child", Type = ownerType, Offset = 16, Attributes = FieldAttributes.Public };
        var read = new FieldValue(new ArgumentValue(0, ownerType, 64), new(field, ownerType), ownerType, 64);
        check.True(ManagedEffects.Value(read).Exceptions == ExceptionEffect.NullReference,
            "托管字段读取与机器位置共用判空异常分类");
        var address = new AddressValue(read with { Receiver = read });
        check.True((ManagedEffects.Value(address).Kinds & EffectKind.Read) != 0,
            "取址只免去目标读取，不能去掉接收者求值中的读取");
        check.True(MemoryFootprint.MayAlias(null, MemoryFootprint.Of(read)), "未知位置不能证明不别名");
        check.True(MemoryFootprint.MayAlias(MemoryFootprint.Of(read), MemoryFootprint.Of(read)), "同一字段位置可能别名");
        var staticField = new StaticFieldValue(new(field, ownerType), ownerType, 64);
        check.True(!ManagedEffects.Value(staticField).CanDiscard && ManagedEffects.Value(staticField).InvalidatesMemory,
            "静态读取的类初始化不能在内联证明中丢弃");
    }

    /// <summary>
    /// 引用共享的代码里 default(T) 是空指针，与类型测试失败的结果同为 0；写出的定义同样由值类型的实例执行，空值在 T 的位置上取 default(T)，不能拆箱。
    /// </summary>
    private static void TypeTestResults(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var abi = new ManagedAbi(facts.Layouts, facts.RuntimeLayout);
        var shapes = new CallShapes(facts, abi, (_, _) => false);
        ManagedValue? Returned(string form, bool constrained = false)
        {
            var owner = Type("TypeTestResults", 830);
            var definition = Method(owner, "Get", 830, MethodAttributes.Public | MethodAttributes.Static);
            var declared = new GenericParameterDef { Name = "T", Position = 0, Attributes = constrained ? GenericParameterAttributes.ReferenceTypeConstraint : 0 };
            var parameter = new GenericParameterRef("T", true, 0) { Parameter = declared, Binding = new(NativeBindingKind.Reference) };
            definition.GenericParameters = [declared];
            definition.Parameters = [new("source", types.Object, 0, null, false)];
            definition.ReturnType = new GenericParameterRef("T", true, 0) { Parameter = declared };
            var method = new MethodRef(definition, [], [parameter]);
            var (cast, zero, merged) = (new Variable(Storage.Gpr(2), 1), new Variable(Storage.Gpr(2), 2), new Variable(Storage.Gpr(2), 3));
            var test = new Call(0, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.IsInst, parameter), Arguments = [new Use(new Variable(abi.Convention.IntegerArguments[0], 0), 64)], Results = [Storage.Gpr(2)], Defines = [cast],
            };
            Return Give(ulong at, Expr value) => new(at) { Pieces = [new(0, value)] };
            var isNull = new Compare(Cond.Eq, new Use(cast, 64), Expr.C(0, 64));
            Block[] blocks;
            if (form == "空则抛出")
                blocks = [new(0) { Statements = [test, new Call(2, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.ThrowIf, "System.InvalidCastException"), Arguments = [isNull] }, Give(4, new Use(cast, 64))] }];
            else if (form == "直接返回") blocks = [new(0) { Statements = [test, Give(4, new Use(cast, 64))] }];
            else if (form == "选择") blocks = [new(0) { Statements = [test, Give(4, new Select(new Compare(Cond.Ult, new Use(new Variable(abi.Convention.IntegerArguments[0], 0), 64), Expr.C(64, 64)), Expr.C(0, 64), new Use(cast, 64), 64))] }];
            else
            {
                var entry = new Block(0) { Statements = [test, new Branch(0, isNull, 8, 4)] };
                var matched = new Block(4) { Statements = [form == "已判非空" ? Give(4, new Use(cast, 64)) : new Jump(4, 12)] };
                var missed = new Block(8) { Statements = [new Define(8, zero, Expr.C(0, 64)), form == "已判非空" ? Give(8, new Use(zero, 64)) : new Jump(8, 12)] };
                MachineFunction.AddEdge(entry, missed); MachineFunction.AddEdge(entry, matched);
                blocks = [entry, matched, missed];
                if (form == "合流")
                {
                    var end = new Block(12) { Statements = [new Phi(12, merged, [cast, zero]), Give(16, new Use(merged, 64))] };
                    MachineFunction.AddEdge(matched, end); MachineFunction.AddEdge(missed, end);
                    blocks = [.. blocks, end];
                }
            }
            var function = new MachineFunction { Entry = 0, Range = new(0, 20, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            var signature = abi.Machine(method, out _)!;
            var environment = new MethodEnvironment(method, signature, shapes);
            var values = ValueModel.Build(function, environment);
            var oracle = new TypeOracle(types, facts, method, environment.Shape, values);
            var analysis = new MethodAnalysis(method, 0, signature, function, new(), new([]), values) { Environment = environment };
            var evidence = new InlineEvidence(types, method, _ => null);
            var lowered = Cpp2CS.Recovery.Lowering.BodyBuilder.Build(analysis, oracle, new TypeUseAnalysis(analysis, oracle).Run(), evidence, new InlineProof(types, method, _ => null, evidence));
            return lowered.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedReturn>().FirstOrDefault(r => r.Address != 8)?.Value;
        }
        bool Defaulted(ManagedValue? value) => value is ChoiceValue { Condition: ComparisonValue { Condition: Cond.Ne, Right: ConstantValue { Bits: 0 } } condition, True: UnboxValue unboxed, False: ComposedValue { Leaves.Count: 0 } }
            && condition.Left.Type.Equals(types.Object) && condition.Left == unboxed.Operand;
        check.True(Defaulted(Returned("直接返回")) && Defaulted(Returned("合流")), "类型测试的结果、它与空值的合流用作 T：为空时取 default(T)");
        check.True(Returned("选择") is ChoiceValue { Type: GenericParameterRef, True: ConstantValue { Bits: 0, Type: GenericParameterRef }, False: ChoiceValue { Type: GenericParameterRef } }, "条件选择的各路分别转成 T");
        check.True(Returned("已判非空") is UnboxValue { Operand: LocalValue }, "支配这里的分支已判过非空：直接拆箱");
        check.True(Returned("空则抛出") is UnboxValue { Operand: LocalValue }, "之前的检查为空时已抛出：直接拆箱");
        check.True(Returned("直接返回", constrained: true) is LocalValue, "反例：约束为引用类型的 T 没有值类型的实例，结果原样使用");
    }

    private static void TypeUses(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var abi = new ManagedAbi(facts.Layouts, facts.RuntimeLayout);
        var shapes = new CallShapes(facts, abi, (_, _) => false);
        (TypeUsePlan Plan, TypeOracle Oracle, ValueModel Values) Analyze(MethodRef method, MachineFunction function)
        {
            var signature = abi.Machine(method, out _)!;
            var environment = new MethodEnvironment(method, signature, shapes);
            var values = ValueModel.Build(function, environment);
            var oracle = new TypeOracle(types, facts, method, environment.Shape, values);
            var analysis = new MethodAnalysis(method, 0, signature, function, new(), new([]), values) { Environment = environment };
            return (new TypeUseAnalysis(analysis, oracle).Run(), oracle, values);
        }
        var method = MethodRef.Open(Method(Type("TypeUseConsumer", 200), "Choose", 200, MethodAttributes.Public | MethodAttributes.Static));
        method.Method.ReturnType = types.Double;
        var left = new Variable(Storage.Gpr(2), 1);
        var right = new Variable(Storage.Gpr(2), 2);
        var joined = new Variable(Storage.Gpr(2), 3);
        var entry = new Block(0) { Statements = [new Branch(0, Expr.C(1, 1), 4, 8)] };
        var a = new Block(4) { Statements = [new Define(4, left, Expr.C(0x3ff0000000000000, 64)), new Jump(4, 12)] };
        var b = new Block(8) { Statements = [new Define(8, right, Expr.C(0x4000000000000000, 64)), new Jump(8, 12)] };
        var end = new Block(12) { Statements = [new Phi(12, joined, [left, right]), new Return(16) { Pieces = [new(0, new Use(joined, 64))] }] };
        MachineFunction.AddEdge(entry, a); MachineFunction.AddEdge(entry, b);
        MachineFunction.AddEdge(a, end); MachineFunction.AddEdge(b, end);
        var function = new MachineFunction { Entry = 0, Range = new(0, 20, CodeRegion.Managed, default), Blocks = [entry, a, b, end] };
        var before = function.Blocks.SelectMany(block => block.Statements).ToArray();
        var result = Analyze(method, function);
        check.Equal(TypeSolveState.Stable, result.Plan.State, "类型用途分析独立收敛");
        check.Equal(types.Double, result.Oracle.TypeOf(result.Values.Of(joined)), "返回签名将无自然类型的常量合流约束为 double");
        check.True(before.SequenceEqual(function.Blocks.SelectMany(block => block.Statements)), "约束收集不改写机器图");

        method.Method.ReturnType = types.Int32;
        method.Method.Parameters = [new("source", new ByRefRef(types.Int32), 0, null, false)];
        var loaded = new Variable(Storage.Gpr(2), 1);
        var read = new Define(0, loaded, new Load(new Use(new Variable(Storage.Gpr(0), 0), 64), 32));
        var unused = new Define(4, new Variable(Storage.Gpr(3), 1), new Load(Expr.C(64, 64), 32));
        var block = new Block(0) { Statements = [read, unused, new Return(8) { Pieces = [new(0, new Use(loaded, 32))] }] };
        var reads = Analyze(method, new() { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] });
        check.True(reads.Plan.Materialized.Count == 1 && ReferenceEquals(reads.Plan.Materialized.Single().Site, read),
            "读取落点来自实际值用途，不收集未使用读取");
        var op = new OpSym(new Operator(OperatorKind.Binary, (byte)BinOp.Shl), [reads.Values.Syms.Arg(0, 64), reads.Values.Syms.Const(1, 32)], 64);
        check.Equal(types.Int32, reads.Oracle.OperationTypes(op, types.Int64).Inputs[1], "移位量与结果类型分别约束");
        var arrayCall = new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NewArray, new ArrayRef(types.Int32, 1)) };
        var inputs = RuntimeOps.Of(OpKind.NewArray)!.Inputs!(arrayCall, [reads.Values.Syms.Const(0, 64), reads.Values.Syms.Const(3, 32)], reads.Oracle);
        check.True(inputs.Count == 1 && inputs[0].Type == types.Int32, "运行时用途描述排除类元数据并约束数组长度");
        var test = arrayCall with { Op = new(OpKind.IsInst, types.Object) };
        check.True(RuntimeOps.Of(OpKind.IsInst)!.Inputs!(test, [reads.Values.Syms.Arg(0, 64)], reads.Oracle).Count == 1,
            "类型实体已在操作数中时，isinst 的单个值实参仍有类型用途");
    }

    private sealed class EmptyEnvironment : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => null;
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    private static void ReturnedTemplates(Assertions check, ManagedTypes types)
    {
        var owner = Type("PairStorage", 40);
        var ownerRef = new DefinitionRef(owner, []);
        FieldDef Field(string name, int index) => new() { Index = index, Owner = owner, Name = name,
            Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 16 + (index - 40) * 4 };
        var first = Field("first", 40);
        var second = Field("second", 41);
        var other = Field("other", 42);
        owner.Fields = [first, second, other];
        var definition = Method(owner, "Sum", 40);
        definition.ReturnType = types.Int32;
        owner.Methods = [definition];
        var method = new MethodRef(definition, [], []);
        var self = new ArgumentValue(-1, ownerRef, 64);
        FieldValue Read(ManagedValue receiver, FieldDef field) => new(receiver, new FieldRef(field, ownerRef), types.Int32, 32);
        var template = new ManagedBody(method, [new(0, [new ManagedReturn(0,
            new BinaryValue(BinOp.Add, Read(self, first), Read(self, second), types.Int32, 32))])]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested == method ? new(method, 0, template, []) : null;
        var callerDefinition = Method(Type("PairConsumer", 41), "Run", 41);
        callerDefinition.ReturnType = types.Int32;
        var caller = new MethodRef(callerDefinition, [], []);
        var receiver = new ArgumentValue(0, ownerRef, 64);
        var a = new LocalValue(new Variable(Storage.Temp(40), 1), types.Int32, 32);
        var b = new LocalValue(new Variable(Storage.Temp(41), 1), types.Int32, 32);
        var unused = new LocalValue(new Variable(Storage.Temp(42), 1), types.Int32, 32);
        TemplateResult Run(bool unrelated)
        {
            var statements = new List<ManagedStatement> { new ManagedAssignment(0, a, Read(receiver, first) with { Pending = new(0, "待证字段", false) }) };
            if (unrelated) statements.Add(new ManagedAssignment(2, unused, Read(new ArgumentValue(1, ownerRef, 64), other)));
            statements.Add(new ManagedAssignment(4, b, Read(receiver, second) with { Pending = new(4, "待证字段", false) }));
            statements.Add(new ManagedReturn(8, new BinaryValue(BinOp.Add, a, b, types.Int32, 32)));
            var fields = new InlineEvidence(types, caller, Summary);
            return new InlineProof(types, caller, Summary, fields).Run(Declared(new(caller, [new(0, statements)])), new Dictionary<Variable, PendingConstruction>(), 0);
        }
        var recovered = Run(false);
        check.True(recovered.Holes.Count == 0 && recovered.Body.Blocks.SelectMany(b => b.Statements)
            .OfType<ManagedCall>().Any(c => c.Inlined && c.Invocation.Method == method), "分段读取的返回表达式可证明为完整取值调用");
        var interleaved = Run(true);
        check.True(interleaved.Body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk)
            .OfType<FieldValue>().Count(f => f.Field.Field == other) == 1, "无关对象上的读取必须保留，即使后续区域可以独立证明");
    }

    /// <summary>
    /// SP 由帧地址减变量得到，算不出固定位置：不知道帧上哪些写入是给被调方的实参。被调方从栈上取实参、取 MethodInfo，或者签名未知时，
    /// 写入都要留着，之后的读取也不换成写入的值；取不到的实参和认不出的调用留洞。只用寄存器的被调方不受影响。
    /// </summary>
    private static void UnusedCallStacks(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var lifter = new Cpp2CS.Machine.Lifting.FunctionLifter(facts);
        var abi = new ManagedAbi(facts.Layouts, facts.RuntimeLayout);
        var shapes = new CallShapes(facts, abi, (_, _) => false);
        var registers = abi.Convention.IntegerArguments;
        var owner = Type("CallStacks", 880);
        foreach (var (variant, count) in new[] { ("registers", 1), ("stack-argument", registers.Length + 1), ("stack-methodinfo", registers.Length), ("unknown", 0) })
        {
            var callee = Method(owner, "Take", 881, MethodAttributes.Public | MethodAttributes.Static);
            callee.Parameters = [.. Enumerable.Range(0, count).Select(i => new ParameterDef($"p{i}", types.Int64, 0, null, false))];
            callee.ReturnType = new PrimitiveRef("void");
            var caller = Method(owner, "Caller", 882, MethodAttributes.Public | MethodAttributes.Static);
            caller.Parameters = [new("size", types.Int64, 0, null, false)];
            caller.ReturnType = types.Int64;
            var method = new MethodRef(caller, [], []);
            // SP 是 frame 减变量；above 在它的基址以上，减得不多时同样落在传出实参区里。
            var (frame, above) = (new FrameAddress(-16), new FrameAddress(-8));
            var (dynamicSp, kept, keptAbove) = (new Variable(Storage.Temp(880), 1), new Variable(Storage.Temp(881), 1), new Variable(Storage.Temp(882), 1));
            var entry = new Use(new Variable(registers[0], 0), 64);
            // 减去的是一段内存的大小，不会是负数。
            var size = new Cpp2CS.Ir.Convert(ConvKind.ZeroExtend, new Use(entry.Variable, 32), 64);
            var used = registers.Take(count).ToArray();
            var call = new Call(8, CallKind.Direct, Expr.C(1, 64))
            {
                StackPointer = new Use(dynamicSp, 64), Resolved = variant == "unknown" ? null : new(callee, [], []),
                Sources = used, Arguments = [.. used.Select(_ => Expr.C(7, 64))],
            };
            var function = new MachineFunction { Entry = 0, Range = new(0, 20, CodeRegion.Managed, default), Blocks = [new(0)
                { Statements = [new Define(0, dynamicSp, new Binary(BinOp.Sub, frame, size, 64)), new Store(4, frame, entry), new Store(5, above, entry), call,
                    new Define(12, kept, new Load(frame, 64)), new Define(13, keptAbove, new Load(above, 64)),
                    new Return(16) { Pieces = [new(0, new Binary(BinOp.Add, new Use(kept, 64), new Use(keptAbove, 64), 64))] }] }] };
            function.Renumber();
            var signature = abi.Machine(method, out _)!;
            var environment = new MethodEnvironment(method, signature, shapes);
            var result = Cpp2CS.Recovery.Memory.MemoryPromotion.Run(function, signature, environment.Shape, abi, lifter.Calls, lifter.Machine.Convention.StackPointer);
            var after = function.EntryBlock.Statements.OfType<Call>().Single();
            check.True(result.TryGet(out var layout, out _), $"内存提升成功 {variant}");
            foreach (var (place, target, where) in new[] { (frame, kept, "基址上"), (above, keptAbove, "基址以上") })
            {
                var stored = function.EntryBlock.Statements.OfType<Store>().Any(s => s.Target == place);
                var read = function.EntryBlock.Statements.OfType<Define>().Any(d => d.Target == target && d.Value is Load);
                // 列出的栈上输入各占 8 字节：九个实参时第九个在 SP，MethodInfo 在它上面；签名未知时，从 SP 往上有多长不知道。
                var reached = variant switch { "registers" => false, "stack-methodinfo" => place == frame, _ => true };
                // 够不着时，写入可以已经转发给读取并删去，那里就不再有单元。
                check.True(layout!.Find(LocalSpace.Frame, place.Offset, 8) is { Promoted: false } == reached && stored == reached && read == reached,
                    $"被调方可能从栈上取走的写入留着，之后的读取不换成写入的值 {variant} {where}");
            }
            // 签名已知时栈上的输入列成操作数，SP 不再留在调用上；签名未知时 SP 留着。
            check.True((after.StackPointer is not null) == (variant == "unknown")
                && after.Arguments.Skip(used.Length).All(a => a is Load { Address: not FrameAddress }) && after.Arguments.Length - used.Length == variant switch { "stack-argument" => 2, "stack-methodinfo" => 1, _ => 0 },
                $"签名列出的栈上输入都是操作数，位置不定时按不定的地址读取 {variant}");
            environment.Layout = layout!;
            var values = ValueModel.Build(function, environment);
            var oracle = new TypeOracle(types, facts, method, environment.Shape, values, layout);
            var analysis = new MethodAnalysis(method, 0, signature, function, new(), layout!, values) { Environment = environment };
            var evidence = new InlineEvidence(types, method, _ => null);
            var lowered = Cpp2CS.Recovery.Lowering.BodyBuilder.Build(analysis, oracle, new TypeUseAnalysis(analysis, oracle).Run(), evidence, new InlineProof(types, method, _ => null, evidence));
            var statements = lowered.Body!.Blocks.SelectMany(b => b.Statements).ToArray();
            var invocation = statements.OfType<ManagedCall>().SingleOrDefault()?.Invocation;
            check.True(variant switch
            {
                "registers" => lowered.Holes.Count == 0 && ManagedValues.Walk(statements.OfType<ManagedReturn>().Single().Value!).OfType<ArgumentValue>().Any(),
                "stack-argument" => invocation!.Arguments[^1] is HoleValue && lowered.Holes.Any(h => h.Address == call.Address),
                "unknown" => invocation is null && lowered.Holes.Any(h => h.Address == call.Address),
                // 不是泛型的方法不靠 MethodInfo 指名，调用照常写出；不定的只是那次写入有没有被取走。
                _ => invocation!.Arguments.All(a => a is ConstantValue) && lowered.Holes.All(h => h.Address != call.Address),
            } && (variant == "registers" || lowered.Holes.Any(h => h.Address == 4) && lowered.Holes.Any(h => h.Address == 12))
                && (variant is not ("unknown" or "stack-argument") || lowered.Holes.Any(h => h.Address == 5) && lowered.Holes.Any(h => h.Address == 13)), $"取不到的实参、认不出的调用、不定的写入和读取都留洞 {variant}");
        }
    }

    /// <summary>调用经 ref 改写单元时抛出，处理块读到被调方留下的内容：这样的单元不提升。</summary>
    private static void ThrowObservedCells(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var lifter = new Cpp2CS.Machine.Lifting.FunctionLifter(facts);
        var slot = new FrameAddress(-16);
        var high = new FrameAddress(-12);
        Stmt ReadSlot() => new Return(56) { Pieces = [new(0, new Load(slot, 64))] };
        foreach (var (name, transfer, handler, promoted) in new (string, Transfer, Stmt[], bool)[]
        {
            ("处理块读取 ref 写入的单元", Transfer.Reference, [ReadSlot()], false),
            ("处理块不读取", Transfer.Reference, [new Return(48)], true),
            ("按副本传递时调用不改写单元", Transfer.Copy, [ReadSlot()], true),
            ("处理块先用部分写入覆盖整个单元再读取", Transfer.Reference, [new Store(48, slot, Expr.C(1, 32)), new Store(52, high, Expr.C(2, 32)), ReadSlot()], true),
            ("处理块的部分写入留下调用写入的字节", Transfer.Reference, [new Store(48, slot, Expr.C(1, 32)), ReadSlot()], false),
        })
        {
            var access = transfer == Transfer.Reference ? MemoryAccess.ReadWrite : MemoryAccess.Read;
            var callee = new MachineSignature([new MachineValue(0, new ByRefRef(types.Int64), transfer, [new(Storage.Gpr(0), 64, 0)], 8, access)], null, null, 0);
            // 两个调用共用落地块：只有一个前驱的落地块没有 φ，读到的就是调用写出的版本。
            Call Invoke(ulong address) => new(address, CallKind.Direct, Expr.C(1, 64)) { Arguments = [slot], Sources = [Storage.Gpr(0)] };
            var entry = new Block(0) { End = 12 };
            var second = new Block(16) { End = 24 };
            var next = new Block(32) { End = 36 };
            var landing = new Block(48) { End = 60, IsLandingPad = true };
            entry.Statements = [new Store(0, slot, Expr.C(0, 64)), Invoke(4), new Jump(8, second.Start)];
            second.Statements = [Invoke(16), new Jump(20, next.Start)];
            next.Statements = [new Return(32) { Pieces = [new(0, new Load(slot, 64))] }];
            landing.Statements = [.. handler];
            MachineFunction.AddEdge(entry, second);
            MachineFunction.AddEdge(second, next);
            foreach (var thrower in new[] { entry, second })
            {
                thrower.Successors.Add(landing);
                landing.Predecessors.Add(thrower);
                thrower.Handler = landing;
            }
            var function = new MachineFunction { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [entry, second, next, landing] };
            function.Renumber();
            var result = Cpp2CS.Recovery.Memory.MemoryPromotion.Run(function, new MachineSignature([], null, null, 0), c => new(c, [], callee),
                new ManagedAbi(facts.Layouts, facts.RuntimeLayout), lifter.Calls, lifter.Machine.Convention.StackPointer);
            check.True(result.TryGet(out var layout, out _) && layout.Cells.Single().Promoted == promoted, $"异常路径观察单元：{name}");
        }
    }

    /// <summary>可寻址单元的类型：RGCTX 项的类型参数带上当前入口的见证；收集证据期间经单元得到的类型不留用。</summary>
    private static void AddressableCellTypes(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var abi = new ManagedAbi(facts.Layouts, facts.RuntimeLayout);
        var shapes = new CallShapes(facts, abi, (_, _) => false);
        var owner = Type("CellTypes", 830);
        (TypeOracle Oracle, ValueModel Values) Analyze(Cell cell, MethodRef method, params Stmt[] statements) => Among([cell], method, statements);
        (TypeOracle Oracle, ValueModel Values) Among(Cell[] cells, MethodRef method, params Stmt[] statements)
        {
            var function = new MachineFunction { Entry = 0, Range = new(0, 32, CodeRegion.Managed, default),
                Blocks = [new Block(0) { End = 32, Statements = [.. statements, new Return(28)] }] };
            function.Renumber();
            GenericContext.Instantiate(function, method);
            var environment = new MethodEnvironment(method, abi.Machine(method, out _)!, shapes);
            var values = ValueModel.Build(function, environment);
            return (new(types, facts, method, environment.Shape, values, new(cells)), values);
        }

        // 方法自身的 RGCTX 项写的是元数据里的 T；当前入口把它绑定为引用。
        var parameter = new GenericParameterRef("T", true, 0);
        var fill = Method(owner, "Fill", 830, MethodAttributes.Public | MethodAttributes.Static);
        fill.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var get = Method(owner, "Get", 831, MethodAttributes.Public | MethodAttributes.Static);
        get.GenericParameters = fill.GenericParameters;
        get.Parameters = [new("value", new ByRefRef(parameter), 0, null, false)];
        var current = new MethodRef(fill, [], [parameter with { Binding = new(NativeBindingKind.Reference, types.Object, 1) }]);
        var narrow = new Cell(0, LocalSpace.Frame, -8, 8, "异常路径观察 ref 调用写入的内容");
        var (typed, _) = Analyze(narrow, current, new Call(4, CallKind.Direct, Expr.C(1, 64))
        {
            Resolved = new MethodRef(get, [], [parameter]),
            Arguments = [new FrameAddress(-8), new Symbol(SymbolKind.Method, new MethodRef(get, [], [parameter]))],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        });
        check.True(typed.CellType(narrow) is GenericParameterRef { SharedReference: true } && typed.Locate(new LocalSym(LocalSpace.Frame, -8), 64) is { Kind: LocationKind.Local },
            "RGCTX 项的类型参数代入当前入口后，单元可以按引用定位");

        // 当前实例的实参里还有外层的 T（内联证明的模板）：T 换成 T[] 只能一次，再代入就成了 T[][]。
        var nested = new ArrayRef(parameter, 1);
        var named = new Call(4, CallKind.Direct, Expr.C(1, 64))
        {
            Resolved = new MethodRef(get, [], [parameter]),
            Arguments = [new FrameAddress(-8), new Symbol(SymbolKind.Method, new MethodRef(get, [], [parameter]))],
            Sources = [Storage.Gpr(0), Storage.Gpr(1)],
        };
        var (once, onceValues) = Analyze(narrow, new MethodRef(fill, [], [nested]), named);
        check.True(onceValues.Function.Blocks[0].Statements.OfType<Call>().Single() is var bound && once.Callee(bound) is { MethodArguments: [var argument] } && argument.Equals(nested),
            "泛型实参里带类型参数时只代入一次");

        // 证据来自 ref this；另一调用的接收者读自单元，它的类型在证据收集之后才可知。
        var holder = new TypeDef { Index = 832, Name = "Holder", Namespace = "Tests", Assembly = "Tests.dll", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout, IsValueType = true, IsEnum = false, Size = 16 };
        holder.Fields =
        [
            new FieldDef { Index = 832, Owner = holder, Name = "item", Type = types.String, Offset = 0, Attributes = FieldAttributes.Public },
            new FieldDef { Index = 833, Owner = holder, Name = "count", Type = types.Int64, Offset = 8, Attributes = FieldAttributes.Public },
        ];
        var wide = new Cell(0, LocalSpace.Frame, -16, 16, "异常路径观察 ref 调用写入的内容");
        var slot = new FrameAddress(-16);
        var read = new Variable(Storage.Gpr(2), 1);
        var (viaCell, values) = Analyze(wide, new MethodRef(Method(owner, "Run", 834, MethodAttributes.Public | MethodAttributes.Static), [], []),
            new Define(4, read, new Load(slot, 64)),
            new Call(8, CallKind.Direct, Expr.C(1, 64)) { Resolved = new MethodRef(Method(owner, "Use", 833), [], []), Arguments = [new Use(read, 64)], Sources = [Storage.Gpr(0)] },
            new Call(12, CallKind.Direct, Expr.C(1, 64)) { Resolved = new MethodRef(Method(holder, "Advance", 832), [], []), Arguments = [slot], Sources = [Storage.Gpr(0)] });
        check.True(viaCell.CellType(wide) == new DefinitionRef(holder, []) && viaCell.TypeOf(values.Of(read)) == types.String,
            "收集证据时经单元读取的类型不留用");

        // 单元只有前半段，类型却盖到后面：后面另有单元时，那里的写入归别的局部，不能写成一个局部。
        var head = new Cell(0, LocalSpace.Frame, -16, 8, "异常路径观察 ref 调用写入的内容");
        TypeRef? Typed(params Cell[] others) => Among([head, .. others], new MethodRef(Method(owner, "Run", 835, MethodAttributes.Public | MethodAttributes.Static), [], []),
            new Call(12, CallKind.Direct, Expr.C(1, 64)) { Resolved = new MethodRef(Method(holder, "Advance", 832), [], []), Arguments = [slot], Sources = [Storage.Gpr(0)] }).Oracle.CellType(head);
        check.True(Typed() == new DefinitionRef(holder, []) && Typed(new Cell(1, LocalSpace.Frame, 0, 8, null), new Cell(2, LocalSpace.Frame, -24, 8, null), new Cell(3, LocalSpace.Result, -8, 8, null)) is not null,
            "类型比单元大而范围内没有别的单元时照常定型");
        check.True(Typed(new Cell(1, LocalSpace.Frame, -8, 8, null)) is null && Typed(new Cell(1, LocalSpace.Frame, -4, 4, "未知调用的实参")) is null, "反例：类型的范围里还有别的单元时不定型");

        // 定不了位时，说明要指出基址、宽度和帧单元没提升的原因。
        var look = Method(owner, "Look", 836, MethodAttributes.Public | MethodAttributes.Static);
        look.Parameters = [new("items", new ArrayRef(types.Int64, 1), 0, null, false), new("at", types.Int64, 0, null, false)];
        var (vague, inputs) = Among([new Cell(0, LocalSpace.Frame, -16, 8, "地址运算"), new Cell(1, LocalSpace.Frame, -32, 8, null)],
            new MethodRef(look, [], []),
            new Define(4, read, new Load(new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(0), 0), 64), new Binary(BinOp.Mul, new Use(new Variable(Storage.Gpr(1), 0), 64), Expr.C(4, 64), 64), 64), 64)));
        var strange = ((ReadSym)SymTable.Resolve(inputs.Of(read))).Address;
        string[] reasons = [vague.Unlocated(new LocalSym(LocalSpace.Frame, -16), 64), vague.Unlocated(new LocalSym(LocalSpace.Frame, -32), 32), vague.Unlocated(new LocalSym(LocalSpace.Frame, -64), 64), vague.Unlocated(new ConstSym(0x18, 64), 32), vague.Unlocated(strange, 64)];
        check.Equal("（帧单元没有提升（地址运算），类型不明，64 位）|（帧单元已提升，这处访问没有改写，32 位）|（帧里这个范围没有登记，64 位）|（空引用加偏移，32 位）|（基址 long[]，步长 4 不是元素大小 8 的倍数，64 位）", string.Join("|", reasons), "洞的说明写出基址、宽度和帧单元没提升的原因");
    }

    private static void ConstantMemoryCopies(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var destination = new FrameAddress(-24);
        var source = new FrameAddress(-16);
        MachineFunction Expand(CallKind kind, ulong size)
        {
            var call = new Call(0, kind, Expr.C(1, 64)) { Op = new(OpKind.Import, "memmove"), Arguments = [destination, source, Expr.C(size, 64)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 4, CodeRegion.Managed, default), Blocks = [new(0) { Statements = [call] }] };
            var next = 0;
            ConstantMemoryNormalizer.Run(function, () => new Variable(Storage.Temp(next++), 1));
            return function;
        }
        var tail = Expand(CallKind.Tail, 16).EntryBlock.Statements;
        check.True(tail.LastOrDefault() is Return { Pieces: [{ Offset: 0, Value: var pointer }] } && pointer.Equals(destination),
            "定长内存尾调用展开后仍返回目标指针");
        check.True(tail.Take(2).All(s => s is Define { Value: Load }) && tail.Skip(2).Take(2).All(s => s is Store),
            "重叠复制必须先读取全部源字节再写入");
        check.True(!Expand(CallKind.Direct, 16).EntryBlock.Statements.Any(s => s is Return), "普通内存调用不能提前终结方法");
        check.True(Expand(CallKind.Tail, 4097).EntryBlock.Statements.Single() is Call, "超过展开上限的尾调用保持原形");
        var buffer = new Entry(Storage.Gpr(8));
        var indirect = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [new(0)
            { Statements = [new Store(0, buffer, Expr.C(7, 64)), new Return(4) { Pieces = [new(0, buffer)] }] }] };
        var signature = new MachineSignature([], new(MachineSignature.ReturnIndex, types.Int64, Transfer.ResultBuffer,
            [new(Storage.Gpr(8), 64, 0)], 8, MemoryAccess.Write), null, 0);
        var lifter = new Cpp2CS.Machine.Lifting.FunctionLifter(facts);
        var promoted = Cpp2CS.Recovery.Memory.MemoryPromotion.Run(indirect, signature, _ => throw new NotSupportedException(),
            new ManagedAbi(facts.Layouts, facts.RuntimeLayout), lifter.Calls, lifter.Machine.Convention.StackPointer);
        check.True(promoted.TryGet(out _, out _) && indirect.EntryBlock.Statements.LastOrDefault() is Return { Pieces: [{ Value: Const { Value: 7 } }] },
            "间接返回按签名读取结果缓冲区，不让附带的目标指针返回值使地址逃逸");
    }

    private static void ReturnedFields(Assertions check, ManagedTypes types)
    {
        var pairDefinition = new TypeDef { Index = 150, Name = "ReturnedPair", Namespace = "Tests", Assembly = "Tests.dll", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout, IsValueType = true, IsEnum = false, Size = 8 };
        pairDefinition.Fields = Enumerable.Range(0, 2).Select(i => new FieldDef { Index = 1500 + i, Owner = pairDefinition,
            Name = $"f{i}", Type = types.Int32, Offset = i * 4, Attributes = FieldAttributes.Public }).ToArray();
        var pair = new DefinitionRef(pairDefinition, []);
        var owner = Type("PairStorage", 151);
        var ownerType = new DefinitionRef(owner, []);
        var state = new FieldDef { Index = 151, Owner = owner, Name = "state", Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 16 };
        owner.Fields = [state];
        var read = Method(owner, "Read", 151);
        read.ReturnType = pair;
        owner.Methods = [read];
        var method = new MethodRef(read, [], []);
        var query = Method(Type("PairSource", 152), "Query", 152, MethodAttributes.Public | MethodAttributes.Static);
        query.ReturnType = pair;
        var consumer = Method(Type("PairConsumer", 153), "Consume", 153, MethodAttributes.Public | MethodAttributes.Static);
        consumer.Parameters = [new("pair", pair, 0, null, false)];
        var caller = new MethodRef(Method(Type("PairCaller", 154, CallerAssembly), "Run", 154), [], []);
        var returned = new LocalValue(new Variable(Storage.Temp(150), 1), pair, 64);
        var first = new LocalValue(new Variable(Storage.Temp(151), 1), types.Int32, 32);
        var second = new LocalValue(new Variable(Storage.Temp(152), 1), types.Int32, 32);
        var paths = types.Leaves(pair).Select(l => l.Path).ToArray();
        ManagedValue Field(int index) => new FieldValue(returned, paths[index][0], types.Int32, 32);
        ComposedValue Pair(ManagedValue a, ManagedValue b) => new(pair, [(paths[0], a), (paths[1], b)]);
        ManagedValue Test(ManagedValue receiver, bool pending) => new ComparisonValue(Cond.Ne,
            new FieldValue(receiver, new(state, ownerType), types.Int32, 32) { Pending = pending ? new(0, "待证字段", false) : null },
            new ConstantValue(0, types.Int32, 32), types.Boolean);
        var call = new ManagedCall(8, new(new(query, [], []), null, [], false), returned);
        var one = new ConstantValue(1, types.Int32, 32);
        var two = new ConstantValue(2, types.Int32, 32);
        var template = new ManagedBody(method,
        [
            new(0, [new ManagedBranch(0, Test(new ArgumentValue(-1, ownerType, 64), false), new(8, []), new(16, []))]),
            new(8, [call, new ManagedReturn(12, Pair(Field(0), Field(1)))]),
            new(16, [new ManagedReturn(16, Pair(one, two))]),
        ]);
        TemplateResult Run(bool consistent, bool complete, bool whole = false, bool grouped = false)
        {
            var selected = whole ? template with { Blocks = template.Blocks.Select(b => b.Address == 8
                ? b with { Statements = [call, new ManagedReturn(12, returned)] } : b).ToArray() } : template;
            MethodRecoveryResult? SelectedSummary(MethodRef requested) => requested == method ? new(method, 0, selected, []) : null;
            var body = new ManagedBody(caller,
            [
                new(0, [new ManagedBranch(0, Test(new ArgumentValue(0, ownerType, 64), true), new(8, []), new(16, []))]),
                new(8, [call, new ManagedJump(12, new(24, complete ? [new(first, Field(0)), new(second, Field(1))] : [new(first, Field(0))]))]),
                new(16, [new ManagedJump(16, new(24, complete ? [new(first, one), new(second, consistent ? two : one)] : [new(first, one)]))]),
                new(24, [new ManagedCall(24, new(new(consumer, [], []), null, [Pair(first, complete ? second : one)], false), null), new ManagedReturn(28, null)]),
            ]);
            if (grouped)
            {
                var aggregate = new LocalValue(new Variable(Storage.Temp(153), 1), pair, 64);
                body = body with { Blocks = body.Blocks.Select(b => b.Address == 8 || b.Address == 16
                    ? b with { Statements = b.Statements.Select(s => s is ManagedJump jump
                        ? jump with { Edge = jump.Edge with { Copies = [.. jump.Edge.Copies,
                            new(aggregate, b.Address == 8 ? Pair(Field(0), Field(1)) : Pair(one, consistent ? two : one))] } } : s).ToArray() }
                    : b.Address == 24 ? b with { Statements = [new ManagedCall(24, new(new(consumer, [], []), null, [aggregate], false), null), new ManagedReturn(28, null)] } : b).ToArray() };
            }
            return new InlineProof(types, caller, SelectedSummary, new InlineEvidence(types, caller, SelectedSummary)).Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0);
        }
        check.Equal(0, Run(true, true).Holes.Count, "结构体返回值由多个字段局部承接时仍可证明完整返回");
        check.True(Run(false, true).Holes.Count > 0, "一个字段在常量路径不同则拒绝结构体返回证明");
        check.Equal(0, Run(true, false).Holes.Count, "未被观察的叶子不需要承接，已承接的字段仍逐路径证明");
        check.Equal(0, Run(true, true, true).Holes.Count, "完整结构体调用结果可按出口字段逐一证明");
        check.True(Run(false, true, true).Holes.Count > 0, "完整结构体的字段证明仍须覆盖其他返回路径");
        check.Equal(0, Run(true, true, true, true).Holes.Count, "出口同时组合已证明字段时使用同一完整返回值");
        check.True(Run(false, true, true, true).Holes.Count > 0, "组合字段不掩盖不同返回路径中的值差异");
        TemplateResult Branched(bool consistent)
        {
            var selected = template with { Blocks = template.Blocks.Select(b => b.Address == 8
                ? b with { Statements = [call, new ManagedReturn(12, returned)] } : b).ToArray() };
            MethodRecoveryResult? Summary(MethodRef requested) => requested == method ? new(method, 0, selected, []) : null;
            var copies = new ManagedCopy[] { new(first, Field(0)), new(second, Field(1)) };
            var body = new ManagedBody(caller,
            [
                new(0, [new ManagedBranch(0, Test(new ArgumentValue(0, ownerType, 64), true), new(8, []), new(16, []))]),
                new(8, [call, new ManagedBranch(12, new ComparisonValue(Cond.Ne, Field(1), two, types.Boolean), new(32, copies), new(40, copies))]),
                new(16, [new ManagedJump(16, new(40, [new(first, consistent ? one : two), new(second, two)]))]),
                new(32, [new ManagedCall(32, new(new(consumer, [], []), null, [Pair(first, second)], false), null), new ManagedReturn(36, null)]),
                new(40, [new ManagedCall(40, new(new(consumer, [], []), null, [Pair(first, second)], false), null), new ManagedReturn(44, null)]),
            ]);
            return new InlineProof(types, caller, Summary, new InlineEvidence(types, caller, Summary)).Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0);
        }
        var branched = Branched(true);
        check.Equal(0, branched.Holes.Count, "结构体返回字段决定分支，其他字段仍经出口复制保留：" + string.Join("；", branched.Holes.Select(h => h.Reason)));
        check.True(Branched(false).Holes.Count > 0, "条件出口的其他字段不同则拒绝内联替换");
    }

    private static void ReturnedPredicates(Assertions check, ManagedTypes types)
    {
        var owner = Type("StatusStorage", 45);
        var ownerRef = new DefinitionRef(owner, []);
        var field = new FieldDef { Index = 45, Owner = owner, Name = "state", Type = types.Int32, Attributes = FieldAttributes.Private, Offset = 16 };
        owner.Fields = [field];
        var definition = Method(owner, "Read", 45);
        definition.ReturnType = types.Int32;
        owner.Methods = [definition];
        var method = new MethodRef(definition, [], []);
        var operation = Method(Type("StatusSource", 46), "Query", 46, MethodAttributes.Public | MethodAttributes.Static);
        operation.ReturnType = types.Int32;
        var query = new MethodRef(operation, [], []);
        var callerDefinition = Method(Type("StatusConsumer", 47, CallerAssembly), "Run", 47);
        callerDefinition.ReturnType = types.Boolean;
        var caller = new MethodRef(callerDefinition, [], []);
        var state = new LocalValue(new Variable(Storage.Temp(45), 1), types.Int32, 32);
        var returned = new LocalValue(new Variable(Storage.Temp(46), 1), types.Int32, 32);
        var result = new LocalValue(new Variable(Storage.Temp(47), 1), types.Boolean, 8);
        var zero = new ConstantValue(0, types.Int32, 32);
        var one = new ConstantValue(1, types.Int32, 32);
        FieldValue Read(ManagedValue receiver) => new(receiver, new FieldRef(field, ownerRef), types.Int32, 32);
        ManagedValue Compare(ManagedValue value) => new ComparisonValue(Cond.Ne, value, zero, types.Boolean);
        var call = new ManagedCall(8, new ManagedInvocation(query, null, [], false), returned);
        var template = new ManagedBody(method,
        [
            new(0, [new ManagedBranch(0, Compare(Read(new ArgumentValue(-1, ownerRef, 64))), new(8, []), new(16, []))]),
            new(8, [call, new ManagedReturn(12, returned)]),
            new(16, [new ManagedReturn(16, one)]),
        ]);
        MethodRecoveryResult? Summary(MethodRef requested) => requested == method ? new(method, 0, template, []) : null;
        TemplateResult Run(bool consistent, string? saved = null, bool sharedCopy = false, bool outsidePredicate = false, bool outsideCall = false)
        {
            var savedLocal = new LocalValue(new Variable(Storage.Temp(48), 1), types.Boolean, 8);
            var external = new LocalValue(new Variable(Storage.Temp(49), 1), types.Int32, 32);
            ManagedValue savedValue = Compare(new BinaryValue(BinOp.LShr, saved == "changed" ? state : external, one, types.Int32, 32));
            if (saved == "memory") savedValue = Compare(Read(new ArgumentValue(0, ownerRef, 64)));
            var entry = new List<ManagedStatement>
            {
                new ManagedAssignment(0, state, Read(new ArgumentValue(0, ownerRef, 64)) with { Pending = new(0, "待证字段", false) }),
            };
            var acrossCall = saved is "entry-same" or "entry-different" or "entry-input-changed";
            if (saved is not null && !acrossCall) entry.Add(new ManagedAssignment(2, savedLocal, savedValue));
            entry.Add(new ManagedBranch(4, Compare(state), new(8, []), new(16, [])));
            var body = new ManagedBody(caller,
            [
                new(0, entry),
                new(8, [.. acrossCall ? new ManagedStatement[] { new ManagedAssignment(8, savedLocal, savedValue) } : [],
                    call, new ManagedJump(12, new(24, [new(result, Compare(returned))]))]),
                new(16, [new ManagedJump(16, new(24, [new(result, new ConstantValue(consistent ? 1UL : 0UL, types.Boolean, 8))]))]),
                new(24, [new ManagedReturn(24, saved is null ? result : new BooleanValue(true, result, savedLocal, types.Boolean))]),
            ]);
            if (acrossCall)
                body = body with
                {
                    Blocks = [new(100, [new ManagedAssignment(100, savedLocal, saved == "entry-different" ? new ConstantValue(0, types.Boolean, 8) : savedValue),
                        call with { Address = 104, Result = saved == "entry-input-changed" ? external : returned }, new ManagedJump(108, new(0, []))]),
                        .. body.Blocks, new(32, [new ManagedReturn(32, savedLocal)])],
                    Regions = [new([0, 8, 16], 32, [32], null, ManagedRegionKind.Catch)],
                };
            if (sharedCopy)
                body = body with
                {
                    Blocks = [.. body.Blocks.Select(b => b.Address != 8 ? b : b with
                        { Statements = [call, new ManagedJump(12, new(20, [new(savedLocal, Compare(returned))]))] }),
                        new(20, [new ManagedJump(20, new(24, [new(result, savedLocal)]))]),
                        new(32, [new ManagedJump(32, new(20, [new(savedLocal, new ConstantValue(0, types.Boolean, 8))]))])],
                };
            // 共享复制块的外部入边 32 由方法入口的另一条分支到达。
            if (sharedCopy)
                body = body with
                {
                    Blocks = [new(300, [new ManagedBranch(300, new ComparisonValue(Cond.Ne, new ArgumentValue(1, types.Int32, 32), zero, types.Boolean), new(0, []), new(32, []))]),
                        .. body.Blocks],
                };
            if (outsidePredicate)
                body = body with
                {
                    Blocks = [.. body.Blocks.Select(b => b.Address != 8 ? b : b with
                        { Statements = [call, new ManagedJump(12, new(20, [new(external, returned)]))] }),
                        new(20, [new ManagedJump(20, new(24, [new(result, Compare(external))]))]),
                        new(40, [new ManagedReturn(40, new ConstantValue(0, types.Boolean, 8))])],
                    Regions = [new([0, 8], 40, [40], null, ManagedRegionKind.Catch)],
                };
            if (outsideCall) body = body with { Regions = [new([0, 16], 24, [24], null, ManagedRegionKind.Catch)] };
            return new InlineProof(types, caller, Summary, new InlineEvidence(types, caller, Summary))
                .Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0);
        }
        check.True(Run(true).Holes.Count == 0, "返回值比较可在所有路径证明后承接到同一布尔局部");
        check.True(Run(false).Holes.Count > 0, "常量路径与同一返回值比较不一致时拒绝恢复");
        var chained = Run(true, sharedCopy: true);
        check.True(chained.Holes.Count == 0, "共享出口复制逐边组合后可承接同一返回值比较");
        check.True(chained.Body.Blocks.Any(b => b.Address == 20), "仍有外部入边的共享复制块保留");
        check.True(Run(false, sharedCopy: true).Holes.Count > 0, "复制链不能掩盖不同路径的结果差异");
        check.Equal(0, Run(true, outsidePredicate: true).Holes.Count, "不抛异常的出口比较复制可以位于 try 外");
        check.True(Run(true, outsideCall: true).Holes.Count > 0, "真实调用不能跨越异常上下文搬移");
        TemplateResult BooleanBranch(bool inverted, bool consistent, string? copy = null, bool shared = false)
        {
            definition.ReturnType = types.Boolean;
            var publicField = new FieldDef { Index = 48, Owner = owner, Name = "fallback", Type = types.Boolean, Attributes = FieldAttributes.Public, Offset = 20 };
            ManagedValue Fallback(int argument) => new FieldValue(new ArgumentValue(argument, ownerRef, 64), new FieldRef(publicField, ownerRef), types.Boolean, 8);
            template = template with { Blocks = [template.Blocks[0], new(8, [call, new ManagedReturn(12, Compare(returned))]),
                new(16, [new ManagedReturn(16, shared ? Fallback(-1) : new ConstantValue(1, types.Boolean, 8))])] };
            var copied = new LocalValue(new Variable(Storage.Temp(50), 1), types.Int32, 32);
            var yes = new ManagedEdge(24, copy is null ? [] : [new(copied, zero)]);
            // 抛异常的复制读另一个对象：入口已解引用过实参 0，它的读取不会抛出。
            var alternate = yes with { Copies = copy is null ? [] : [new(copied, copy == "throwing" ? Read(new ArgumentValue(1, ownerRef, 64)) : one)] };
            var no = new ManagedEdge(32, []);
            var body = new ManagedBody(caller,
            [
                new(0, [new ManagedBranch(0, Compare(Read(new ArgumentValue(0, ownerRef, 64)) with { Pending = new(0, "待证字段", false) }), new(8, []), new(16, []))]),
                new(8, [call, new ManagedBranch(12, inverted ? new NegatedValue(Compare(returned), types.Boolean) : Compare(returned), inverted ? no : yes, inverted ? yes : no)]),
                new(16, [new ManagedJump(16, shared ? new(20, []) : consistent ? alternate : no)]),
                new(24, [call with { Address = 24 }, new ManagedReturn(28, copy == "live" ? Compare(copied) : new ConstantValue(1, types.Boolean, 8))]),
                new(32, [call with { Address = 32 }, new ManagedReturn(36, new ConstantValue(0, types.Boolean, 8))]),
            ]);
            // 其他入口 40 由方法入口的另一条分支到达。
            if (shared) body = body with { Blocks = [new(300, [new ManagedBranch(300, Fallback(1), new(0, []), new(40, []))]), .. body.Blocks,
                new(20, [new ManagedBranch(20, Fallback(0), yes, no)]), new(40, [new ManagedJump(40, new(20, []))])] };
            var recovered = new InlineProof(types, caller, Summary, new InlineEvidence(types, caller, Summary)).Run(Declared(body), new Dictionary<Variable, PendingConstruction>(), 0);
            definition.ReturnType = types.Int32;
            template = template with { Blocks = [template.Blocks[0], new(8, [call, new ManagedReturn(12, returned)]), new(16, [new ManagedReturn(16, one)])] };
            return recovered;
        }
        var directBranch = BooleanBranch(false, true);
        check.True(directBranch.Holes.Count == 0, $"返回布尔谓词可直接承接调用方分支：{string.Join("；", directBranch.Holes.Select(h => h.Reason))}");
        check.Equal(0, BooleanBranch(true, true).Holes.Count, "返回布尔谓词的取反可承接相反分支");
        check.True(BooleanBranch(false, false).Holes.Count > 0, "常量路径去向不一致时拒绝布尔分支证明");
        var deadCopy = BooleanBranch(false, true, "dead");
        check.True(deadCopy.Holes.Count == 0, "条件出口未使用的纯局部复制不要求各路径相同：" + string.Join("；", deadCopy.Holes.Select(h => h.Reason)));
        check.True(BooleanBranch(false, true, "live").Holes.Count > 0, "条件出口仍使用的局部复制必须相同");
        check.True(BooleanBranch(false, true, "throwing").Holes.Count > 0, "条件出口可能抛异常的复制不能因无用而丢弃");
        var sharedBranch = BooleanBranch(false, true, shared: true);
        check.True(sharedBranch.Holes.Count == 0 && sharedBranch.Body.Blocks.Any(b => b.Address == 20)
            && sharedBranch.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Invocation.Method == method),
            "共享条件尾部可被已证明调用旁路，其他入口使用的原块仍保留：" + string.Join("；", sharedBranch.Holes.Select(h => h.Reason)));
        var copied = Run(true, "stable");
        // 保存可以是赋值语句，也可以是出口边上的复制。
        check.True(copied.Holes.Count == 0 && copied.Body.Blocks.SelectMany(b => b.Statements)
            .SelectMany(s => s is ManagedAssignment a ? [a.Value] : ManagedValues.Edges(s).SelectMany(e => e.Copies).Select(c => c.Value))
            .Any(v => v is ComparisonValue { Left: BinaryValue { Op: BinOp.LShr } }), "稳定整数表达式可提前保存，供内联区域外继续使用");
        check.True(Run(true, "changed").Holes.Count > 0, "依赖区域内定义的表达式不能提前保存");
        check.True(Run(true, "entry-same").Holes.Count == 0, "跨调用证明入口局部已保存同值，异常读取不阻止内联");
        check.True(Run(true, "entry-different").Holes.Count > 0, "异常路径可见的旧值不同，不得提前覆盖");
        check.True(Run(true, "entry-input-changed").Holes.Count > 0, "入口表达式的输入已被调用改写，不能沿用旧值证明");
        var memory = Run(true, "memory");
        check.True(memory.Body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk)
            .OfType<FieldValue>().Any(f => f.Field.Field == field), "读取内存的表达式仍保留实际读取，不按稳定整数副本消除");
    }

    private static void NestedEnumStack(Assertions check)
    {
        using var module = Cecil.ModuleDefinition.CreateModule("EnumStack", Cecil.ModuleKind.Dll);
        var owner = new Cecil.TypeDefinition("Tests", "Container`1", Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        owner.GenericParameters.Add(new Cecil.GenericParameter("T", owner));
        module.Types.Add(owner);
        var enumeration = new Cecil.TypeDefinition("", "State", Cecil.TypeAttributes.NestedPublic | Cecil.TypeAttributes.Sealed,
            new Cecil.TypeReference("System", "Enum", module, module.TypeSystem.CoreLibrary));
        enumeration.GenericParameters.Add(new Cecil.GenericParameter("T", enumeration));
        enumeration.Fields.Add(new Cecil.FieldDefinition("value__", Cecil.FieldAttributes.Public | Cecil.FieldAttributes.SpecialName | Cecil.FieldAttributes.RTSpecialName, module.TypeSystem.Int32));
        owner.NestedTypes.Add(enumeration);
        var instance = new Cecil.GenericInstanceType(enumeration);
        instance.GenericArguments.Add(module.TypeSystem.Int32);
        var method = new Cecil.MethodDefinition("Read", Cecil.MethodAttributes.Public | Cecil.MethodAttributes.Static, instance);
        owner.Methods.Add(method);
        method.Body.Instructions.Add(Cil.Instruction.Create(Cil.OpCodes.Ldc_I4_0));
        method.Body.Instructions.Add(Cil.Instruction.Create(Cil.OpCodes.Ret));
        check.True(CilStackTypes.Check(method, method.Body) is null, "泛型声明中的嵌套枚举按底层整数检查栈");
        method.Body.Instructions[0] = Cil.Instruction.Create(Cil.OpCodes.Ldc_I8, 0L);
        check.True(CilStackTypes.Check(method, method.Body) is not null, "嵌套枚举仍拒绝错误位宽的返回值");
    }

    private static void InterfaceSlots(Assertions check, ManagedTypes types)
    {
        var owner = new TypeDef { Index = 50, Name = "ISignal", Namespace = "Tests", Assembly = "Tests.dll", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, IsValueType = false, IsEnum = false };
        var method = new MethodDef { Index = 50, Owner = owner, Name = "Notify", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Abstract | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0 };
        owner.Methods = [method];
        var reference = new DefinitionRef(owner, []);
        check.Equal(Cpp2CS.Recovery.Calls.DispatchResolution.VirtualSlot(types.Object, 0, types)!,
            Cpp2CS.Recovery.Calls.DispatchResolution.VirtualSlot(reference, 0, types)!, "接口引用上的对象虚表槽解析到 Object");
        check.Equal(method, Cpp2CS.Recovery.Calls.DispatchResolution.Slot(reference, 0, true)!.Method,
            "interface offset 分派继续使用接口自身槽号");
        var parent = Type("VirtualBase", 51);
        parent.GenericParameters = [new() { Name = "TValue", Position = 0, Attributes = 0 }];
        var callback = new MethodDef { Index = 51, Owner = parent, Name = "Read", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 7 };
        parent.Methods = [callback];
        var constraint = new DefinitionRef(parent, [new GenericParameterRef("TValue", false, 0)]);
        var parameter = new GenericParameterRef("TReceiver", true, 0)
        {
            Parameter = new() { Name = "TReceiver", Position = 0, Attributes = 0, Constraints = [constraint] },
        };
        check.Equal(new MethodRef(callback, [types.Int32], []), DispatchResolution.VirtualSlot(parameter, 7, types,
            t => t.Substitute([types.Int32], []))!, "基类约束提供虚表声明，并代入调用方的类型实参");
        var shared = new GenericParameterRef("T", true, 0) { Binding = new(NativeBindingKind.Reference) };
        check.Equal(DispatchResolution.VirtualSlot(types.Object, 0, types)!, DispatchResolution.VirtualSlot(shared, 0, types)!,
            "引用共享形参使用 Object 的对象虚表槽");
        check.True(DispatchResolution.VirtualSlot(shared, 7, types) is null,
            "没有基类约束时不能推断额外虚表槽");
        check.True(DispatchResolution.VirtualSlot(shared with { Binding = new(NativeBindingKind.Shared) }, 0, types) is null,
            "未知值类型形参不能套用引用接收者约定");
    }

    private static void EntryKinds(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var entries = new MethodEntries(facts, types);
        var thunks = facts.Registrations.Entries.Where(e => e.Kind == EntryKind.AdjustorThunk
            && e.Method is { Method.Address: not 0 } && e.Address != e.Method.Method.Address).ToArray();
        check.True(thunks.Length > 0, "输入包含可检查的值类型调整桩");
        check.True(thunks.All(e => entries.Of(e.Method!) == e.Method!.Method.Address), "普通方法索引始终指向本体，不受调整桩地址影响");
        var generic = facts.Registrations.Entries.Where(e => e.Kind == EntryKind.GenericMethod && e.Method is not null)
            .GroupBy(e => e.Method!).ToDictionary(g => g.Key, g => g.Select(e => e.Address).ToHashSet());
        check.True(entries.Definitions.Where(e => e.Instance.Method.Address == 0)
            .All(e => generic.TryGetValue(e.Instance, out var bodies) && bodies.Contains(e.Address)), "泛型定义见证来自方法本体注册");
    }

    private static void Barriers(Assertions check, ManagedTypes types)
    {
        var context = new BarrierContext(types);
        check.True(RuntimeOps.Of(OpKind.MemoryBarrier)!.Lower!(context, out var terminal), "内存屏障可下降");
        check.True(terminal is null && context.Statements is [ManagedCall { Invocation.Method.Method.Name: "MemoryBarrier" }], "内存屏障保留为托管调用");
        context.Statements.Clear();
        check.True(RuntimeOps.Of(OpKind.WriteBarrier)!.Lower!(context, out _) && context.Statements.Count == 0, "GC 写屏障由托管存储承担");
    }

    private static void UnchangedBarriers(Assertions check, ProgramFacts facts)
    {
        foreach (var variant in new[] { "unchanged", "different-location", "write", "call" })
        {
            var address = new Use(new Variable(Storage.Gpr(0), 0), 64);
            var loaded = new Variable(Storage.Gpr(1), 1);
            var block = new Block(0);
            block.Statements.Add(new Define(0, loaded, new Load(address, 64)));
            if (variant == "write") block.Statements.Add(new Store(4, address, Expr.C(0, 64)));
            if (variant == "call") block.Statements.Add(new Call(4, CallKind.Direct, Expr.C(100, 64)));
            var function = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] };
            var state = new IdiomState(new IdiomRewriter(facts), function);
            Expr target = variant == "different-location" ? new Binary(BinOp.Add, address, Expr.C(8, 64), 64) : address;
            check.Equal(variant == "unchanged", state.UnchangedReference(block, block.Statements.Count, target, new Use(loaded, 64)),
                $"未改变引用的屏障 {variant}");
        }
    }

    private static void CardMarkingBarriers(Assertions check)
    {
        uint[] body = [0xf003aea8, 0xb941c908, 0x340001e8, 0x90039e2a, 0xd3528008, 0x9133014a,
            0x528c9c0b, 0xd34cfc09, 0x72a0008b, 0x5280002c, 0x8b080d48, 0x8b0b0108,
            0x9ac92189, 0xc85f7d0a, 0xaa09014a, 0xc80b7d0a, 0x35ffffab, 0xd65f03c0];
        // 新版编译器：原子操作放在运行库的函数里，为调用保存返回地址。
        uint[] outlined = [0xb000a8e8, 0xb9410908, 0x340001a8, 0xf81f0ffe, 0xd3528009, 0xd000984a, 0x9130014a, 0xd34cfc08,
            0x5280002b, 0x8b090d49, 0x9ac82160, 0x91411928, 0x91138101, 0x94000003, 0xf84107fe, 0xd65f03c0,
            0xd503245f, 0x9000a570, 0x394c4210, 0x34000070, 0xf8203020, 0xd65f03c0, 0xaa0003f0, 0xc85f7c20, 0xaa100011, 0xc80f7c31, 0x35ffffaf, 0xd65f03c0];
        static bool Marks(uint[] words) => RuntimeHelpers.CardMarkingBody(0x1000, pc => pc >= 0x1000 && (pc - 0x1000) / 4 is var i && i < (ulong)words.Length ? words[i] : null);
        uint[] With(uint[] words, int at, uint word) { var changed = words.ToArray(); changed[at] = word; return changed; }
        check.True(Marks(body), "GC 位图通知完整指令证据");
        check.True(Marks(outlined), "原子操作放在单独函数里的 GC 位图通知");
        check.True(!Marks(With(body, 15, 0xf9000001)), "写入对象引用的实现不是纯 GC 通知"); // str x1, [x0]
        check.True(!Marks(With(body, 2, 0x34000208)), "跳出已证明函数体的实现不能归一"); // cbz w8, 函数体之后
        check.True(!Marks(With(body, 7, 0xd34dfc09)), "位号取自别的地址位"); // lsr x9, x0, 13
        check.True(!Marks(With(body, 4, 0xd3528408)), "字号少取一位"); // ubfx x8, x0, 18, 16 的变体
        check.True(!Marks(With(body, 14, 0xca09014a)), "不是或"); // eor x10, x10, x9
        check.True(!Marks(With(outlined, 20, 0xf8200020)), "外置的原子加不是置位"); // ldadd x0, x0, [x1]
        check.True(!Marks(With(outlined, 3, 0xf9000001)), "保存返回地址的位置上写了对象引用"); // str x1, [x0]
        check.True(!Marks(With(outlined, 2, 0x340000a8)), "开关为 0 时跳到函数中间"); // cbz w8, 置位之前
    }

    /// <summary>没有开增量回收时，写屏障的通知是空函数；写入照样由有名的三参接口给出。</summary>
    private static void EmptyBarriers(Assertions check)
    {
        // 0x1000 三参接口：mov x0, x1; str x2, [x1]; b 0x1010。0x1010 只标记：b 0x1020。0x1020 空函数。
        uint[] Words(uint store) => [0xaa0103e0, store, 0x14000002, 0, 0x14000004, 0, 0, 0, 0xd65f03c0];
        (WriteBarrierContract Contract, ulong Terminal)? Trace(uint[] words, ulong entry, ulong? terminal) =>
            RuntimeHelpers.TraceArmBarrier(entry, terminal, pc => pc >= 0x1000 && (pc - 0x1000) / 4 is var i && i < (ulong)words.Length ? words[i] : null, _ => false);
        var words = Words(0xf9000022); // str x2, [x1]
        check.True(Trace(words, 0x1000, null) is ({ Destination: 1, StoredValue: 2 }, 0x1020), "三参接口写入之后转到空的通知");
        check.True(Trace(words, 0x1010, 0x1020) is ({ Destination: 0, StoredValue: null }, 0x1020), "只标记的入口");
        check.True(Trace(Words(0xd503201f), 0x1000, null) is null, "反例：写入换成了空操作");
        check.True(Trace([0xaa0103e0, 0x14000002, 0, 0xd65f03c0], 0x1000, null) is null, "反例：没有写入就转到空函数，说不出这是不是写屏障");
        check.True(Trace(Words(0xf9000062), 0x1000, null) is null, "反例：写的不是随后通知的位置"); // str x2, [x3]
    }

    /// <summary>只有把实参原样传下去、没有别的效果的包装才等于它转到的函数。</summary>
    private static void ForwardingWrappers(Assertions check)
    {
        const ulong start = 0x1000;
        const uint call = 0x94000100, tail = 0x14000100, save = 0xa9bf7bfd, frame = 0x910003fd, restore = 0xa8c17bfd, ret = 0xd65f03c0;
        bool Forwards(uint[] words, bool conditional = false, bool writes = false) => RuntimeHelpers.Forwards(start, pc => (pc - start) / 4 is var i && i < (ulong)words.Length ? words[i] : null, conditional, writes);
        check.True(Forwards([tail]), "单条跳转");
        check.True(Forwards([save, frame, call, restore, ret]), "建帧、调用、返回");
        check.True(Forwards([0x2a0103e1, tail]), "只换后一个实参的宽度"); // mov w1, w1
        check.True(Forwards([0xaa1f03e1, tail]), "后面多补一个空实参"); // mov x1, xzr
        check.True(Forwards([save, 0xaa0003f3, 0x52800020, 0xaa1303e0, call, restore, ret]), "首个实参先存起来再放回"); // mov x19, x0; mov w0, #1; mov x0, x19
        check.True(!Forwards([0x52800a80, tail]), "首个实参换成常量"); // mov w0, #84
        check.True(!Forwards([0xf9400c08, 0xf9400d00, tail]), "首个实参换成它的字段"); // ldr x8, [x0, #24]; ldr x0, [x8, #24]
        check.True(!Forwards([0xa9400028, tail]), "成对读取覆盖了首个实参"); // ldp x8, x0, [x1]
        check.True(!Forwards([0xaa0103e9, 0xaa0003e8, 0xaa0903e0, tail]), "首个实参换成第二个"); // mov x9, x1; mov x8, x0; mov x0, x9
        check.True(!Forwards([0xf8010c01, tail]), "先写了一个字段"); // str x1, [x0, #16]!
        check.True(!Forwards([0xf9400028, 0xc85ffc09, 0xc80afc08, 0x35ffffca, 0xd5033bbf, 0xf9000049, tail]), "先做了一次原子交换");
        check.True(Forwards([0xf81f0ffe, 0xa9037c1f, call], writes: true), "抛出之前清掉旧堆栈"); // stp xzr, xzr, [x0, #48]
        check.True(!Forwards([0xf81f0ffe, 0xa9037c1f, 0x52800020, call], writes: true), "清掉旧堆栈之后抛出的是别的对象");
        check.True(!Forwards([save, frame, call, 0x2a2003e8, 0x12000100, restore, ret]), "返回值取反"); // mvn w8, w0; and w0, w8, #1
        check.True(!Forwards([0xb4000040, tail, ret]), "有条件才调用"); // cbz x0, ret
        check.True(Forwards([0xb4000040, tail, ret], conditional: true), "先看条件再调用");
        check.True(Forwards([0xb940e008, 0x34000048, ret, tail], conditional: true), "已经做过时直接返回，调用排在后面"); // ldr w8, [x0, #224]; cbz w8, 调用
        check.True(!Forwards([0xb940e008, 0x34000048, ret, 0xf9400000, tail], conditional: true), "调用排在后面，但换了实参");
        check.True(!Forwards([0xf861d800, 0x3944c808, 0x37000048, tail, ret], conditional: true), "按下标取出来的不是首个实参"); // ldr x0, [x0, w1, sxtw #3]
    }

    /// <summary>引用的原子交换与比较交换，原子操作在运行库的函数里。</summary>
    private static void OutlinedExchanges(Assertions check)
    {
        const ulong start = 0x1000, barrier = 0x2000;
        static uint Bl(ulong from, ulong to) => 0x94000000u | (uint)((long)(to - from) / 4) & 0x03FFFFFF;
        uint[] atomicCompare = [0xd503245f, 0x9000a570, 0x394c4210, 0x34000070, 0xc8e0fc41, 0xd65f03c0, 0xaa0003f0, 0xc85ffc40, 0xeb10001f, 0x54000061, 0xc811fc41, 0x35ffff91, 0xd65f03c0];
        uint[] atomicSwap = [0xd503245f, 0x9000a570, 0x394c4210, 0x34000070, 0xf8e08020, 0xd65f03c0, 0xaa0003f0, 0xc85ffc20, 0xc811fc30, 0x35ffffd1, 0xd65f03c0];
        // 比较交换：保存位置与期望值；调用；cmp、csel 得到旧值；通知；返回。
        uint[] compare = [0xf81e0ffe, 0xa9014ff4, 0xaa0003f4, 0xaa0203f3, 0xaa0203e0, 0xaa1403e2, Bl(start + 24, start + 64), 0xeb13001f, 0xd5033bbf, 0x9a800273, 0xaa1403e0,
            Bl(start + 44, barrier), 0xaa1303e0, 0xa9414ff4, 0xf84207fe, 0xd65f03c0];
        // 交换：mov x19, x0; mov x0, x1; mov x1, x19; bl; mov x20, x0; mov x0, x19; bl 屏障; mov x0, x20
        uint[] swap = [0xf81e0ffe, 0xa9014ff4, 0xaa0003f3, 0xaa0103e0, 0xaa1303e1, Bl(start + 20, start + 64), 0xaa0003f4, 0xaa1303e0, Bl(start + 32, barrier), 0xaa1403e0, 0xa9414ff4, 0xf84207fe, 0xd65f03c0, 0, 0, 0];
        HelperKind Kind(uint[] body, uint[] atomic, ulong wall = barrier)
        {
            uint[] words = [.. body, .. atomic];
            return RuntimeHelpers.ReferenceExchange(start, pc => pc >= start && (pc - start) / 4 is var i && i < (ulong)words.Length ? words[i] : null, target => target == wall);
        }
        uint[] With(uint[] words, int at, uint word) { var changed = words.ToArray(); changed[at] = word; return changed; }
        check.Equal(HelperKind.CompareExchangeReference, Kind(compare, atomicCompare), "外置的引用比较交换");
        check.Equal(HelperKind.ExchangeReference, Kind(swap, atomicSwap), "外置的引用交换");
        check.Equal(HelperKind.Unknown, Kind(compare, atomicSwap), "比较交换的实参配交换");
        // 就地写成的循环：stp; ldaxr x19, [x0]; cmp x19, x2; b.ne 不等; stlxr w8, x1, [x0]; cbnz w8, 重试; b 汇合; 不等: clrex; 汇合: dmb ish; bl 屏障; mov x0, x19; ldp; ret
        uint[] inline = [0xa9bf7bf3, 0xc85ffc13, 0xeb02027f, 0x54000081, 0xc808fc01, 0x35ffff88, 0x14000002, 0xd5033f5f, 0xd5033bbf, Bl(start + 36, barrier), 0xaa1303e0, 0xa8c17bf3, 0xd65f03c0];
        uint[] inlineSwap = [0xa9bf7bf3, 0xc85ffc13, 0xc808fc01, 0x35ffffc8, 0xd5033bbf, Bl(start + 20, barrier), 0xaa1303e0, 0xa8c17bf3, 0xd65f03c0];
        check.Equal(HelperKind.CompareExchangeReference, Kind(inline, []), "就地写成循环的引用比较交换");
        check.Equal(HelperKind.ExchangeReference, Kind(inlineSwap, []), "就地写成循环的引用交换");
        check.Equal(HelperKind.Unknown, Kind(With(inline, 2, 0xeb01027f), []), "循环里比较的是新值"); // cmp x19, x1
        check.Equal(HelperKind.Unknown, Kind(With(inline, 4, 0xc808fc02), []), "循环里写入的是期望值"); // stlxr w8, x2, [x0]
        check.Equal(HelperKind.Unknown, Kind(With(inline, 5, 0x35ffffa8), []), "重试没有回到读取处");
        check.Equal(HelperKind.Unknown, Kind(With(inline, 7, 0xf900001f), []), "不等的一侧写了内存"); // str xzr, [x0]
        check.Equal(HelperKind.Unknown, Kind(compare, atomicCompare, 0x3000), "第二次调用不是写屏障");
        check.Equal(HelperKind.Unknown, Kind(With(compare, 11, 0xd503201f), atomicCompare), "没有通知写屏障"); // nop
        check.Equal(HelperKind.Unknown, Kind(With(compare, 12, 0xaa1403e0), atomicCompare), "返回的不是旧值"); // mov x0, x20
        check.Equal(HelperKind.Unknown, Kind(With(compare, 10, 0xaa1303e0), atomicCompare), "屏障通知的不是交换的位置"); // mov x0, x19
        check.Equal(HelperKind.Unknown, Kind(With(compare, 4, 0xaa0103e0), atomicCompare), "期望值与新值对调"); // mov x0, x1
        check.Equal(HelperKind.Unknown, Kind(With(compare, 8, 0xf9000001), atomicCompare), "中间多写了一处内存"); // str x1, [x0]
        check.Equal(HelperKind.Unknown, Kind(compare, With(atomicCompare, 9, 0x54000060)), "独占访问的循环在不等时继续写入"); // b.eq
    }

    private static void CheckedByteArrays(Assertions check, ProgramFacts facts)
    {
        uint[] body = [0xf81f0ffe, 0xb9401808, 0x6b08003f, 0x540000a2, 0x8b010008, 0x39408100, 0xf84107fe, 0xd65f03c0, 0x94000004];
        check.True(RuntimeHelpers.CheckedByteArrayBody(body, facts.RuntimeLayout), "字节读取包含完整的无符号边界检查");
        var signed = body.ToArray();
        signed[3] = 0x540000aa; // b.ge
        check.True(!RuntimeHelpers.CheckedByteArrayBody(signed, facts.RuntimeLayout), "有符号比较不能替代数组下标边界检查");
        var index = new Use(new Variable(Storage.Gpr(1), 0), 32);
        check.True(DirectPass.ArrayIndex32(new Cpp2CS.Ir.Convert(ConvKind.SignExtend, index, 64)) == index
            && DirectPass.ArrayIndex32(new Use(index.Variable, 64)) is null, "地址下标必须有完整的高位扩展证据");
    }

    private static void ArrayIndices(Assertions check)
    {
        var syms = new SymTable();
        var index = syms.Arg(0, 32);
        check.True(ReferenceEquals(index, TypeOracle.ArrayIndex(syms, syms.ZeroExtend(index, 64))), "数组访问与边界检查共用零扩展下标");
        check.True(ReferenceEquals(index, TypeOracle.ArrayIndex(syms, syms.Convert(ConvKind.SignExtend, index, 64))), "数组下标保留 32 位来源");
        var whole = new PhiSym(new Block(0), new object(), 64);
        var low = new PhiSym(whole.Block, new object(), 32) { Projection = (whole, 0) };
        check.True(ReferenceEquals(low, TypeOracle.ArrayIndex(syms, low)), "截到 32 位的下标是源码里的转换，不能换成截断之前的值");
        var wide = syms.Arg(1, 64);
        var cast = syms.Slice(wide, 0, 32);
        check.True(ReferenceEquals(cast, TypeOracle.ArrayIndex(syms, syms.Convert(ConvKind.SignExtend, cast, 64))), "a[(int)x] 保留截断");
        check.True(ReferenceEquals(wide, TypeOracle.ArrayIndex(syms, syms.Slice(wide, 0, 61))), "比例寻址丢掉的高位不影响下标");
        var fields = syms.Arg(2, 128);
        check.True(TypeOracle.ArrayIndex(syms, syms.Slice(fields, 0, 61)) is { Width: 64 } field && ReferenceEquals(field, syms.Slice(fields, 0, 64)), "下标取自结构体的字段时只补回字段的高位");
        check.True(ReferenceEquals(whole, TypeOracle.LengthSource(low)) && ReferenceEquals(wide, TypeOracle.LengthSource(cast)), "长度读成 64 位再截断仍是同一个长度");
        var narrow = syms.Slice(index, 0, 16);
        check.True(ReferenceEquals(narrow, TypeOracle.ArrayIndex(syms, narrow)), "不能丢弃 16 位下标的截断");
    }

    private static void ArrayElementTypes(Assertions check, ProgramFacts facts, ManagedTypes types)
    {
        var element = new ArrayRef(types.Byte, 1);
        var array = new Variable(Storage.Gpr(0), 1);
        var result = new Variable(Storage.Gpr(2), 1);
        foreach (var variant in new[] { "element", "wrong-scale", "partial-read" })
        {
            var index = new Binary(BinOp.Shl, new Use(new(Storage.Gpr(1), 0), 64), Expr.C(variant == "wrong-scale" ? 2UL : 3UL, 64), 64);
            var block = new Block(0) { Statements = [
                new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.NewArray, new ArrayRef(element, 1)), Defines = [array] },
                new Define(4, result, new Load(new Binary(BinOp.Add, new Binary(BinOp.Add, new Use(array, 64), index, 64), Expr.C(32, 64), 64),
                    variant == "partial-read" ? 32 : 64))] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [block] };
            check.Equal(variant == "element" ? element : null, DelegateCallNormalizer.TypeQuery(facts, function)(new Use(result, 64)),
                $"机器数组元素类型 {variant}");
        }
    }


    /// <summary>
    /// 夹具类型。证明被拒绝时，同程序集的调用方按原生代码直接写出访问（不留洞）；要从洞看出拒绝的检查把调用方放在 <see cref="CallerAssembly"/>。
    /// </summary>
    private static TypeDef Type(string name, int index, string assembly = "Tests.dll") => new()
    {
        Index = index, Name = name, Namespace = "Tests", Assembly = assembly, Token = 0,
        Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
    };

    private const string CallerAssembly = "Caller.dll";

    /// <summary>调用方的形参按方法体里用到的实参补齐：模型里的方法定义只写名字，入口状态按形参表建立实参。</summary>
    private static ManagedBody Declared(ManagedBody body)
    {
        var definition = body.Method.Method;
        var used = body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)))
            .SelectMany(ManagedValues.Walk).OfType<ArgumentValue>().Where(a => a.Index >= 0).GroupBy(a => a.Index).ToDictionary(g => g.Key, g => g.First().Type);
        if (used.Count == 0 || definition.Parameters.Count > used.Keys.Max()) return body;
        definition.Parameters = Enumerable.Range(0, used.Keys.Max() + 1)
            .Select(i => new ParameterDef($"p{i}", used.TryGetValue(i, out var type) ? type : new PrimitiveRef("int"), 0, null, false)).ToList();
        return body;
    }

    private static MethodDef Method(TypeDef owner, string name, int index, MethodAttributes attributes = MethodAttributes.Public) => new()
    {
        Index = index, Owner = owner, Name = name, Token = 0, Attributes = attributes, ImplAttributes = 0, Slot = -1,
    };

    private sealed class MissingDefinitions : IMethodResults
    {
        public List<MethodDef> Requests { get; } = [];
        public MethodRecoveryResult RecoverDefinition(MethodDef method)
        {
            Requests.Add(method);
            return new(MethodRef.Open(method), 0, null, [new(0, "无定义体")]);
        }
        public MethodRecoveryResult Recover(MethodRef method, ulong entry) => throw new NotSupportedException();
        public MethodRecoveryResult RecoverInstance(MethodRef method, ulong entry) => throw new NotSupportedException();
    }

    private sealed class BarrierContext(ManagedTypes types) : IRuntimeLowering
    {
        public void Assign(int index, ManagedValue value) => throw new NotSupportedException();
        public ManagedTypes Types => types;
        public Call Call { get; } = new(0, CallKind.Direct, new Const(0, 64));
        public List<ManagedStatement> Statements { get; } = [];
        public void Emit(ManagedStatement statement) => Statements.Add(statement);
        public RuntimeOp Op => new(OpKind.MemoryBarrier, null);
        public IReadOnlyList<Sym> Arguments => [];
        public TypeRef? ClassOperand => throw new NotSupportedException();
        public Sym Result => throw new NotSupportedException();
        public Sym ResultAt(int index) => throw new NotSupportedException();
        public bool InFault => throw new NotSupportedException();
        public ManagedValue Input(int index) => throw new NotSupportedException();
        public TypeRef? TypeOf(Sym sym) => throw new NotSupportedException();
        public LocalValue Local(Sym sym, TypeRef type) => throw new NotSupportedException();
        public LocalValue Temporary(TypeRef type) => throw new NotSupportedException();
        public ManagedValue Field(ManagedValue receiver, FieldRef field) => throw new NotSupportedException();
        public void AwaitConstruction() => throw new NotSupportedException();
        public bool Absorb(Sym target) => throw new NotSupportedException();
        public bool KnownNonNull(Sym target) => throw new NotSupportedException();
        public bool AbsorbBounds(Sym index, Sym length) => throw new NotSupportedException();
        public bool InCatchOf(Sym exception) => throw new NotSupportedException();
        public MethodRef? ExceptionConstructor(string fullName) => throw new NotSupportedException();
        public bool IsCurrent(MethodRef target) => false;
        public ManagedValue Hole(string reason, TypeRef? type) => throw new NotSupportedException();
        public Sym? ClassOwner(Sym klass) => throw new NotSupportedException();
        public bool InitializesNext(TypeRef owner) => throw new NotSupportedException();
    }
}

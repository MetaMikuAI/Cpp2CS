using System.Reflection;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>内联的 async 构建器方法：Start 的写回、值类型上的受约束调用、同一地址的两种写法与交出前写好的局部。</summary>
internal static partial class InlineRulesChecks
{
    private static void Async(Assertions check)
    {
        Start_FoldsToBuilder(check);
        Target_ConstrainedOnValueType(check);
        TypeArgument_CallIsNotAnchor(check);
        Definition_CallsThroughConstraint(check);
        TypeArgument_WrapperStillFolds(check);
        Constrained_OnReferenceType(check);
        Boxed_ComparedWithNull(check);
        Instantiate_ComparesBoxed(check);
        Address_LeadingField(check);
        Local_WrittenBeforeHandOver(check);
        Local_WrittenByTemplate(check);
        Call_InitializesItsClass(check);
        Suspension_Simplified(check);
    }

    /// <summary>挂起段的化简：没人读的构建器副本去掉；判断为 0 之后直接用那个局部写状态，换成常量 0。</summary>
    private static void Suspension_Simplified(Assertions check)
    {
        var f = CreateAsync();
        var state = f.E.AddField(f.Machine, "<>1__state", FieldAttributes.Public, f.E.Int32);
        var self = new ArgumentValue(-1, new ByRefRef(f.MachineRef), 64);
        ManagedValue Field(FieldDef field, int width) => new FieldValue(self, Env.Ref(field), field.Type, width);
        ManagedValue Int(long value) => new ConstantValue((uint)value, f.E.Int32, 32);
        var (status, copy, other) = (Env.Local(1, f.E.Int32), Env.Local(2, Env.Ref(f.Builder)), Env.Local(3, f.E.Int32));
        ManagedEdge To(ulong block, params ManagedCopy[] copies) => new(block, copies);
        // 0：status = 参数；判断；1：写状态；2：返回。
        ManagedBody Body(Cond condition, bool stateOnTaken, ManagedValue written, ManagedStatement[]? before = null, ManagedStatement[]? after = null, ManagedEdge? into = null, ManagedValue? tested = null)
        {
            var (hit, miss) = (into ?? To(1), To(2));
            return new(Env.Ref(f.MoveNext),
            [
                new(0, [new ManagedAssignment(1, status, new ArgumentValue(0, f.E.Int32, 32)),
                    new ManagedBranch(2, new ComparisonValue(condition, tested ?? status, Int(0), f.E.Bool), stateOnTaken ? hit : miss, stateOnTaken ? miss : hit)]),
                new(1, [.. before ?? [], new ManagedStore(3, Field(state, 32), written), .. after ?? [], new ManagedJump(4, To(2))]),
                new(2, [new ManagedReturn(5, null)]),
            ]);
        }
        ManagedStatement[] Run(ManagedBody body) => [.. Cpp2CS.Recovery.Control.StateMachineForm.Suspensions(body, "<>t__builder").Blocks[1].Statements];
        bool Zero(ManagedBody body) => Run(body).OfType<ManagedStore>().Single().Value is ConstantValue { Bits: 0 };

        check.True(Zero(Body(Cond.Eq, true, status)), "挂起段：判断等于 0 之后写入的局部就是 0");
        check.True(Zero(Body(Cond.Ne, false, status)), "挂起段：不等于 0 的另一边同样");
        check.True(!Zero(Body(Cond.Eq, false, status)), "反例：判断不成立的一边，值不是 0");
        check.True(!Zero(Body(Cond.Eq, true, other)), "反例：写入的不是被判断的局部");
        check.True(!Zero(Body(Cond.Eq, true, status, before: [new ManagedAssignment(6, status, Int(5))])), "反例：判断之后又给局部赋值");
        check.True(!Zero(Body(Cond.Eq, true, status, into: To(1, new ManagedCopy(status, other)))), "反例：进入挂起段的边上改了局部");
        check.True(!Zero(Body(Cond.Eq, true, status, before: [new ManagedAssignment(6, Env.Local(4, new ByRefRef(f.E.Int32)), new AddressValue(status))])), "反例：局部被取过地址");

        check.True(!Zero(Body(Cond.Eq, true, status, tested: status with { Width = 8 })), "反例：判断只看了低 8 位");

        var copied = new ManagedAssignment(7, copy, Field(f.BuilderField, 64));
        check.True(!Run(Body(Cond.Eq, true, Int(0), after: [copied])).Contains(copied), "挂起段：没人读的构建器副本去掉");
        check.True(Run(Body(Cond.Eq, true, Int(0), after: [copied, new ManagedAssignment(8, Env.Local(5, Env.Ref(f.Builder)), copy)])).Contains(copied), "反例：副本后面还要读");
        var plain = new ManagedAssignment(7, other, Field(state, 32));
        check.True(Run(Body(Cond.Eq, true, Int(0), after: [plain])).Contains(plain), "反例：只去掉构建器的副本");
    }

    /// <summary>
    /// 构建器 Builder { runner; } 与状态机 Machine { &lt;&gt;t__builder }：Machine.MoveNext 不可访问；Builder.Start&lt;T&gt;(ref T) 只经约束调用它。
    /// </summary>
    private sealed class AsyncFixture
    {
        public required Env E { get; init; }
        public required TypeDef Builder { get; init; }
        public required FieldDef Runner { get; init; }
        public required TypeDef Machine { get; init; }
        public required FieldDef BuilderField { get; init; }
        public required MethodDef InterfaceMoveNext { get; init; }
        public required MethodDef MoveNext { get; init; }
        public required MethodDef Start { get; init; }
        public required TypeDef CallerType { get; init; }
        public GenericParameterRef T => new("T", true, 0) { Parameter = Start.GenericParameters[0] };
        public DefinitionRef MachineRef => Env.Ref(Machine);
        public MethodRef Closed => new(Start, [], [MachineRef]);
        public ManagedCall Constrained(TypeRef constraint) => new(1, new(Env.Ref(InterfaceMoveNext), new ArgumentValue(0, new ByRefRef(constraint), 64), [], true) { Constraint = constraint }, null);
    }

    private static AsyncFixture CreateAsync(string startName = "Start", bool valueBuilder = true, TypeRef? builderFieldType = null)
    {
        var e = CreateEnv();
        var machineInterface = e.AddType(e.Core, "System.Runtime.CompilerServices", "IAsyncStateMachine", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var declared = e.AddSlotted(machineInterface, "MoveNext", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, 0, e.Void);
        var builder = e.AddType(e.Core, "Core", "Builder", TypeAttributes.Public | TypeAttributes.Sealed, isValue: valueBuilder);
        var runner = e.AddField(builder, "runner", FieldAttributes.Private, Env.Ref(e.Obj));
        if (valueBuilder) e.Layouts.Struct(builder, Env.Ref(builder), (runner, Env.Ref(e.Obj), 8, 0));
        var start = e.AddMethod(builder, startName, MethodAttributes.Public, e.Void);
        start.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        start.Parameters = [new ParameterDef("machine", new ByRefRef(new GenericParameterRef("T", true, 0) { Parameter = start.GenericParameters[0] }), ParameterAttributes.None, null, false)];
        var machine = e.AddType(e.App, "App", "Machine", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
        machine.Interfaces = [Env.Ref(machineInterface)];
        var field = e.AddField(machine, "<>t__builder", FieldAttributes.Public, builderFieldType ?? Env.Ref(builder));
        e.Layouts.Struct(machine, Env.Ref(machine), (field, field.Type, 8, 0));
        var moveNext = e.AddSlotted(machine, "MoveNext", MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final, 0, e.Void);
        machine.VTable = [Env.Ref(moveNext)];
        machine.InterfaceOffsets = [(Env.Ref(machineInterface), 0)];
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        return new AsyncFixture { E = e, Builder = builder, Runner = runner, Machine = machine, BuilderField = field, InterfaceMoveNext = declared, MoveNext = moveNext, Start = start, CallerType = callerType };
    }

    private static void Start_FoldsToBuilder(Assertions check)
    {
        void Case(string name, bool expected, AsyncFixture f, bool local = true)
        {
            var e = f.E;
            var caller = e.AddMethod(f.CallerType, "Kickoff", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("machine", new ByRefRef(f.MachineRef)));
            var machine = Env.Local(1, f.MachineRef);
            ManagedValue address = local ? new AddressValue(machine) : new ArgumentValue(0, new ByRefRef(f.MachineRef), 64);
            var result = Fold(e, caller, Body(Env.Ref(caller),
                new ManagedAssignment(0x10, machine, new ComposedValue(f.MachineRef, [])),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(f.MoveNext), address, [], false), null) { Pending = Denied(0x11) },
                new ManagedReturn(0x12, null)), (f.Closed, Body(f.Closed, f.Constrained(f.MachineRef), new ManagedReturn(2, null))));
            var folded = CallTo(result, f.Start);
            check.Equal(expected, folded is { Invocation: { Receiver: AddressValue { Target: FieldValue { Receiver: AddressValue { Target: LocalValue at }, Field.Field: var by } }, Arguments: [AddressValue { Target: LocalValue passed }] } }
                && at.Equals(machine) && passed.Equals(machine) && by == f.BuilderField, "async 启动：" + name);
            if (!expected) check.True(folded is null, "async 启动：" + name + "，也不写成别的形式");
        }
        Case("内联的 Start 写成对状态机自己的构建器字段调用", true, CreateAsync());
        Case("方法不叫 Start 时不猜接收者", false, CreateAsync("Launch"));
        Case("状态机不是调用方的局部时不猜接收者", false, CreateAsync(), local: false);
        Case("构建器是引用类型时调用会判空，原代码没有", false, CreateAsync(valueBuilder: false));
        var other = CreateEnv();
        Case("构建器字段不是声明 Start 的类型", false, CreateAsync(builderFieldType: new DefinitionRef(((DefinitionRef)other.Types.Int64).Definition, [])));
    }

    private static void Target_ConstrainedOnValueType(Assertions check)
    {
        var f = CreateAsync();
        var e = f.E;
        ManagedInvocation Call(MethodDef method, TypeRef constraint) => new(Env.Ref(method), new ArgumentValue(0, new ByRefRef(constraint), 64), [], true) { Constraint = constraint };
        void Case(string name, MethodDef expected, ManagedInvocation call) => check.True(Cpp2CS.Recovery.Inlining.Program.Target(call).Method == expected, "受约束调用的目标：" + name);
        Case("值类型实现的接口方法", f.MoveNext, Call(f.InterfaceMoveNext, f.MachineRef));
        Case("没有约束时不变", f.InterfaceMoveNext, Call(f.InterfaceMoveNext, f.MachineRef) with { Constraint = null });
        Case("类型形参上不变", f.InterfaceMoveNext, Call(f.InterfaceMoveNext, f.T));

        var text = e.AddSlotted(e.Obj, "Describe", MethodAttributes.Public | MethodAttributes.Virtual, 1, e.Void);
        var inherited = e.AddMethod(e.Val, "Describe", MethodAttributes.Public | MethodAttributes.Virtual, e.Void);
        var inheriting = e.AddType(e.App, "App", "Inherits", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
        inheriting.VTable = [null, Env.Ref(inherited)];
        Case("值类型自己没有重写，实现在基类里，要装箱，不变", text, Call(text, Env.Ref(inheriting)));
        var own = e.AddType(e.App, "App", "Overrides", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
        var described = e.AddMethod(own, "Describe", MethodAttributes.Public | MethodAttributes.Virtual, e.Void);
        own.VTable = [null, Env.Ref(described)];
        Case("值类型重写的基类方法", described, Call(text, Env.Ref(own)));
        var holder = e.AddType(e.App, "App", "Reference", TypeAttributes.Public | TypeAttributes.Class);
        var overriding = e.AddMethod(holder, "Describe", MethodAttributes.Public | MethodAttributes.Virtual, e.Void);
        holder.VTable = [null, Env.Ref(overriding)];
        Case("引用类型要按运行时类型分派，不变", text, Call(text, Env.Ref(holder)));

        // 泛型接口按实参区分：只实现了 IRun<int> 时，IRun<bool> 的调用不对应它。
        var generic = e.AddType(e.Core, "Core", "IRun`1", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        generic.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var run = e.AddSlotted(generic, "Run", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, 0, e.Void);
        var runner = e.AddType(e.App, "App", "Runner", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
        var implementation = e.AddMethod(runner, "Run", MethodAttributes.Private | MethodAttributes.Virtual, e.Void);
        runner.VTable = [Env.Ref(e.AddMethod(runner, "First", MethodAttributes.Public | MethodAttributes.Virtual, e.Void)), null, Env.Ref(implementation)];
        runner.InterfaceOffsets = [(new DefinitionRef(generic, [e.Int32]), 2)];
        Case("接口的起始槽", implementation, Call(run, Env.Ref(runner)) with { Method = new MethodRef(run, [e.Int32], []) });
        Case("别的泛型接口实例不变", run, Call(run, Env.Ref(runner)) with { Method = new MethodRef(run, [e.Bool], []) });
        runner.VTable = [null, null];
        Case("虚表里没有这个槽时不变", run, Call(run, Env.Ref(runner)) with { Method = new MethodRef(run, [e.Int32], []) });
        var bare = e.AddMethod(e.Obj, "Plain", MethodAttributes.Public, e.Void);
        Case("没有槽的方法不变", bare, Call(bare, Env.Ref(own)));
    }

    /// <summary>Start 的原生实例直接调用 Machine.MoveNext，方法写成封闭实例或开放定义时都不去找包装；别的类型上的越权调用照常找。</summary>
    private static void TypeArgument_CallIsNotAnchor(Assertions check)
    {
        foreach (var (own, open) in new[] { (true, false), (true, true), (false, false) })
        {
            var f = CreateAsync();
            var e = f.E;
            var wrapper = e.AddMethod(f.Machine, "Advance", MethodAttributes.Public, e.Void);
            var self = new ArgumentValue(-1, new ByRefRef(f.MachineRef), 64);
            var closed = open ? MethodRef.Open(f.Start) : own ? f.Closed : new MethodRef(f.Start, [], [e.Int32]);
            var argument = new ArgumentValue(0, new ByRefRef(open ? f.T : f.MachineRef), 64);
            var result = Fold(e, f.Start, Body(closed, new ManagedCall(0x11, new ManagedInvocation(Env.Ref(f.MoveNext), argument, [], false), null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)),
                (Env.Ref(wrapper), Body(Env.Ref(wrapper), new ManagedCall(1, new ManagedInvocation(Env.Ref(f.MoveNext), self, [], false), null), new ManagedReturn(2, null))));
            check.Equal(!own, CallTo(result, wrapper) is not null, own ? $"泛型方法调用类型实参自己的方法：不是内联了包装（{(open ? "定义" : "实例")}）" : "类型实参之外的越权调用仍找包装");
            if (own) check.True(CallTo(result, f.MoveNext) is not null, "泛型方法调用类型实参自己的方法：原样保留，不留洞");
        }
    }

    /// <summary>类型实参的公开方法被内联后，留下对它的非虚私有方法的调用：引用类型与值类型都照常找包装。</summary>
    private static void TypeArgument_WrapperStillFolds(Assertions check)
    {
        foreach (var (isValue, isVirtual) in new[] { (false, false), (false, true), (true, false) })
            foreach (var open in new[] { false, true })
            {
                var f = CreateAsync();
                var e = f.E;
                var item = e.AddType(e.App, "App", "Item", TypeAttributes.Public | (isValue ? TypeAttributes.Sealed : TypeAttributes.Class), isValue: isValue);
                var itemRef = Env.Ref(item);
                if (isValue) e.Layouts.Struct(item, itemRef, (e.AddField(item, "id", FieldAttributes.Private, e.Int32), e.Int32, 4, 0));
                TypeRef self = isValue ? new ByRefRef(itemRef) : itemRef, element = open && !isValue ? f.T : itemRef;
                if (!isValue) f.Start.GenericParameters[0].Constraints = [itemRef];
                var init = isVirtual ? e.AddSlotted(item, "Init", MethodAttributes.Family | MethodAttributes.Virtual, 3, e.Void) : e.AddMethod(item, "Init", MethodAttributes.Private, e.Void);
                var publicly = e.AddMethod(item, "Open", MethodAttributes.Public, e.Void);
                var method = open ? MethodRef.Open(f.Start) : new MethodRef(f.Start, [], [itemRef]);
                ManagedValue receiver = new ArgumentValue(0, new ByRefRef(isValue && open ? f.T : element), 64);
                if (!isValue) receiver = new IndirectValue(receiver, element, 64);
                if (isValue && open) continue; // 值类型实例的接收者类型是类型形参时，Open 在它上面写不出来。
                var result = Fold(e, f.Start, Body(method, new ManagedCheck(0x10, new ComparisonValue(Cond.Eq, isValue ? new ConstantValue(1, e.Bool, 1) : receiver, new ConstantValue(0, isValue ? e.Bool : element, isValue ? 1 : 64), e.Bool), Env.Ref(e.NreCtor)),
                    new ManagedCall(0x11, new ManagedInvocation(Env.Ref(init), receiver, [], false), null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)),
                    (Env.Ref(publicly), Body(Env.Ref(publicly), new ManagedCall(1, new ManagedInvocation(Env.Ref(init), new ArgumentValue(-1, self, 64), [], false), null), new ManagedReturn(2, null))));
                check.True(CallTo(result, publicly) is not null, $"类型实参的公开方法被内联：{(isValue ? "值类型" : "引用类型")}{(open ? "的定义" : "的实例")}仍找包装{(isVirtual ? "，直接调用虚方法" : "")}");
            }
    }

    /// <summary>引用类型上的受约束调用：实参求值之后读出引用，判空，再分派；和读到局部、判空、虚调用相同。</summary>
    private static void Constrained_OnReferenceType(Assertions check)
    {
        foreach (var tested in new[] { true, false })
        {
            var e = CreateEnv();
            var node = e.AddType(e.Core, "Core", "Node", TypeAttributes.Public | TypeAttributes.Class);
            var nodeRef = Env.Ref(node);
            var touch = e.AddSlotted(node, "Touch", MethodAttributes.Public | MethodAttributes.Virtual, 1, e.Void);
            var tools = e.AddType(e.Core, "Core", "Tools", TypeAttributes.Public | TypeAttributes.Class);
            var secret = e.AddMethod(tools, "Changed", MethodAttributes.Private | MethodAttributes.Static, e.Void);
            var update = e.AddMethod(tools, "Update", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("field", new ByRefRef(nodeRef)));
            update.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
            var instance = new MethodRef(update, [], [nodeRef]);
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("field", new ByRefRef(nodeRef)));
            var field = new ArgumentValue(0, new ByRefRef(nodeRef), 64);
            var held = Env.Local(1, nodeRef);
            var body = new List<ManagedStatement> { new ManagedAssignment(0x10, held, new IndirectValue(field, nodeRef, 64)) };
            if (tested) body.Add(new ManagedCheck(0x11, new ComparisonValue(Cond.Eq, held, new ConstantValue(0, nodeRef, 64), e.Bool), Env.Ref(e.NreCtor)));
            // 不判空的直接调用不是受约束调用：引用为空时行为不同。
            body.AddRange([new ManagedCall(0x12, new ManagedInvocation(Env.Ref(touch), held, [], tested), null), new ManagedCall(0x13, new ManagedInvocation(Env.Ref(secret), null, [], false), null) { Pending = Denied(0x13) }, new ManagedReturn(0x14, null)]);
            var result = Fold(e, caller, Body(Env.Ref(caller), [.. body]), (instance, Body(instance,
                new ManagedCall(1, new ManagedInvocation(Env.Ref(touch), field, [], true) { Constraint = nodeRef }, null), new ManagedCall(2, new ManagedInvocation(Env.Ref(secret), null, [], false), null), new ManagedReturn(3, null))));
            check.Equal(tested, CallTo(result, update) is { Invocation.Arguments: [var passed] } && (passed is AddressValue { Target: IndirectValue { Address: var place } } ? place : passed).Equals(field), $"引用类型上的受约束调用：{(tested ? "等于读出、判空、虚调用" : "不等于不判空的直接调用")}");
        }
    }

    /// <summary>定义取自值类型的实例时，方法体里写成经约束的接口调用，不再提到见证实例的状态机。</summary>
    private static void Definition_CallsThroughConstraint(Assertions check)
    {
        foreach (var constrained in new[] { true, false })
        {
            var f = CreateAsync();
            if (constrained) f.Start.GenericParameters[0].Constraints = [Env.Ref(f.InterfaceMoveNext.Owner)];
            var witness = f.T with { Binding = new NativeBinding(NativeBindingKind.Aggregate, f.MachineRef) };
            var local = Env.Local(1, witness);
            foreach (var (name, receiver) in new (string, ManagedValue)[] { ("引用", new ArgumentValue(0, new ByRefRef(witness), 64)), ("局部", local) })
            {
                var body = Body(MethodRef.Open(f.Start), new ManagedCall(1, new ManagedInvocation(Env.Ref(f.MoveNext), receiver, [], false), null) { Pending = Denied(1) }, new ManagedReturn(2, null));
                var call = (ManagedCall)Cpp2CS.Recovery.Lowering.ConstrainedReceivers.Run(body, f.E.Types).Blocks[0].Statements[0];
                check.Equal(constrained, call is { Pending: null, Invocation: { Virtual: true, Constraint: GenericParameterRef { Name: "T" }, Receiver.Type: ByRefRef { Element: GenericParameterRef { Name: "T" } } } } && call.Invocation.Method.Method == f.InterfaceMoveNext,
                    $"泛型定义：类型形参的{name}上直接调用实参的方法，{(constrained ? "写成经约束的接口调用" : "没有对应的约束时不变")}");
            }
            if (!constrained) continue;
            // 见证实例的第一个字段是另一个状态机：地址相同，调用的是那个字段的方法。
            var outer = f.E.AddType(f.E.App, "App", "Outer", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
            foreach (var (name, binding) in new (string, NativeBinding?)[] { ("声明类型不是见证实例的类型", new NativeBinding(NativeBindingKind.Aggregate, Env.Ref(outer))), ("不知道见证实例", null) })
                check.True(new ManagedInvocation(Env.Ref(f.MoveNext), new ArgumentValue(0, new ByRefRef(f.T with { Binding = binding }), 64), [], false).ThroughConstraint() is null, $"泛型定义：{name}时不变");
            // 泛型的接口方法：方法实参一并带上，个数对不上时不写。
            var receiverType = new ByRefRef(witness);
            var named = new GenericParameterDef { Name = "U", Position = 0, Attributes = 0 };
            (f.InterfaceMoveNext.GenericParameters, f.MoveNext.GenericParameters) = ([named], [named]);
            check.True(new ManagedInvocation(new MethodRef(f.MoveNext, [], [f.E.Int32]), new ArgumentValue(0, receiverType, 64), [], false).ThroughConstraint() is { Method.MethodArguments: [var passed] } && passed.Equals(f.E.Int32), "泛型定义：受约束调用带上方法的泛型实参");
            f.InterfaceMoveNext.GenericParameters = [];
            check.True(new ManagedInvocation(new MethodRef(f.MoveNext, [], [f.E.Int32]), new ArgumentValue(0, receiverType, 64), [], false).ThroughConstraint() is null, "泛型定义：泛型实参的个数与接口方法对不上时不变");
        }
    }

    private static void Boxed_ComparedWithNull(Assertions check)
    {
        var e = CreateEnv();
        var obj = Env.Ref(e.Obj);
        var helper = e.AddType(e.Core, "Core", "Helper", TypeAttributes.Public | TypeAttributes.Class);
        var secret = e.AddMethod(helper, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("x", e.Int32));
        var use = e.AddMethod(helper, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", e.Int32));
        use.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var holder = e.AddType(e.Core, "Core", "Holder", TypeAttributes.Public | TypeAttributes.Class);
        var count = e.AddField(holder, "Count", FieldAttributes.Public, e.Int32);
        var nullable = e.AddType(e.Core, "System", "Nullable`1", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
        nullable.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var hasValue = e.AddField(nullable, "hasValue", FieldAttributes.Private, e.Bool);
        e.Layouts.Struct(nullable, new DefinitionRef(nullable, [e.Int32]), (hasValue, e.Bool, 1, 0));
        var x = new ArgumentValue(0, e.Int32, 32);
        ManagedValue Zero(TypeRef type) => new ConstantValue(0, type, 64);

        void Case(string name, bool expected, ManagedValue condition)
        {
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", e.Int32));
            var method = new MethodRef(use, [], [e.Int32]);
            var target = new ManagedInvocation(Env.Ref(secret), null, [x], false);
            var result = Fold(e, caller, Body(Env.Ref(caller), new ManagedCall(0x11, target, null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)),
                (method, Body(method, new ManagedCheck(0, condition, Env.Ref(e.NreCtor)), new ManagedCall(1, target, null), new ManagedReturn(2, null))));
            check.Equal(expected, CallTo(result, use) is not null, "装箱后与空比较：" + name);
        }
        ComparisonValue Compare(ManagedValue left, ManagedValue right, Cond condition = Cond.Eq) => new(condition, left, right, e.Bool);
        Case("值类型装箱后不是空", true, Compare(new BoxValue(x, e.Int32, obj), Zero(obj)));
        Case("空写在左边", true, Compare(Zero(obj), new BoxValue(x, e.Int32, obj)));
        Case("不等于空恒成立", false, Compare(new BoxValue(x, e.Int32, obj), Zero(obj), Cond.Ne));
        Case("只处理相等与不等", false, Compare(new BoxValue(x, e.Int32, obj), Zero(obj), Cond.Ugt));
        Case("Nullable 装箱后可能是空", false, Compare(new BoxValue(new ConstantValue(0, new DefinitionRef(nullable, [e.Int32]), 0), new DefinitionRef(nullable, [e.Int32]), obj), Zero(obj)));
        Case("操作数仍要求值，它可能抛出", false, Compare(new BoxValue(new FieldValue(Zero(Env.Ref(holder)), Env.Ref(count), e.Int32, 32), e.Int32, obj), Zero(obj)));
        Case("与非空对象比较不定", false, Compare(new BoxValue(x, e.Int32, obj), new StringValue("s", e.Types.String)));

        // 装箱得到的对象是否已知非空：模板对它判空，调用方没有判空。装箱在证明的这一段之前，或两侧各有一次。
        void NonNull(string name, bool expected, TypeRef boxed, bool inside)
        {
            var show = e.AddMethod(helper, "Show", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("o", obj));
            var wrap = e.AddMethod(helper, "Wrap", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("v", inside ? boxed : obj));
            wrap.GenericParameters = use.GenericParameters;
            var method = new MethodRef(wrap, [], [e.Int32]);
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("v", boxed));
            var (mine, own) = (Env.Local(1, obj), Env.Local(2, obj));
            var width = e.Types.ValueWidth(boxed);
            ManagedValue taken = inside ? own : new ArgumentValue(0, obj, 64);
            var template = new List<ManagedStatement> { new ManagedCheck(1, Compare(taken, Zero(obj)), Env.Ref(e.NreCtor)), new ManagedCall(2, new ManagedInvocation(Env.Ref(show), null, [taken], false), null), new ManagedReturn(3, null) };
            if (inside) template.Insert(0, new ManagedAssignment(0, own, new BoxValue(new ArgumentValue(0, boxed, width), boxed, obj)));
            var result = Fold(e, caller, Body(Env.Ref(caller), new ManagedAssignment(0x10, mine, new BoxValue(new ArgumentValue(0, boxed, width), boxed, obj)),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(show), null, [mine], false), null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)), (method, Body(method, [.. template])));
            check.Equal(expected, CallTo(result, wrap) is not null, $"装箱的结果：{name}（{(inside ? "两侧各装箱一次" : "先装箱再进入这一段")}）");
        }
        foreach (var inside in new[] { false, true })
        {
            NonNull("值类型装箱得到新对象，非空", true, e.Int32, inside);
            NonNull("Nullable 装箱可能得到空引用", false, new DefinitionRef(nullable, [e.Int32]), inside);
            NonNull("类型形参装箱可能得到空引用", false, new GenericParameterRef("T", false, 0), inside);
        }
    }

    /// <summary>类型形参的相等比较代入值类型后，仍是装箱后的引用比较。</summary>
    private static void Instantiate_ComparesBoxed(Assertions check)
    {
        var f = CreateAsync();
        var e = f.E;
        var open = MethodRef.Open(f.Start);
        var use = f.T;
        ComparisonValue Mapped(TypeRef parameter, ManagedValue right, TypeRef actual, Cond condition = Cond.Eq)
        {
            var left = new IndirectValue(new ArgumentValue(0, new ByRefRef(parameter), 64), parameter, 64);
            var body = ManagedTypeMap.Instantiate(Body(open, new ManagedCheck(0, new ComparisonValue(condition, left, right, e.Bool), Env.Ref(e.NreCtor)), new ManagedReturn(1, null)), new MethodRef(f.Start, [], [actual]), e.Types);
            return (ComparisonValue)((ManagedCheck)body.Blocks[0].Statements[0]).Condition;
        }
        ManagedValue Null(TypeRef type) => new ConstantValue(0, type, 64);
        foreach (var condition in new[] { Cond.Eq, Cond.Ne })
            check.True(Mapped(use, Null(use), f.MachineRef, condition) is { Left: BoxValue { Boxed: var boxed }, Right: ConstantValue { Bits: 0, Width: 64, Type: var zero } } && boxed.Equals(f.MachineRef) && zero.Equals(e.Types.Object),
                $"代入比较：结构体装箱后与空引用比较（{condition}）");
        check.True(Mapped(use, Null(use), f.MachineRef, Cond.Ugt) is { Left: IndirectValue, Right: ConstantValue }, "代入比较：写出时只有相等与不等装箱，其他比较不变");
        check.True(Mapped(use, Null(use), e.Types.String) is { Left: IndirectValue, Right: ConstantValue }, "代入比较：代入引用类型时不装箱");
        var scalar = new GenericParameterRef("T", true, 0) { Parameter = f.Start.GenericParameters[0], Binding = new NativeBinding(NativeBindingKind.Scalar, e.Int32) };
        check.True(Mapped(scalar, Null(scalar), e.Int32) is { Left: IndirectValue, Right: ConstantValue }, "代入比较：标量实例比较的是值，不装箱");
        check.True(Mapped(use, new ArgumentValue(1, e.Types.Object, 64), f.MachineRef) is { Left: BoxValue, Right: ArgumentValue }, "代入比较：另一侧已是对象时只装箱类型形参的一侧");
        check.True(ManagedTypeMap.Instantiate(Body(open, new ManagedCheck(0, new ComparisonValue(Cond.Eq, new ArgumentValue(1, e.Int32, 32), new ConstantValue(0, e.Int32, 32), e.Bool), Env.Ref(e.NreCtor))), f.Closed, e.Types)
            .Blocks[0].Statements[0] is ManagedCheck { Condition: ComparisonValue { Left: ArgumentValue } }, "代入比较：与类型形参无关的比较不变");
    }

    /// <summary>传给 ref 形参的地址：结构体与它开头的字段地址相同，形参类型说明要的是哪一个。</summary>
    private static void Address_LeadingField(Assertions check)
    {
        void Case(string name, bool expected, int runnerOffset = 0, bool twin = false, bool nested = false, bool scalar = false)
        {
            var e = CreateEnv();
            var obj = Env.Ref(e.Obj);
            var builder = e.AddType(e.Core, "Core", "Builder", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
            var builderRef = Env.Ref(builder);
            var inner = e.AddType(e.Core, "Core", "Inner", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
            var value = e.AddField(inner, "value", FieldAttributes.Private, obj);
            e.Layouts.Struct(inner, Env.Ref(inner), (value, obj, 8, 0));
            var runner = e.AddField(builder, "runner", FieldAttributes.Private, nested ? Env.Ref(inner) : obj);
            var second = e.AddField(builder, "second", FieldAttributes.Private, twin ? obj : e.Int32);
            e.Layouts.Struct(builder, builderRef, (runner, runner.Type, 8, runnerOffset), (second, second.Type, twin ? 8 : 4, twin ? 0 : 8 - runnerOffset));
            var element = scalar ? e.Int32 : (TypeRef)obj;
            var secret = e.AddMethod(builder, "Register", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("target", new ByRefRef(element)));
            var use = e.AddMethod(builder, "Use", MethodAttributes.Public, e.Void);
            var holder = e.AddType(e.App, "App", "Holder", TypeAttributes.Public | TypeAttributes.Class);
            var field = e.AddField(holder, "builder", FieldAttributes.Public, builderRef);
            var caller = e.AddMethod(holder, "Run", MethodAttributes.Public, e.Void);
            var location = new FieldValue(new ArgumentValue(-1, Env.Ref(holder), 64), Env.Ref(field), builderRef, 0);
            ManagedValue passed = new FieldValue(location, Env.Ref(runner), runner.Type, nested ? 0 : 64);
            if (nested) passed = new FieldValue(passed, Env.Ref(value), obj, 64);
            var result = Fold(e, caller, Body(Env.Ref(caller),
                new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [new AddressValue(passed)], false), null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)),
                (Env.Ref(use), Body(Env.Ref(use), new ManagedCall(1, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(-1, new ByRefRef(builderRef), 64)], false), null), new ManagedReturn(2, null))));
            check.Equal(expected, CallTo(result, use) is not null, "传给 ref 形参的地址：" + name);
        }
        Case("结构体的地址就是它开头字段的地址", true);
        Case("开头的字段可以再嵌套", true, nested: true);
        Case("字段不在开头时不是同一个地址", false, runnerOffset: 8);
        Case("形参要的类型不是开头字段的类型", false, scalar: true);
        Case("开头有两个同类型的字段时不选", false, twin: true);

        // 基元的布局里也有一个同类型的字段，它不是结构体，不往里取。
        var env = CreateEnv();
        var m = env.AddField(env.Int32.Definition, "m_value", FieldAttributes.Private, env.Int32);
        env.Layouts.Struct(env.Int32.Definition, env.Int32, (m, env.Int32, 4, 0));
        var counter = env.AddType(env.Core, "Core", "Counter", TypeAttributes.Public | TypeAttributes.Class);
        var reference = new ByRefRef(env.Int32);
        var add = env.AddMethod(counter, "AddCore", MethodAttributes.Private | MethodAttributes.Static, env.Void, ("target", reference));
        var shared = env.AddMethod(counter, "Add", MethodAttributes.Public | MethodAttributes.Static, env.Void, ("target", reference));
        var run = env.AddMethod(env.AddType(env.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, env.Void);
        var count = Env.Local(1, env.Int32);
        var folded = Fold(env, run, Body(Env.Ref(run), new ManagedAssignment(0x10, count, new ConstantValue(1, env.Int32, 32)),
            new ManagedCall(0x11, new ManagedInvocation(Env.Ref(add), null, [new AddressValue(count)], false), null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)),
            (Env.Ref(shared), Body(Env.Ref(shared), new ManagedCall(1, new ManagedInvocation(Env.Ref(add), null, [new ArgumentValue(0, reference, 64)], false), null), new ManagedReturn(2, null))));
        check.True(CallTo(folded, shared) is not null, "传给 ref 形参的地址：基元不当作结构体");
    }

    /// <summary>写出的调用自己会触发声明类型的类初始化，原代码没有这次初始化时不能折回。</summary>
    private static void Call_InitializesItsClass(Assertions check)
    {
        void Case(string name, bool expected, bool constructor = true, bool initialized = false, bool isValue = true, bool isStatic = false, bool result = false, double version = 31, bool precise = false)
        {
            var e = CreateEnv(version);
            var token = e.AddType(e.Core, "Core", "Token", TypeAttributes.Public | (precise ? 0 : TypeAttributes.BeforeFieldInit) | (isValue ? TypeAttributes.Sealed : TypeAttributes.Class), isValue: isValue);
            var tokenRef = Env.Ref(token);
            if (isValue) e.Layouts.Struct(token, tokenRef, (e.AddField(token, "id", FieldAttributes.Private, e.Int32), e.Int32, 4, 0));
            if (constructor) e.AddMethod(token, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
            var secret = e.AddMethod(e.AddType(e.Core, "Core", "Helper", TypeAttributes.Public | TypeAttributes.Class), "Secret", MethodAttributes.Private | MethodAttributes.Static, result ? e.Int32 : e.Void);
            var use = e.AddMethod(token, "Use", MethodAttributes.Public | (isStatic ? MethodAttributes.Static : 0), result ? e.Int32 : e.Void);
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, result ? e.Int32 : e.Void,
                ("t", isValue ? new ByRefRef(tokenRef) : tokenRef));
            // 引用类型的实例方法自己不触发，值类型的接收者没有出现在方法体里，写回时取不到，所以让方法体提到它。
            ManagedStatement[] Calls(ulong at, ManagedValue? self, PendingAccess? pending)
            {
                var value = result ? Env.Local((int)at, e.Int32) : null;
                var touch = self is { Type: ByRefRef } ? new ManagedStatement[] { new ManagedStore(at, new IndirectValue(self, tokenRef), new ComposedValue(tokenRef, [])) } : [];
                return [.. touch, new ManagedCall(at + 1, new ManagedInvocation(Env.Ref(secret), null, [], false), value) { Pending = pending }, new ManagedReturn(at + 2, value)];
            }
            var body = new List<ManagedStatement>(Calls(0x10, isStatic ? null : new ArgumentValue(0, isValue ? new ByRefRef(tokenRef) : tokenRef, 64), Denied(0x11)));
            if (initialized) body.Insert(0, new ManagedCall(8, new ManagedInvocation(Env.Ref(e.RunCctor), null, [new TypeHandleValue(tokenRef, e.Types.RuntimeTypeHandle, 64)], false), null));
            var folded = Fold(e, caller, Body(Env.Ref(caller), [.. body]), (Env.Ref(use), Body(Env.Ref(use), Calls(1, isStatic ? null : new ArgumentValue(-1, isValue ? new ByRefRef(tokenRef) : tokenRef, 64), null))));
            check.Equal(expected, CallTo(folded, use) is not null, "折回的调用触发类初始化：" + name);
        }
        Case("值类型的实例方法，原代码没有初始化", false);
        Case("值类型的实例方法，原代码先初始化过", true, initialized: true);
        Case("没有静态构造函数时没有初始化", true, constructor: false);
        Case("值类型的实例方法，元数据 v29 的生成器不插检查", true, version: 29);
        Case("没有 beforefieldinit 的值类型，元数据 v29 上仍要求初始化", false, version: 29, precise: true);
        Case("静态方法，与版本无关", false, isValue: false, isStatic: true, version: 29);
        Case("静态方法，原代码没有初始化", false, isValue: false, isStatic: true);
        Case("静态方法，原代码先初始化过", true, isValue: false, isStatic: true, initialized: true);
        Case("有返回值的静态方法，原代码没有初始化", false, isValue: false, isStatic: true, result: true);

        // 下降时，紧随其后、自己会触发的操作吸收了原代码的初始化检查：按区域里第一个有副作用的操作判断。
        void Absorbed(string name, bool expected, Func<Env, DefinitionRef, ManagedValue, ManagedValue?, bool, ManagedStatement[]> statements)
        {
            var e = CreateEnv();
            var token = e.AddType(e.Core, "Core", "Token", TypeAttributes.Public | TypeAttributes.BeforeFieldInit | TypeAttributes.Sealed, isValue: true);
            var tokenRef = Env.Ref(token);
            e.Layouts.Struct(token, tokenRef, (e.AddField(token, "id", FieldAttributes.Private, e.Int32), e.Int32, 4, 0));
            e.AddField(token, "shared", FieldAttributes.Private | FieldAttributes.Static, e.Int32);
            e.AddMethod(token, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
            e.AddMethod(token, "Hidden", MethodAttributes.Private, e.Void);
            var other = e.AddType(e.Core, "Core", "Helper", TypeAttributes.Public | TypeAttributes.Class);
            e.AddMethod(other, "Log", MethodAttributes.Public | MethodAttributes.Static, e.Void);
            e.AddMethod(other, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void);
            e.AddField(other, "Count", FieldAttributes.Public | FieldAttributes.Static, e.Int32);
            var use = e.AddMethod(token, "Use", MethodAttributes.Public, e.Void);
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("t", new ByRefRef(tokenRef)));
            var folded = Fold(e, caller, Body(Env.Ref(caller), statements(e, tokenRef, new ArgumentValue(0, new ByRefRef(tokenRef), 64), Env.Local(1, e.Int32), true)),
                (Env.Ref(use), Body(Env.Ref(use), statements(e, tokenRef, new ArgumentValue(-1, new ByRefRef(tokenRef), 64), Env.Local(1, e.Int32), false))));
            check.Equal(expected, CallTo(folded, use) is not null, "折回的调用触发类初始化：" + name);
        }
        static MethodRef Named(DefinitionRef type, string name) => Env.Ref(type.Definition.Methods.Single(m => m.Name == name));
        static DefinitionRef Helper(Env e) => Env.Ref(e.AllTypes.Single(t => t.Name == "Helper"));
        static StaticFieldValue Static(Env e, DefinitionRef type, string name, bool pending) =>
            new(Env.Ref(type.Definition.Fields.Single(f => f.Name == name)), e.Int32, 32) { Pending = pending ? Denied(0) : null };
        static ManagedCall Do(ulong at, MethodRef method, ManagedValue? self = null, bool pending = false) => new(at, new ManagedInvocation(method, self, [], false), null) { Pending = pending ? Denied(at) : null };
        // 方法体都提到接收者，写回时才取得到它。
        static ManagedStatement Touch(Env e, ulong at, ManagedValue self, DefinitionRef type) => new ManagedStore(at, new IndirectValue(self, type), new ComposedValue(type, []));
        Absorbed("第一个操作读声明类型自己的静态字段", true, (e, type, self, local, pending) =>
            [new ManagedAssignment(1, (LocalValue)local!, Static(e, type, "shared", pending)), Touch(e, 2, self, type), new ManagedStore(3, Static(e, Helper(e), "Count", false), local!), new ManagedReturn(4, null)]);
        Absorbed("第一个操作写声明类型自己的静态字段", true, (e, type, self, _, pending) =>
            [new ManagedStore(1, Static(e, type, "shared", pending), new ConstantValue(1, e.Int32, 32)), Touch(e, 2, self, type), new ManagedReturn(4, null)]);
        Absorbed("第一个操作调用声明类型的私有实例方法", true, (e, type, self, _, pending) =>
            [Do(1, Named(type, "Hidden"), self, pending), Touch(e, 2, self, type), new ManagedReturn(4, null)]);
        Absorbed("先有别的调用，之后才读静态字段", false, (e, type, self, local, pending) =>
            [Do(1, Named(Helper(e), "Log")), new ManagedAssignment(2, (LocalValue)local!, Static(e, type, "shared", pending)), Touch(e, 3, self, type), new ManagedStore(4, Static(e, Helper(e), "Count", false), local!), new ManagedReturn(5, null)]);
        Absorbed("先写过别的存储，之后才读静态字段", false, (e, type, self, local, pending) =>
            [Touch(e, 1, self, type), new ManagedAssignment(2, (LocalValue)local!, Static(e, type, "shared", pending)), new ManagedStore(4, Static(e, Helper(e), "Count", false), local!), new ManagedReturn(5, null)]);
        Absorbed("静态字段在中间初始化，待证的调用在它后面", false, (e, type, self, local, pending) =>
            [Do(1, Named(Helper(e), "Log")), new ManagedAssignment(2, (LocalValue)local!, Static(e, type, "shared", false) with { Pending = null }), Do(3, Named(Helper(e), "Secret"), null, pending), Touch(e, 4, self, type), new ManagedStore(5, Static(e, Helper(e), "Count", false), local!), new ManagedReturn(6, null)]);
        First_EffectInitializes(check);
        Accessor_InitializesItsClass(check);
    }

    /// <summary>
    /// 值类型的访问器也在调用点触发声明类型的初始化。读出的值先存着、检查和使用都在后面时，读取处不是原来的调用，写成访问器会让静态构造提前运行。
    /// </summary>
    private static void Accessor_InitializesItsClass(Assertions check)
    {
        void Case(string name, bool expected, string order, bool constructor = true, double version = 31, bool startup = false)
        {
            var e = CreateEnv(version);
            var token = e.AddType(e.Core, "Core", "Token", TypeAttributes.Public | TypeAttributes.BeforeFieldInit | TypeAttributes.Sealed, isValue: true);
            var (tokenRef, id) = (Env.Ref(token), e.AddField(token, "id", FieldAttributes.Private, e.Int32));
            e.Layouts.Struct(token, tokenRef, (id, e.Int32, 4, 0));
            var shared = e.AddField(token, "Shared", FieldAttributes.Public | FieldAttributes.Static, e.Int32);
            if (constructor) e.AddMethod(token, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
            if (startup)
                token.CustomAttributes = [new CustomAttributeDef(e.AddMethod(e.AddType(e.Core, "Unity.IL2CPP.CompilerServices", "Il2CppEagerStaticClassConstructionAttribute", TypeAttributes.Class), ".ctor", MethodAttributes.Public, e.Void), [], [], [])];
            var log = e.AddMethod(e.AddType(e.Core, "Core", "Helper", TypeAttributes.Public | TypeAttributes.Class), "Log", MethodAttributes.Public | MethodAttributes.Static, e.Void);
            var get = e.AddMethod(token, "get_Id", MethodAttributes.Public, e.Int32);
            var self = new ByRefRef(tokenRef);
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("t", self));
            FieldValue Id(int argument, PendingAccess? pending) => new(new IndirectValue(new ArgumentValue(argument, self, 64), tokenRef), Env.Ref(id), e.Int32, 32) { Pending = pending };
            var (value, other) = (Env.Local(1, e.Int32), Env.Local(2, e.Int32));
            // 读：读字段；查：初始化检查；调：别的调用；静：读声明类型的静态字段。
            var statements = order.Select((step, i) => (ManagedStatement)(step switch
            {
                '读' => new ManagedAssignment((ulong)i, value, Id(0, Denied((ulong)i))),
                '查' => new ManagedCall((ulong)i, new ManagedInvocation(Env.Ref(e.RunCctor), null, [new TypeHandleValue(tokenRef, e.Types.RuntimeTypeHandle, 64)], false), null),
                '调' => new ManagedCall((ulong)i, new ManagedInvocation(Env.Ref(log), null, [], false), null),
                '静' => new ManagedAssignment((ulong)i, other, new StaticFieldValue(Env.Ref(shared), e.Int32, 32)),
                _ => throw new ArgumentOutOfRangeException(nameof(order)),
            })).Append(new ManagedReturn(9, value)).ToArray();
            var folded = Fold(e, caller, Body(Env.Ref(caller), statements), (Env.Ref(get), Body(Env.Ref(get), new ManagedReturn(1, Id(-1, null)))));
            var used = folded.Body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).Any(v => v is FieldValue { Accessor: not null, Pending: null } or StaticCallValue { Method.Method.Name: "get_Id" })
                || CallTo(folded, get) is not null;
            check.Equal(expected, used, "值类型的访问器触发类初始化：" + name);
            check.Equal(expected, folded.Holes.Count == 0, "值类型的访问器触发类初始化，写不成时留洞：" + name);
        }
        Case("读取之前没有初始化", false, "读");
        Case("先读出来存着，检查在后面", false, "读调查");
        Case("读取排到了检查前面，中间没有别的", true, "读查调");
        Case("读取之前检查过", true, "查读");
        Case("检查过，中间隔着别的调用", true, "查调读");
        Case("紧接着读声明类型的静态字段，自己触发", true, "读静");
        Case("先有别的调用，才读静态字段", false, "读调静");
        Case("没有静态构造函数", true, "读", constructor: false);
        Case("元数据 v29 的生成器不插检查", true, "读", version: 29);
        Case("启动时就构造的类型", true, "读", startup: true);
        Argument_InitializesItsClass(check);
    }

    /// <summary>折回的调用要把字段读取写成实参：值类型的访问器在区域起点触发类初始化，原来那里没有这次初始化时写不成。</summary>
    private static void Argument_InitializesItsClass(Assertions check)
    {
        void Case(string name, bool expected, bool initialized = false, bool constructor = true)
        {
            var e = CreateEnv();
            var token = e.AddType(e.Core, "Core", "Token", TypeAttributes.Public | TypeAttributes.BeforeFieldInit | TypeAttributes.Sealed, isValue: true);
            var (tokenRef, id) = (Env.Ref(token), e.AddField(token, "id", FieldAttributes.Private, e.Int32));
            e.Layouts.Struct(token, tokenRef, (id, e.Int32, 4, 0));
            if (constructor) e.AddMethod(token, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
            var get = e.AddMethod(token, "get_Id", MethodAttributes.Public, e.Int32);
            var helper = e.AddType(e.Core, "Core", "Helper", TypeAttributes.Public | TypeAttributes.Class);
            var secret = e.AddMethod(helper, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("value", e.Int32));
            var use = e.AddMethod(helper, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("value", e.Int32));
            var self = new ByRefRef(tokenRef);
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("t", self));
            FieldValue Id(int argument, PendingAccess? pending) => new(new IndirectValue(new ArgumentValue(argument, self, 64), tokenRef), Env.Ref(id), e.Int32, 32) { Pending = pending };
            ManagedCall Secret(ulong at, ManagedValue value, bool pending) => new(at, new ManagedInvocation(Env.Ref(secret), null, [value], false), null) { Pending = pending ? Denied(at) : null };
            List<ManagedStatement> body = [Secret(0x10, Id(0, Denied(0x10)), true), new ManagedReturn(0x11, null)];
            if (initialized) body.Insert(0, new ManagedCall(8, new ManagedInvocation(Env.Ref(e.RunCctor), null, [new TypeHandleValue(tokenRef, e.Types.RuntimeTypeHandle, 64)], false), null));
            var folded = Fold(e, caller, Body(Env.Ref(caller), [.. body]), (Env.Ref(get), Body(Env.Ref(get), new ManagedReturn(1, Id(-1, null)))),
                (Env.Ref(use), Body(Env.Ref(use), Secret(1, new ArgumentValue(0, e.Int32, 32), false), new ManagedReturn(2, null))));
            check.Equal(expected, CallTo(folded, use) is { Invocation.Arguments: [FieldValue { Accessor.Method: { } accessor }] } && accessor.Method == get, "折回时写成实参的访问器触发类初始化：" + name);
        }
        Case("区域起点没有初始化", false);
        Case("区域起点已经初始化", true, initialized: true);
        Case("没有静态构造函数", true, constructor: false);
    }

    /// <summary>每条路径上第一个有副作用的操作是否自己触发某个类型的初始化。</summary>
    private static void First_EffectInitializes(Assertions check)
    {
        var e = CreateEnv();
        var token = e.AddType(e.Core, "Core", "Token", TypeAttributes.Public | TypeAttributes.BeforeFieldInit | TypeAttributes.Sealed, isValue: true);
        var other = e.AddType(e.Core, "Core", "Other", TypeAttributes.Public | TypeAttributes.BeforeFieldInit | TypeAttributes.Class);
        var twin = e.AddType(e.Core, "Core", "Twin", TypeAttributes.Public | TypeAttributes.BeforeFieldInit | TypeAttributes.Sealed, isValue: true);
        e.Layouts.Struct(twin, Env.Ref(twin), (e.AddField(twin, "id", FieldAttributes.Private, e.Int32), e.Int32, 4, 0));
        foreach (var type in new[] { token, other, twin }) e.AddMethod(type, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, e.Void);
        e.Layouts.Struct(token, Env.Ref(token), (e.AddField(token, "id", FieldAttributes.Private, e.Int32), e.Int32, 4, 0));
        StaticFieldValue Static(TypeDef owner) => new(Env.Ref(owner.Fields.FirstOrDefault(f => f.IsStatic) ?? e.AddField(owner, "shared", FieldAttributes.Public | FieldAttributes.Static, e.Int32)), e.Int32, 32);
        var ask = e.AddMethod(other, "Ask", MethodAttributes.Public, e.Int32);
        var asked = e.AddMethod(token, "Ask", MethodAttributes.Public, e.Int32);
        var (local, flag) = (Env.Local(1, e.Int32), Env.Local(2, e.Bool));
        var obj = Env.Ref(e.Obj);
        var place = new ArgumentValue(0, new ByRefRef(e.Int32), 64);
        var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("p", new ByRefRef(e.Int32)));
        void Case(string name, bool expected, ManagedStatement[][] blocks, params TypeDef[] initialized) => CaseIn(31, name, expected, blocks, initialized);
        void CaseIn(double version, string name, bool expected, ManagedStatement[][] blocks, params TypeDef[] initialized)
        {
            var body = new ManagedBody(Env.Ref(caller), [.. blocks.Select((b, i) => new ManagedBlock((ulong)i * 0x10, b))]);
            check.Equal(expected, Cpp2CS.Recovery.Inlining.Program.Compile(body, e.Types).InitializesFirst(0, 0, Env.Ref(token), initialized.Select(Env.Ref).ToHashSet(), version), "第一个有副作用的操作：" + name);
        }
        ManagedAssignment Set(ManagedValue value) => new(1, local, value);
        ManagedStatement To(int block) => new ManagedJump(8, new((ulong)block * 0x10, []));
        var end = new ManagedReturn(9, null);
        Case("读静态字段", true, [[Set(Static(token)), end]]);
        Case("取静态字段的地址", true, [[new ManagedAssignment(1, Env.Local(3, new ByRefRef(e.Int32)), new AddressValue(Static(token))), end]]);
        Case("读别的内存、改局部之后", true, [[Set(new IndirectValue(place, e.Int32, 32)), Set(Static(token)), end]]);
        Case("改局部结构体的字段之后", true, [[new ManagedStore(1, new FieldValue(Env.Local(5, Env.Ref(token)), Env.Ref(token.Fields.First(f => !f.IsStatic)), e.Int32, 32), new ConstantValue(1, e.Int32, 32)), Set(Static(token)), end]]);
        Case("调用另一个值类型的实例方法", false, [[new ManagedCall(1, new ManagedInvocation(Env.Ref(e.AddMethod(twin, "Ask", MethodAttributes.Public, e.Int32)), new AddressValue(Env.Local(6, Env.Ref(twin))), [], false), local), Set(Static(token)), end]]);
        Case("装箱", true, [[new ManagedAssignment(1, Env.Local(4, obj), new BoxValue(new ComposedValue(Env.Ref(token), []), Env.Ref(token), obj)), end]]);
        Case("装箱别的类型", false, [[new ManagedAssignment(1, Env.Local(4, obj), new BoxValue(local, e.Int32, obj)), Set(Static(token)), end]]);
        Case("表达式里调用它的实例方法", true, [[new ManagedCall(1, new ManagedInvocation(Env.Ref(asked), new AddressValue(Env.Local(5, Env.Ref(token))), [], false), local), end]]);
        CaseIn(29, "表达式里调用它的实例方法，这个版本的生成器不为它插检查", false, [[new ManagedCall(1, new ManagedInvocation(Env.Ref(asked), new AddressValue(Env.Local(5, Env.Ref(token))), [], false), local), end]]);
        Case("调用别的类型的方法", false, [[new ManagedCall(1, new ManagedInvocation(Env.Ref(ask), new ConstantValue(0, Env.Ref(other), 64), [], false), local), Set(Static(token)), end]]);
        Case("先读别的类型的静态字段", false, [[Set(Static(other)), Set(Static(token)), end]]);
        Case("别的类型已经初始化过", true, [[Set(Static(other)), Set(Static(token)), end]], other);
        Case("之前有可能抛出的检查", false, [[new ManagedCheck(0, new ComparisonValue(Cond.Eq, local, new ConstantValue(0, e.Int32, 32), e.Bool), Env.Ref(e.NreCtor)), Set(Static(token)), end]]);
        Case("之前写过内存", false, [[new ManagedStore(0, new IndirectValue(place, e.Int32, 32), new ConstantValue(1, e.Int32, 32)), Set(Static(token)), end]]);
        Case("没有触发就返回", false, [[Set(new ConstantValue(1, e.Int32, 32)), end]]);
        var branch = new ManagedBranch(2, flag, new(0x10, []), new(0x20, []));
        Case("两条分支都触发", true, [[branch], [Set(Static(token)), end], [Set(Static(token)), end]]);
        Case("只有一条分支触发", false, [[branch], [Set(Static(token)), end], [end]]);
        Case("只有另一条分支触发", false, [[branch], [end], [Set(Static(token)), end]]);
        Case("跳转之后触发", true, [[To(1)], [Set(Static(token)), end]]);
        Case("循环之后触发", true, [[branch], [To(0)], [Set(Static(token)), end]]);
    }

    /// <summary>局部在区域里写好后第一次把地址交出：调用之前先写好它。</summary>
    private static void Local_WrittenBeforeHandOver(Assertions check)
    {
        void Case(string name, bool expected, bool handler = false, bool differs = false, bool exposed = false, bool unchanged = false, bool constructed = false, bool whole = true)
        {
            var e = CreateEnv();
            var obj = Env.Ref(e.Obj);
            var inner = e.AddType(e.Core, "Core", "Inner", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
            var innerRef = Env.Ref(inner);
            var source = e.AddField(inner, "source", FieldAttributes.Private, obj);
            e.Layouts.Struct(inner, innerRef, (source, obj, 8, 0));
            var token = e.AddType(e.Core, "Core", "Token", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
            var tokenRef = Env.Ref(token);
            var part = e.AddField(token, "part", constructed ? FieldAttributes.Private : FieldAttributes.Public, innerRef);
            e.Layouts.Struct(token, tokenRef, (part, innerRef, 8, 0));
            // 字段不可访问时经构造函数写回：构造函数收整个内层结构体，或只收它里面的那个字段。
            var constructor = e.AddMethod(token, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, e.Void, ("v", whole ? innerRef : obj));
            ManagedValue own = new FieldValue(new ArgumentValue(-1, new ByRefRef(tokenRef), 64), Env.Ref(part), innerRef, 0);
            var construct = Body(Env.Ref(constructor), new ManagedStore(0, whole ? own : new FieldValue(own, Env.Ref(source), obj, 64), new ArgumentValue(0, whole ? innerRef : obj, whole ? 0 : 64)), new ManagedReturn(1, null));
            var helper = e.AddType(e.Core, "Core", "Helper", TypeAttributes.Public | TypeAttributes.Class);
            var secret = e.AddMethod(helper, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("t", new ByRefRef(tokenRef)));
            var ready = e.AddMethod(helper, "Ready", MethodAttributes.Public | MethodAttributes.Static, e.Bool);
            var save = e.AddMethod(helper, "Save", MethodAttributes.Public | MethodAttributes.Static, new PointerRef(tokenRef), ("t", new ByRefRef(tokenRef)));
            var use = e.AddMethod(helper, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("t", new ByRefRef(tokenRef)));
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("a", innerRef), ("b", innerRef));
            var (local, flag, seen) = (Env.Local(1, tokenRef), Env.Local(2, e.Bool), Env.Local(3, tokenRef));
            var error = Env.Local(4, obj);
            ManagedStore Write(int argument) => new(0x20, new FieldValue(local, Env.Ref(part), innerRef, 0), new ArgumentValue(argument, innerRef, 0));
            var pass = new ManagedCall(0x30, new ManagedInvocation(Env.Ref(secret), null, [new AddressValue(local)], false), null) { Pending = Denied(0x30) };
            var before = new List<ManagedStatement> { new ManagedAssignment(8, local, new ComposedValue(tokenRef, [])) };
            if (unchanged) before.Add(Write(0));
            if (exposed) before.Add(new ManagedCall(9, new ManagedInvocation(Env.Ref(save), null, [new AddressValue(local)], false), null));
            var ask = new ManagedCall(0x11, new ManagedInvocation(Env.Ref(ready), null, [], false), flag);
            var branch = new ManagedBranch(0x12, flag, new(0x20, []), new(0x28, []));
            ManagedStatement[] Side(int argument) => unchanged ? [new ManagedJump(0x22, new(0x30, []))] : [Write(argument), new ManagedJump(0x22, new(0x30, []))];
            var blocks = new List<ManagedBlock>
            {
                new(0, [.. before, new ManagedJump(0xf, new(0x10, []))]), new(0x10, [ask, branch]), new(0x20, Side(0)), new(0x28, Side(differs ? 1 : 0)), new(0x30, [pass, new ManagedReturn(0x31, null)]),
            };
            var body = new ManagedBody(Env.Ref(caller), blocks);
            if (handler)
                body = body with
                {
                    Blocks = [.. blocks, new(0x40, [new ManagedAssignment(0x40, seen, local), new ManagedCall(0x41, new ManagedInvocation(Env.Ref(save), null, [new AddressValue(seen)], false), null), new ManagedReturn(0x42, null)])],
                    Regions = [new ManagedRegion([0x10, 0x20, 0x28, 0x30], 0x40, [0x40], error, ManagedRegionKind.Catch)],
                };
            // 原代码先问 Ready，再把写好的局部交出；两条分支只是为了让写入落在第一个事件之后。
            var template = new ManagedBody(Env.Ref(use), [new(0, [new ManagedCall(1, new ManagedInvocation(Env.Ref(ready), null, [], false), Env.Local(5, e.Bool)),
                new ManagedCall(2, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, new ByRefRef(tokenRef), 64)], false), null), new ManagedReturn(3, null)])]);
            var result = constructed ? Fold(e, caller, body, (Env.Ref(use), template), (Env.Ref(constructor), construct)) : Fold(e, caller, body, (Env.Ref(use), template));
            var statements = result.Body.Blocks.SelectMany(b => b.Statements).ToList();
            var at = statements.FindIndex(s => s is ManagedCall c && c.Invocation.Method.Method == use);
            check.Equal(expected, at >= 0, "交出前写好的局部：" + name);
            if (expected && !unchanged) check.True(at > 0 && statements[at - 1] is ManagedAssignment { Value: ComposedValue { Leaves: [{ Value: ArgumentValue { Index: 0 } }] } or NewObjectValue { Arguments: [ArgumentValue { Index: 0 }] } } written
                && written.Target.Equals(local), "交出前写好的局部：" + name + "，写在调用之前");
            if (expected && unchanged) check.True(!statements.Skip(1).Any(s => s is ManagedAssignment a && a.Target.Equals(local)), "交出前写好的局部：" + name + "，不重复写");
        }
        Case("整个内层结构体来自调用方的值", true);
        Case("内层结构体整个交给构造函数", true, constructed: true);
        Case("构造函数要的是内层结构体里不可访问的字段", false, constructed: true, whole: false);
        Case("入口处已经写好", true, unchanged: true);
        Case("途中的调用抛出时处理块会读到它", false, handler: true);
        Case("各路径写的内容不同", false, differs: true);
        Case("地址早已交出，途中的调用看得到它", false, exposed: true);

        // 模板只经引用读内容，这一段里没有把地址交出去：不需要提前写。
        var env = CreateEnv();
        var text = Env.Ref(env.Obj);
        var cell = env.AddType(env.Core, "Core", "Cell", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
        var held = env.AddField(cell, "held", FieldAttributes.Public, text);
        env.Layouts.Struct(cell, Env.Ref(cell), (held, text, 8, 0));
        var tools = env.AddType(env.Core, "Core", "Tools", TypeAttributes.Public | TypeAttributes.Class);
        var show = env.AddMethod(tools, "ShowCore", MethodAttributes.Private | MethodAttributes.Static, env.Void, ("o", text));
        var peek = env.AddMethod(tools, "Peek", MethodAttributes.Public | MethodAttributes.Static, env.Void, ("c", new ByRefRef(Env.Ref(cell))));
        var run = env.AddMethod(env.AddType(env.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, env.Void, ("c", Env.Ref(cell)));
        var own = Env.Local(1, Env.Ref(cell));
        var peeked = Fold(env, run, Body(Env.Ref(run), new ManagedStore(0x10, own, new ArgumentValue(0, Env.Ref(cell), 0)),
            new ManagedCall(0x11, new ManagedInvocation(Env.Ref(show), null, [new FieldValue(own, Env.Ref(held), text, 64)], false), null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)),
            (Env.Ref(peek), Body(Env.Ref(peek), new ManagedCall(1, new ManagedInvocation(Env.Ref(show), null, [new FieldValue(new ArgumentValue(0, new ByRefRef(Env.Ref(cell)), 64), Env.Ref(held), text, 64)], false), null), new ManagedReturn(2, null))));
        check.True(CallTo(peeked, peek) is not null, "交出前写好的局部：模板只经引用读内容时照常折回");
    }

    /// <summary>交出时的内容由谁写：模板自己写的不提前写，模板交出之后才写的照常提前写；两个形参是同一个局部时只写一次；之前可能交出过时不提前写。</summary>
    private static void Local_WrittenByTemplate(Assertions check)
    {
        void Case(string name, int? written, Func<ManagedValue, ManagedStatement[]> middle, Func<ManagedValue, ManagedStatement[]>? last = null, bool twice = false, ulong saved = 0, bool asks = true, int kept = 1)
        {
            var e = CreateEnv();
            var reference = new ByRefRef(e.Int32);
            var helper = e.AddType(e.Core, "Core", "Helper", TypeAttributes.Public | TypeAttributes.Class);
            (string, TypeRef)[] parameters = twice ? [("a", reference), ("b", reference)] : [("a", reference)];
            var secret = e.AddMethod(helper, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, parameters);
            var ready = e.AddMethod(helper, "Ready", MethodAttributes.Public | MethodAttributes.Static, e.Void);
            var save = e.AddMethod(helper, "Save", MethodAttributes.Public | MethodAttributes.Static, new PointerRef(e.Void), ("a", reference));
            var use = e.AddMethod(helper, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, parameters);
            var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Int32, ("n", e.Int32));
            var local = Env.Local(1, e.Int32);
            ManagedCall Call(ulong at, MethodDef method, params ManagedValue[] arguments) => new(at, new ManagedInvocation(Env.Ref(method), null, arguments, false), null);
            ManagedValue[] Both(ManagedValue one) => twice ? [one, one] : [one];
            var place = new IndirectValue(new ArgumentValue(0, reference, 64), e.Int32, 32);
            ManagedStatement[] region = [.. asks ? [Call(0x10, ready)] : Array.Empty<ManagedStatement>(), .. middle(local), Call(0x12, secret, Both(new AddressValue(local))) with { Pending = Denied(0x12) }, .. last?.Invoke(local) ?? [], new ManagedReturn(0x14, local)];
            // saved 指出地址在哪个块里交出过；0x30 是到不了处理块的块。
            ManagedStatement[] Saved(ulong block) => saved == block + 1 ? [Call(9, save, new AddressValue(local))] : [];
            var body = saved == 0 ? Body(Env.Ref(caller), [new ManagedAssignment(8, local, new ArgumentValue(0, e.Int32, 32)), .. region])
                : new ManagedBody(Env.Ref(caller), [new(0, [new ManagedAssignment(8, local, new ArgumentValue(0, e.Int32, 32)), .. Saved(0), new ManagedJump(9, new(1, []))]), new(1, [Call(9, ready), .. Saved(1), new ManagedReturn(10, local)]), new(0x10, region),
                    new(0x30, [.. Saved(0x30), new ManagedReturn(0x31, local)])])
                    { Regions = [new ManagedRegion([1], 0x10, [0x10], Env.Local(4, Env.Ref(e.Obj)), ManagedRegionKind.Catch)] };
            ManagedValue second = new ArgumentValue(twice ? 1 : 0, reference, 64);
            var folded = Fold(e, caller, body, (Env.Ref(use), Body(Env.Ref(use), [.. asks ? [Call(1, ready)] : Array.Empty<ManagedStatement>(), .. written is null ? middle(place) : [], Call(2, secret, twice ? [new ArgumentValue(0, reference, 64), second] : [second]), .. last?.Invoke(place) ?? [], new ManagedReturn(3, null)])));
            var statements = folded.Body.Blocks.SelectMany(b => b.Statements).ToList();
            var at = statements.FindIndex(s => s is ManagedCall c && c.Invocation.Method.Method == use);
            check.Equal(kept > 0, at >= 0, "交出的局部：" + name);
            if (kept == 0) return;
            var assigned = statements.Take(at).OfType<ManagedAssignment>().Where(a => a.Target.Equals(local) && a.Value is not ArgumentValue).ToArray();
            check.True(written is { } bits ? assigned is [{ Value: ConstantValue { Bits: var content } }] && content == (ulong)bits : assigned.Length == 0, "交出的局部：" + name + (written is null ? "，调用之前不写" : "，调用之前写一次"));
        }
        static ManagedStatement Put(ManagedValue place, ManagedValue value) => new ManagedStore(0x11, place, value);
        static ManagedValue Number(ManagedValue place, ulong bits) => new ConstantValue(bits, place.Type, 32);
        static ManagedStatement[] Five(ManagedValue place) => [Put(place, Number(place, 5))];
        Case("调用方写的内容", 5, Five);
        Case("模板自己加一再交出", null, place => [Put(place, new BinaryValue(BinOp.Add, place, Number(place, 1), place.Type, 32))], asks: false);
        Case("模板自己写成常量再交出", null, Five);
        Case("模板在交出之后才写", 5, Five, place => [Put(place, Number(place, 0))]);
        Case("两个形参是同一个局部", 5, Five, twice: true);
        Case("到达处理块之前在 try 里交出过", 5, Five, saved: 1 + 1, kept: 0);
        Case("进入 try 之前交出过", 5, Five, saved: 0 + 1, kept: 0);
        Case("只在到不了处理块的地方交出", 5, Five, saved: 0x30 + 1);

        // 处理块可达的每个程序点都知道 try 里可能交出过哪些地址，包括块中间和与正常路径合流之后；之后才交出的不算。
        var env = CreateEnv();
        var run = env.AddMethod(env.AddType(env.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, env.Void);
        var keep = env.AddMethod(run.Owner, "Keep", MethodAttributes.Public | MethodAttributes.Static, new PointerRef(env.Int32), ("a", new ByRefRef(env.Int32)));
        ManagedStatement Hand(ulong at, int local) => new ManagedCall(at, new ManagedInvocation(Env.Ref(keep), null, [new AddressValue(Env.Local(local, env.Int32))], false), null);
        ManagedStatement To(ulong target) => new ManagedJump(target, new(target, []));
        foreach (var (handler, merge) in new (ulong, ulong)[] { (0x20, 0x30), (0x30, 0x20) })
        {
            var merged = new ManagedBody(Env.Ref(run), [new(0, [Hand(1, 1), To(0x10)]), new(0x10, [Hand(2, 2), To(merge)]), new(handler, [Hand(3, 3), To(merge)]), new(merge, [Hand(4, 5), new ManagedReturn(5, null)])])
                { Regions = [new ManagedRegion([0x10], handler, [handler], Env.Local(4, Env.Ref(env.Obj)), ManagedRegionKind.Catch)] };
            var facts = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(merged, env.Types));
            string At(ulong block, int index) => facts.At(block, index) is var state && state.Detached ? "?" : string.Join(",", new[] { 1, 2, 3, 5 }.Where(v => state.Escaped.Contains(Env.Local(v, env.Int32).Variable)));
            check.Equal("|1|1,2|1,2|1,2,3|1,2,3|1,2,3,5", string.Join("|", At(0, 0), At(0x10, 0), At(0x10, 1), At(handler, 0), At(handler, 1), At(merge, 0), At(merge, 1)), $"入口事实：处理块入口知道之前可能交出过哪些地址（合流块在{(merge > handler ? "后" : "前")}）");
        }
        // 外层处理块往回找时要经过内层处理块和它的 try；边上的复制也会交出地址。
        var alias = Env.Local(6, new ByRefRef(env.Int32));
        var nested = new ManagedBody(Env.Ref(run), [new(0, [To(0x10)]), new(0x10, [Hand(1, 1), new ManagedJump(2, new(0x40, [new(alias, new AddressValue(Env.Local(2, env.Int32)))]))]), new(0x20, [Hand(3, 3), To(0x40)]), new(0x30, [Hand(4, 5), To(0x40)]), new(0x40, [new ManagedReturn(5, null)])])
            { Regions = [new ManagedRegion([0x10], 0x20, [0x20], Env.Local(4, Env.Ref(env.Obj)), ManagedRegionKind.Catch), new ManagedRegion([0x20], 0x30, [0x30], Env.Local(7, Env.Ref(env.Obj)), ManagedRegionKind.Catch)] };
        var outer = new EntryFacts(Cpp2CS.Recovery.Inlining.Program.Compile(nested, env.Types)).At(0x30, 0);
        check.Equal("1,2,3", string.Join(",", new[] { 1, 2, 3, 5 }.Where(v => outer.Escaped.Contains(Env.Local(v, env.Int32).Variable))), "入口事实：外层处理块入口算上内层处理块和它的 try 里交出的地址，包括边上的复制");
        // 合流不依赖先处理哪一边。
        var (known, unknown) = (new EntryFacts.State(), new EntryFacts.State { Detached = true });
        check.True(known.Narrow(unknown) && known.Detached && !known.Narrow(unknown), "入口事实：与事实作废的一侧合流后也不知道");
        check.True(!unknown.Narrow(new EntryFacts.State()) && unknown.Detached, "入口事实：事实作废的一侧与正常路径合流后仍不知道");
    }
}

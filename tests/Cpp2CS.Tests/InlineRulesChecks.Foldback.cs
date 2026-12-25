using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;
using EventInfo = Cpp2CS.Recovery.Inlining.EventInfo;

namespace Cpp2CS.Tests;

/// <summary>内联折回：候选的来源、返回新对象的工厂、存储别名与合成实参的正反例。</summary>
internal static partial class InlineRulesChecks
{
    private static void Foldback(Assertions check)
    {
        Witness_GenericInstanceFolds(check);
        Witness_OnlyWhenOthersFail(check);
        Witness_SlotsOfTheFunction(check);
        Witness_InstancesApart(check);
        Witness_WrapperNamesTheTwin(check);
        Witness_TypesFit(check);
        Witness_StepLimit(check);
        Evidence_OnlyOutermost(check);
        Witness_SharedContext(check);
        Context_AfterPromotion(check);
        Factory_StartsStateMachine(check);
        Factory_StartedNearby(check);
        Factory_LocalTakesDeclaredType(check);
        Created_ApartFromEarlierPointers(check);
        Created_ClosureBeforeOutParameter(check);
        Region_OutParameterKeptInRegister(check);
        Region_StartsBeforeTheTests(check);
        Region_ReceiverIsACopy(check);
        ReturnBinding(check);
    }

    private static TemplateResult Fold(Env e, MethodDef caller, ManagedBody body, params (MethodRef Method, ManagedBody Body)[] templates)
    {
        MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
        var evidence = new InlineEvidence(e.Types, Env.Ref(caller), Summary, witnessed: templates.Select(t => t.Method).ToArray());
        return new InlineProof(e.Types, body.Method, Summary, evidence).Run(body, new Dictionary<Variable, PendingConstruction>(), 20);
    }

    private static ManagedBody Body(MethodRef method, params ManagedStatement[] statements) => new(method, [new ManagedBlock(0, statements)]);

    private static ManagedCall? CallTo(TemplateResult result, MethodDef target) => result.Holes.Count > 0 ? null
        : result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().FirstOrDefault(c => c.Invocation.Method.Method == target);

    private static PendingAccess Denied(ulong at) => new(at, "内存 调用 Secret 对调用方不可访问", false);

    /// <summary>Pool.Secret(object) 不可访问；Pool.Take&lt;T&gt;(object) 与可选的 Pool.Use(object) 都只调用它。调用方内联了其中一个。</summary>
    private static (Env Env, MethodDef Take, MethodDef Use, MethodDef Caller, Func<MethodRef, MethodRecoveryResult?> Summary, List<MethodRef> Asked, ManagedBody Body) PoolFixture(MethodAttributes access = MethodAttributes.Public, bool usable = true)
    {
        var e = CreateEnv();
        var pool = e.AddType(e.Core, "Core", "Pool", TypeAttributes.Public | TypeAttributes.Class);
        var value = Env.Ref(e.Obj);
        var secret = e.AddMethod(pool, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("x", value));
        var use = e.AddMethod(pool, "Use", (usable ? MethodAttributes.Public : MethodAttributes.Private) | MethodAttributes.Static, e.Void, ("x", value));
        var take = e.AddMethod(pool, "Take", access | MethodAttributes.Static, e.Void, ("x", value));
        take.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", value));
        ManagedBody Wrapper(MethodRef method) => new(method, [new ManagedBlock(0,
            [new ManagedCall(1, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, value, 64)], false), null), new ManagedReturn(2, null)])]);
        var asked = new List<MethodRef>();
        MethodRecoveryResult? Summary(MethodRef m)
        {
            asked.Add(m);
            return m.Method == take || m.Method == use ? new(m, 0x100, Wrapper(m), []) : null;
        }
        var body = new ManagedBody(Env.Ref(caller), [new ManagedBlock(0,
            [new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, value, 64)], false), null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)])]);
        return (e, take, use, caller, Summary, asked, body);
    }

    private static void Witness_GenericInstanceFolds(Assertions check)
    {
        foreach (var (name, witnessed, access, unwritable, expected) in new[]
        {
            ("元数据槽见证了泛型实例时，折回成这个实例的调用", true, MethodAttributes.Public, false, true),
            ("没有见证时不猜泛型实参", false, MethodAttributes.Public, false, false),
            ("见证的方法对调用方不可访问时不折回", true, MethodAttributes.Private, false, false),
            ("下降已经留洞的方法不试只由槽见证的候选", true, MethodAttributes.Public, true, false),
        })
        {
            var f = PoolFixture(access, usable: false);
            var instance = new MethodRef(f.Take, [], [f.Env.Int32]);
            var evidence = new InlineEvidence(f.Env.Types, Env.Ref(f.Caller), f.Summary, witnessed: witnessed ? [instance] : null);
            var result = new InlineProof(f.Env.Types, Env.Ref(f.Caller), f.Summary, evidence).Run(f.Body, new Dictionary<Variable, PendingConstruction>(), 10, unwritable);
            check.Equal(expected, result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Invocation.Method.Equals(instance)), $"内联见证：{name}");
        }
    }

    private static void Witness_OnlyWhenOthersFail(Assertions check)
    {
        var f = PoolFixture();
        var instance = new MethodRef(f.Take, [], [f.Env.Int32]);
        var evidence = new InlineEvidence(f.Env.Types, Env.Ref(f.Caller), f.Summary, witnessed: [instance]);
        var result = new InlineProof(f.Env.Types, Env.Ref(f.Caller), f.Summary, evidence).Run(f.Body, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(FoldedTo(result, f.Use), "内联见证：其他来源的候选已经证成时，结果不变");
        check.True(!f.Asked.Any(m => m.Equals(instance)), "内联见证：其他来源的候选已经证成时，不恢复只由槽见证的方法");
    }

    /// <summary>OnCompleted 与 UnsafeOnCompleted 的方法体相同：函数引用过的 Await&lt;T&gt; 调用后者，折回成后者；没有这个依据时取第一个。</summary>
    private static void Witness_WrapperNamesTheTwin(Assertions check)
    {
        foreach (var known in new[] { false, true })
        {
            var f = new Lab();
            var secret = f.Hidden(f.Pool, "Secret", f.E.Void, ("x", f.Object));
            var (first, second) = (f.Method(f.Pool, "OnCompleted", f.E.Void, ("x", f.Object)), f.Method(f.Pool, "UnsafeOnCompleted", f.E.Void, ("x", f.Object)));
            var outer = f.Method(f.Pool, "Await", f.E.Void, ("x", f.Object));
            outer.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
            var instance = new MethodRef(outer, [], [f.E.Int32]);
            var x = f.Arg(0, f.Object);
            var bodies = new Dictionary<MethodRef, ManagedBody>
            {
                [Env.Ref(first)] = f.One(first, f.Call(1, secret, null, null, x), new ManagedReturn(2, null)),
                [Env.Ref(second)] = f.One(second, f.Call(1, secret, null, null, x), new ManagedReturn(2, null)),
                [instance] = Body(instance, f.Call(1, f.Look, null, null), f.Call(2, second, null, null, x), new ManagedReturn(3, null)),
            };
            MethodRecoveryResult? Summary(MethodRef m) => bodies.TryGetValue(m, out var found) ? new(m, 0x100, found, []) : null;
            var caller = f.Caller(f.E.Void, ("x", f.Object));
            var evidence = new InlineEvidence(f.E.Types, Env.Ref(caller), Summary, referenced: [Env.Ref(first), Env.Ref(second)], witnessed: known ? [instance] : null);
            var result = new InlineProof(f.E.Types, Env.Ref(caller), Summary, evidence).Run(f.One(caller, f.Secret(0x10, secret, null, null, x), new ManagedReturn(0x11, null)), new Dictionary<Variable, PendingConstruction>(), 20);
            check.True(CallTo(result, known ? second : first) is not null, known ? "方法体相同的两个方法：取引用过的外层方法调用的那个" : "方法体相同的两个方法：没有依据时照旧取第一个");
        }
    }

    /// <summary>两个见证只差引用类型的实参、共享同一份机器码：各处折成自己的那个实例；没有对应的见证时不借用别的实例。</summary>
    private static void Witness_InstancesApart(Assertions check)
    {
        var e = CreateEnv();
        var pool = e.AddType(e.Core, "Core", "Pool", TypeAttributes.Public | TypeAttributes.Class);
        var store = e.AddType(e.Core, "Core", "Store`1", TypeAttributes.Public | TypeAttributes.Class);
        var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.ReferenceTypeConstraint };
        store.GenericParameters = [parameter];
        var value = Env.Ref(e.Obj);
        var current = e.AddField(store, "current", FieldAttributes.Private | FieldAttributes.Static, value);
        MethodDef Generic(TypeDef owner, string name, MethodAttributes access)
        {
            var method = e.AddMethod(owner, name, access | MethodAttributes.Static, e.Void, ("x", value));
            method.GenericParameters = [parameter];
            return method;
        }
        var core = Generic(pool, "AddCore", MethodAttributes.Private);
        var add = Generic(pool, "Add", MethodAttributes.Public);
        var set = Generic(pool, "Set", MethodAttributes.Public);
        TypeRef first = e.Types.String, second = Env.Ref(e.AddType(e.Core, "Core", "Item", TypeAttributes.Public | TypeAttributes.Class)), open = new GenericParameterRef("T", true, 0) { Parameter = parameter };
        var x = new ArgumentValue(0, value, 64);
        MethodRef Of(MethodDef method, TypeRef argument) => new(method, [], [argument]);
        ManagedCall Core(ulong at, TypeRef argument, bool pending) => new(at, new ManagedInvocation(Of(core, argument), null, [x], false), null) { Pending = pending ? Denied(at) : null };
        ManagedStore Put(ulong at, TypeRef argument, bool pending) => new(at, new StaticFieldValue(new FieldRef(current, new DefinitionRef(store, [argument])), value, 64) { Pending = pending ? Denied(at) : null }, x);
        // 待证的调用本身不分实例，区别只在它的实参：新数组的元素类型，或委托指向的方法。
        var give = e.AddMethod(pool, "Give", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("x", value));
        var action = Env.Ref(e.AddType(e.Core, "System", "Action", TypeAttributes.Public | TypeAttributes.Sealed));
        Func<ulong, TypeRef, bool, ManagedStatement> Gives(Func<TypeRef, ManagedValue> given) => (at, u, pending) =>
            new ManagedCall(at, new ManagedInvocation(Env.Ref(give), null, [given(u)], false), null) { Pending = pending ? Denied(at) : null };
        foreach (var (kind, wrapper, anchor) in new (string, MethodDef, Func<ulong, TypeRef, bool, ManagedStatement>)[]
        {
            ("调用", add, Core), ("静态字段", set, Put), ("数组", Generic(pool, "GiveArray", MethodAttributes.Public), Gives(u => new NewArrayValue(new ArrayRef(u, 1), new ConstantValue(1, e.Int32, 32)))),
            ("委托", Generic(pool, "GiveDelegate", MethodAttributes.Public), Gives(u => new DelegateValue(action, new ConstantValue(0, value, 64), Of(add, u), DelegateBinding.Static))),
        })
        {
            TypeRef[] Folded(TypeRef[] witnesses, params TypeRef[] used)
            {
                var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", value));
                var result = Fold(e, caller, Body(Env.Ref(caller), [.. used.Select((u, i) => anchor(0x10 + (ulong)i, u, true)), new ManagedReturn(0x20, null)]),
                    [.. witnesses.Select(w => (Of(wrapper, w), Body(Of(wrapper, w), anchor(1, w, false), new ManagedReturn(2, null))))]);
                return [.. result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Where(c => c.Invocation.Method.Method == wrapper).Select(c => c.Invocation.Method.MethodArguments[0])];
            }
            check.True(Folded([first, second], first, second) is [var one, var two] && one.Equals(first) && two.Equals(second), $"内联见证：只差引用实参的两个实例，{kind}各折成自己的那个");
            check.True(Folded([second, first], first, second) is [var three, var four] && three.Equals(first) && four.Equals(second), $"内联见证：与见证的先后无关（{kind}）");
            check.Equal(0, Folded([first], second).Length, $"内联见证：没有对应实例的见证时，{kind}不借用别的实例");
            check.Equal(0, Folded([first], open).Length, $"内联见证：类型形参上的{kind}不折成某个封闭实例");
        }
    }

    /// <summary>
    /// 类型实参只体现在读写的宽度上时，几个实例都能通过复核：承接处、实参与接收者的类型说明是哪一个；说明不了时不折回。
    /// </summary>
    private static void Witness_TypesFit(Assertions check)
    {
        var e = CreateEnv();
        var (boolean, bytes, integer, single) = (e.Bool, e.Types.Byte, e.Int32, e.Types.Single);
        var pool = e.AddType(e.Core, "Core", "Pool", TypeAttributes.Public | TypeAttributes.Class);
        var seen = e.AddField(pool, "Seen", FieldAttributes.Public | FieldAttributes.Static, boolean);
        var show = e.AddMethod(pool, "Show", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("n", integer));
        var log = e.AddMethod(pool, "Log", MethodAttributes.Private | MethodAttributes.Static, e.Void);
        TypeRef raw = new ByRefRef(bytes);
        var item = Env.Ref(e.AddType(e.Core, "Core", "Item", TypeAttributes.Public | TypeAttributes.Class));
        var special = Env.Ref(e.AddType(e.Core, "Core", "Special", TypeAttributes.Public | TypeAttributes.Class, item));
        GenericParameterDef Open() => new() { Name = "T", Position = 0, Attributes = 0 };
        MethodDef Generic(string name, Func<GenericParameterRef, TypeRef> result, Func<GenericParameterRef, TypeRef> parameter)
        {
            var open = Open();
            var t = new GenericParameterRef("T", true, 0) { Parameter = open };
            var method = e.AddMethod(pool, name, MethodAttributes.Public | MethodAttributes.Static, result(t), ("place", parameter(t)));
            method.GenericParameters = [open];
            return method;
        }
        var read = Generic("Read", t => t, _ => raw);
        var clear = Generic("Clear", _ => e.Void, t => new ByRefRef(t));
        MethodRef Of(MethodDef method, TypeRef argument) => new(method, [], [argument]);
        ManagedCall Log(ulong at, bool pending) => new(at, new ManagedInvocation(Env.Ref(log), null, [], false), null) { Pending = pending ? Denied(at) : null };
        ManagedValue Place(TypeRef type, TypeRef address) => new IndirectValue(new ArgumentValue(0, address, 64), type, e.Types.ValueWidth(type));
        MethodDef Caller(TypeRef result, TypeRef parameter) =>
            e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, result, ("place", parameter));
        MethodRef? Folded(MethodDef definition, TemplateResult result) => CallTo(result, definition)?.Invocation.Method;

        // T Read<T>(ref byte)：只有返回值的类型说明 T。
        MethodRef? Read(TypeRef used, bool dropped, params TypeRef[] witnesses)
        {
            var caller = Caller(dropped ? e.Void : used, raw);
            var local = Env.Local(1, used);
            ManagedStatement[] body = [Log(0x10, true), new ManagedAssignment(0x11, local, Place(used, raw)), new ManagedReturn(0x12, dropped ? null : local)];
            return Folded(read, Fold(e, caller, Body(Env.Ref(caller), body), [.. witnesses.Select(w => (Of(read, w), Body(Of(read, w), Log(1, false),
                new ManagedAssignment(2, Env.Local(5, w), Place(w, raw)), new ManagedReturn(3, Env.Local(5, w)))))]));
        }
        foreach (var (one, two) in new[] { (boolean, bytes), (integer, single) })
            foreach (var used in new TypeRef[] { one, two })
            {
                var wrong = used.Equals(one) ? two : one;
                check.True(Read(used, false, one, two) is { } first && first.MethodArguments[0].Equals(used), $"见证的类型：返回值放进 {used}，取返回它的实例");
                check.True(Read(used, false, two, one) is { } second && second.MethodArguments[0].Equals(used), $"见证的类型：返回值放进 {used}，与槽的次序无关");
                check.True(Read(used, false, wrong) is null, $"见证的类型：返回值放进 {used}，只有返回 {wrong} 的实例时不折回");
            }
        check.True(Read(item, false, special) is { } derived && derived.MethodArguments[0].Equals(special), "见证的类型：返回派生类的实例可以放进基类的局部");
        check.True(Read(special, false, item) is null, "见证的类型：返回基类的实例放不进派生类的局部");

        // void Clear<T>(ref T)：形参的元素类型说明 T。
        MethodRef? Clear(TypeRef used, params TypeRef[] witnesses)
        {
            var caller = Caller(e.Void, new ByRefRef(used));
            ManagedStatement[] Statements(ulong at, TypeRef type, bool pending) => [Log(at, pending),
                new ManagedStore(at + 1, Place(type, new ByRefRef(type)), new ConstantValue(0, type, e.Types.ValueWidth(type))), new ManagedReturn(at + 2, null)];
            return Folded(clear, Fold(e, caller, Body(Env.Ref(caller), Statements(0x10, used, true)), [.. witnesses.Select(w => (Of(clear, w), Body(Of(clear, w), Statements(1, w, false))))]));
        }
        foreach (var (one, two) in new[] { ((TypeRef)e.Types.String, (TypeRef)item), (boolean, bytes), (item, special) })
        {
            check.True(Clear(two, one, two) is { } first && first.MethodArguments[0].Equals(two), $"见证的类型：ref {two} 的实参，取形参相同的实例");
            check.True(Clear(two, two, one) is { } second && second.MethodArguments[0].Equals(two), $"见证的类型：ref {two} 的实参，与槽的次序无关");
            check.True(Clear(two, one) is null, $"见证的类型：ref {two} 的实参不传给 ref {one} 的形参");
        }

        // 返回值没有用到，类型不能说明是哪个实例。
        check.True(Read(boolean, true, boolean, bytes) is null, "见证的类型：返回值没有用到，两个实例都成立时不折回");
        check.True(Read(boolean, true, boolean) is null, "见证的类型：返回值没有用到，只有一个实例时也不折回");

        // void Pass<T>(bool)：类型实参没有体现在任何地方。
        var pass = Generic("Pass", _ => e.Void, _ => boolean);
        MethodRef? Pass(params TypeRef[] witnesses)
        {
            ManagedStatement[] Statements(ulong at, bool pending) => [Log(at, pending), new ManagedStore(at + 1, new StaticFieldValue(Env.Ref(seen), boolean, 8), new ArgumentValue(0, boolean, 8)), new ManagedReturn(at + 2, null)];
            return Folded(pass, Fold(e, Caller(e.Void, boolean), Body(Env.Ref(e.AllMethods[^1]), Statements(0x10, true)), [.. witnesses.Select(w => (Of(pass, w), Body(Of(pass, w), Statements(1, false))))]));
        }
        check.True(Pass(boolean, bytes) is null, "见证的类型：类型实参没有体现出来，两个实例都成立时不折回");
        check.True(Pass(boolean) is not null, "见证的类型：类型实参没有体现出来，只有一个实例时折回");
        // 两个不同的方法做同样的事，也分不出是哪一个。
        var other = Generic("Other", _ => e.Void, _ => boolean);
        ManagedStatement[] Same(ulong at, bool pending) => [Log(at, pending), new ManagedStore(at + 1, new StaticFieldValue(Env.Ref(seen), boolean, 8), new ArgumentValue(0, boolean, 8)), new ManagedReturn(at + 2, null)];
        var both = Fold(e, Caller(e.Void, boolean), Body(Env.Ref(e.AllMethods[^1]), Same(0x10, true)), (Of(pass, boolean), Body(Of(pass, boolean), Same(1, false))), (Of(other, boolean), Body(Of(other, boolean), Same(1, false))));
        check.True(CallTo(both, pass) is null && CallTo(both, other) is null, "见证的类型：两个不同的方法都成立时不折回");

        // 一个包着另一个时，两个都成立，但覆盖得更多的那个才是源码里的调用。
        var wide = Generic("Wide", _ => e.Void, _ => boolean);
        ManagedStatement[] More(ulong at, bool pending) => [.. Same(at, pending)[..2], new ManagedCall(at + 2, new ManagedInvocation(Env.Ref(show), null, [new ConstantValue(1, integer, 32)], false), null), new ManagedReturn(at + 3, null)];
        foreach (var first in new[] { false, true })
        {
            (MethodRef, ManagedBody)[] nested = [(Of(pass, boolean), Body(Of(pass, boolean), Same(1, false))), (Of(wide, boolean), Body(Of(wide, boolean), More(1, false)))];
            if (first) Array.Reverse(nested);
            check.True(CallTo(Fold(e, Caller(e.Void, boolean), Body(Env.Ref(e.AllMethods[^1]), More(0x10, true)), nested), wide) is not null, $"见证的类型：一个包着另一个时取覆盖更多的{(first ? "，与槽的次序无关" : "")}");
        }

        // 只限制声明里含类型形参的位置，也只限制由槽见证的候选。
        var measure = e.AddMethod(pool, "Measure", MethodAttributes.Public | MethodAttributes.Static, integer, ("place", new ByRefRef(new GenericParameterRef("T", true, 0))), ("n", e.Types.UInt32));
        measure.GenericParameters = [Open()];
        measure.Parameters = [new ParameterDef("place", new ByRefRef(new GenericParameterRef("T", true, 0) { Parameter = measure.GenericParameters[0] }), ParameterAttributes.None, null, false), measure.Parameters[1]];
        var sized = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("place", new ByRefRef(boolean)), ("n", integer));
        ManagedStatement[] Counted(ulong at, TypeRef number, bool pending) => [Log(at, pending), new ManagedStore(at + 1, Place(boolean, new ByRefRef(boolean)), new ConstantValue(0, boolean, 8)),
            new ManagedCall(at + 2, new ManagedInvocation(Env.Ref(show), null, [new ArgumentValue(1, number, 32)], false), null), new ManagedReturn(at + 3, pending ? null : new ConstantValue(0, integer, 32))];
        check.True(Folded(measure, Fold(e, sized, Body(Env.Ref(sized), Counted(0x10, integer, true)), (Of(measure, boolean), Body(Of(measure, boolean), Counted(1, e.Types.UInt32, false))))) is not null,
            "见证的类型：声明里不含类型形参的实参与返回值不受限制");
        {
            var caller = Caller(e.Void, new ByRefRef(e.Types.UInt32));
            ManagedStatement[] Zero(ulong at, TypeRef type, bool pending) => [Log(at, pending), new ManagedStore(at + 1, Place(type, new ByRefRef(type)), new ConstantValue(0, type, 32)), new ManagedReturn(at + 2, null)];
            MethodRecoveryResult? Summary(MethodRef m) => m.Equals(Of(clear, integer)) ? new(m, 0x100, Body(m, Zero(1, integer, false)), []) : null;
            var evidence = new InlineEvidence(e.Types, Env.Ref(caller), Summary, referenced: [Of(clear, integer)]);
            check.True(Folded(clear, new InlineProof(e.Types, Env.Ref(caller), Summary, evidence).Run(Body(Env.Ref(caller), Zero(0x10, e.Types.UInt32, true)), new Dictionary<Variable, PendingConstruction>(), 10)) is not null, "见证的类型：语句里仍引用着的实例，形参的类型不受限制");
        }
        foreach (var dropped in new[] { false, true })
        {
            var caller = Caller(dropped ? e.Void : e.Types.UInt32, raw);
            var local = Env.Local(1, e.Types.UInt32);
            var body = Body(Env.Ref(caller), Log(0x10, true), new ManagedAssignment(0x11, local, Place(e.Types.UInt32, raw)), new ManagedReturn(0x12, dropped ? null : local));
            MethodRecoveryResult? Summary(MethodRef m) => m.Equals(Of(read, integer)) ? new(m, 0x100, Body(m, Log(1, false), new ManagedAssignment(2, Env.Local(5, integer), Place(integer, raw)), new ManagedReturn(3, Env.Local(5, integer))), []) : null;
            var evidence = new InlineEvidence(e.Types, Env.Ref(caller), Summary, referenced: [Of(read, integer)]);
            check.True(Folded(read, new InlineProof(e.Types, Env.Ref(caller), Summary, evidence).Run(body, new Dictionary<Variable, PendingConstruction>(), 10)) is not null, $"见证的类型：语句里仍引用着的实例不受限制{(dropped ? "，返回值没有用到" : "")}");
        }

        // Shelf<T>.Flush()：接收者的类型说明 T。
        var shelf = e.AddType(e.Core, "Core", "Shelf`1", TypeAttributes.Public | TypeAttributes.Class);
        shelf.GenericParameters = [Open()];
        var keep = e.AddMethod(pool, "Keep", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("o", e.Types.Object));
        var flush = e.AddMethod(shelf, "Flush", MethodAttributes.Public, e.Void);
        MethodRef? Flush(TypeRef used, params TypeRef[] witnesses)
        {
            var self = new DefinitionRef(shelf, [used]);
            var caller = Caller(e.Void, self);
            // 两个实例的方法体只差声明类型。
            ManagedStatement[] Statements(ulong at, int index, TypeRef argument, bool pending) =>
                [Log(at, pending), new ManagedCall(at + 1, new ManagedInvocation(Env.Ref(keep), null, [new ArgumentValue(index, new DefinitionRef(shelf, [argument]), 64)], false), null), new ManagedReturn(at + 2, null)];
            return Folded(flush, Fold(e, caller, Body(Env.Ref(caller), [new ManagedCheck(0x10, new ComparisonValue(Cond.Eq, new ArgumentValue(0, self, 64), new ConstantValue(0, self, 64), e.Bool), Env.Ref(e.NreCtor)), .. Statements(0x11, 0, used, true)]), [.. witnesses.Select(w => (new MethodRef(flush, [w], []), Body(new MethodRef(flush, [w], []), Statements(1, -1, w, false))))]));
        }
        check.True(Flush(item, e.Types.String, item) is { } own && own.TypeArguments[0].Equals(item), "见证的类型：取接收者那个实例的方法");
        check.True(Flush(item, item, e.Types.String) is { } same && same.TypeArguments[0].Equals(item), "见证的类型：取接收者那个实例的方法，与槽的次序无关");

        // 不同程序集里同名的类型：静态字段按类型定义区分。
        var store = e.AddType(e.Core, "Core", "Store`1", TypeAttributes.Public | TypeAttributes.Class);
        store.GenericParameters = [Open()];
        var current = e.AddField(store, "current", FieldAttributes.Private | FieldAttributes.Static, e.Int32);
        var twins = new[] { e.Core, e.App }.Select(a => Env.Ref(e.AddType(a, "Shared", "Twin", TypeAttributes.Public | TypeAttributes.Class))).ToArray();
        var reset = Generic("Reset", _ => e.Void, _ => e.Int32);
        ManagedStatement[] Put(ulong at, TypeRef argument, bool pending) => [new ManagedStore(at,
            new StaticFieldValue(new FieldRef(current, new DefinitionRef(store, [argument])), e.Int32, 32) { Pending = pending ? Denied(at) : null }, new ArgumentValue(0, e.Int32, 32)), new ManagedReturn(at + 1, null)];
        MethodRef? Reset(TypeRef used, TypeRef witness)
        {
            var caller = Caller(e.Void, e.Int32);
            return Folded(reset, Fold(e, caller, Body(Env.Ref(caller), Put(0x10, used, true)), (Of(reset, witness), Body(Of(reset, witness), Put(1, witness, false)))));
        }
        check.True(Reset(twins[0], twins[0]) is not null, "见证的类型：同一个类型的静态字段");
        check.True(Reset(twins[0], twins[1]) is null, "见证的类型：不同程序集里同名类型的静态字段不是同一个");
    }

    /// <summary>试见证的步数单独限额，每取下一个见证之前检查。</summary>
    private static void Witness_StepLimit(Assertions check)
    {
        var f = PoolFixture(usable: false);
        var (first, second) = (new MethodRef(f.Take, [], [f.Env.Types.Byte]), new MethodRef(f.Take, [], [f.Env.Int32]));
        // 排在前面的见证传的实参不同，不成立。
        MethodRecoveryResult? Summary(MethodRef method) => f.Summary(method) is not { Body: { } body } result ? null : !method.Equals(first) ? result
            : result with { Body = body with { Blocks = [new ManagedBlock(0, [((ManagedCall)body.Blocks[0].Statements[0]) with { Invocation = ((ManagedCall)body.Blocks[0].Statements[0]).Invocation with { Arguments = [new ConstantValue(0, f.Env.Types.Object, 64)] } }, .. body.Blocks[0].Statements.Skip(1)])] } };
        bool Folds(long? limit)
        {
            var evidence = new InlineEvidence(f.Env.Types, Env.Ref(f.Caller), Summary, witnessed: [first, second]);
            var proof = limit is { } steps ? new InlineProof(f.Env.Types, Env.Ref(f.Caller), Summary, evidence) { WitnessSteps = steps } : new InlineProof(f.Env.Types, Env.Ref(f.Caller), Summary, evidence);
            return CallTo(proof.Run(f.Body, new Dictionary<Variable, PendingConstruction>(), 10), f.Take)?.Invocation.Method.Equals(second) == true;
        }
        check.True(Folds(null), "见证的步数：前一个不成立时试下一个");
        check.True(!Folds(1), "见证的步数：前一个用完限额之后不再试下一个");
    }

    private sealed class SlotScan(ICodeMap map, params CodeRef[] references) : ICodeScan
    {
        public ICodeMap Map => map;
        public IReadOnlyList<CodeRef> All => references;
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => function switch { 0 => references, 1 => [], _ => throw new ArgumentOutOfRangeException(nameof(function)) };
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);
    }

    private sealed class SlotMap : ICodeMap
    {
        public ImageDocument Image => null!;
        public IReadOnlyList<CodeFunction> Functions { get; } = [new(0x100, 0x140, CodeRegion.Managed, BoundaryEvidence.EhFrame), new(0x200, 0x240, CodeRegion.Managed, BoundaryEvidence.EhFrame)];
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => EntryIndex(address);
        public CodeFunction? At(ulong address) => EntryIndex(address) is >= 0 and var i ? Functions[i] : null;
        public bool IsEntry(ulong address) => EntryIndex(address) >= 0;
        public int EntryIndex(ulong address) => address switch { 0x100 => 0, 0x200 => 1, _ => -1 };
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => CodeRegion.Managed;
    }

    /// <summary>0x100 处的函数引用元数据槽 slot，槽里是 value。</summary>
    private static ProgramFacts SlotFacts(Env env, ulong slot, object value)
    {
        var (map, model) = (new SlotMap(), env.Types.Model);
        return new ProgramFacts(new BaseFacts
        {
            Model = new ProgramModel
            {
                Image = ExternCallChecks.TestImage("", slot, writableType: 1), MetadataVersion = 29, Assemblies = model.Assemblies, Types = model.Types, Methods = model.Methods, Fields = model.Fields,
                RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [], Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
            },
            Code = map, Scan = new SlotScan(map, new CodeRef(0x104, slot, RefKind.Address, 8)),
            Usages = new UsageSlots
            {
                Slots = new Dictionary<ulong, UsageSlot> { [slot] = new(slot, new Usage(UsageKind.MethodRef, 1, value), 1, 1) },
                UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>(),
            },
        });
    }

    /// <summary>见证取自函数引用的元数据槽：只取封闭的泛型实例，只取这个函数的引用。</summary>
    private static void Witness_SlotsOfTheFunction(Assertions check)
    {
        const ulong slot = 0x8000;
        var f = PoolFixture();
        var closed = new MethodRef(f.Take, [], [f.Env.Int32]);
        MethodRef[] Found(object value, ulong entry) => MemberReferrers.Witnesses(SlotFacts(f.Env, slot, value), entry);
        check.True(Found(closed, 0x100) is [var only] && only.Equals(closed), "内联见证：函数引用过的槽里的泛型实例是见证");
        check.Equal(0, Found(closed, 0x200).Length, "内联见证：别的函数引用的槽不是见证");
        check.Equal(0, Found(closed, 0x180).Length, "内联见证：不是函数入口时没有见证");
        check.Equal(0, Found(Env.Ref(f.Use), 0x100).Length, "内联见证：非泛型方法不靠槽见证");
        check.Equal(0, Found(MethodRef.Open(f.Take), 0x100).Length, "内联见证：没有封闭的实例不是见证");
        var holder = f.Env.AddType(f.Env.Core, "Core", "Holder`1", TypeAttributes.Public | TypeAttributes.Class);
        holder.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var initializer = f.Env.AddMethod(holder, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, f.Env.Void);
        check.Equal(0, Found(new MethodRef(initializer, [f.Env.Int32], []), 0x100).Length, "内联见证：类构造函数不是见证");
    }

    /// <summary>各个 T 共用的代码经泛型上下文表取方法实例：表里的泛型方法是见证，以调用方的类型参数写出。</summary>
    private static void Witness_SharedContext(Assertions check)
    {
        var f = PoolFixture();
        var machine = f.Env.AddType(f.Env.App, "App", "Machine`1", TypeAttributes.Public | TypeAttributes.Class);
        machine.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var own = new GenericParameterRef("T", false, 0) { Parameter = machine.GenericParameters[0] };
        var step = f.Env.AddMethod(machine, "MoveNext", MethodAttributes.Public, f.Env.Void);
        var other = f.Env.AddType(f.Env.App, "App", "Other`1", TypeAttributes.Public | TypeAttributes.Class);
        other.GenericParameters = machine.GenericParameters;
        var elsewhere = f.Env.AddMethod(other, "MoveNext", MethodAttributes.Public, f.Env.Void);
        var initializer = f.Env.AddMethod(machine, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, f.Env.Void);
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = f.Env.Types.Model,
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]>
                {
                    [(machine.Assembly, machine.Token)] = [new(RgctxKind.Class, own), new(RgctxKind.Method, new MethodRef(f.Take, [], [own])),
                        new(RgctxKind.Method, new MethodRef(f.Use, [], [])), new(RgctxKind.Method, new MethodRef(initializer, [own], []))],
                },
                MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        });
        check.True(MemberReferrers.SharedWitnesses(facts, new MethodRef(step, [own], [])) is [var open] && open.Equals(new MethodRef(f.Take, [], [own])), "共用代码的见证：只取表里的泛型方法");
        var array = new ArrayRef(own, 1);
        check.True(MemberReferrers.SharedWitnesses(facts, new MethodRef(step, [array], [])) is [var bound] && bound.Equals(new MethodRef(f.Take, [], [array])), "共用代码的见证：换成调用方的类型实参");
        check.Equal(0, MemberReferrers.SharedWitnesses(facts, new MethodRef(step, [f.Env.Int32], [])).Length, "共用代码的见证：封闭的实例由元数据槽见证");
        check.Equal(0, MemberReferrers.SharedWitnesses(facts, new MethodRef(elsewhere, [own], [])).Length, "共用代码的见证：别的类型的表不算");
    }

    /// <summary>MethodInfo 先存在栈上的，内存提升之后才认得出从泛型上下文表里取的类型；这时实参已经代入过，取出的要是当前实例的。</summary>
    private static void Context_AfterPromotion(Assertions check)
    {
        var f = PoolFixture();
        var machine = f.Env.AddType(f.Env.App, "App", "Machine`1", TypeAttributes.Public | TypeAttributes.Class);
        machine.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var (own, inner) = (new GenericParameterRef("T", false, 0) { Parameter = machine.GenericParameters[0] }, new GenericParameterRef("U", true, 0));
        var step = f.Env.AddMethod(machine, "MoveNext", MethodAttributes.Public, f.Env.Void);
        step.GenericParameters = [new GenericParameterDef { Name = "U", Position = 0, Attributes = 0 }];
        CodeEntry[] entries = [new(0x100, EntryKind.GenericMethod, new MethodRef(step, [f.Env.Int32], [f.Env.Int32]), 0, null)];
        var model = f.Env.Types.Model;
        var abi = new ManagedAbi(f.Env.Types.Layouts, RuntimeLayoutTable.Get(TargetAbi.Itanium));
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = new ProgramModel
            {
                Image = ExternCallChecks.TestImage("", 0x8000, writableType: 1), MetadataVersion = 29, Assemblies = model.Assemblies, Types = model.Types, Methods = model.Methods, Fields = model.Fields,
                RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [], Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
            },
            Code = new SlotMap(), Abi = abi, Machine = new ContractChecks.ConventionMachine(Architecture.Arm64, abi.Convention), Helpers = HelperDirectory.Empty,
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = entries, ByAddress = new Dictionary<ulong, CodeEntry[]> { [0x100] = entries },
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]> { [(machine.Assembly, machine.Token)] = [new(RgctxKind.Class, own)], [(machine.Assembly, step.Token)] = [new(RgctxKind.Class, inner)] },
                MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        });
        var layout = facts.RuntimeLayout;
        var info = new Use(new Variable(facts.Abi.Classify(entries[0].Method!, out _)!.MethodInfo!.Register, 0), 64);
        static Expr At(Expr address, long offset) => new Load(new Binary(BinOp.Add, address, Expr.C((ulong)offset, 64), 64), 64);
        string Entry(Expr table)
        {
            var function = new MachineFunction { Entry = 0x100, Range = new(0x100, 16, CodeRegion.Managed, default),
                Blocks = [new Block(0x100) { End = 0x110, Statements = [new Return(0x100) { Value = new Load(table, 64) }] }] };
            function.Renumber();
            new IdiomRewriter(facts).ResolvePromotedMetadata(function, [], new MethodRef(step, [new ArrayRef(own, 1)], [new ArrayRef(inner, 1)]));
            return function.Blocks[0].Statements[0] is Return { Value: Symbol symbol } ? $"{symbol.Kind} {symbol.Value}" : "没有认出";
        }
        check.Equal("Class T[]", Entry(At(At(info, layout.MethodKlass), layout.ClassRgctxData)), "提升之后认出的类型表条目：是当前实例的");
        check.Equal("Class U[]", Entry(At(info, layout.MethodRgctxData)), "提升之后认出的方法表条目：是当前实例的");
        // 提升之前就认出、还没取条目的表：代入时一并带上实参。
        var early = new MachineFunction { Entry = 0x100, Range = new(0x100, 16, CodeRegion.Managed, default),
            Blocks = [new Block(0x100) { End = 0x110, Statements = [new Define(0x100, new Variable(Storage.Gpr(9), 1), new Symbol(SymbolKind.Rgctx, new RgctxTable(machine.Assembly, step.Token, "", null, null))), new Return(0x108)] }] };
        GenericContext.Instantiate(early, new MethodRef(step, [new ArrayRef(own, 1)], [new ArrayRef(inner, 1)]));
        check.Equal("T[] U[]", early.Blocks[0].Statements[0] is Define { Value: Symbol { Value: RgctxTable { TypeArguments: [var type], MethodArguments: [var argument] } } } ? $"{type} {argument}" : "没有实参", "代入时自身的表带上实参");
    }

    /// <summary>反向引用与槽见证只用于最外层的方法。</summary>
    private static void Evidence_OnlyOutermost(Assertions check)
    {
        var f = PoolFixture();
        var closed = new MethodRef(f.Take, [], [f.Env.Int32]);
        var facts = SlotFacts(f.Env, 0x8000, closed);
        InlineEvidence For(bool outermost, params MethodRef[] referenced) => InlineEvidence.For(facts, f.Env.Types, Env.Ref(f.Caller), 0x100, f.Summary, referenced, outermost);
        check.True(For(true) is { Referrers: not null, Witnessed: [var witness] } && witness.Equals(closed), "内联依据：最外层的方法用反向引用与槽见证");
        check.True(For(false) is { Referrers: null, Witnessed.Count: 0 }, "内联依据：恢复模板时不用反向引用与槽见证");
        check.Equal(0, For(true, closed).Witnessed.Count, "内联依据：语句里已经引用的方法不再作槽见证");
    }

    /// <summary>协程的启动方法：新建私有的状态机，写好接收者与实参，按 IEnumerator 返回。调用方内联了它，按 IEnumerator 使用。</summary>
    private sealed class StarterFixture
    {
        public readonly Env E = CreateEnv();
        public readonly TypeDef Owner, Machine;
        public readonly DefinitionRef Enumerator, OwnerRef, MachineRef;
        public readonly FieldDef Self, Delay, Current;
        public readonly MethodDef Constructor, OwnerConstructor, Start, Run, Caller, Move, Sibling;
        public readonly LocalValue Receiver, Held;

        public StarterFixture()
        {
            Enumerator = Env.Ref(E.AddType(E.Core, "System.Collections", "IEnumerator", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract));
            Owner = E.AddType(E.App, "App", "Owner", TypeAttributes.Public | TypeAttributes.Class);
            Machine = E.AddType(E.App, "", "<Wait>d__1", TypeAttributes.NestedPrivate | TypeAttributes.Class);
            Machine.DeclaringType = Owner;
            Machine.Interfaces = [Enumerator];
            Owner.NestedTypes = [Machine];
            (OwnerRef, MachineRef) = (Env.Ref(Owner), Env.Ref(Machine));
            Self = E.AddField(Machine, "<>4__this", FieldAttributes.Public, OwnerRef);
            Delay = E.AddField(Machine, "delay", FieldAttributes.Public, E.Int32);
            Current = E.AddField(Machine, "<>2__current", FieldAttributes.Public, Env.Ref(E.Obj));
            E.AddField(Machine, "<>1__state", FieldAttributes.Private, E.Int32);
            Constructor = E.AddMethod(Machine, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, E.Void, ("state", E.Int32));
            Move = E.AddMethod(Machine, "Move", MethodAttributes.Public, E.Void);
            OwnerConstructor = E.AddMethod(Owner, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, E.Void);
            Start = E.AddMethod(Owner, "Wait", MethodAttributes.Public, Enumerator, ("delay", E.Int32));
            Sibling = E.AddMethod(Owner, "Sibling", MethodAttributes.Public | MethodAttributes.Static, E.Void, ("seconds", E.Int32));
            var user = E.AddType(E.App, "App", "User", TypeAttributes.Public | TypeAttributes.Class);
            Run = E.AddMethod(user, "StartCoroutine", MethodAttributes.Public | MethodAttributes.Static, E.Void, ("routine", Enumerator));
            Caller = E.AddMethod(user, "Run", MethodAttributes.Public | MethodAttributes.Static, E.Void, ("seconds", E.Int32));
            (Receiver, Held) = (Env.Local(0, OwnerRef), Env.Local(1, MachineRef));
        }

        public ManagedValue Int(long value) => new ConstantValue((uint)value, E.Int32, 32);
        public ManagedStatement New(ulong at, LocalValue target, ManagedValue state) => new ManagedAssignment(at, target, new NewObjectValue(Env.Ref(Constructor), [state]));
        public ManagedStore Set(ulong at, LocalValue target, FieldDef field, ManagedValue value, bool pending = false) =>
            new(at, new FieldValue(target, Env.Ref(field), field.Type, value.Width) { Pending = pending ? new PendingAccess(at, "内存 字段对调用方不可访问", true) : null }, value);
        public ManagedStatement Use(ulong at, ManagedValue value) => new ManagedCall(at, new ManagedInvocation(Env.Ref(Run), null, [value], false), null);

        /// <summary>启动方法的方法体；state 是状态机的初始状态，more 是它另外做的事。</summary>
        public (MethodRef, ManagedBody) Starter(MethodDef? method = null, long state = 0, params ManagedStatement[] more)
        {
            var machine = Env.Local(2, MachineRef);
            return (Env.Ref(method ?? Start), Body(Env.Ref(method ?? Start), [New(1, machine, Int(state)), Set(2, machine, Self, new ArgumentValue(-1, OwnerRef, 64)),
                Set(3, machine, Delay, new ArgumentValue(0, E.Int32, 32)), .. more, new ManagedReturn(5, machine)]));
        }

        public TemplateResult Fold(ManagedStatement[] inlined, params (MethodRef Method, ManagedBody Body)[] templates) => Fold(Caller, inlined, templates);

        public TemplateResult Fold(MethodDef caller, ManagedStatement[] inlined, params (MethodRef Method, ManagedBody Body)[] templates)
        {
            MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
            var body = Body(Env.Ref(caller), [new ManagedAssignment(0x10, Receiver, new NewObjectValue(Env.Ref(OwnerConstructor), [])), .. inlined, new ManagedReturn(0x30, null)]);
            var evidence = new InlineEvidence(E.Types, Env.Ref(caller), Summary, referenced: [.. templates.Select(t => t.Method)]);
            return new InlineProof(E.Types, Env.Ref(caller), Summary, evidence).Run(body, new Dictionary<Variable, PendingConstruction>(), 20);
        }

        /// <summary>同一个类里内联的启动方法：成员都访问得到，只有新建状态机这一处待证。</summary>
        public ManagedStatement[] InlinedNearby(long state = 0) =>
            [new ManagedAssignment(0x11, Held, new NewObjectValue(Env.Ref(Constructor), [Int(state)]) { Pending = new PendingAccess(0x11, "内存 构造 只由启动方法新建", false) }),
                Set(0x12, Held, Self, Receiver), Set(0x13, Held, Delay, new ArgumentValue(0, E.Int32, 32))];

        /// <summary>调用方内联的启动方法：各处写入都是待证访问。</summary>
        public ManagedStatement[] Inlined(long state = 0, ManagedValue? self = null, ManagedValue? delay = null) =>
            [New(0x11, Held, Int(state)), Set(0x12, Held, Self, self ?? Receiver, true), Set(0x13, Held, Delay, delay ?? new ArgumentValue(0, E.Int32, 32), true)];
    }

    private static void Factory_StartsStateMachine(Assertions check)
    {
        var f = new StarterFixture();
        var seconds = new ArgumentValue(0, f.E.Int32, 32);
        ManagedStatement use = f.Use(0x20, f.Held);
        var folded = CallTo(f.Fold([.. f.Inlined(), use], f.Starter()), f.Start);
        check.True(folded is { Invocation: { Receiver: LocalValue receiver, Arguments: [ArgumentValue { Index: 0 }] } } && receiver.Variable.Equals(f.Receiver.Variable), "启动方法：新建状态机、写好接收者与实参，折回成对它的调用");
        check.True(CallTo(f.Fold([.. f.Inlined(delay: f.Int(7)), use], f.Starter()), f.Start) is { Invocation.Arguments: [ConstantValue { Bits: 7 }] }, "启动方法：实参从状态机的字段反解");

        void Different(string name, ManagedStatement[] inlined, params (MethodRef, ManagedBody)[] templates) =>
            check.True(CallTo(f.Fold([.. inlined, use], templates), f.Start) is null, $"启动方法反例：{name}");
        Different("启动方法里还写了别的字段", f.Inlined(), f.Starter(more: f.Set(4, Env.Local(2, f.MachineRef), f.Current, new ArgumentValue(-1, f.OwnerRef, 64))));
        Different("启动方法里还调用了别的方法", f.Inlined(), f.Starter(more: new ManagedCall(4, new ManagedInvocation(Env.Ref(f.Move), Env.Local(2, f.MachineRef), [], false), null)));
        Different("调用方少写了实参的字段", f.Inlined()[..2], f.Starter());
        Different("调用方多写了启动方法不写的字段", [.. f.Inlined(), f.Set(0x14, f.Held, f.Current, f.Receiver, true)], f.Starter());
        Different("初始状态不同（返回 IEnumerable 的是 -2）", f.Inlined(state: -2), f.Starter());
        Different("接收者可能为空，原代码没有判空", f.Inlined(self: new ConstantValue(0, f.OwnerRef, 64)), f.Starter());
        var other = f.E.AddMethod(f.Owner, "WaitAgain", MethodAttributes.Public, f.Enumerator, ("delay", f.E.Int32));
        Different("两个方法启动同一个状态机", f.Inlined(), f.Starter(), f.Starter(other));
        check.True(CallTo(f.Fold([.. f.Inlined(), use], f.Starter(), f.Starter(other, state: -2)), f.Start) is not null, "启动方法：另一个方法的初始状态不同时分得清");
        check.True(CallTo(f.Fold([.. f.Inlined(), use], f.Starter(), f.Starter(other, more: f.Use(4, Env.Local(2, f.MachineRef)))), other) is not null, "启动方法：另一个方法覆盖了更多语句时取它，不算分不出");
        // 不新建对象的两个相同方法照旧取第一个：行为相同，不丢掉原来能折回的。
        var secret = f.E.AddField(f.Owner, "secret", FieldAttributes.Private, f.OwnerRef);
        MethodDef Setter(string name) => f.E.AddMethod(f.Owner, name, MethodAttributes.Public | MethodAttributes.Static, f.E.Void, ("owner", f.OwnerRef));
        ManagedStore Write(ulong at, ManagedValue owner, bool pending) => new(at, new FieldValue(owner, Env.Ref(secret), f.OwnerRef, 64) { Pending = pending ? new PendingAccess(at, "内存 字段对调用方不可访问", true) : null }, owner);
        var (first, second) = (Setter("First"), Setter("Second"));
        (MethodRef, ManagedBody) Twin(MethodDef method) => (Env.Ref(method), Body(Env.Ref(method), Write(1, new ArgumentValue(0, f.OwnerRef, 64), false), new ManagedReturn(2, null)));
        check.True(CallTo(f.Fold([Write(0x11, f.Receiver, true)], Twin(second), Twin(first)), first) is not null, "两个不新建对象的方法相同时，仍取第一个");
    }

    /// <summary>状态机只由启动方法新建：同一个类的其他方法访问得到它，出现新建也说明内联了启动方法。</summary>
    private static void Factory_StartedNearby(Assertions check)
    {
        var f = new StarterFixture();
        ManagedStatement use = f.Use(0x20, f.Held);
        bool Elsewhere(MethodDef caller) => Cpp2CS.Recovery.Control.IteratorForms.StartedElsewhere(Env.Ref(f.Constructor), Env.Ref(caller));
        check.True(Elsewhere(f.Sibling), "状态机的新建：同类的其他方法里出现时待证");
        check.True(!Elsewhere(f.Start), "反例：启动方法自己新建状态机");
        check.True(!Elsewhere(f.Move), "反例：状态机自己的方法（GetEnumerator）新建状态机");
        check.True(!Cpp2CS.Recovery.Control.IteratorForms.StartedElsewhere(Env.Ref(f.OwnerConstructor), Env.Ref(f.Caller)), "反例：普通类型的构造不待证");
        check.True(CallTo(f.Fold(f.Sibling, [.. f.InlinedNearby(), use], f.Starter()), f.Start) is not null, "启动方法：同一个类里的内联也折回");
        var kept = f.Fold(f.Sibling, [.. f.InlinedNearby(state: -2), use], f.Starter());
        check.True(CallTo(kept, f.Start) is null && kept.Holes.Count == 0 && kept.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>()
            .Any(a => a.Value is NewObjectValue { Pending: null } created && created.Constructor.Method == f.Constructor), "启动方法反例：证不出时照原样新建，不留洞");
        var read = new ManagedAssignment(0x18, Env.Local(4, f.E.Int32), new FieldValue(f.Held, Env.Ref(f.Delay), f.E.Int32, 32));
        check.True(CallTo(f.Fold(f.Sibling, [.. f.InlinedNearby(), read, use], f.Starter()), f.Start) is null, "启动方法反例：同类的调用方还读了状态机的字段");
        // 候选只按状态机的名字取：同一个类里别的方法不为它恢复。
        var other = f.E.AddMethod(f.Owner, "Unrelated", MethodAttributes.Public, f.Enumerator, ("delay", f.E.Int32));
        check.True(CallTo(f.Fold(f.Sibling, [.. f.InlinedNearby(), use], f.Starter(other)), other) is null, "启动方法反例：名字对不上的方法不是候选");
    }

    /// <summary>承接的局部改成声明的返回类型；使用处要求状态机本身的类型时，原代码不可能是这次调用。</summary>
    private static void Factory_LocalTakesDeclaredType(Assertions check)
    {
        var f = new StarterFixture();
        var copy = Env.Local(3, f.MachineRef);
        TypeRef[] Types(TemplateResult result, params LocalValue[] locals) => [.. result.Body.Blocks.SelectMany(b => b.Statements)
            .SelectMany(s => ManagedValues.Of(s)).SelectMany(ManagedValues.Walk).OfType<LocalValue>().Where(l => locals.Any(x => x.Variable.Equals(l.Variable))).Select(l => l.Type).Distinct()];
        var used = f.Fold([.. f.Inlined(), new ManagedAssignment(0x18, copy, f.Held), f.Use(0x20, copy)], f.Starter());
        check.True(CallTo(used, f.Start) is not null && Types(used, f.Held, copy) is [var type] && type.Equals(f.Enumerator), "承接的局部：它和它的复制都改成声明的返回类型");
        var test = f.Fold([.. f.Inlined(), new ManagedCheck(0x18, new ComparisonValue(Cond.Eq, f.Held, new ConstantValue(0, f.MachineRef, 64), f.E.Bool), Env.Ref(f.E.NreCtor)), f.Use(0x20, f.Held)], f.Starter());
        check.True(CallTo(test, f.Start) is not null, "承接的局部：与空比较不要求类型");
        foreach (var (name, statement) in new (string, ManagedStatement)[]
        {
            ("读状态机的字段", new ManagedAssignment(0x18, Env.Local(4, f.E.Int32), new FieldValue(f.Held, Env.Ref(f.Delay), f.E.Int32, 32))),
            ("调用状态机自己的方法", new ManagedCall(0x18, new ManagedInvocation(Env.Ref(f.Move), f.Held, [], false), null)),
            ("取局部的地址", new ManagedAssignment(0x18, Env.Local(4, new ByRefRef(f.MachineRef)), new AddressValue(f.Held))),
        })
            check.True(CallTo(f.Fold([.. f.Inlined(), statement, f.Use(0x20, f.Held)], f.Starter()), f.Start) is null, $"承接的局部反例：{name}");

        // 以下直接给出折回后的方法体，逐条看承接的局部能不能改类型。
        var result = Env.Local(5, f.Enumerator);
        var call = new ManagedCall(0x11, new ManagedInvocation(Env.Ref(f.Start), f.Receiver, [f.Int(1)], false), result) { Inlined = true };
        var make = f.E.AddMethod(f.Owner, "Make", MethodAttributes.Public | MethodAttributes.Static, f.MachineRef);
        var keep = f.E.AddMethod(f.Owner, "Keep", MethodAttributes.Public | MethodAttributes.Static, f.MachineRef);
        var box = f.E.AddMethod(f.E.AddType(f.E.App, "App", "Box", TypeAttributes.Public | TypeAttributes.Class), ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void, ("machine", f.MachineRef));
        var field = f.E.AddField(f.Owner, "machine", FieldAttributes.Public, f.MachineRef);
        TypeRef? Widened(MethodDef method, IReadOnlyList<ManagedStatement> statements, params ManagedRegion[] regions)
        {
            var body = Body(Env.Ref(method), [call, new ManagedAssignment(0x12, f.Held, result), .. statements]) with { Regions = regions };
            return ReturnedLocals.Widen(body, Env.Ref(f.Start), f.E.Types) is { } widened ? widened.Blocks[0].Statements.OfType<ManagedAssignment>().First().Target.Type : null;
        }
        ManagedStatement end = new ManagedReturn(0x30, null);
        ManagedValue condition = new ComparisonValue(Cond.Eq, f.Int(1), f.Int(2), f.E.Bool);
        ChoiceValue Choose(DefinitionRef type) => new(condition, f.Held, new ConstantValue(0, type, 64), type, 64);
        Same(true, "按 IEnumerator 选择", Widened(f.Caller, [f.Use(0x20, Choose(f.Enumerator)), end]));
        Same(false, "按状态机的类型选择", Widened(f.Caller, [f.Use(0x20, Choose(f.MachineRef)), end]));
        void Same(bool expected, string name, TypeRef? type) => check.True(expected ? type?.Equals(f.Enumerator) == true : type is null, $"承接的局部{(expected ? "" : "反例")}：{name}");
        Same(true, "另一处赋值是空引用", Widened(f.Caller, [new ManagedAssignment(0x20, f.Held, new ConstantValue(0, f.Enumerator, 64)), end]));
        Same(false, "另一处赋值不是 IEnumerator", Widened(f.Caller, [new ManagedAssignment(0x20, f.Held, f.Receiver), end]));
        Same(true, "另一处是返回状态机的调用的结果", Widened(f.Caller, [new ManagedCall(0x20, new ManagedInvocation(Env.Ref(make), null, [], false), f.Held), end]));
        Same(false, "另一处是返回别的类型的调用的结果", Widened(f.Caller, [new ManagedCall(0x20, new ManagedInvocation(Env.Ref(make), null, [], false), f.Held with { Type = f.OwnerRef }), end]));
        Same(false, "在受约束的调用里作接收者", Widened(f.Caller, [new ManagedCall(0x20, new ManagedInvocation(Env.Ref(f.Move), f.Held, [], true) { Constraint = f.MachineRef }, null), end]));
        Same(true, "返回类型就是 IEnumerator 的方法返回它", Widened(f.Start, [new ManagedReturn(0x20, f.Held)]));
        Same(false, "返回类型是状态机的方法返回它", Widened(keep, [new ManagedReturn(0x20, f.Held)]));
        Same(false, "存进状态机类型的字段", Widened(f.Caller, [new ManagedStore(0x20, new FieldValue(f.Receiver, Env.Ref(field), f.MachineRef, 64), f.Held), end]));
        Same(false, "作要求状态机类型的构造实参", Widened(f.Caller, [new ManagedAssignment(0x20, Env.Local(6, Env.Ref(box.Owner)), new NewObjectValue(Env.Ref(box), [f.Held])), end]));
        Same(false, "抛出它", Widened(f.Caller, [new ManagedThrow(0x20, f.Held)]));
        Same(false, "它是异常处理块的异常变量", Widened(f.Caller, [end], new ManagedRegion([0], 0, [0], f.Held, ManagedRegionKind.Catch)));
        var unrelated = Env.Local(7, f.OwnerRef);
        var kept = ReturnedLocals.Widen(Body(Env.Ref(f.Caller), call, new ManagedAssignment(0x12, unrelated, result), end), Env.Ref(f.Start), f.E.Types);
        check.True(kept?.Blocks[0].Statements.OfType<ManagedAssignment>().Single().Target.Type.Equals(f.OwnerRef) == true, "承接的局部：两个类型没有继承关系时不归这里管，原样保留");
        check.True(ReturnedLocals.Creates(f.Starter().Item2) && !ReturnedLocals.Creates(Body(Env.Ref(make), new ManagedAssignment(1, f.Held, new NewObjectValue(Env.Ref(f.Constructor), [f.Int(0)])), new ManagedReturn(2, f.Receiver))),
            "返回自己新建的对象才算工厂");
        var span = f.E.AddType(f.E.Core, "Core", "Span", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
        var spanConstructor = f.E.AddMethod(span, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void, ("length", f.E.Int32));
        check.True(!ReturnedLocals.Creates(Body(Env.Ref(make), new ManagedReturn(2, new NewObjectValue(Env.Ref(spanConstructor), [f.Int(0)]))))
            && ReturnedLocals.Creates(Body(Env.Ref(make), new ManagedReturn(2, new NewObjectValue(Env.Ref(f.Constructor), [f.Int(0)])))), "返回结构体值的不算工厂，直接返回新对象的算");
    }

    /// <summary>区域里分配的对象不在入口时就有的引用和指针能到的地方，逃逸之后也一样；事件的结果可能就是它，分不开。</summary>
    private static void Created_ApartFromEarlierPointers(Assertions check)
    {
        var e = CreateEnv();
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var (boxRef, field) = (Env.Ref(box), e.AddField(box, "value", FieldAttributes.Public, e.Int32));
        var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void);
        var terms = new TermTable(e.Types);
        var interpreter = new Interpreter(e.Types, new Solver(terms, e.Types), new InlineEvidence(e.Types, Env.Ref(caller), _ => null));
        var side = new SideState { Frames = [new Frame { Program = Cpp2CS.Recovery.Inlining.Program.Compile(Body(Env.Ref(caller), new ManagedReturn(1, null)), e.Types), Id = 0, Arguments = [], Temps = [terms.Zero64] }] };
        Term Finished(EventKind kind, TypeRef type, int serial)
        {
            var happened = new EventInfo(kind, kind == EventKind.Call ? Env.Ref(caller) : type, null, [], false) { ResultType = type };
            var result = interpreter.Result(happened, serial)!;
            side.Stop = null;
            interpreter.Complete(side, happened, result);
            return result;
        }
        var array = new ArrayRef(e.Int32, 1);
        var (created, items, returned) = (Finished(EventKind.Allocate, boxRef, 1), Finished(EventKind.Allocate, array, 2), interpreter.Result(new EventInfo(EventKind.Call, Env.Ref(caller), null, [], false) { ResultType = boxRef }, 3)!);
        interpreter.Escape(side, created);
        interpreter.Escape(side, items);
        Term Value(Term target) => terms.FieldRoot(target, terms.Path([Env.Ref(field)]));
        Term Through(Term address) => terms.ReferenceRoot(address, FieldPath.Empty);
        foreach (var (name, earlier, value) in new[]
        {
            ("实参", true, interpreter.Atom(AtomKind.Argument, 0, boxRef)), ("入口的局部", true, interpreter.Atom(AtomKind.Entry, Env.Local(0, boxRef).Variable, boxRef)),
            ("模板的形参", false, interpreter.Atom(AtomKind.Formal, 0, boxRef)), ("调用的结果", false, returned),
        })
        {
            check.Equal(!earlier, interpreter.MayOverlap(side, Value(created), Value(value)), $"新对象与{name}：字段");
            check.Equal(!earlier, interpreter.MayOverlap(side, Value(value), Value(created)), $"新对象与{name}：字段，次序相反");
            check.Equal(!earlier, interpreter.MayOverlap(side, Through(value), Value(created)), $"新对象与{name}：经指针的写入");
            check.Equal(!earlier, interpreter.MayOverlap(side, terms.ElementRoot(items, terms.Constant(0, 32), FieldPath.Empty), Through(value)), $"新数组与{name}：经指针的写入");
        }
        check.True(interpreter.MayOverlap(side, Value(interpreter.Atom(AtomKind.Argument, 0, boxRef)), Value(returned)), "调用的结果可能就是实参");
        // 各路径各自编号：一条路径上第一个事件是分配，另一条路径上是调用。
        check.True(!ReferenceEquals(created, interpreter.Result(new EventInfo(EventKind.Call, Env.Ref(caller), null, [], false) { ResultType = boxRef }, 1)), "同一序号的分配与调用，结果不是同一个项");
        var nullable = new DefinitionRef(e.AddType(e.Core, "System", "Nullable", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true), []);
        EventInfo Boxed(TypeRef type) => new(EventKind.Box, type, null, [], false) { ResultType = Env.Ref(e.Obj) };
        check.True(Boxed(e.Int32).Creates && !Boxed(nullable).Creates, "可空类型装箱可能得到空引用，不算新对象");
    }

    /// <summary>闭包的构造函数内联成基类构造，之后先清零 out 参数再读闭包的字段：清零写不到刚分配的闭包上，构造成立。</summary>
    private static void Created_ClosureBeforeOutParameter(Assertions check)
    {
        var e = CreateEnv();
        var parent = Env.Ref(e.AddMethod(e.Obj, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, e.Void));
        var closure = e.AddType(e.App, "App", "Closure", TypeAttributes.Public | TypeAttributes.Class);
        var (closureRef, field) = (Env.Ref(closure), e.AddField(closure, "kind", FieldAttributes.Public, e.Int32));
        var constructor = Env.Ref(e.AddMethod(closure, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, e.Void));
        var user = e.AddType(e.App, "App", "User", TypeAttributes.Public | TypeAttributes.Class);
        var use = Env.Ref(e.AddMethod(user, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("kind", e.Int32)));
        var caller = Env.Ref(e.AddMethod(user, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("kind", e.Int32), ("result", new ByRefRef(e.Int32))));
        var (local, read) = (Env.Local(0, closureRef), Env.Local(2, e.Int32));
        ManagedValue Kind() => new FieldValue(local, Env.Ref(field), e.Int32, 32);
        var body = new ManagedBody(caller, [
            new ManagedBlock(0, [new ManagedCall(0x10, new ManagedInvocation(parent, local, [], false), null), new ManagedStore(0x11, Kind(), new ArgumentValue(0, e.Int32, 32)),
                new ManagedStore(0x13, new IndirectValue(new ArgumentValue(1, new ByRefRef(e.Int32), 64), e.Int32, 32), new ConstantValue(0, e.Int32, 32)), new ManagedJump(0x14, new(0x20, []))]),
            new ManagedBlock(0x20, [new ManagedAssignment(0x20, read, Kind()), new ManagedCall(0x21, new ManagedInvocation(use, null, [read], false), null), new ManagedReturn(0x22, null)])]);
        MethodRecoveryResult? Summary(MethodRef m) => m.Equals(constructor)
            ? new(m, 0x100, Body(constructor, new ManagedCall(1, new ManagedInvocation(parent, new ArgumentValue(-1, closureRef, 64), [], false), null), new ManagedReturn(2, null)), []) : null;
        var result = new InlineProof(e.Types, caller, Summary, new InlineEvidence(e.Types, caller, Summary)).Run(body, new Dictionary<Variable, PendingConstruction> { [local.Variable] = new(0x10, closureRef, parent) }, 20);
        check.True(result.Holes.Count == 0 && result.Body.Blocks[0].Statements[0] is ManagedAssignment { Value: NewObjectValue { Transparent: true } }, "闭包构造：之后清零 out 参数不妨碍证明");
    }

    private static TemplateResult Inline(Env e, ManagedBody caller, params (MethodDef Method, ManagedBody Body)[] templates)
    {
        MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => Env.Ref(t.Method).Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
        var evidence = new InlineEvidence(e.Types, caller.Method, Summary, referenced: [.. templates.Select(t => Env.Ref(t.Method))]);
        return new InlineProof(e.Types, caller.Method, Summary, evidence).Run(caller, new Dictionary<Variable, PendingConstruction>(), 40);
    }

    private static ManagedValue Private(ManagedValue receiver, FieldDef field, int width, bool pending) =>
        new FieldValue(receiver, Env.Ref(field), field.Type, width) { Pending = pending ? new PendingAccess(0x11, "内存 字段对调用方不可访问", false) : null };

    /// <summary>bool TryRead(box, out value)：内联后 out 的写入没有了，调用方直接用取到的值。折回时给它一个新局部，之后从局部取值。</summary>
    private static void Region_OutParameterKeptInRegister(Assertions check)
    {
        foreach (var (name, attributes, scaled, inside, expected) in new[]
        {
            ("out 参数传新局部的地址", ParameterAttributes.Out, false, false, true), ("分派的出口在块中间", ParameterAttributes.Out, false, true, true),
            ("ref 参数的原值不知道", ParameterAttributes.None, false, false, false), ("用的值取不回来", ParameterAttributes.Out, true, false, false),
        })
        {
            var e = CreateEnv();
            var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
            var boxRef = Env.Ref(box);
            var load = Env.Ref(e.AddMethod(box, "Load", MethodAttributes.Private | MethodAttributes.Static, e.Int32, ("box", boxRef)));
            var touch = Env.Ref(e.AddMethod(box, "Touch", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("box", boxRef)));
            var read = e.AddMethodWithAttrs(box, "TryRead", MethodAttributes.Public | MethodAttributes.Static, e.Bool, ("box", boxRef, ParameterAttributes.None), ("value", new ByRefRef(e.Int32), attributes));
            var user = e.AddType(e.App, "App", "User", TypeAttributes.Public | TypeAttributes.Class);
            var use = Env.Ref(e.AddMethod(user, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("value", e.Int32)));
            var caller = Env.Ref(e.AddMethod(user, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("box", boxRef)));
            var (self, zero, target, held) = (new ArgumentValue(0, boxRef, 64), new ConstantValue(0, e.Int32, 32), new IndirectValue(new ArgumentValue(1, new ByRefRef(e.Int32), 64), e.Int32, 32), Env.Local(0, e.Int32));
            ManagedStatement Use(ulong at, ManagedValue value) => new ManagedCall(at, new ManagedInvocation(use, null, [value], false), null);
            ManagedStatement Load(ulong at, bool pending) => new ManagedCall(at, new ManagedInvocation(load, null, [self], false), held) { Pending = pending ? Denied(at) : null };
            ManagedStatement[] Touch(ulong at, bool pending) => inside ? [new ManagedCall(at, new ManagedInvocation(touch, null, [self], false), null) { Pending = pending ? Denied(at) : null }] : [];
            ManagedStatement Test(ulong at, ulong yes, ulong no) => new ManagedBranch(at, new ComparisonValue(Cond.Eq, held, zero, e.Bool), new(yes, []), new(no, []));
            // scaled：模板给出的是取到的值的平方，调用方用的是取到的值本身，从 out 反解不回来。
            ManagedValue given = scaled ? new BinaryValue(BinOp.Mul, held, held, e.Int32, 32) : held;
            var template = new ManagedBody(Env.Ref(read), [
                new ManagedBlock(0, [new ManagedStore(0, target, zero), Load(1, false), Test(2, 0x10, 0x20)]),
                new ManagedBlock(0x10, [new ManagedReturn(0x10, new ConstantValue(0, e.Bool, 8))]),
                new ManagedBlock(0x20, [.. Touch(0x20, false), new ManagedStore(0x21, target, given), new ManagedReturn(0x22, new ConstantValue(1, e.Bool, 8))])]);
            var body = new ManagedBody(caller, [
                new ManagedBlock(0, [Load(0x101, true), Test(0x102, 0x110, 0x120)]),
                new ManagedBlock(0x110, [Use(0x110, new ConstantValue(9, e.Int32, 32)), new ManagedReturn(0x111, null)]),
                new ManagedBlock(0x120, [.. Touch(0x120, true), Use(0x121, held), new ManagedReturn(0x122, null)])]);
            var result = Inline(e, body, (read, template));
            check.Equal(expected, CallTo(result, read) is { Invocation.Arguments: [ArgumentValue { Index: 0 }, AddressValue { Target: LocalValue output }] } && CallTo(result, load.Method) is null && CallTo(result, touch.Method) is null
                && result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Invocation is { Method: var called, Arguments: [LocalValue passed] } && called.Equals(use) && passed.Variable.Equals(output.Variable)
                    || result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().Any(a => a.Target.Variable.Equals(held.Variable) && a.Value is LocalValue from && from.Variable.Equals(output.Variable))
                    || result.Body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Edges).SelectMany(x => x.Copies).Any(x => x.Value is LocalValue from && from.Variable.Equals(output.Variable))), $"折回 out 参数：{name}");
            check.Equal(result.Body.Blocks.Count, result.Body.Blocks.Select(b => b.Address).Distinct().Count(), $"折回 out 参数：块的地址不重复（{name}）");
        }
    }

    /// <summary>
    /// Hurt(box, damage) 先看 box.dead，再调用私有的 Apply。调用方内联后，实参里的取整被移到判断之后：取整只是计算，不挡住区域；
    /// 区域要从判断开始，否则会写成先判断一遍、再调用自己又判断一遍的方法。
    /// </summary>
    private static void Region_StartsBeforeTheTests(Assertions check)
    {
        var e = CreateEnv();
        var number = e.Types.Double;
        var math = e.AddType(e.Core, "System", "Math", TypeAttributes.Public | TypeAttributes.Class);
        MethodDef Of(TypeDef owner, string name, params TypeRef[] parameters) => e.AddMethod(owner, name, MethodAttributes.Public | MethodAttributes.Static, number, [.. parameters.Select((p, i) => ($"p{i}", p))]);
        var floor = Of(math, "Floor", number);
        var box = e.AddType(e.Core, "Core", "Box", TypeAttributes.Public | TypeAttributes.Class);
        var (boxRef, dead) = (Env.Ref(box), e.AddField(box, "dead", FieldAttributes.Public, e.Bool));
        var apply = Env.Ref(e.AddMethod(box, "Apply", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("box", boxRef), ("damage", number)));
        var hurt = e.AddMethod(box, "Hurt", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("box", boxRef), ("damage", number));
        var user = e.AddType(e.App, "App", "User", TypeAttributes.Public | TypeAttributes.Class);
        var other = Of(user, "Floor", number);
        var caller = Env.Ref(e.AddMethod(user, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("box", boxRef), ("damage", number)));
        var (self, damage, flag, rounded) = (new ArgumentValue(0, boxRef, 64), new ArgumentValue(1, number, 64), Env.Local(0, e.Bool), Env.Local(1, number) with { Width = 64 });
        ManagedBlock Test(ManagedValue receiver, ulong next, ulong end, params ManagedStatement[] before) => new(0, [.. before, new ManagedAssignment(1, flag, new FieldValue(receiver, Env.Ref(dead), e.Bool, 8)),
            new ManagedBranch(2, new ComparisonValue(Cond.Ne, flag, new ConstantValue(0, e.Bool, 8), e.Bool), new(end, []), new(next, []))]);
        var template = new ManagedBody(Env.Ref(hurt), [Test(self, 0x10, 0x20), new ManagedBlock(0x10, [new ManagedCall(0x10, new ManagedInvocation(apply, null, [self, damage], false), null), new ManagedReturn(0x11, null)]), new ManagedBlock(0x20, [new ManagedReturn(0x20, null)])]);
        var own = new ManagedAssignment(0, Env.Local(5, e.Int32), new ConstantValue(3, e.Int32, 32));
        TemplateResult Folded(MethodDef computed, params ManagedStatement[] before) => Inline(e, new ManagedBody(caller, [Test(self, 0x110, 0x120, before),
            new ManagedBlock(0x110, [new ManagedCall(0x110, new ManagedInvocation(Env.Ref(computed), null, [damage], false), rounded),
                new ManagedCall(0x111, new ManagedInvocation(apply, null, [self, rounded], false), null) { Pending = Denied(0x111) }, new ManagedJump(0x112, new(0x120, []))]),
            new ManagedBlock(0x120, [new ManagedReturn(0x120, null)])]), (hurt, template));
        var result = Folded(floor);
        check.True(CallTo(result, hurt) is { Invocation.Arguments: [_, UnaryValue { Op: UnOp.FFloor }] }, "实参里的取整移到了判断之后：照样折回");
        check.True(!result.Body.Blocks.SelectMany(b => b.Statements).Any(s => s is ManagedBranch || ManagedValues.Of(s).SelectMany(ManagedValues.Walk).Any(v => v is FieldValue)), "区域从判断开始：调用之外不再判断一遍，读判断用的字段也不留下");
        var kept = Folded(floor, own);
        check.True(CallTo(kept, hurt) is not null && kept.Body.Blocks[0].Statements is [ManagedAssignment first, ManagedCall, ..] && first == own, "判断之前是调用方自己的语句：到它为止，不吞进来");
        check.True(CallTo(Folded(other), hurt) is null, "反例：判断之后有别的调用，不能移到折回的调用之前");
        check.True(MathFunctions.Operation(Env.Ref(floor)) == UnOp.FFloor && MathFunctions.Operation(Env.Ref(other)) is null && MathFunctions.Operation(Env.Ref(Of(math, "Sin", number))) is null
            && MathFunctions.Operation(Env.Ref(Of(math, "Floor", e.Types.String))) is null && MathFunctions.Operation(Env.Ref(Of(math, "Round", number, e.Int32))) is null, "写成运算的数学方法：按所在类型、名字与形参认");
    }

    /// <summary>接收者是经访问器取出的结构体（枚举器的 Current）：先复制到临时局部再调用；方法改写自己的字段时不成立。</summary>
    private static void Region_ReceiverIsACopy(Assertions check)
    {
        foreach (var writes in new[] { false, true })
        {
            var e = CreateEnv();
            var key = e.AddType(e.Core, "Core", "Key", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
            var (keyRef, items) = (Env.Ref(key), e.AddField(key, "items", FieldAttributes.Private, e.Int32));
            e.Layouts.Struct(key, keyRef, (items, e.Int32, 4, 0));
            var walker = e.AddType(e.Core, "Core", "Walker", TypeAttributes.Public | TypeAttributes.Sealed, isValue: true);
            var (walkerRef, current) = (Env.Ref(walker), e.AddField(walker, "current", FieldAttributes.Private, keyRef));
            e.Layouts.Struct(walker, walkerRef, (current, keyRef, 4, 0));
            var getCurrent = e.AddMethod(walker, "get_Current", MethodAttributes.Public, keyRef);
            var next = e.AddMethod(key, "Next", MethodAttributes.Public, e.Int32);
            var user = e.AddType(e.App, "App", "User", TypeAttributes.Public | TypeAttributes.Class);
            var make = Env.Ref(e.AddMethod(user, "Make", MethodAttributes.Public | MethodAttributes.Static, walkerRef));
            var use = Env.Ref(e.AddMethod(user, "Use", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("value", e.Int32)));
            var look = Env.Ref(e.AddMethod(user, "Look", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("walker", walkerRef)));
            var caller = Env.Ref(e.AddMethod(user, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void));
            ManagedValue More(ManagedValue value) => new BinaryValue(BinOp.Add, value, new ConstantValue(1, e.Int32, 32), e.Int32, 32);
            var (local, read, self) = (Env.Local(0, walkerRef), Env.Local(1, e.Int32), new ArgumentValue(-1, new ByRefRef(keyRef), 64));
            // 写进去的不是零：写成零时整个 walker 都是零，写回来就是 default，不丢内容。
            ManagedStatement[] write = writes ? [new ManagedStore(2, Private(self, items, 32, false), new ConstantValue(7, e.Int32, 32))] : [];
            ManagedValue Inner(bool pending) => new FieldValue(local, Env.Ref(current), keyRef, 0) { Pending = pending ? new PendingAccess(0x11, "内存 字段对调用方不可访问", false) : null };
            var result = Inline(e, Body(caller, [new ManagedCall(0x10, new ManagedInvocation(make, null, [], false), local), new ManagedAssignment(0x11, read, More(Private(Inner(true), items, 32, true))),
                    .. writes ? [new ManagedStore(0x12, Private(Inner(true), items, 32, true), new ConstantValue(7, e.Int32, 32))] : Array.Empty<ManagedStatement>(),
                    new ManagedCall(0x13, new ManagedInvocation(use, null, [read], false), null), new ManagedCall(0x14, new ManagedInvocation(look, null, [local], false), null), new ManagedReturn(0x15, null)]),
                (getCurrent, Body(Env.Ref(getCurrent), new ManagedReturn(1, new FieldValue(new ArgumentValue(-1, new ByRefRef(walkerRef), 64), Env.Ref(current), keyRef, 0)))),
                (next, Body(Env.Ref(next), [new ManagedAssignment(1, read, More(Private(self, items, 32, false))), .. write, new ManagedReturn(3, read)])));
            check.Equal(!writes, CallTo(result, next) is { Invocation.Receiver: AddressValue { Target: LocalValue copy } } && !copy.Variable.Equals(local.Variable),
                writes ? "接收者是副本反例：方法改写了自己的字段" : "接收者是经访问器取出的结构体：复制到临时局部再调用");
        }
    }
}

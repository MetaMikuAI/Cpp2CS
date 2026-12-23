using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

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
        Witness_TypesFit(check);
        Witness_StepLimit(check);
        Evidence_OnlyOutermost(check);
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
}

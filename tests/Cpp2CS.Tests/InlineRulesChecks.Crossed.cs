using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>几条能力同时用上的情形：各自成立，合在一起才可能出错。反例都是两段行为不同的代码，折回就是写错。</summary>
internal static partial class InlineRulesChecks
{
    private const MethodAttributes PublicConstructor = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;

    private static void Crossed(Assertions check)
    {
        Crossed_FieldGivenWhileLent(check);
        Crossed_ClassConstructorWritesLent(check);
        Crossed_FieldOverwrittenAfterConstructor(check);
        Crossed_FieldWrittenThroughAddress(check);
        Crossed_CheckedFieldReplaced(check);
        Crossed_ConstructedOverItself(check);
        Crossed_CopyThenFieldWritten(check);
        Crossed_KeptCallInLoop(check);
        Crossed_KeptCallAndOpenedHelper(check);
        Crossed_KeptCallRunsConstructor(check);
        Crossed_KeptCallTriedTwice(check);
        Crossed_OverwrittenAfterLoop(check);
        Crossed_LoopStartAfterRetry(check);
        Crossed_ObjectInsideNewObject(check);
        Crossed_ObjectInsideConstructed(check);
        Crossed_ObjectLentByReference(check);
        Crossed_LocalReplacedThroughAddress(check);
    }

    /// <summary>x = new Slot(y, ref y)：构造函数先改写 y，再把按值收到的那一份写进字段。字段里是改写之前的 y，后面读的 y 已经不是它；按引用传的是另一个局部时还是它。</summary>
    private static void Crossed_FieldGivenWhileLent(Assertions check)
    {
        foreach (var argument in new[] { false, true })
            foreach (var same in new[] { true, false })
            {
                var f = new Lab();
                var slot = f.Class("Slot");
                var (type, reference) = (Env.Ref(slot), new ByRefRef(f.E.Int32));
                var (value, copy) = (f.E.AddField(slot, "value", FieldAttributes.Private, f.E.Int32), f.E.AddField(slot, "copy", FieldAttributes.Private, f.E.Int32));
                var steps = f.E.AddField(slot, "steps", FieldAttributes.Private, f.E.Int32);
                var create = f.E.AddMethod(slot, ".ctor", PublicConstructor, f.E.Void, ("v", f.E.Int32), ("next", reference));
                var keep = f.Instance(slot, "Keep", f.E.Void);
                var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
                var (self, made, y, z, held) = (new ArgumentValue(-1, type, 64), f.Local(1, type), f.Local(2, f.E.Int32), f.Local(3, f.E.Int32), f.Local(4, f.E.Int32));
                var createBody = f.One(create, new ManagedStore(1, new IndirectValue(f.Arg(1, reference), f.E.Int32, 32), f.Int(7)), new ManagedStore(2, f.Field(self, value), f.Arg(0, f.E.Int32)), new ManagedReturn(3, null));
                ManagedValue number = argument ? f.Arg(0, f.E.Int32) : y;
                var result = f.Fold(caller, f.One(caller, f.Let(0xe, y, f.Arg(0, f.E.Int32)), f.Let(0xf, z, f.Int(0)), f.Let(0x10, made, new NewObjectValue(Env.Ref(create), [number, new AddressValue(same ? number : z)]) { Transparent = true, ProofBody = createBody }),
                        new ManagedStore(0x11, f.Field(made, steps, 0x11, true), f.Int(1)), new ManagedStore(0x12, f.Field(made, copy, 0x12, true), number), f.Call(0x13, f.Use, null, null, made), new ManagedReturn(0x14, null)),
                    (create, createBody), (keep, f.One(keep, new ManagedStore(1, f.Field(self, steps), f.Int(1)), f.Let(2, held, f.Field(self, value)), new ManagedStore(3, f.Field(self, copy), held), new ManagedReturn(4, null))));
                check.Equal(!same, Lab.Found(result, keep) is not null, $"叠加：{(argument ? "实参" : "局部")}按值传给构造函数，按引用传的{(same ? "也是它" : "是另一个局部")}");
            }
    }

    /// <summary>类的构造函数先写自己的字段、再经引用改写收到的局部：之前知道的内容不再成立。</summary>
    private static void Crossed_ClassConstructorWritesLent(Assertions check)
    {
        foreach (var written in new[] { false, true })
        {
            var f = new Lab();
            var slot = f.Class("Slot");
            var (type, reference) = (Env.Ref(slot), new ByRefRef(f.E.Int32));
            var (value, copy) = (f.E.AddField(slot, "value", FieldAttributes.Private, f.E.Int32), f.E.AddField(slot, "copy", FieldAttributes.Private, f.E.Int32));
            var create = f.E.AddMethod(slot, ".ctor", PublicConstructor, f.E.Void, ("v", f.E.Int32), ("next", reference));
            var reset = f.Instance(slot, "Reset", f.E.Void);
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            var (self, made, y) = (new ArgumentValue(-1, type, 64), f.Local(1, type), f.Local(2, f.E.Int32));
            ManagedStatement[] change = written ? [new ManagedStore(2, new IndirectValue(f.Arg(1, reference), f.E.Int32, 32), f.Int(7))] : [];
            var createBody = f.One(create, [new ManagedStore(1, f.Field(self, value), f.Arg(0, f.E.Int32)), .. change, new ManagedReturn(3, null)]);
            var result = f.Fold(caller, f.One(caller, f.Let(0xf, y, f.Int(5)), f.Let(0x10, made, new NewObjectValue(Env.Ref(create), [f.Arg(0, f.E.Int32), new AddressValue(y)]) { Transparent = true, ProofBody = createBody }),
                    new ManagedStore(0x11, f.Field(made, copy, 0x11, true), y), f.Call(0x12, f.Use, null, null, made), new ManagedReturn(0x13, null)),
                (create, createBody), (reset, f.One(reset, new ManagedStore(1, f.Field(self, copy), f.Int(5)), new ManagedReturn(2, null))));
            // 没有改写时要不要沿用旧内容是能力问题，只要求改写时不沿用。
            if (written) check.True(Lab.Found(result, reset) is null, "叠加：类的构造函数写过自己的字段之后，又改写按引用收到的局部");
        }
    }

    /// <summary>构造函数写过的字段随后又改写，经同一个对象的另一个局部改写也一样：里面是后来写的。</summary>
    private static void Crossed_FieldOverwrittenAfterConstructor(Assertions check)
    {
        foreach (var (name, alias, read, expected) in new[] { ("读的是后来写的", false, 8, true), ("读的是构造函数写的", false, 9, false), ("经另一个局部改写，读的是构造函数写的", true, 9, false) })
        {
            var f = new Lab();
            var slot = f.Class("Slot");
            var type = Env.Ref(slot);
            var (value, copy) = (f.E.AddField(slot, "value", FieldAttributes.Public, f.E.Int32), f.E.AddField(slot, "copy", FieldAttributes.Private, f.E.Int32));
            var steps = f.E.AddField(slot, "steps", FieldAttributes.Private, f.E.Int32);
            var create = f.E.AddMethod(slot, ".ctor", PublicConstructor, f.E.Void);
            var keep = f.Instance(slot, "Keep", f.E.Void);
            var caller = f.Caller(f.E.Void);
            var (self, made, other, held) = (new ArgumentValue(-1, type, 64), f.Local(1, type), f.Local(2, type), f.Local(3, f.E.Int32));
            var createBody = f.One(create, new ManagedStore(1, f.Field(self, value), f.Int(9)), new ManagedReturn(2, null));
            var result = f.Fold(caller, f.One(caller, f.Let(0x10, made, new NewObjectValue(Env.Ref(create), []) { Transparent = true, ProofBody = createBody }), f.Let(0x11, other, made),
                    new ManagedStore(0x12, f.Field(alias ? other : made, value), f.Int(8)), new ManagedStore(0x13, f.Field(made, steps, 0x13, true), f.Int(1)), new ManagedStore(0x14, f.Field(made, copy, 0x14, true), f.Int(read)), f.Call(0x15, f.Use, null, null, made), f.Call(0x16, f.Use, null, null, other), new ManagedReturn(0x17, null)),
                (create, createBody), (keep, f.One(keep, new ManagedStore(1, f.Field(self, steps), f.Int(1)), f.Let(2, held, f.Field(self, value)), new ManagedStore(3, f.Field(self, copy), held), new ManagedReturn(4, null))));
            check.Equal(expected, Lab.Found(result, keep) is not null, $"叠加：构造之后又改写字段，{name}");
        }
    }

    /// <summary>x = s.a（或 t = s）之后改写 s.a：下降时写成经 s 的地址写，折回之后写成直接写 s 的字段，两种都要作废先前的等式。</summary>
    private static void Crossed_FieldWrittenThroughAddress(Assertions check)
    {
        foreach (var (name, whole, given, direct, field, expected) in new[]
        {
            ("先读出一个字段，再经地址改写它", false, false, false, 0, false), ("先读出一个字段，再经地址改写另一个", false, false, false, 1, true), ("先读出一个字段，再直接改写它", false, false, true, 0, false),
            ("先整个抄一份，再经地址改写一个字段", true, false, false, 0, false), ("先整个抄一份，再直接改写一个字段", true, false, true, 0, false), ("先把实参整个抄一份，再经地址改写一个字段", true, true, false, 0, false),
        })
        {
            var f = new Lab();
            var (pair, parts) = f.Open("Pair", ("a", f.E.Int32), ("b", f.E.Int32));
            var (type, box) = (Env.Ref(pair), f.Class("Box"));
            var (left, right) = (f.E.AddField(box, "left", FieldAttributes.Private, f.E.Int32), f.E.AddField(box, "right", FieldAttributes.Private, f.E.Int32));
            var both = f.Instance(box, "Both", f.E.Void, ("v", f.E.Int32));
            var touch = f.Method(f.Pool, "Touch", f.E.Void, ("p", new ByRefRef(type)));
            var self = new ArgumentValue(-1, Env.Ref(box), 64);
            var caller = f.Caller(f.E.Void, ("o", Env.Ref(box)), ("p", type), ("n", f.E.Int32), ("m", f.E.Int32));
            var (s, t, x) = (f.Local(1, type), f.Local(2, type), f.Local(3, f.E.Int32));
            ManagedValue holder = given ? f.Arg(1, type) : s;
            // 说不清是多少的值：不会另外记成这个字段此刻的内容。
            var unknown = new BinaryValue(BinOp.SDiv, f.Arg(2, f.E.Int32), f.Arg(3, f.E.Int32), f.E.Int32, 32);
            var result = f.Fold(caller, f.One(caller, f.Let(0x10, s, f.Arg(1, type)), whole ? f.Let(0x11, t, holder) : f.Let(0x11, x, f.Field(holder, parts[0])),
                    new ManagedStore(0x12, f.Field(direct ? holder : new AddressValue(holder), parts[field]), unknown),
                    new ManagedStore(0x13, f.Field(f.Arg(0, Env.Ref(box)), left, 0x13, true), whole ? f.Field(t, parts[0]) : x), new ManagedStore(0x14, f.Field(f.Arg(0, Env.Ref(box)), right, 0x14, true), f.Field(holder, parts[0])),
                    f.Call(0x15, touch, null, null, new AddressValue(s)), new ManagedReturn(0x16, null)),
                (both, f.One(both, new ManagedStore(1, f.Field(self, left), f.Arg(0, f.E.Int32)), new ManagedStore(2, f.Field(self, right), f.Arg(0, f.E.Int32)), new ManagedReturn(3, null))));
            check.Equal(expected, Lab.Found(result, both) is not null, $"叠加：{name}");
        }
    }

    /// <summary>判过 s.text 非空之后经 s 的地址换成别的，再读出来：读到的是换过的，可能是空。</summary>
    private static void Crossed_CheckedFieldReplaced(Assertions check)
    {
        foreach (var replaced in new[] { false, true })
        {
            var f = new Lab();
            var (holder, parts) = f.Open("Holder", ("text", f.Object), ("other", f.Object));
            var type = Env.Ref(holder);
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("x", f.Object));
            var run = f.Method(f.Pool, "Run", f.E.Void, ("x", f.Object));
            var touch = f.Method(f.Pool, "Touch", f.E.Void, ("p", new ByRefRef(type)));
            var caller = f.Caller(f.E.Void, ("p", type), ("q", f.Object));
            var (s, r, x) = (f.Local(1, type), f.Local(2, f.Object), f.Arg(0, f.Object));
            var result = f.Fold(caller, f.One(caller, f.Let(0x10, s, f.Arg(0, type)), f.NotNull(0x11, f.Field(s, parts[0])), new ManagedStore(0x12, f.Field(new AddressValue(s), parts[replaced ? 0 : 1]), f.Arg(1, f.Object)),
                    f.Let(0x13, r, f.Field(s, parts[0])), f.Call(0x14, f.Look, null, null), f.Secret(0x15, core, null, null, r), f.Call(0x16, touch, null, null, new AddressValue(s)), new ManagedReturn(0x17, null)),
                (run, f.Blocks(run, (1, [new ManagedBranch(1, f.Equal(x, f.Null(f.Object)), Lab.To(8), Lab.To(2))]), (2, [f.Call(2, core, null, null, x), new ManagedReturn(3, null)]),
                    (8, [f.Call(8, f.Use, null, null, f.Null(f.Object)), new ManagedReturn(9, null)]))));
            check.Equal(!replaced, Lab.Found(result, run) is not null, replaced ? "叠加：判过非空的字段经地址换过再读" : "叠加：判过非空的字段再读，换的是另一个字段");
        }
    }

    /// <summary>s = new Task(ref s)：构造函数只读借来的 s，写回的却是同一个局部。</summary>
    private static void Crossed_ConstructedOverItself(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var (task, parts) = f.Open("Task", ("source", f.Object), ("token", f.E.Int32));
            var type = Env.Ref(task);
            var create = f.E.AddMethod(task, ".ctor", PublicConstructor, f.E.Void, ("other", new ByRefRef(type)));
            var (s, t) = (f.Local(1, type), f.Local(2, type));
            var body = f.One(f.Caller(f.E.Void, ("p", type)), f.Let(1, s, f.Arg(0, type)), f.NotNull(2, f.Field(s, parts[0])), f.Let(3, same ? s : t, new NewObjectValue(Env.Ref(create), [new AddressValue(s)]) { Transparent = true }), new ManagedReturn(4, null));
            var facts = new EntryFacts(Recovery.Inlining.Program.Compile(body, f.E.Types), onlyBuilds: _ => true).At(0, 3);
            check.Equal(!same, facts.Literals.Keys.Any(k => k is ComparisonValue { Left: FieldValue { Receiver: LocalValue } }), same ? "叠加：新值写回借出去的那个局部" : "叠加：新值写进另一个局部，借出去的没有变");
        }
    }

    /// <summary>t = s; s.a = 1; Take(t)：改写一个字段不是给整个局部赋值，两份仍然不同，不能合并。</summary>
    private static void Crossed_CopyThenFieldWritten(Assertions check)
    {
        foreach (var direct in new[] { false, true })
        {
            var f = new Lab();
            var (pair, parts) = f.Open("Pair", ("a", f.E.Int32), ("b", f.E.Int32));
            var type = Env.Ref(pair);
            var take = f.Method(f.Pool, "Take", f.E.Void, ("p", type));
            var (s, t) = (f.Local(1, type), f.Local(2, type));
            var body = Cpp2CS.Recovery.Lowering.LocalCoalescing.Run(f.One(f.Caller(f.E.Void, ("p", type)), f.Let(1, s, f.Arg(0, type)), f.Let(2, t, s), new ManagedStore(3, f.Field(direct ? s : new AddressValue(s), parts[0]), f.Int(1)),
                f.Call(4, take, null, null, t), f.Call(5, take, null, null, s), new ManagedReturn(6, null)));
            check.True(body.Blocks[0].Statements.OfType<ManagedCall>().Select(c => c.Invocation.Arguments[0]).Distinct().Count() == 2, $"叠加：抄完之后{(direct ? "直接" : "经地址")}改写其中一份的字段");
        }
    }

    /// <summary>Turn(n) 单独编译时把 Middle 内联进了循环，调用方的循环里却留着对 Middle 的调用。</summary>
    private static void Crossed_KeptCallInLoop(Assertions check)
    {
        foreach (var (name, second, step, expected) in new[] { ("相同", 3, 1, true), ("里面传的不同", 4, 1, false), ("每次前进两格", 3, 2, false) })
        {
            var f = new Lab();
            var inner = f.Hidden(f.Pool, "Inner", f.E.Void, ("x", f.E.Int32), ("y", f.E.Int32));
            var middle = f.Hidden(f.Pool, "Middle", f.E.Void, ("x", f.E.Int32));
            var turn = f.Method(f.Pool, "Turn", f.E.Void, ("n", f.E.Int32));
            ManagedBody Body(MethodDef method, Func<LocalValue, ManagedCall> call, int by)
            {
                var i = f.Local(1, f.E.Int32);
                return f.Blocks(method, (1, [new ManagedJump(1, Lab.To(3, (i, f.Int(0))))]), (3, [new ManagedBranch(3, f.Equal(i, f.Arg(0, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [call(i), new ManagedJump(6, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(by), f.E.Int32, 32))))]), (9, [new ManagedReturn(9, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            var result = f.Fold(caller, Body(caller, i => f.Secret(5, middle, null, null, i), step), (middle, f.One(middle, f.Call(1, inner, null, null, f.Arg(0, f.E.Int32), f.Int(second)), new ManagedReturn(2, null))),
                (turn, Body(turn, i => f.Call(5, inner, null, null, i, f.Int(3)), 1)));
            check.Equal(expected, Lab.Found(result, turn) is not null, $"叠加：循环里留着的调用展开来比，{name}");
        }
    }

    /// <summary>Turn(x) { Inner(x, 3); Core(x); }：Middle 在 Turn 里内联了、调用方留着；Core 正相反。两处各展开一侧。</summary>
    private static void Crossed_KeptCallAndOpenedHelper(Assertions check)
    {
        foreach (var (name, second, put, expected) in new[] { ("相同", 3, 0, true), ("留着的调用里传的不同", 4, 0, false), ("内联了的方法里传的不同", 3, 1, false) })
        {
            var f = new Lab();
            var inner = f.Hidden(f.Pool, "Inner", f.E.Void, ("x", f.E.Int32), ("y", f.E.Int32));
            var middle = f.Hidden(f.Pool, "Middle", f.E.Void, ("x", f.E.Int32));
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("x", f.E.Int32));
            var show = f.Method(f.Pool, "Put", f.E.Void, ("x", f.E.Int32));
            var turn = f.Method(f.Pool, "Turn", f.E.Void, ("x", f.E.Int32));
            var x = f.Arg(0, f.E.Int32);
            var caller = f.Caller(f.E.Void, ("x", f.E.Int32));
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, middle, null, null, x), f.Call(0x11, show, null, null, put == 0 ? x : f.Int(put)), new ManagedReturn(0x12, null)),
                (middle, f.One(middle, f.Call(1, inner, null, null, x, f.Int(second)), new ManagedReturn(2, null))), (core, f.One(core, f.Call(1, show, null, null, x), new ManagedReturn(2, null))),
                (turn, f.One(turn, f.Call(1, inner, null, null, x, f.Int(3)), f.Call(2, core, null, null, x), new ManagedReturn(3, null))));
            check.Equal(expected, Lab.Found(result, turn) is not null, $"叠加：一处展开调用方的调用、一处展开模板的，{name}");
        }
    }

    /// <summary>调用方留着的 Middle 在有静态构造的类里：调用它先运行静态构造，Turn 里没有。</summary>
    private static void Crossed_KeptCallRunsConstructor(Assertions check)
    {
        foreach (var initialized in new[] { false, true })
        {
            var f = new Lab();
            var gate = f.Class("Gate");
            if (initialized) f.E.AddMethod(gate, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, f.E.Void);
            var inner = f.Hidden(f.Pool, "Inner", f.E.Void, ("x", f.E.Int32), ("y", f.E.Int32));
            var middle = f.E.AddMethod(gate, "Middle", MethodAttributes.Assembly | MethodAttributes.Static, f.E.Void, ("x", f.E.Int32));
            var turn = f.Method(f.Pool, "Turn", f.E.Void, ("x", f.E.Int32));
            var x = f.Arg(0, f.E.Int32);
            var caller = f.Caller(f.E.Void, ("x", f.E.Int32));
            ManagedBody Whole(MethodDef method) => f.One(method, f.Call(1, inner, null, null, x, f.Int(3)), new ManagedReturn(2, null));
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, middle, null, null, x), new ManagedReturn(0x11, null)), (middle, Whole(middle)), (turn, Whole(turn)));
            check.Equal(!initialized, Lab.Found(result, turn) is not null, initialized ? "叠加：留着的调用会先运行静态构造" : "叠加：留着的调用在另一个类里");
        }
    }

    /// <summary>{ Look(); Middle(o.hidden); }：同一条语句里的字段与调用都等着证，字段先试，那时还不知道 Middle 要展开；轮到调用时不能沿用那次失败。</summary>
    private static void Crossed_KeptCallTriedTwice(Assertions check)
    {
        foreach (var second in new[] { 3, 4 })
        {
            var f = new Lab();
            var box = f.Class("Box");
            var hidden = f.E.AddField(box, "hidden", FieldAttributes.Private, f.E.Int32);
            var inner = f.Hidden(box, "Inner", f.E.Void, ("x", f.E.Int32), ("y", f.E.Int32));
            var middle = f.Hidden(box, "Middle", f.E.Void, ("x", f.E.Int32));
            var turn = f.Method(box, "Turn", f.E.Void, ("o", Env.Ref(box)));
            var caller = f.Caller(f.E.Void, ("o", Env.Ref(box)));
            var o = f.Arg(0, Env.Ref(box));
            var result = f.Fold(caller, f.One(caller, f.Call(0x10, f.Look, null, null), f.Secret(0x11, middle, null, null, f.Field(o, hidden, 0x11)), new ManagedReturn(0x12, null)),
                (middle, f.One(middle, f.Call(1, inner, null, null, f.Arg(0, f.E.Int32), f.Int(second)), new ManagedReturn(2, null))),
                (turn, f.One(turn, f.Call(1, f.Look, null, null), f.Call(2, inner, null, null, f.Field(o, hidden), f.Int(3)), new ManagedReturn(3, null))));
            check.Equal(second == 3, Lab.Found(result, turn) is not null, second == 3 ? "叠加：同一条语句里先试字段、再试调用" : "叠加：同一条语句里先试字段、再试调用，里面传的不同");
        }
    }

    /// <summary>基类的构造函数转完一个循环再写 code，派生类随后改写它。写在循环之前的看得到，写在圈里的次数不定，都不能当作盖掉的。</summary>
    private static void Crossed_OverwrittenAfterLoop(Assertions check)
    {
        foreach (var (name, before, inside, expected) in new[] { ("写在循环之后", false, false, true), ("基类写在循环之前", true, false, false), ("派生类写在圈里", false, true, false) })
        {
            var f = new Lab();
            var error = f.Class("Error");
            var fatal = f.E.AddType(f.E.App, "App", "Fatal", TypeAttributes.Public | TypeAttributes.Class, Env.Ref(error));
            var code = f.E.AddField(error, "code", FieldAttributes.Family, f.E.Int32);
            var root = f.E.AddMethod(f.E.Obj, ".ctor", Constructor, f.E.Void);
            var plain = f.E.AddMethod(error, ".ctor", Constructor, f.E.Void, ("n", f.E.Int32));
            var derived = f.E.AddMethod(fatal, ".ctor", Constructor, f.E.Void, ("n", f.E.Int32));
            ManagedBody Body(MethodDef method, int written, int at)
            {
                var (self, i) = (new ArgumentValue(-1, Env.Ref(method.Owner), 64), f.Local(1, f.E.Int32));
                ManagedStatement[] Store(int here) => here == at ? [new ManagedStore((ulong)(10 + here), f.Field(self, code), f.Int(written))] : [];
                return f.Blocks(method, (1, [f.Call(1, root, null, self), .. Store(0), new ManagedJump(2, Lab.To(3, (i, f.Int(0))))]), (3, [new ManagedBranch(3, f.Equal(i, f.Arg(0, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [f.Call(5, f.Look, null, null), .. Store(1), new ManagedJump(6, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(1), f.E.Int32, 32))))]), (9, [.. Store(2), new ManagedReturn(20, null)]));
            }
            var result = f.Fold(derived, Body(derived, 2, inside ? 1 : 2), (root, f.One(root, new ManagedReturn(1, null))), (plain, Body(plain, 1, before ? 0 : 2)));
            var statements = result.Body.Blocks.SelectMany(b => b.Statements).ToArray();
            check.Equal(expected, Lab.Found(result, plain) is not null, $"叠加：基类构造函数里有循环，初值被改写，{name}");
            if (expected) check.True(statements.OfType<ManagedStore>().ToArray() is [{ Value: ConstantValue { Bits: 2 } }], "叠加：派生类的写入留在循环之后");
        }
    }

    /// <summary>计数从实参开始的循环，头一轮因为别的原因没走完：重来时形参与初值的对应还要认得出来。</summary>
    private static void Crossed_LoopStartAfterRetry(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var put = f.Method(f.Pool, "Put", f.E.Void, ("a", f.E.Int32));
            var (native, core) = (f.Hidden(f.Pool, "Native", f.E.Void), f.Hidden(f.Pool, "Core", f.E.Void));
            var run = f.Method(f.Pool, "Run", f.E.Void, ("from", f.E.Int32), ("to", f.E.Int32));
            ManagedBody Body(MethodDef method, int step, bool pending)
            {
                var i = f.Local(1, f.E.Int32);
                return f.Blocks(method, (1, [pending ? f.Secret(1, native, null, null) : f.Call(1, native, null, null), new ManagedJump(2, Lab.To(3, (i, f.Arg(0, f.E.Int32))))]),
                    (3, [new ManagedBranch(3, f.Equal(i, f.Arg(1, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]), (5, [f.Call(5, put, null, null, i), new ManagedJump(6, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(step), f.E.Int32, 32))))]),
                    (9, [pending ? f.Call(9, f.Look, null, null) : f.Call(9, core, null, null), new ManagedReturn(10, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32), ("m", f.E.Int32));
            var found = Lab.Found(f.Fold(caller, Body(caller, same ? 1 : 2, true), (core, f.One(core, f.Call(1, f.Look, null, null), new ManagedReturn(2, null))), (run, Body(run, 1, false))), run);
            check.True(same ? found?.Invocation.Arguments is [ArgumentValue { Index: 0 }, ArgumentValue { Index: 1 }] : found is null, same ? "叠加：循环之后的私有方法也内联了" : "叠加：循环之后的私有方法也内联了，每次前进两格");
        }
        foreach (var swapped in new[] { false, true })
        {
            var f = new Lab();
            var put = f.Method(f.Pool, "Put", f.E.Void, ("a", f.E.Int32), ("b", f.E.Int32));
            var native = f.Hidden(f.Pool, "Native", f.E.Void);
            var run = f.Method(f.Pool, "Run", f.E.Void, ("from", f.E.Int32), ("to", f.E.Int32));
            ManagedBody Body(MethodDef method, bool pending)
            {
                var (one, two) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32));
                ManagedValue Plus(LocalValue l, int by) => new BinaryValue(BinOp.Add, l, f.Int(by), f.E.Int32, 32);
                return f.Blocks(method, (1, [pending ? f.Secret(1, native, null, null) : f.Call(1, native, null, null), new ManagedJump(2, Lab.To(3, (one, f.Arg(0, f.E.Int32)), (two, f.Arg(0, f.E.Int32))))]),
                    (3, [new ManagedBranch(3, f.Equal(one, f.Arg(1, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [pending && swapped ? f.Call(5, put, null, null, two, one) : f.Call(5, put, null, null, one, two), new ManagedJump(8, Lab.To(3, (one, Plus(one, 1)), (two, Plus(two, 2))))]), (9, [new ManagedReturn(10, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32), ("m", f.E.Int32));
            check.Equal(!swapped, Lab.Found(f.Fold(caller, Body(caller, true), (run, Body(run, false))), run) is not null, swapped ? "叠加：两个计数从同一个实参开始，传反了" : "叠加：两个计数从同一个实参开始，走一圈才分得开");
        }
    }

    /// <summary>a = new Outer(); b = new Inner(); b.v = 1; a.inner = b; 再把 a 交出去（或返回）：b 也跟着交出去了，b.v 写的什么看得见。</summary>
    private static void Crossed_ObjectInsideNewObject(Assertions check)
    {
        foreach (var returned in new[] { false, true })
            foreach (var array in new[] { false, true })
                foreach (var same in new[] { true, false })
                {
                    var f = new Lab();
                    var (outer, part) = (f.Class("Outer"), f.Class("Part"));
                    var (type, items) = (Env.Ref(outer), new ArrayRef(f.E.Int32, 1));
                    var v = f.E.AddField(part, "v", FieldAttributes.Public, f.E.Int32);
                    var inner = f.E.AddField(outer, "inner", FieldAttributes.Public, array ? items : Env.Ref(part));
                    var (create, make) = (f.E.AddMethod(outer, ".ctor", PublicConstructor, f.E.Void), f.E.AddMethod(part, ".ctor", PublicConstructor, f.E.Void));
                    var hidden = f.Hidden(f.Pool, "Keep", f.E.Void, ("x", f.Object));
                    var run = f.Method(f.Pool, "Run", returned ? type : f.E.Void);
                    ManagedBody Body(MethodDef method, int written, bool pending)
                    {
                        var (a, b) = (f.Local(1, type), f.Local(2, inner.Type));
                        ManagedCall Keep(ulong at, ManagedValue x) => pending ? f.Secret(at, hidden, null, null, x) : f.Call(at, hidden, null, null, x);
                        return f.One(method, [.. returned ? [Keep(1, f.Null(f.Object))] : Array.Empty<ManagedStatement>(), f.Let(2, a, new NewObjectValue(Env.Ref(create), [])),
                            f.Let(3, b, array ? new NewArrayValue(items, f.Int(2)) : new NewObjectValue(Env.Ref(make), [])), new ManagedStore(4, array ? new ArrayElementValue(b, f.Int(0), f.E.Int32, 32) : f.Field(b, v), f.Int(written)),
                            new ManagedStore(5, f.Field(a, inner), b), .. returned ? Array.Empty<ManagedStatement>() : [Keep(6, a)], new ManagedReturn(7, returned ? a : null)]);
                    }
                    var caller = f.Caller(returned ? type : f.E.Void);
                    check.Equal(same, Lab.Found(f.Fold(caller, Body(caller, same ? 1 : 2, true), (run, Body(run, 1, false))), run) is not null, $"叠加：新{(array ? "数组" : "对象")}放在另一个新对象里{(returned ? "返回" : "交出去")}，里面写的{(same ? "相同" : "不同")}");
                }
    }

    /// <summary>new Node(x) 在构造函数里新建一个 Part 存进自己；调用方还给那个 Part 写了别的内容：折回之后这次写入要留着。</summary>
    private static void Crossed_ObjectInsideConstructed(Assertions check)
    {
        foreach (var extra in new[] { false, true })
        {
            var f = BuildConstruction();
            var part = f.E.AddType(f.E.App, "App", "Part", TypeAttributes.Public | TypeAttributes.Class);
            var (v, inner) = (f.E.AddField(part, "v", FieldAttributes.Public, f.E.Int32), f.E.AddField(f.Node, "inner", FieldAttributes.Public, Env.Ref(part)));
            var make = f.E.AddMethod(part, ".ctor", PublicConstructor, f.E.Void);
            var (held, x) = (new LocalValue(new Variable(Storage.Temp(7), 1), Env.Ref(part), 64), new ArgumentValue(0, f.E.Int32, 32));
            ManagedStatement[] Statements(ManagedValue owner, bool more) => [new ManagedAssignment(0x11, held, new NewObjectValue(Env.Ref(make), [])), .. more ? [f.Set(0x12, held, v, new ConstantValue(5, f.E.Int32, 32))] : Array.Empty<ManagedStatement>(),
                new ManagedStore(0x13, new FieldValue(owner, Env.Ref(inner), Env.Ref(part), 64), held), f.Set(0x14, owner, f.Kind, x)];
            var made = Built(f, Body(Env.Ref(f.Caller), [.. Statements(f.Made, extra), new ManagedReturn(0x15, f.Made)]), false, [.. Statements(f.This, false), new ManagedReturn(0x16, null)]);
            if (!extra) check.True(made?.Constructor.Method == f.Create, "叠加：构造函数里又新建一个对象存进自己");
            else check.True(made is null || written!.Blocks.SelectMany(b => b.Statements).Any(s => s is ManagedStore { Value: ConstantValue { Bits: 5 } }), "叠加：给构造函数里新建的对象另外写的内容不能丢");
        }
    }

    /// <summary>b = new Part(); b.v = 1; Take(ref b)：交出去的是局部的地址，局部里的新对象也看得见。</summary>
    private static void Crossed_ObjectLentByReference(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var part = f.Class("Part");
            var type = Env.Ref(part);
            var v = f.E.AddField(part, "v", FieldAttributes.Public, f.E.Int32);
            var make = f.E.AddMethod(part, ".ctor", PublicConstructor, f.E.Void);
            var hidden = f.Hidden(f.Pool, "Take", f.E.Void, ("x", new ByRefRef(type)));
            var run = f.Method(f.Pool, "Run", f.E.Void);
            var b = f.Local(1, type);
            ManagedBody Body(MethodDef method, int written, bool pending) => f.One(method, f.Let(1, b, new NewObjectValue(Env.Ref(make), [])), new ManagedStore(2, f.Field(b, v), f.Int(written)),
                pending ? f.Secret(3, hidden, null, null, new AddressValue(b)) : f.Call(3, hidden, null, null, new AddressValue(b)), new ManagedReturn(4, null));
            var caller = f.Caller(f.E.Void);
            check.Equal(same, Lab.Found(f.Fold(caller, Body(caller, same ? 1 : 2, true), (run, Body(run, 1, false))), run) is not null, $"叠加：放着新对象的局部按引用交出去，里面写的{(same ? "相同" : "不同")}");
        }
    }

    /// <summary>x = 5; *(&amp;x) = n：整个换掉了。</summary>
    private static void Crossed_LocalReplacedThroughAddress(Assertions check)
    {
        var f = new Lab();
        var (x, y) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32));
        foreach (var other in new[] { false, true })
        {
            var body = f.One(f.Caller(f.E.Void, ("n", f.E.Int32)), f.Let(1, x, f.Int(5)), f.Let(2, y, f.Int(6)), new ManagedStore(3, new IndirectValue(new AddressValue(other ? y : x), f.E.Int32, 32), f.Arg(0, f.E.Int32)), new ManagedReturn(4, null));
            check.Equal(other, new EntryFacts(Recovery.Inlining.Program.Compile(body, f.E.Types)).At(0, 3).Vars.ContainsKey(x.Variable), other ? "叠加：经地址换掉的是另一个局部" : "叠加：经地址整个换掉的局部");
        }
    }
}

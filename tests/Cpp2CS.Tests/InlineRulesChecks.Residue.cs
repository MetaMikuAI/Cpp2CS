using System.Collections.Immutable;
using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>内联之后只差一点对不上的写法：写入被盖掉、副本合并、条件与常量合在一起、内层的方法也内联了。每条配一个真的不同的反例。</summary>
internal static partial class InlineRulesChecks
{
    private static void Residue(Assertions check)
    {
        Residue_RebuiltConstruction(check);
        Residue_OverwrittenByDerived(check);
        Residue_ObjectNotReached(check);
        Residue_NullGiven(check);
        Residue_NullHasNoType(check);
        Residue_NotNullYet(check);
        Residue_WrongGuess(check);
        Residue_ReceiverNotGuessed(check);
        Residue_MergedCopy(check);
        Residue_HelperAfterMatch(check);
        Residue_Terms(check);
    }

    /// <summary>
    /// Look(); Show(d.Trim())，Trim() =&gt; new Date(raw - raw % 10)，构造函数不公开。Digits() { Look(); return raw; } 收进去的语句更多，
    /// 但换出来还剩一个写不出的构造。
    /// </summary>
    private static void Residue_RebuiltConstruction(Assertions check)
    {
        var f = new Lab();
        var (date, fields) = f.Struct("Date", ("raw", f.E.Int32));
        var type = Env.Ref(date);
        var create = f.E.AddMethod(date, ".ctor", MethodAttributes.Private | MethodAttributes.RTSpecialName, f.E.Void, ("raw", f.E.Int32));
        var digits = f.Instance(date, "Digits", f.E.Int32);
        var trim = f.Instance(date, "Trim", type);
        var show = f.Method(f.Pool, "Show", f.E.Void, ("d", type));
        var self = new ArgumentValue(-1, new ByRefRef(type), 64);
        var createBody = f.One(create, new ManagedStore(1, f.Field(self, fields[0]), f.Arg(0, f.E.Int32)), new ManagedReturn(2, null));
        ManagedValue Trimmed(ManagedValue owner, ulong pending) => new BinaryValue(BinOp.Sub, f.Field(owner, fields[0], pending), new BinaryValue(BinOp.SRem, f.Field(owner, fields[0], pending), f.Int(10), f.E.Int32, 32), f.E.Int32, 32);
        var caller = f.Caller(f.E.Void, ("d", type));
        var (given, made, r) = (f.Local(1, type), f.Local(2, type), f.Local(3, f.E.Int32));
        var result = f.Fold(caller, f.One(caller, f.Let(0x10, given, f.Arg(0, type)), f.Call(0x11, f.Look, null, null),
                f.Let(0x12, made, new NewObjectValue(Env.Ref(create), [Trimmed(given, 0x12)]) { Transparent = true, ProofBody = createBody, Pending = Denied(0x12) }), f.Call(0x13, show, null, null, made), new ManagedReturn(0x14, null)),
            (create, createBody), (digits, f.One(digits, f.Call(1, f.Look, null, null), f.Let(2, r, f.Field(self, fields[0])), new ManagedReturn(3, r))),
            (trim, f.One(trim, new ManagedReturn(1, new NewObjectValue(Env.Ref(create), [Trimmed(self, 0)]) { Transparent = true, ProofBody = createBody }))));
        check.True(Lab.Found(result, trim) is not null && Lab.Found(result, digits) is null, "残差：换出来的方法体里还有写不出的构造时，不算证完");
    }

    /// <summary>
    /// class Fatal : Error，构造函数 base(m) 之后改写 code：基类写进 code 的内容没有人看到，编译器去掉了。
    /// 有构造函数正好写的就是这个内容时用它；基类写了之后还调用过别的方法时，那次写入看得到。
    /// </summary>
    private static void Residue_OverwrittenByDerived(Assertions check)
    {
        foreach (var kind in new[] { 0, 1, 2 })
        {
            var f = new Lab();
            var error = f.Class("Error");
            var fatal = f.E.AddType(f.E.App, "App", "Fatal", TypeAttributes.Public | TypeAttributes.Class, Env.Ref(error));
            var (message, code) = (f.E.AddField(error, "message", FieldAttributes.Family, f.Object), f.E.AddField(error, "code", FieldAttributes.Family, f.E.Int32));
            var root = f.E.AddMethod(f.E.Obj, ".ctor", Constructor, f.E.Void);
            var plain = f.E.AddMethod(error, ".ctor", Constructor, f.E.Void, ("m", f.Object));
            var exact = f.E.AddMethod(error, ".ctor", Constructor, f.E.Void, ("m", f.Object), ("code", f.E.Int32));
            var derived = f.E.AddMethod(fatal, ".ctor", Constructor, f.E.Void, ("m", f.Object));
            ManagedBody Body(MethodDef method, ManagedValue? written, bool late)
            {
                var self = new ArgumentValue(-1, Env.Ref(method.Owner), 64);
                ManagedStatement[] store = written is null ? [] : [new ManagedStore(4, f.Field(self, code), written)];
                ManagedStatement[] look = kind == 1 ? [f.Call(3, f.Look, null, null)] : [];
                return f.One(method, [f.Call(1, root, null, self), new ManagedStore(2, f.Field(self, message), f.Arg(0, f.Object)), .. late ? [.. look, .. store] : new List<ManagedStatement>([.. store, .. look]), new ManagedReturn(5, null)]);
            }
            var templates = new List<(MethodDef, ManagedBody)> { (root, f.One(root, new ManagedReturn(1, null))), (plain, Body(plain, f.Int(1), false)) };
            if (kind == 2) templates.Add((exact, Body(exact, f.Arg(1, f.E.Int32), false)));
            var result = f.Fold(derived, Body(derived, f.Int(2), true), [.. templates]);
            var called = result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().FirstOrDefault(c => c.Invocation.Method.Method.Name == ".ctor")?.Invocation.Method.Method;
            check.True(called == (kind switch { 0 => plain, 1 => root, _ => exact }), kind switch
            {
                0 => "残差：基类构造函数写的内容随即被改写", 1 => "残差：改写之前调用过别的方法", _ => "残差：有逐处都对得上的构造函数时不用写入被盖掉的",
            });
        }
    }

    /// <summary>new Node(kind, owner, attach: false)：owner 只在 attach 时用到，写成 null。</summary>
    private static void Residue_ObjectNotReached(Assertions check)
    {
        var f = BuildConstruction();
        var (x, owner) = (new ArgumentValue(0, f.E.Int32, 32), f.E.AddField(f.Node, "owner", FieldAttributes.Public, Env.Ref(f.E.Obj)));
        var full = f.E.AddMethod(f.Node, ".ctor", Constructor, f.E.Void, ("kind", f.E.Int32), ("owner", Env.Ref(f.E.Obj)), ("attach", f.E.Bool));
        var join = f.E.AddMethod(f.Node, "Join", MethodAttributes.Public | MethodAttributes.Static, f.E.Void, ("owner", Env.Ref(f.E.Obj)));
        var (given, attach) = (new ArgumentValue(1, Env.Ref(f.E.Obj), 64), new ArgumentValue(2, f.E.Bool, 8));
        var template = new ManagedBody(Env.Ref(full), [new(0, [f.Set(1, f.This, f.Kind, x), new ManagedBranch(2, attach, Lab.To(3), Lab.To(5))]),
            new(3, [new ManagedCall(3, new ManagedInvocation(Env.Ref(join), null, [given], false), null), f.Set(4, f.This, owner, given), new ManagedJump(4, Lab.To(5))]),
            new(5, [f.Set(5, f.This, f.Next, new ConversionValue(ConvKind.ZeroExtend, attach, f.E.Int32, 32)), new ManagedReturn(6, null)])]);
        var made = Built(f, Body(Env.Ref(f.Caller), f.Set(0x11, f.Made, f.Kind, x), f.Set(0x12, f.Made, f.Next, new ConstantValue(0, f.E.Int32, 32)), new ManagedReturn(0x13, f.Made)), false,
            [f.Set(1, f.This, f.Kind, x), f.Set(2, f.This, f.Next, x), new ManagedReturn(3, null)], more: [(Env.Ref(full), template)]);
        check.True(made is { Arguments: [_, ConstantValue { Bits: 0, Type: DefinitionRef }, ConstantValue { Bits: 0 }] }, "残差：选项决定了用不到的对象传 null");
    }

    /// <summary>Wrap(x) { Native(); if (x == null) Look(); else Use(x); }，传的是 null：用到 x 的一边在调用方没有了。</summary>
    private static void Residue_NullGiven(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var native = f.Hidden(f.Pool, "Native", f.E.Void);
            var wrap = f.Method(f.Pool, "Wrap", f.E.Void, ("x", f.Object));
            var x = f.Arg(0, f.Object);
            var caller = f.Caller(f.E.Void);
            ManagedStatement[] after = same ? [f.Call(0x11, f.Look, null, null)] : [];
            var result = f.Fold(caller, f.One(caller, [f.Secret(0x10, native, null, null), .. after, new ManagedReturn(0x12, null)]),
                (wrap, f.Blocks(wrap, (1, [f.Call(1, native, null, null), new ManagedBranch(2, f.Equal(x, f.Null(f.Object)), Lab.To(3), Lab.To(4))]),
                    (3, [f.Call(3, f.Look, null, null), new ManagedReturn(3, null)]), (4, [f.Call(4, f.Use, null, null, x), new ManagedReturn(4, null)]))));
            var found = Lab.Found(result, wrap);
            check.True(same ? found?.Invocation.Arguments is [ConstantValue { Bits: 0 }] : found is null, same ? "残差：对象形参传的是 null" : "残差：对象形参传 null 时要做的事调用方没有做");
        }
    }

    /// <summary>b.Fill(n); copy = b; copy.Sum()：调用方多抄了一次结构体，抄完再不用原来那一份。</summary>
    private static void Residue_MergedCopy(Assertions check)
    {
        foreach (var again in new[] { false, true })
        {
            var f = new Lab();
            var (buffer, _) = f.Struct("Buffer", ("sum", f.E.Int32));
            var type = Env.Ref(buffer);
            var fill = f.E.AddMethod(buffer, "Fill", MethodAttributes.Private, f.E.Void, ("n", f.E.Int32));
            var sum = f.E.AddMethod(buffer, "Sum", MethodAttributes.Private, f.E.Int32);
            var total = f.Method(buffer, "Total", f.E.Int32, ("n", f.E.Int32));
            var caller = f.Caller(f.E.Int32, ("n", f.E.Int32));
            var (first, copy, r) = (f.Local(1, type), f.Local(2, type), f.Local(3, f.E.Int32));
            ManagedStatement[] more = again ? [f.Secret(0x13, fill, null, new AddressValue(first), f.Int(1))] : [];
            var result = f.Fold(caller, f.One(caller, [f.Let(0x10, first, new ComposedValue(type, [])), f.Secret(0x11, fill, null, new AddressValue(first), f.Arg(0, f.E.Int32)), f.Let(0x12, copy, first), .. more,
                    f.Secret(0x14, sum, r, new AddressValue(copy)), new ManagedReturn(0x15, r)]),
                (total, f.One(total, f.Let(1, first, new ComposedValue(type, [])), f.Call(2, fill, null, new AddressValue(first), f.Arg(0, f.E.Int32)), f.Call(3, sum, r, new AddressValue(first)), new ManagedReturn(4, r))));
            check.Equal(!again, Lab.Found(result, total) is not null, again ? "残差：抄完之后又改了原来那一份" : "残差：结构体抄进另一个局部再用");
        }
    }

    /// <summary>Wrap(x) { Native(x); Core(x); }：Native 已经对上，Core 在调用方里也内联了。</summary>
    private static void Residue_HelperAfterMatch(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var native = f.Hidden(f.Pool, "Native", f.E.Void, ("x", f.E.Int32));
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("x", f.E.Int32));
            var put = f.Method(f.Pool, "Put", f.E.Void, ("x", f.E.Int32));
            var wrap = f.Method(f.Pool, "Wrap", f.E.Void, ("x", f.E.Int32));
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            var n = f.Arg(0, f.E.Int32);
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, native, null, null, n), f.Call(0x11, put, null, null, same ? n : f.Int(3)), new ManagedReturn(0x12, null)),
                (core, f.One(core, f.Call(1, put, null, null, n), new ManagedReturn(2, null))),
                (wrap, f.One(wrap, f.Call(1, native, null, null, n), f.Call(2, core, null, null, n), new ManagedReturn(3, null))));
            check.Equal(same, Lab.Found(result, wrap) is not null, same ? "残差：前面都对得上，后面调用的私有方法也内联了" : "残差：内联的私有方法里传的不同");
        }
    }

    private static void Residue_Terms(Assertions check)
    {
        var f = new Lab();
        var terms = new TermTable(f.E.Types);
        Solver Fresh() => new(terms, f.E.Types);
        Term K(ulong bits, int width = 32) => terms.Constant(bits, width);
        var (x, flag) = (terms.Atom(AtomKind.Argument, 0, 32), terms.Atom(AtomKind.Argument, 1, 8, true));
        Term? Solve(Term template, Term caller, Term formal) => Fresh() is var solver && solver.Unify(template, caller) ? solver.Apply(formal) : null;
        var formal = terms.Atom(AtomKind.Formal, 0, 32);
        // 标志位。
        check.True(Solve(terms.Binary(BinOp.Or, formal, K(0x1000), 32), K(0x1004), formal) is { IsConstant: true, Bits: 4 }, "残差：标志位合进常量，解出另外几位");
        check.True(Solve(terms.Binary(BinOp.Or, formal, K(0x1000), 32), K(4), formal) is null, "残差：常量里没有固定要有的那一位");
        check.True(Solve(terms.Binary(BinOp.And, formal, K(0xff), 32), K(0x100), formal) is null, "残差：屏蔽掉的位不可能是一");
        // 真假选出两个常量。
        var choice = terms.Choice(terms.ToBit(flag), K(3), K(2), 32);
        check.True(ReferenceEquals(terms.Binary(BinOp.Add, choice, K(1), 32), terms.Choice(terms.ToBit(flag), K(4), K(3), 32)) && ReferenceEquals(terms.Binary(BinOp.Add, terms.Convert(ConvKind.ZeroExtend, flag, 32), K(2), 32), choice), "残差：真假选出的常量再加常量");
        check.True(ReferenceEquals(terms.Convert(ConvKind.ZeroExtend, choice, 64), terms.Choice(terms.ToBit(flag), K(3, 64), K(2, 64), 64)), "残差：真假选出的常量扩展");
        var asked = terms.Atom(AtomKind.Formal, 1, 8, true);
        var pattern = terms.Binary(BinOp.Shl, terms.Binary(BinOp.And, terms.Binary(BinOp.Add, terms.Convert(ConvKind.ZeroExtend, asked, 32), K(2), 32), K(3), 32), K(4), 32);
        check.True(Solve(pattern, terms.Choice(terms.ToBit(flag), K(0x30), K(0x20), 32), asked) is { } solved && ReferenceEquals(terms.ToBit(solved), terms.ToBit(flag)), "残差：bool 形参算进常量，调用方按它分成两个常量");
        check.True(Solve(pattern, terms.Choice(terms.ToBit(flag), K(0x30), K(0x50), 32), asked) is null, "残差：两个常量里有一个得不出来");
        check.True(Solve(pattern, K(0x30), asked) is { IsConstant: true, Bits: 1 } && Solve(pattern, K(0x40), asked) is null, "残差：由得数定出选了哪一个");
        // x + 1 == 5 就是 x == 4。
        var (shifted, plain) = (terms.Compare(Cond.Eq, terms.Binary(BinOp.Add, x, K(1), 32), K(5)), terms.Compare(Cond.Eq, x, K(4)));
        check.True(Fresh().Decide([shifted], plain) == true && Fresh().Decide([plain], shifted) == true && Fresh().Decide([terms.Not(shifted)], plain) == false && Fresh().Decide([terms.Not(plain)], shifted) == false, "残差：加法常与比较合在一起");
        check.True(Fresh().Decide([shifted], terms.Compare(Cond.Eq, x, K(5))) is null or false && Fresh().Decide([terms.Not(shifted)], terms.Compare(Cond.Eq, x, K(5))) is null, "残差：差一个常量就不是同一个条件");
    }

    /// <summary>Wrap(x) { Native(); if (x == null) Look(); else Put(x); }：x 要走到后面的调用才绑定，前面失败的路径不说明它是 null。</summary>
    private static void Residue_NotNullYet(Assertions check)
    {
        var f = new Lab();
        var native = f.Hidden(f.Pool, "Native", f.E.Void);
        var wrap = f.Method(f.Pool, "Wrap", f.E.Void, ("x", f.Object));
        var x = f.Arg(0, f.Object);
        var caller = f.Caller(f.E.Void, ("x", f.Object));
        ManagedBody Body(MethodDef method, bool pending) => f.Blocks(method, (1, [pending ? f.Secret(1, native, null, null) : f.Call(1, native, null, null), new ManagedBranch(2, f.Equal(x, f.Null(f.Object)), Lab.To(3), Lab.To(4))]),
            (3, [f.Call(3, f.Look, null, null), new ManagedReturn(3, null)]), (4, [f.Call(4, f.Use, null, null, x), new ManagedReturn(4, null)]));
        check.True(Lab.Found(f.Fold(caller, Body(caller, true), (wrap, Body(wrap, false))), wrap)?.Invocation.Arguments is [ArgumentValue { Index: 0 }], "残差：对象形参后来才绑定");
    }

    /// <summary>
    /// TryFind(out r) { r = 0; if (!open) return false; r = Next(); return true; }：out 的写入在一条路径上没有对应，要补一个新局部。
    /// 那时接收者还没有绑定，猜它是 null 就看不出缺的是什么。
    /// </summary>
    private static void Residue_WrongGuess(Assertions check)
    {
        foreach (var instance in new[] { true, false })
        {
            var f = new Lab();
            var gate = f.Class("Gate");
            var type = Env.Ref(gate);
            var reference = new ByRefRef(f.E.Int32);
            var open = f.E.AddField(gate, "open", FieldAttributes.Private, f.E.Bool);
            var next = f.Method(f.Pool, "Next", f.E.Int32);
            var find = instance ? f.E.AddMethodWithAttrs(gate, "TryFind", MethodAttributes.Public, f.E.Bool, ("r", reference, ParameterAttributes.Out))
                : f.E.AddMethodWithAttrs(gate, "TryFind", MethodAttributes.Public | MethodAttributes.Static, f.E.Bool, ("owner", type, ParameterAttributes.None), ("r", reference, ParameterAttributes.Out));
            var owner = new ArgumentValue(instance ? -1 : 0, type, 64);
            ManagedValue Slot() => new IndirectValue(new ArgumentValue(instance ? 0 : 1, reference, 64), f.E.Int32, 32);
            ManagedValue Flag(ulong value) => new ConstantValue(value, f.E.Bool, 8);
            var (o, n, g) = (f.Local(1, f.E.Bool), f.Local(2, f.E.Int32), f.Arg(0, type));
            var template = f.Blocks(find, (1, [new ManagedStore(1, Slot(), f.Int(0)), f.Let(2, o, f.Field(owner, open)), new ManagedBranch(3, f.Equal(o, Flag(0)), Lab.To(9), Lab.To(5))]),
                (5, [f.Call(5, next, n, null), new ManagedStore(6, Slot(), n), new ManagedReturn(7, Flag(1))]), (9, [new ManagedReturn(9, Flag(0))]));
            var caller = f.Caller(f.E.Void, ("g", type));
            var result = f.Fold(caller, f.Blocks(caller, (0x10, [f.Let(0x10, o, f.Field(g, open, 0x10)), new ManagedBranch(0x11, f.Equal(o, Flag(0)), Lab.To(0x19), Lab.To(0x15))]),
                (0x15, [f.Call(0x15, next, n, null), f.Call(0x16, f.Look, null, null), new ManagedReturn(0x17, null)]), (0x19, [f.Call(0x19, f.Use, null, null, g), new ManagedReturn(0x1a, null)])), (find, template));
            check.True(Lab.Found(result, find)?.Invocation.Arguments[^1] is AddressValue, $"残差：out 的写入没有对应，对象是{(instance ? "接收者" : "实参")}");
        }
    }

    /// <summary>
    /// owner.Wrap(x) { Native(); if (x != null) { …几条路径… } else Use(this); }，传的是 null：几条失败的路径走完就猜，
    /// 那时接收者也还没有绑定，不能一起猜成 null。
    /// </summary>
    private static void Residue_ReceiverNotGuessed(Assertions check)
    {
        var f = new Lab();
        var native = f.Hidden(f.Pool, "Native", f.E.Void);
        var gate = f.Class("Gate");
        var flags = Enumerable.Range(0, 12).Select(i => f.E.AddField(f.Host, "flag" + i, FieldAttributes.Public | FieldAttributes.Static, f.E.Bool)).ToArray();
        var wrap = f.Instance(gate, "Wrap", f.E.Void, ("x", f.Object));
        var (x, self) = (f.Arg(0, f.Object), new ArgumentValue(-1, Env.Ref(gate), 64));
        // x 不是 null 的一边：每个开关各走一条，每条都用到 x；条数多到第一轮走不到 null 的一边。
        var blocks = new List<(ulong, ManagedStatement[])> { (1, [f.Call(1, native, null, null), new ManagedBranch(2, f.Equal(x, f.Null(f.Object), Cond.Ne), Lab.To(10), Lab.To(3))]), (3, [f.Call(3, f.Use, null, null, self), new ManagedReturn(4, null)]) };
        for (var i = 0; i < flags.Length; i++)
        {
            var at = (ulong)(10 + 10 * i);
            blocks.Add((at, [new ManagedBranch(at, f.Equal(new StaticFieldValue(Env.Ref(flags[i]), f.E.Bool, 8), new ConstantValue(0, f.E.Bool, 8)), Lab.To(at + 5), Lab.To(at + 10))]));
            blocks.Add((at + 5, [f.Call(at + 5, f.Look, null, null), f.Call(at + 6, f.Use, null, null, x), new ManagedReturn(at + 7, null)]));
        }
        var last = (ulong)(10 + 10 * flags.Length);
        blocks.Add((last, [f.Call(last, f.Look, null, null), f.Call(last + 1, f.Use, null, null, x), new ManagedReturn(last + 2, null)]));
        var caller = f.Caller(f.E.Void, ("g", Env.Ref(gate)));
        var g = f.Arg(0, Env.Ref(gate));
        var result = f.Fold(caller, f.One(caller, f.NotNull(0xf, g), f.Secret(0x10, native, null, null), f.Call(0x11, f.Use, null, null, g), new ManagedReturn(0x12, null)), (wrap, f.Blocks(wrap, [.. blocks])));
        check.True(Lab.Found(result, wrap)?.Invocation is { Receiver: ArgumentValue { Index: 0 }, Arguments: [ConstantValue { Bits: 0 }] }, "残差：猜实参是 null 时接收者还没有绑定");
    }

    /// <summary>空引用没有自己的类型：同一个零在别处按另一个类型用过。</summary>
    private static void Residue_NullHasNoType(Assertions check)
    {
        var f = new Lab();
        var terms = new TermTable(f.E.Types);
        var (zero, held) = (terms.Zero64, terms.Atom(AtomKind.Formal, 2, 64));
        Term? Solve(Term given) => new Solver(terms, f.E.Types) is var solver && solver.Unify(held, given) ? solver.Apply(held) : null;
        zero.Hint = Env.Ref(f.Class("Left"));
        held.Hint = Env.Ref(f.Class("Right"));
        check.True(Solve(zero) is { IsConstant: true, Bits: 0 }, "残差：同一个零上记着别处的类型");
        var other = terms.Atom(AtomKind.Argument, 3, 64);
        other.Hint = zero.Hint;
        check.True(Solve(other) is null, "残差：类型不相容的对象");
    }
}

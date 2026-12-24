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
        Residue_CopyOfLentLocal(check);
        Residue_HelperAfterMatch(check);
        Residue_TermsAgree(check);
        Residue_BoundsLearned(check);
        Residue_HelperRunsConstructor(check);
        Residue_HelperCallsItself(check);
        Residue_OwnChecksLookAlike(check);
        Residue_FieldGivenToConstructor(check);
        Residue_NarrowedByConstructor(check);
        Residue_ReadAgainAfterCheck(check);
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

    /// <summary>模板先查自己的数组、再查传进来的数组：两次检查形状相同，不说明传进来的就是前一个。</summary>
    private static void Residue_OwnChecksLookAlike(Assertions check)
    {
        var f = new Lab();
        var array = new ArrayRef(f.E.Int32, 1);
        var names = f.E.AddField(f.Pool, "names", FieldAttributes.Private | FieldAttributes.Static, array);
        var put = f.Method(f.Pool, "Put", f.E.Void, ("a", f.E.Int32), ("b", f.E.Int32));
        var compare = f.Method(f.Pool, "Compare", f.E.Void, ("other", array));
        ManagedBody Body(MethodDef method, ulong pending)
        {
            var (own, other, a, b) = (f.Local(1, array), new ArgumentValue(0, array, 64), f.Local(2, f.E.Int32), f.Local(3, f.E.Int32));
            return f.One(method, f.Let(1, own, new StaticFieldValue(Env.Ref(names), array, 64) { Pending = pending == 0 ? null : Denied(pending) }), f.Let(2, a, new ArrayElementValue(own, f.Int(0), f.E.Int32, 32)),
                f.Let(3, b, new ArrayElementValue(other, f.Int(0), f.E.Int32, 32)), f.Call(4, put, null, null, a, b), new ManagedReturn(5, null));
        }
        var caller = f.Caller(f.E.Void, ("other", array));
        check.True(Lab.Found(f.Fold(caller, Body(caller, 1), (compare, Body(compare, 0))), compare)?.Invocation.Arguments is [ArgumentValue { Index: 0 }], "残差：模板自己前后两次检查形状相同");
    }

    /// <summary>w = new Walker(r); w.Step()：Step 里读的 this.reader 就是刚传进去的 r，调用方直接用了 r。</summary>
    private static void Residue_FieldGivenToConstructor(Assertions check)
    {
        foreach (var between in new[] { false, true })
        {
            var f = new Lab();
            var (reader, walker) = (f.Class("Reader"), f.Class("Walker"));
            var (size, held) = (f.E.AddField(reader, "size", FieldAttributes.Private, f.E.Int32), f.E.AddField(walker, "reader", FieldAttributes.Private, Env.Ref(reader)));
            var steps = f.E.AddField(walker, "steps", FieldAttributes.Private, f.E.Int32);
            var create = f.E.AddMethod(walker, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void, ("r", Env.Ref(reader)));
            var step = f.Instance(walker, "Step", f.E.Int32);
            var caller = f.Caller(f.E.Int32, ("r", Env.Ref(reader)));
            var self = new ArgumentValue(-1, Env.Ref(walker), 64);
            var createBody = f.One(create, new ManagedStore(1, f.Field(self, held), f.Arg(0, Env.Ref(reader))), new ManagedReturn(2, null));
            var (made, s, r) = (f.Local(1, Env.Ref(walker)), f.Local(2, f.E.Int32), f.Local(3, Env.Ref(reader)));
            ManagedStatement[] more = between ? [f.Call(0x11, f.Use, null, null, made)] : [];
            var result = f.Fold(caller, f.One(caller, [f.Let(0x10, made, new NewObjectValue(Env.Ref(create), [f.Arg(0, Env.Ref(reader))]) { Transparent = true, ProofBody = createBody }), .. more,
                    f.Let(0x12, s, f.Field(f.Arg(0, Env.Ref(reader)), size, 0x12)), new ManagedStore(0x12, f.Field(made, steps, 0x12, true), f.Int(1)), f.Call(0x13, f.Use, null, null, made), new ManagedReturn(0x14, s)]),
                (create, createBody), (step, f.One(step, f.Let(1, r, f.Field(self, held)), f.Let(2, s, f.Field(r, size)), new ManagedStore(2, f.Field(self, steps), f.Int(1)), new ManagedReturn(3, s))));
            check.Equal(!between, Lab.Found(result, step) is not null, between ? "残差：构造之后又交给别的方法，字段可能换了" : "残差：字段就是刚传给构造函数的对象");
        }
    }

    /// <summary>构造函数把形参写进字段：传的实参比字段宽时，字段里是截断之后的，不是它。</summary>
    private static void Residue_NarrowedByConstructor(Assertions check)
    {
        var f = new Lab();
        var cell = f.Class("Slot");
        var field = f.E.AddField(cell, "value", FieldAttributes.Private, f.E.Int32);
        var create = f.E.AddMethod(cell, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void, ("v", f.E.Int32));
        var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
        var made = f.Local(1, Env.Ref(cell));
        bool Known(int width) => new EntryFacts(Recovery.Inlining.Program.Compile(f.One(caller, f.Let(1, made, new NewObjectValue(Env.Ref(create), [f.Arg(0, f.E.Int32)]) { Transparent = true }), new ManagedReturn(2, null)), f.E.Types),
            created: _ => [new(-1, Env.Ref(field), f.E.Int32, width, null) { Argument = 0 }]).At(0, 1).Known.Count == 1;
        check.True(Known(32) && !Known(8), "残差：构造函数写进较窄字段的不是实参原来的值");
    }

    /// <summary>判过字段非空、又读了一次，之后有别的调用：读进局部的那一份仍非空。</summary>
    private static void Residue_ReadAgainAfterCheck(Assertions check)
    {
        foreach (var (name, tested, shared, expected) in new[] { ("判过非空之后重读的字段", Cond.Ne, false, true), ("没有判过空的字段", Cond.Slt, false, false), ("判过是空的字段", Cond.Eq, false, false),
            ("每次读取之后都有屏障，两次之间别的线程能改的字段", Cond.Ne, true, false) })
        {
            var f = new Lab();
            var text = f.E.AddField(f.Host, "text", FieldAttributes.Public | FieldAttributes.Static, f.Object);
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("x", f.Object));
            var run = f.Method(f.Pool, "Run", f.E.Void, ("x", f.Object));
            var caller = f.Caller(f.E.Void);
            var (first, second) = (f.Local(1, f.Object), f.Local(2, f.Object));
            ManagedValue Text() => new StaticFieldValue(Env.Ref(text), f.Object, 64);
            // 检查的条件成立时抛出：要的是相反的那一边。
            ManagedStatement[] before = tested == Cond.Slt ? [] : [f.Let(0x10, first, Text()), .. shared ? new ManagedStatement[] { f.Call(0x10, f.Look, null, null) } : [], new ManagedCheck(0x11, f.Equal(first, f.Null(f.Object), tested == Cond.Ne ? Cond.Eq : Cond.Ne), Env.Ref(f.E.NreCtor))];
            var result = f.Fold(caller, f.One(caller, [.. before, f.Let(0x12, second, Text()), f.Call(0x13, f.Look, null, null), f.Secret(0x14, core, null, null, second), new ManagedReturn(0x15, null)]),
                (run, f.Blocks(run, (1, [new ManagedBranch(1, f.Equal(f.Arg(0, f.Object), f.Null(f.Object)), Lab.To(8), Lab.To(2))]), (2, [f.Call(2, core, null, null, f.Arg(0, f.Object)), new ManagedReturn(3, null)]),
                    (8, [f.Call(8, f.Use, null, null, f.Null(f.Object)), new ManagedReturn(9, null)]))));
            check.Equal(expected, Lab.Found(result, run) is not null, $"残差：{name}");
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

    /// <summary>项的归一不改变取值，判定不与取值矛盾：随机造式子，两边都按定义算出来比。</summary>
    private static void Residue_TermsAgree(Assertions check)
    {
        var f = new Lab();
        var random = new Random(20);
        static ulong Mask(int width) => width >= 64 ? ulong.MaxValue : (1UL << width) - 1;
        static long Signed(ulong bits, int width) => (long)(bits << (64 - width)) >> (64 - width);
        static ulong? Apply(BinOp op, ulong x, ulong y, int width) => op switch
        {
            BinOp.Add => x + y, BinOp.Sub => x - y, BinOp.Mul => x * y, BinOp.And => x & y, BinOp.Or => x | y, BinOp.Xor => x ^ y,
            BinOp.Shl when y < (ulong)width => x << (int)y, BinOp.LShr when y < (ulong)width => x >> (int)y, BinOp.AShr when y < (ulong)width => (ulong)(Signed(x, width) >> (int)y),
            BinOp.UDiv when y != 0 => x / y, BinOp.URem when y != 0 => x % y,
            BinOp.SDiv when y != 0 && Signed(y, width) != -1 => (ulong)(Signed(x, width) / Signed(y, width)), BinOp.SRem when y != 0 && Signed(y, width) != -1 => (ulong)(Signed(x, width) % Signed(y, width)),
            _ => null,
        } & Mask(width);
        static bool Holds(Cond cond, ulong x, ulong y, int width) => cond switch
        {
            Cond.Eq => x == y, Cond.Ne => x != y, Cond.Ult => x < y, Cond.Ule => x <= y, Cond.Ugt => x > y, Cond.Uge => x >= y,
            Cond.Slt => Signed(x, width) < Signed(y, width), Cond.Sle => Signed(x, width) <= Signed(y, width), Cond.Sgt => Signed(x, width) > Signed(y, width), Cond.Sge => Signed(x, width) >= Signed(y, width),
            _ => throw new NotSupportedException(cond.ToString()),
        };
        BinOp[] operations = [BinOp.Add, BinOp.Add, BinOp.Sub, BinOp.Mul, BinOp.And, BinOp.Or, BinOp.Xor, BinOp.Shl, BinOp.LShr, BinOp.AShr, BinOp.UDiv, BinOp.URem, BinOp.SDiv, BinOp.SRem];
        Cond[] conditions = [Cond.Eq, Cond.Eq, Cond.Ne, Cond.Ult, Cond.Ule, Cond.Ugt, Cond.Uge, Cond.Slt, Cond.Sle, Cond.Sgt, Cond.Sge];
        ulong[] corners = [0, 1, 2, 3, 0x7f, 0x80, 0xff, 0x7fffffff, 0x80000000, 0xffffffff, 0x8000000000000000, ulong.MaxValue];
        var (wrong, decided) = (new List<string>(), 0);
        for (var round = 0; round < 6000; round++)
        {
            var terms = new TermTable(f.E.Types);
            var solver = new Solver(terms, f.E.Types);
            var atoms = new Dictionary<Term, ulong>(ReferenceEqualityComparer.Instance);
            ulong Pick(int width) => (random.Next(4) == 0 ? (ulong)random.NextInt64() : corners[random.Next(corners.Length)]) & Mask(width);
            (Term Term, ulong Value) Atom(int width)
            {
                var bit = random.Next(3) == 0;
                var term = terms.Atom(AtomKind.Argument, (random.Next(2), width, bit), width, bit);
                if (!atoms.TryGetValue(term, out var value)) atoms[term] = value = bit ? (ulong)random.Next(2) : Pick(width);
                return (term, value);
            }
            (Term Term, ulong Value) Condition(int depth)
            {
                if (depth == 0 || random.Next(5) == 0) return Atom(8) is var (truth, held) ? (terms.ToBit(truth), held != 0 ? 1UL : 0) : default;
                if (random.Next(5) == 0) return Condition(depth - 1) is var (inner, known) ? (terms.Not(inner), known ^ 1) : default;
                var width = random.Next(2) == 0 ? 32 : 8;
                var (left, right) = (Number(width, depth - 1), random.Next(3) == 0 ? Number(width, depth - 1) : Constant(width));
                var cond = conditions[random.Next(conditions.Length)];
                return (terms.Compare(cond, left.Term, right.Term), Holds(cond, left.Value, right.Value, width) ? 1UL : 0);
            }
            (Term Term, ulong Value) Constant(int width) => Pick(width) is var value ? (terms.Constant(value, width), value) : default;
            (Term Term, ulong Value) Number(int width, int depth)
            {
                if (depth == 0) return random.Next(2) == 0 ? Atom(width) : Constant(width);
                switch (random.Next(6))
                {
                    case 0:
                        var (chosen, yes, no) = (Condition(depth - 1), random.Next(2) == 0 ? Constant(width) : Number(width, depth - 1), Constant(width));
                        return (terms.Choice(chosen.Term, yes.Term, no.Term, width), chosen.Value != 0 ? yes.Value : no.Value);
                    case 1:
                        var from = width == 8 ? 32 : width == 32 && random.Next(2) == 0 ? 64 : 8;
                        var source = Number(from, depth - 1);
                        var kind = from > width ? ConvKind.Truncate : random.Next(2) == 0 ? ConvKind.ZeroExtend : ConvKind.SignExtend;
                        return (terms.Convert(kind, source.Term, width), (kind == ConvKind.SignExtend ? (ulong)Signed(source.Value, from) : source.Value) & Mask(width));
                    case 2 when Condition(depth - 1) is var (truth, held):
                        return (terms.Widen(truth, width), held);
                    default:
                        var op = operations[random.Next(operations.Length)];
                        var (left, right) = (Number(width, depth - 1), random.Next(3) == 0 ? Number(width, depth - 1) : Constant(width));
                        if (width == 8 && op is BinOp.Shl or BinOp.LShr or BinOp.AShr || Apply(op, left.Value, right.Value, width) is not { } result) return left;
                        return (terms.Binary(op, left.Term, right.Term, width), result);
                }
            }
            ulong Evaluate(Term term)
            {
                if (term.IsConstant) return term.Bits;
                if (term.Kind == TermKind.Atom) return atoms[term];
                var args = term.Args.Select(Evaluate).ToArray();
                return term.Op switch
                {
                    OpCode.Binary => Apply(term.BinOp, args[0], args[1] & Mask(term.Width), term.Width) ?? throw new InvalidOperationException(term.ToString()),
                    OpCode.Compare => Holds(term.Cond, args[0], args[1], Math.Max(term.Args[0].Width, term.Args[1].Width)) ? 1UL : 0,
                    OpCode.Not => args[0] == 0 ? 1UL : 0,
                    OpCode.ToBit => args[0] != 0 ? 1UL : 0,
                    OpCode.And => args[0] & args[1],
                    OpCode.Or => args[0] | args[1],
                    OpCode.Choice => args[0] != 0 ? args[1] : args[2],
                    OpCode.Convert => (term.Conv == ConvKind.SignExtend ? (ulong)Signed(args[0], term.Args[0].Width) : args[0]) & Mask(term.Width),
                    _ => throw new NotSupportedException(term.ToString()),
                };
            }
            var number = Number(32, 3);
            if (Evaluate(number.Term) != number.Value) wrong.Add($"{number.Term} 应为 {number.Value:x}");
            // 几个成立的条件之下判断另一个条件。
            var known = System.Collections.Immutable.ImmutableList<Term>.Empty;
            for (var i = 0; i < 3; i++)
                if (Condition(2) is var (literal, holds)) known = known.Add(holds != 0 ? literal : terms.Not(literal));
            var asked = Condition(2);
            if (Evaluate(asked.Term) != asked.Value) wrong.Add($"{asked.Term} 应为 {asked.Value}");
            if (solver.Decide(known, asked.Term) is not { } answer) continue;
            decided++;
            if (answer != (asked.Value != 0)) wrong.Add($"已知 {string.Join("，", known)}，{asked.Term} 判为 {answer}");
        }
        check.True(wrong.Count == 0 && decided > 500, $"残差：项的取值与判定（判定 {decided} 次）{string.Join("；", wrong.Take(3))}");
    }

    /// <summary>访问过的数组元素说明下标在界内；下标或数组换过、元素不一定访问到时不算。</summary>
    private static void Residue_BoundsLearned(Assertions check)
    {
        var f = new Lab();
        var list = new ArrayRef(f.E.Int32, 1);
        var next = f.Method(f.Pool, "Next", f.E.Void, ("a", f.E.Int32), ("i", new ByRefRef(f.E.Int32)));
        var caller = f.Caller(f.E.Void, ("a", list), ("b", list), ("n", f.E.Int32), ("c", f.E.Bool));
        var (a, i, x, p) = (f.Local(1, list), f.Local(2, f.E.Int32), f.Local(3, f.E.Int32), f.Local(4, new ByRefRef(list)));
        ManagedValue At(ManagedValue index) => new ArrayElementValue(a, index, f.E.Int32, 32);
        bool Known(ManagedValue index, params ManagedStatement[] after)
        {
            var body = f.One(caller, [f.Let(1, a, f.Arg(0, list)), f.Let(2, i, f.Arg(2, f.E.Int32)), f.Call(3, f.Look, null, null), .. after, new ManagedReturn(0x20, null)]);
            var state = new EntryFacts(Recovery.Inlining.Program.Compile(body, f.E.Types)).At(body.Blocks[0].Address, 3 + after.Length);
            return state.Literals.Any(l => l is { Value: true, Key: ComparisonValue { Condition: Cond.Ult, Left: var left, Right: ArrayLengthValue } } && left.Equals(index));
        }
        check.True(Known(f.Arg(2, f.E.Int32), f.Let(5, x, At(i))) && Known(f.Int(5), f.Let(5, x, At(f.Int(5))), f.Let(6, x, At(f.Int(3)))), "残差：访问过的下标在界内，常量下标留最大的");
        check.True(!Known(i, f.Call(5, next, null, null, At(i), new AddressValue(i))), "残差：访问时把下标按引用交了出去");
        check.True(!Known(f.Int(5), f.Let(5, x, new ChoiceValue(f.Arg(3, f.E.Bool), At(f.Int(5)), f.Int(0), f.E.Int32, 32))), "残差：元素只在一种情形下访问");
        check.True(!Known(f.Int(5), f.Let(5, x, At(f.Int(5))), f.Let(6, a, f.Arg(1, list))), "残差：访问之后换了数组");
        check.True(!Known(f.Int(5), f.Let(5, x, At(f.Int(5))), f.Let(6, p, new AddressValue(a)), new ManagedStore(7, new IndirectValue(p, list, 64), f.Arg(1, list))), "残差：访问之后经引用换了数组");
        check.True(!Known(f.Int(5), f.Let(4, p, new AddressValue(a)), f.Let(5, x, At(f.Int(5))), f.Call(6, f.Look, null, null)), "残差：数组的地址早就交了出去");
    }

    /// <summary>展开的私有方法在另一个类里：那个类有静态构造时，调用它先运行静态构造，调用方里没有。</summary>
    private static void Residue_HelperRunsConstructor(Assertions check)
    {
        foreach (var initialized in new[] { false, true })
        {
            var f = new Lab();
            var gate = f.Class("Gate");
            if (initialized) f.E.AddMethod(gate, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, f.E.Void);
            var native = f.Hidden(f.Pool, "Native", f.E.Void, ("x", f.E.Int32));
            var core = f.E.AddMethod(gate, "Core", MethodAttributes.Assembly | MethodAttributes.Static, f.E.Void, ("x", f.E.Int32));
            var put = f.Method(f.Pool, "Put", f.E.Void, ("x", f.E.Int32));
            var wrap = f.Method(f.Pool, "Wrap", f.E.Void, ("x", f.E.Int32));
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            var n = f.Arg(0, f.E.Int32);
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, native, null, null, n), f.Call(0x11, put, null, null, n), new ManagedReturn(0x12, null)),
                (core, f.One(core, f.Call(1, put, null, null, n), new ManagedReturn(2, null))),
                (wrap, f.One(wrap, f.Call(1, native, null, null, n), f.Call(2, core, null, null, n), new ManagedReturn(3, null))));
            check.Equal(!initialized, Lab.Found(result, wrap) is not null, initialized ? "残差：展开的方法所在的类有静态构造" : "残差：展开的方法在另一个类里");
        }
    }

    /// <summary>展开的私有方法调用自己：调用方里只内联了一层，里面那次照常调用；传的次数不同就不是。</summary>
    private static void Residue_HelperCallsItself(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var native = f.Hidden(f.Pool, "Native", f.E.Void, ("x", f.E.Int32));
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("x", f.E.Int32));
            var put = f.Method(f.Pool, "Put", f.E.Void, ("x", f.E.Int32));
            var wrap = f.Method(f.Pool, "Wrap", f.E.Void, ("x", f.E.Int32));
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            ManagedStatement[] Core(ulong at, int step, bool pending) => [f.Call(at, put, null, null, f.Arg(0, f.E.Int32)), pending ? f.Secret(at + 1, core, null, null, Less(step)) : f.Call(at + 1, core, null, null, Less(step))];
            ManagedValue Less(int step) => new BinaryValue(BinOp.Sub, f.Arg(0, f.E.Int32), f.Int(step), f.E.Int32, 32);
            ManagedBody Whole(MethodDef method, ManagedStatement[] before, int step, bool pending, ulong at) => f.Blocks(method,
                (at, [.. before, new ManagedBranch(at + 1, f.Equal(f.Arg(0, f.E.Int32), f.Int(0), Cond.Sgt), Lab.To(at + 4), Lab.To(at + 8))]),
                (at + 4, [.. Core(at + 4, step, pending), new ManagedJump(at + 6, Lab.To(at + 8))]), (at + 8, [new ManagedReturn(at + 8, null)]));
            var result = f.Fold(caller, Whole(caller, [f.Secret(0x10, native, null, null, f.Arg(0, f.E.Int32))], same ? 1 : 2, true, 0x10),
                (core, Whole(core, [], 1, false, 1)), (wrap, f.One(wrap, f.Call(1, native, null, null, f.Arg(0, f.E.Int32)), f.Call(2, core, null, null, f.Arg(0, f.E.Int32)), new ManagedReturn(3, null))));
            check.Equal(same, Lab.Found(result, wrap) is not null, same ? "残差：展开的方法调用自己" : "残差：展开的方法调用自己，传的不同");
        }
    }

    /// <summary>first 的地址交出去，抄出 copy，再有别的调用，然后读 copy。地址在调用之后还留着时，那次调用能改 first，两份不能合并。</summary>
    private static void Residue_CopyOfLentLocal(Assertions check)
    {
        var f = new Lab();
        var type = Env.Ref(f.Struct("Buffer", ("sum", f.E.Int32)).Item1);
        var view = Env.Ref(f.Struct("View", ("at", new ByRefRef(type))).Item1);
        var use = f.Method(f.Pool, "Take", f.E.Void, ("b", type));
        var (first, copy, held) = (f.Local(1, type), f.Local(2, type), f.Local(3, view));
        foreach (var (name, method, result, merged) in new (string, MethodDef, LocalValue?, bool)[]
        {
            ("按引用传给普通方法", f.Method(f.Pool, "Fill", f.E.Void, ("b", new ByRefRef(type))), null, true),
            ("返回值里留着引用", f.Method(f.Pool, "Open", view, ("b", new ByRefRef(type))), held, false),
            ("写进按引用传的另一个实参", f.Method(f.Pool, "Bind", f.E.Void, ("b", new ByRefRef(type)), ("v", new ByRefRef(view))), null, false),
            ("按指针传", f.Method(f.Pool, "Keep", f.E.Void, ("b", new PointerRef(type))), null, false),
        })
        {
            ManagedValue[] arguments = method.Name == "Bind" ? [new AddressValue(first), new AddressValue(held)] : [new AddressValue(first)];
            var body = Cpp2CS.Recovery.Lowering.LocalCoalescing.Run(f.One(f.Caller(f.E.Void), f.Let(1, first, new ComposedValue(type, [])), f.Call(2, method, result, null, arguments), f.Let(3, copy, first),
                f.Call(4, f.Look, null, null), f.Call(5, use, null, null, copy), new ManagedReturn(6, null)));
            check.Equal(merged, !body.Blocks[0].Statements.Any(s => s.Address == 3), $"残差：局部的地址交出去之后抄一份，{name}");
        }
        var (window, moved, count) = (f.Local(4, view), f.Local(5, view), f.Local(6, f.E.Int32));
        foreach (var returned in new[] { false, true })
        {
            var ask = f.Method(f.Pool, returned ? "Self" : "Count", returned ? new ByRefRef(view) : f.E.Int32, ("v", new ByRefRef(view)));
            var body = Cpp2CS.Recovery.Lowering.LocalCoalescing.Run(f.One(f.Caller(f.E.Void), f.Let(1, window, new ComposedValue(view, [])), f.Call(2, ask, returned ? f.Local(6, new ByRefRef(view)) : count, null, new AddressValue(window)),
                f.Let(3, moved, window), f.Call(4, f.Look, null, null), f.Call(5, f.Method(f.Pool, "Show", f.E.Void, ("v", view)), null, null, moved), new ManagedReturn(6, null)));
            check.Equal(returned, body.Blocks[0].Statements.Any(s => s.Address == 3), returned ? "残差：ref struct 的引用直接返回" : "残差：ref struct 的引用放不进别的值");
        }
        // 同一次调用收到两份的地址：合并之后写一份就改了另一份。按值传的在调用之前已经读出，可以合并。
        foreach (var both in new[] { true, false })
        {
            var add = f.Method(f.Pool, both ? "AddBoth" : "AddOne", f.E.Int32, ("a", new ByRefRef(type)), ("b", both ? new ByRefRef(type) : type));
            var body = Cpp2CS.Recovery.Lowering.LocalCoalescing.Run(f.One(f.Caller(f.E.Void), f.Let(1, first, new ComposedValue(type, [])), f.Let(3, copy, first),
                f.Call(4, add, null, null, new AddressValue(first), both ? new AddressValue(copy) : copy), new ManagedReturn(6, null)));
            check.Equal(both, body.Blocks[0].Statements.Any(s => s.Address == 3), both ? "残差：两份的地址交给同一次调用" : "残差：一份交出地址，另一份按值传");
        }
    }
}

using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>访问不到的成员：源码里本来就是另一种写法，或者模板单独看时少了一点调用方才有的线索。每条配一个真的不同的反例。</summary>
internal static partial class InlineRulesChecks
{
    private static void Reach(Assertions check)
    {
        Reach_ExplicitImplementation(check);
        Reach_RaisedByTheRuntime(check);
        Reach_BetweenCreationAndThrow(check);
        Reach_ThrownElsewhere(check);
        Reach_FlagFoldedAway(check);
        Reach_FirstElement(check);
        Reach_RestAfterFirst(check);
        Reach_ForwardedToOwnField(check);
    }

    /// <summary>using (scope) 的 Dispose 是显式实现的，私有：源码写的是受约束的接口调用，去虚化成了直接调用。</summary>
    private static void Reach_ExplicitImplementation(Assertions check)
    {
        foreach (var (name, hidden, implements) in new[] { ("显式实现的接口方法写成受约束调用", false, true), ("接口也引用不到时照旧", true, true), ("私有方法没有实现接口时照旧", false, false) })
        {
            var f = new Lab();
            var contract = f.E.AddType(f.E.Core, "Core", "ICloseable", (hidden ? TypeAttributes.NotPublic : TypeAttributes.Public) | TypeAttributes.Interface | TypeAttributes.Abstract);
            var declared = f.E.AddSlotted(contract, "Close", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, 0, f.E.Void);
            var (scope, _) = f.Struct("Scope", ("id", f.E.Int32));
            var close = f.E.AddSlotted(scope, "Core.ICloseable.Close", MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final, 2, f.E.Void);
            scope.VTable = [null, null, Env.Ref(close)];
            scope.InterfaceOffsets = [(Env.Ref(contract), implements ? 2 : 1)];
            var (caller, held) = (f.Caller(f.E.Void), f.Local(1, Env.Ref(scope)));
            var result = f.Fold(caller, f.One(caller, f.Call(0x10, f.Method(f.Pool, "Open", Env.Ref(scope)), held, null), f.Secret(0x11, close, null, new AddressValue(held)), new ManagedReturn(0x12, null)),
                (f.Look, f.One(f.Look, new ManagedReturn(1, null))));
            var written = result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Last().Invocation;
            check.Equal(implements && !hidden, written is { Virtual: true, Constraint: DefinitionRef { Definition: var owner } } && owner == scope && written.Method.Method == declared, $"可达：{name}");
        }
    }

    /// <summary>
    /// Buffer.At(i) { Look(); return i &lt; count ? data : throw }，抛出写在公开的 Fail() 里：throw new IndexOutOfRangeException()。内联的一份换成了内建，直接由运行时抛出同一种异常。
    /// 抛的是别的异常、Fail 在抛出之前还做了别的事时不是同一段。
    /// </summary>
    private static void Reach_RaisedByTheRuntime(Assertions check)
    {
        foreach (var (name, other, busy) in new[] { ("抛出异常的方法与运行时抛出同一种异常", false, false), ("抛的是另一种异常", true, false), ("抛出之前还调用过别的方法", false, true) })
        {
            var f = new Lab();
            var exception = Env.Ref(f.E.AddType(f.E.Core, "System", "Exception", TypeAttributes.Public | TypeAttributes.Class));
            MethodDef Raise(string type) => f.E.AddMethod(f.E.AddType(f.E.Core, "System", type, TypeAttributes.Public | TypeAttributes.Class, exception), ".ctor", Constructor, f.E.Void);
            var (range, state) = (Raise("IndexOutOfRangeException"), Raise("InvalidOperationException"));
            var buffer = f.Class("Buffer");
            var (count, data) = (f.E.AddField(buffer, "count", FieldAttributes.Private, f.E.Int32), f.E.AddField(buffer, "data", FieldAttributes.Private, f.Object));
            var type = Env.Ref(buffer);
            var fail = f.Method(f.Pool, "Fail", f.E.Void);
            var at = f.Instance(buffer, "At", f.Object, ("i", f.E.Int32));
            var self = new ArgumentValue(-1, type, 64);
            var (n, d, made) = (f.Local(1, f.E.Int32), f.Local(2, f.Object), f.Local(3, exception));
            var template = f.Blocks(at, (1, [f.Call(0, f.Look, null, null), f.Let(1, n, f.Field(self, count)), new ManagedBranch(2, f.Equal(f.Arg(0, f.E.Int32), n, Cond.Ult), Lab.To(5), Lab.To(3))]),
                (3, [f.Call(3, fail, null, null), new ManagedThrow(4, f.Null(f.Object))]), (5, [f.Let(5, d, f.Field(self, data)), new ManagedReturn(6, d)]));
            var thrower = f.One(fail, [.. busy ? [f.Call(0, f.Look, null, null)] : Array.Empty<ManagedStatement>(), f.Let(1, made, new NewObjectValue(Env.Ref(other ? state : range), [])), new ManagedThrow(2, made)]);
            var caller = f.Caller(f.Object, ("b", type), ("i", f.E.Int32));
            var (length, item) = (f.Local(4, f.E.Int32), f.Local(5, f.Object));
            var result = f.Fold(caller, f.One(caller, f.NotNull(0xe, f.Arg(0, type)), f.Call(0xf, f.Look, null, null), f.Let(0x10, length, f.Field(f.Arg(0, type), count, 0x10)), new ManagedCheck(0x11, f.Equal(f.Arg(1, f.E.Int32), length, Cond.Uge), Env.Ref(range)),
                f.Let(0x12, item, f.Field(f.Arg(0, type), data, 0x12)), new ManagedReturn(0x13, item)), (at, template), (fail, thrower));
            check.Equal(!other && !busy, Lab.Found(result, at) is not null, $"可达：{name}");
        }
    }

    /// <summary>抛出异常的方法在构造与抛出之间还写过内存：运行时直接抛出时没有这次写入，写成对它的调用会多改一处。只把异常放进自己的局部时没有别的效果。</summary>
    private static void Reach_BetweenCreationAndThrow(Assertions check)
    {
        foreach (var name in new[] { "放进自己的局部", "改写了静态字段", "把异常存进了静态字段", "改写了异常自己的字段" })
        {
            var f = new Lab();
            var exception = f.E.AddType(f.E.Core, "System", "Exception", TypeAttributes.Public | TypeAttributes.Class);
            var code = f.E.AddField(exception, "code", FieldAttributes.Public, f.E.Int32);
            var range = f.E.AddMethod(f.E.AddType(f.E.Core, "System", "IndexOutOfRangeException", TypeAttributes.Public | TypeAttributes.Class, Env.Ref(exception)), ".ctor", Constructor, f.E.Void);
            var (failures, last) = (f.E.AddField(f.Pool, "failures", FieldAttributes.Public | FieldAttributes.Static, f.E.Int32), f.E.AddField(f.Pool, "last", FieldAttributes.Public | FieldAttributes.Static, Env.Ref(exception)));
            var buffer = f.Class("Buffer");
            var (count, data) = (f.E.AddField(buffer, "count", FieldAttributes.Private, f.E.Int32), f.E.AddField(buffer, "data", FieldAttributes.Private, f.Object));
            var type = Env.Ref(buffer);
            var fail = f.Method(f.Pool, "Fail", f.E.Void);
            var at = f.Instance(buffer, "At", f.Object, ("i", f.E.Int32));
            var self = new ArgumentValue(-1, type, 64);
            var (n, d, made, copy) = (f.Local(1, f.E.Int32), f.Local(2, f.Object), f.Local(3, Env.Ref(exception)), f.Local(4, Env.Ref(exception)));
            ManagedStatement late = name switch
            {
                "改写了静态字段" => new ManagedStore(2, new StaticFieldValue(Env.Ref(failures), f.E.Int32, 32), f.Int(5)),
                "把异常存进了静态字段" => new ManagedStore(2, new StaticFieldValue(Env.Ref(last), Env.Ref(exception), 64), made),
                "改写了异常自己的字段" => new ManagedStore(2, f.Field(made, code), f.Int(5)),
                _ => f.Let(2, copy, made),
            };
            var template = f.Blocks(at, (1, [f.Call(0, f.Look, null, null), f.Let(1, n, f.Field(self, count)), new ManagedBranch(2, f.Equal(f.Arg(0, f.E.Int32), n, Cond.Ult), Lab.To(5), Lab.To(3))]),
                (3, [f.Call(3, fail, null, null), new ManagedThrow(4, f.Null(f.Object))]), (5, [f.Let(5, d, f.Field(self, data)), new ManagedReturn(6, d)]));
            var thrower = f.One(fail, f.Let(1, made, new NewObjectValue(Env.Ref(range), [])), late, new ManagedThrow(3, made));
            var caller = f.Caller(f.Object, ("b", type), ("i", f.E.Int32));
            var (length, item) = (f.Local(5, f.E.Int32), f.Local(6, f.Object));
            var result = f.Fold(caller, f.One(caller, f.NotNull(0xe, f.Arg(0, type)), f.Call(0xf, f.Look, null, null), f.Let(0x10, length, f.Field(f.Arg(0, type), count, 0x10)), new ManagedCheck(0x11, f.Equal(f.Arg(1, f.E.Int32), length, Cond.Uge), Env.Ref(range)),
                f.Let(0x12, item, f.Field(f.Arg(0, type), data, 0x12)), new ManagedReturn(0x13, item)), (at, template), (fail, thrower));
            check.Equal(name == "放进自己的局部", Lab.Found(result, at) is not null, $"可达：构造与抛出之间{name}");
        }
    }

    /// <summary>
    /// 调用方自己造出异常再抛出，模板由运行时在同一处抛出。两者相同，看的是抛出的那一刻：抛出的地方在 try 里、构造在外面时，异常会被接住；
    /// 处理块要读的局部在构造之后才改写时，接住之后读到的不同。
    /// </summary>
    private static void Reach_ThrownElsewhere(Assertions check)
    {
        foreach (var (name, tried, late) in new[] { ("没有处理块", Array.Empty<ulong>(), false), ("两处都在 try 里", [0x10, 0x20, 0x30, 0x40], false), ("只有抛出在 try 里", [0x40], false), ("处理块要读的局部在构造之后改写", new ulong[] { 0x10, 0x20, 0x30, 0x40 }, true) })
        {
            var f = new Lab();
            var exception = Env.Ref(f.E.AddType(f.E.Core, "System", "Exception", TypeAttributes.Public | TypeAttributes.Class));
            var range = f.E.AddMethod(f.E.AddType(f.E.Core, "System", "IndexOutOfRangeException", TypeAttributes.Public | TypeAttributes.Class, exception), ".ctor", Constructor, f.E.Void);
            var buffer = f.Class("Buffer");
            var (count, data) = (f.E.AddField(buffer, "count", FieldAttributes.Private, f.E.Int32), f.E.AddField(buffer, "data", FieldAttributes.Private, f.Object));
            var type = Env.Ref(buffer);
            var at = f.Instance(buffer, "At", f.Object, ("i", f.E.Int32));
            var self = new ArgumentValue(-1, type, 64);
            var (n, d) = (f.Local(1, f.E.Int32), f.Local(2, f.Object));
            var template = f.One(at, f.Call(0, f.Look, null, null), f.Let(1, n, f.Field(self, count)), new ManagedCheck(2, f.Equal(f.Arg(0, f.E.Int32), n, Cond.Uge), Env.Ref(range)), f.Let(3, d, f.Field(self, data)), new ManagedReturn(4, d));
            var caller = f.Caller(f.Object, ("b", type), ("i", f.E.Int32), ("x", f.Object));
            var (length, item, made, seen) = (f.Local(4, f.E.Int32), f.Local(5, f.Object), f.Local(6, exception), f.Local(7, f.Object));
            var body = f.Blocks(caller, (0, [f.NotNull(0xd, f.Arg(0, type)), f.Let(0xe, seen, f.Arg(2, f.Object)), new ManagedJump(0xf, Lab.To(0x10))]),
                (0x10, [f.Call(0x10, f.Look, null, null), f.Let(0x11, length, f.Field(f.Arg(0, type), count, 0x11)), new ManagedBranch(0x12, f.Equal(f.Arg(1, f.E.Int32), length, Cond.Ult), Lab.To(0x20), Lab.To(0x30))]),
                (0x20, [f.Let(0x20, item, f.Field(f.Arg(0, type), data, 0x20)), new ManagedReturn(0x21, item)]),
                (0x30, [f.Let(0x30, made, new NewObjectValue(Env.Ref(range), [])), .. late ? [f.Let(0x31, seen, f.Null(f.Object))] : Array.Empty<ManagedStatement>(), new ManagedJump(0x32, Lab.To(0x40))]),
                (0x40, [new ManagedThrow(0x40, made)]), (0x50, [new ManagedReturn(0x50, seen)]));
            body = tried.Length == 0 ? body with { Blocks = [.. body.Blocks.Take(5)] } : body with { Regions = [new ManagedRegion(tried, 0x50, [0x50], f.Local(8, f.Object), ManagedRegionKind.Catch)] };
            var result = f.Fold(caller, body, (at, template));
            check.Equal(tried.Length is 0 or 4 && !late, Lab.Found(result, at) is not null, $"可达：调用方自己抛出，{name}");
        }
    }

    /// <summary>
    /// Reader.Finish(bool update) { state = 8; if (update &amp;&amp; has) position++; }。传的是常量，那次判断在内联时折叠掉了：做了后半段的传的是 true，
    /// 只写了 state 的传的是 false；后半段判断反过来的两者都不是。
    /// </summary>
    private static void Reach_FlagFoldedAway(Assertions check)
    {
        foreach (var (name, body, expected) in new[] { ("做了后半段，传的是 true", 1, 1UL), ("没有后半段，传的是 false", 0, 0UL), ("后半段的条件反过来", 2, (ulong?)null) })
        {
            var f = new Lab();
            var reader = f.Class("Reader");
            var type = Env.Ref(reader);
            FieldDef Member(string name, TypeRef held) => f.E.AddField(reader, name, FieldAttributes.Private, held);
            var (state, has, position) = (Member("state", f.E.Int32), Member("has", f.E.Bool), Member("position", f.E.Int32));
            var finish = f.Instance(reader, "Finish", f.E.Void, ("update", f.E.Bool));
            var self = new ArgumentValue(-1, type, 64);
            ManagedStatement Count(ulong at, ManagedValue owner, ulong pending) => new ManagedStore(at, f.Field(owner, position, pending, pending != 0), new BinaryValue(BinOp.Add, f.Field(owner, position, pending), f.Int(1), f.E.Int32, 32));
            var template = f.Blocks(finish, (1, [new ManagedStore(1, f.Field(self, state), f.Int(8)), new ManagedBranch(2, f.Arg(0, f.E.Bool), Lab.To(3), Lab.To(5))]),
                (3, [new ManagedBranch(3, f.Field(self, has), Lab.To(4), Lab.To(5))]), (4, [Count(4, self, 0), new ManagedJump(4, Lab.To(5))]), (5, [new ManagedReturn(5, null)]));
            var caller = f.Caller(f.E.Void, ("r", type));
            var owner = f.Arg(0, type);
            var write = new ManagedStore(0x10, f.Field(owner, state, 0x10, true), f.Int(8));
            var result = f.Fold(caller, body == 0 ? f.One(caller, write, new ManagedReturn(0x15, null)) : f.Blocks(caller,
                (0x10, [write, new ManagedBranch(0x11, f.Field(owner, has, 0x11), Lab.To(body == 1 ? 0x12UL : 0x15), Lab.To(body == 1 ? 0x15UL : 0x12))]),
                (0x12, [Count(0x12, owner, 0x12), new ManagedJump(0x13, Lab.To(0x15))]), (0x15, [new ManagedReturn(0x15, null)])), (finish, template));
            check.True(expected is { } bits ? Lab.Found(result, finish)?.Invocation.Arguments is [ConstantValue passed] && passed.Bits == bits : Lab.Found(result, finish) is null, $"可达：{name}");
        }
    }

    /// <summary>元素地址 = 起点 + 下标 × 元素大小，元素大小是 sizeof(T)：调用方取第一个元素时没有下标那一项，取第二个时只剩元素大小。</summary>
    private static void Reach_FirstElement(Assertions check)
    {
        var f = new Lab();
        var terms = new TermTable(f.E.Types);
        var (start, index, held, size) = (terms.Atom(AtomKind.Formal, 0, 64), terms.Atom(AtomKind.Formal, 1, 32), terms.Atom(AtomKind.Argument, 0, 64), terms.Atom(AtomKind.Token, "size", 64));
        var pattern = terms.Binary(BinOp.Add, start, terms.Binary(BinOp.Mul, terms.Convert(ConvKind.SignExtend, index, 64), size, 64), 64);
        string Solved(Term target)
        {
            var solver = new Solver(terms, f.E.Types);
            return solver.Unify(pattern, target) ? $"{(ReferenceEquals(solver.Apply(start), held) ? "起点" : "?")}[{(solver.Apply(index) is { IsConstant: true } at ? at.Bits.ToString() : "?")}]" : "";
        }
        check.Equal("起点[0]", Solved(held), "可达：第一个元素的地址就是起点");
        check.Equal("起点[1]", Solved(terms.Binary(BinOp.Add, held, size, 64)), "可达：第二个元素差一个元素大小");
        check.Equal("起点[3]", Solved(terms.Binary(BinOp.Add, held, terms.Binary(BinOp.Mul, size, terms.Constant(3, 64), 64), 64)), "可达：下标是常量倍数");
        var masked = terms.Binary(BinOp.And, start, size, 64);
        check.True(!new Solver(terms, f.E.Types).Unify(masked, size), "可达：按位与没有剩下的项时不取零");

        // 下标检查 i < count 在 i 是常量时写成 count 与常量的比较，归一之后看不出原来的 i。
        var (count, given) = (terms.Convert(ConvKind.ZeroExtend, terms.Atom(AtomKind.Formal, 2, 16), 32), terms.Convert(ConvKind.ZeroExtend, terms.Atom(AtomKind.Argument, 1, 16), 32));
        ulong? Index(Term target)
        {
            var solver = new Solver(terms, f.E.Types);
            return solver.Unify(terms.Compare(Cond.Ult, index, count), target) && solver.Apply(index) is { IsConstant: true } at ? at.Bits : null;
        }
        check.Equal(0UL, Index(terms.Compare(Cond.Ne, given, terms.Constant(0, 32))), "可达：第一个元素的下标检查写成长度非零");
        check.Equal(3UL, Index(terms.Compare(Cond.Uge, given, terms.Constant(4, 32))), "可达：下标是 3 时写成长度至少是 4");
        check.Equal(null, Index(terms.Compare(Cond.Eq, given, terms.Constant(4, 32))), "可达：长度等于某个数不是下标检查");
    }

    /// <summary>
    /// range.First() = 5; Pass(range.From(1))：两处都从私有的起点算起。First() 能把两处读取一起盖住，From(1) 只盖住后一处，剩下的待证访问一样多。
    /// 前一种之后，后面那一段是用 First() 返回的引用构造的，再没有模板对得上，所以要选后一种。
    /// 引用本来就是别的调用返回的时，换与不换都有这一次，不能算进展。
    /// </summary>
    private static void Reach_RestAfterFirst(Assertions check)
    {
        foreach (var (name, shorter, borrowed) in new[] { ("写第一个元素，再取后面的一段", true, false), ("长度没有跟着减少，不是后面的一段", false, false), ("引用是别的调用返回的，不算进展", true, true) })
        {
            var f = new Lab();
            var (item, reference) = (f.E.Types.Byte, new ByRefRef(f.E.Types.Byte));
            var (range, fields) = f.Struct("Range", ("start", reference), ("count", f.E.Int32));
            var type = Env.Ref(range);
            var raw = f.E.AddMethod(range, ".ctor", MethodAttributes.Assembly | MethodAttributes.RTSpecialName, f.E.Void, ("start", reference), ("count", f.E.Int32));
            var (first, from) = (f.Instance(range, "First", reference), f.Instance(range, "From", type, ("skip", f.E.Int32)));
            var (pass, locate) = (f.Method(f.Pool, "Pass", f.E.Void, ("r", type)), f.Method(f.Pool, "Locate", reference));
            var self = new ArgumentValue(-1, new ByRefRef(type), 64);
            var rawBody = f.One(raw, new ManagedStore(1, f.Field(self, fields[0]), new ArgumentValue(0, reference, 64)), new ManagedStore(2, f.Field(self, fields[1]), f.Arg(1, f.E.Int32)), new ManagedReturn(3, null));
            NewObjectValue Made(ManagedValue start, ManagedValue offset, ManagedValue count) => new(Env.Ref(raw), [new PointerOffsetValue(start, offset), count]) { Transparent = true, ProofBody = rawBody };
            // 比 least 个还少时抛出。
            ManagedCheck Fewer(ulong at, ManagedValue of, ManagedValue least) => new(at, f.Equal(f.Field(of, fields[1]), least, Cond.Ult), Env.Ref(f.E.NreCtor));
            ManagedValue Count(ManagedValue of, BinOp op, ManagedValue by) => new BinaryValue(op, f.Field(of, fields[1]), by, f.E.Int32, 32);
            var firstBody = f.One(first, Fewer(1, self, f.Int(1)), new ManagedReturn(2, f.Field(self, fields[0])));
            var skip = f.Arg(0, f.E.Int32);
            var fromBody = f.One(from, Fewer(1, self, skip), new ManagedReturn(2, Made(f.Field(self, fields[0]), new ConversionValue(ConvKind.SignExtend, skip, f.E.Types.Int64, 64), Count(self, BinOp.Sub, skip))));
            var caller = f.Caller(f.E.Void, ("v", type));
            var (v, held) = (f.Arg(0, type), f.Local(1, reference));
            ManagedValue Start(ulong at) => borrowed ? held : f.Field(v, fields[0], at);
            var result = f.Fold(caller, f.One(caller, [.. borrowed ? [f.Call(0xf, locate, held, null)] : Array.Empty<ManagedStatement>(), Fewer(0x10, v, f.Int(1)),
                    new ManagedStore(0x11, new IndirectValue(Start(0x11), item, 8), new ConstantValue(5, item, 8)),
                    f.Call(0x12, pass, null, null, Made(Start(0x12), new ConstantValue(1, f.E.Types.Int64, 64), shorter ? Count(v, BinOp.Add, f.Int(-1)) : f.Field(v, fields[1])) with { Pending = Denied(0x12) }),
                    new ManagedReturn(0x13, null)]),
                (raw, rawBody), (first, firstBody), (from, fromBody));
            var whole = shorter && !borrowed;
            var bare = result.Body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<NewObjectValue>().Any(n => n.Constructor.Method == raw);
            check.Equal((!borrowed, whole, !whole), (Lab.Found(result, first) is not null, Lab.Found(result, from) is not null, bare), $"可达：{name}（取第一个，取后面的，私有的构造还在）");
        }
    }

    /// <summary>
    /// Awaiter.IsDone() =&gt; task.Done()，Task.Done() 读自己的私有字段：两层都内联时，折回里面那一层要写 awaiter.task，访问不到，只能整个折回外层。
    /// 外层自己还调用过别的方法、调用方没有调用时不是它。
    /// </summary>
    private static void Reach_ForwardedToOwnField(Assertions check)
    {
        foreach (var more in new[] { false, true })
        {
            var f = new Lab();
            var (task, parts) = f.Struct("Task", ("source", f.Object));
            var (awaiter, held) = f.Struct("Awaiter", ("task", Env.Ref(task)));
            var (done, isDone) = (f.Instance(task, "Done", f.Object), f.Instance(awaiter, "IsDone", f.Object));
            var (t, r) = (f.Local(1, f.Object), f.Local(2, f.Object));
            ManagedValue Self(TypeDef type) => new ArgumentValue(-1, new ByRefRef(Env.Ref(type)), 64);
            var inner = f.One(done, f.Let(1, t, f.Field(Self(task), parts[0])), f.Call(2, f.Use, null, null, t), new ManagedReturn(3, t));
            ManagedStatement[] extra = more ? [f.Call(1, f.Look, null, null)] : [];
            var outer = f.One(isDone, [.. extra, f.Call(2, done, r, new AddressValue(f.Field(Self(awaiter), held[0]))), new ManagedReturn(3, r)]);
            var caller = f.Caller(f.Object);
            var (waiting, source) = (f.Local(3, Env.Ref(awaiter)), f.Local(4, f.Object));
            var result = f.Fold(caller, f.One(caller, f.Call(0x10, f.Method(f.Pool, "Make", Env.Ref(awaiter)), waiting, null), f.Let(0x11, source, f.Field(f.Field(waiting, held[0], 0x11), parts[0], 0x11)),
                f.Call(0x12, f.Use, null, null, source), new ManagedReturn(0x13, source)), (done, inner), (isDone, outer));
            check.Equal(!more, Lab.Found(result, isDone) is not null, more ? "可达：外层还调用过别的方法" : "可达：转给自己字段的调用一起内联");
        }

        // Info.Get(c) { Ensure(c); return label; }，Ensure 在 label 为空时才用到 c，取它的 current 登记之后填进去。调用方只读 label、随即经它调用：为空时两边都抛空引用，写成 Get(null) 行为相同，
        // 却凭空多出一次调用。
        var g = new Lab();
        var (maker, info) = (g.Class("Maker"), g.Class("Info"));
        var (current, label) = (g.E.AddField(maker, "current", FieldAttributes.Public, g.Object), g.E.AddField(info, "label", FieldAttributes.Private, g.Object));
        var (ensure, get) = (g.Instance(info, "Ensure", g.E.Void, ("c", Env.Ref(maker))), g.Instance(info, "Get", g.Object, ("c", Env.Ref(maker))));
        var own = new ArgumentValue(-1, Env.Ref(info), 64);
        var filled = g.Blocks(ensure, (1, [new ManagedBranch(1, g.Equal(g.Field(own, label), g.Null(g.Object)), Lab.To(2), Lab.To(3))]), (2, [g.Let(2, g.Local(3, g.Object), g.Field(g.Arg(0, Env.Ref(maker)), current)), g.Call(2, g.Use, null, null, g.Local(3, g.Object)), new ManagedStore(2, g.Field(own, label), g.Local(3, g.Object)), new ManagedJump(2, Lab.To(3))]), (3, [new ManagedReturn(3, null)]));
        var (l, value) = (g.Local(1, g.Object), g.Local(2, g.Object));
        var reader = g.Caller(g.E.Void, ("info", Env.Ref(info)));
        var read = g.Fold(reader, g.One(reader, g.Let(0x10, value, g.Field(g.Arg(0, Env.Ref(info)), label, 0x10)), g.NotNull(0x11, value), g.Call(0x12, g.Use, null, null, value), new ManagedReturn(0x13, null)),
            (ensure, filled), (get, g.One(get, g.Call(1, ensure, null, own, g.Arg(0, Env.Ref(maker))), g.Let(2, l, g.Field(own, label)), new ManagedReturn(3, l))));
        check.True(Lab.Found(read, get) is null, "可达：模板的真实调用在调用方里没有痕迹时，不当成传了空引用");
    }
}

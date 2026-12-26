using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Output;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>构造函数整个内联之后写回 newobj：基类的构造调用看得见、看不见、本来就什么也不做，以及不能写回的情形。</summary>
internal static partial class InlineRulesChecks
{
    private const MethodAttributes Constructor = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;

    private sealed record ConstructionFixture(Env E, MethodDef Root, TypeDef Node, FieldDef Kind, FieldDef Next, MethodDef Create, MethodDef Caller)
    {
        public DefinitionRef Type => Env.Ref(Node);
        public LocalValue Made => Env.Local(5, Type);
        public ManagedStore Set(ulong at, ManagedValue receiver, FieldDef field, ManagedValue value) => new(at, new FieldValue(receiver, Env.Ref(field), field.Type, value.Width), value);
        public ManagedCall Base(ulong at, ManagedValue receiver) => new(at, new ManagedInvocation(Env.Ref(Root), receiver, [], false), null);
        public ArgumentValue This => new(-1, Type, 64);
    }

    /// <summary>Node(int kind) 写两个字段：kind 是实参，next 固定为 9。</summary>
    private static ConstructionFixture BuildConstruction()
    {
        var e = CreateEnv();
        var root = e.AddMethod(e.Obj, ".ctor", Constructor, e.Void);
        var node = e.AddType(e.App, "App", "Node", TypeAttributes.Public | TypeAttributes.Class);
        var (kind, next) = (e.AddField(node, "kind", FieldAttributes.Public, e.Int32), e.AddField(node, "next", FieldAttributes.Public, e.Int32));
        var create = e.AddMethod(node, ".ctor", Constructor, e.Void, ("kind", e.Int32));
        var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, Env.Ref(node), ("x", e.Int32), ("go", e.Bool));
        return new(e, root, node, kind, next, create, caller);
    }

    /// <summary>最近一次写出的方法体。</summary>
    private static ManagedBody? written;

    /// <summary>证明之后写出的 newobj；留了洞时为 null。</summary>
    private static NewObjectValue? Built(ConstructionFixture f, ManagedBody body, bool visible, ManagedStatement[] template, ulong? allocation = null, (MethodRef, ManagedBody)[]? more = null)
    {
        (MethodRef Method, ManagedBody Body)[] templates = [(Env.Ref(f.Root), Body(Env.Ref(f.Root), new ManagedReturn(1, null))), (Env.Ref(f.Create), Body(Env.Ref(f.Create), template)), .. more ?? []];
        MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
        var result = new InlineProof(f.E.Types, body.Method, Summary, new InlineEvidence(f.E.Types, Env.Ref(f.Caller), Summary, witnessed: [])).Run(body,
            new Dictionary<Variable, PendingConstruction> { [f.Made.Variable] = new(0x10, f.Type, visible ? Env.Ref(f.Root) : null) { Block = allocation ?? 0, Allocation = 0x10 } }, 20);
        written = result.Body;
        var made = result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().Where(a => a.Value is NewObjectValue).ToArray();
        return result.Holes.Count == 0 && made is [{ Value: NewObjectValue { Transparent: true } value }] ? value : null;
    }

    private static void Constructions(Assertions check)
    {
        var f = BuildConstruction();
        var (x, nine) = (new ArgumentValue(0, f.E.Int32, 32), new ConstantValue(9, f.E.Int32, 32));
        ManagedStatement[] Template(bool visible) => [f.Set(1, f.This, f.Next, nine), .. visible ? [f.Base(2, f.This)] : Array.Empty<ManagedStatement>(), f.Set(3, f.This, f.Kind, x), new ManagedReturn(4, null)];
        ManagedBody Caller(bool visible, ulong next) => Body(Env.Ref(f.Caller), [f.Set(0x11, f.Made, f.Next, new ConstantValue(next, f.E.Int32, 32)), .. visible ? [f.Base(0x12, f.Made)] : Array.Empty<ManagedStatement>(), f.Set(0x13, f.Made, f.Kind, x), new ManagedReturn(0x14, f.Made)]);
        foreach (var visible in new[] { true, false })
        {
            var what = visible ? "基类构造看得见" : "基类构造也内联没了";
            check.True(Built(f, Caller(visible, 9), visible, Template(visible)) is { Arguments: [ArgumentValue { Index: 0 }] } made && made.Constructor.Method == f.Create, $"{what}：两个字段的写入收进构造函数，实参由字段写入定出");
            // 构造函数写的 9 紧接着被调用方的 8 盖掉，编译器只留下后一次写入。
            ManagedStatement[] initial = [.. visible ? [f.Base(1, f.This)] : Array.Empty<ManagedStatement>(), f.Set(2, f.This, f.Next, nine), f.Set(3, f.This, f.Kind, x), new ManagedReturn(4, null)];
            check.True(Built(f, Body(Env.Ref(f.Caller), [.. visible ? [f.Base(0x11, f.Made)] : Array.Empty<ManagedStatement>(), f.Set(0x12, f.Made, f.Next, new ConstantValue(8, f.E.Int32, 32)), f.Set(0x13, f.Made, f.Kind, x), new ManagedReturn(0x14, f.Made)]), visible, initial) is { Arguments: [ArgumentValue { Index: 0 }] } && Left() is [(var kept, 8)] && kept == f.Next, $"{what}：初值被改写过的字段，后一次写入留在构造之后");
            check.True(Built(f, Body(Env.Ref(f.Caller), [.. visible ? [f.Base(0x12, f.Made)] : Array.Empty<ManagedStatement>(), f.Set(0x13, f.Made, f.Kind, x), new ManagedReturn(0x14, f.Made)]), visible, Template(visible)) is null,
                $"反例，{what}：构造函数写的字段，调用方根本没有写过");
        }
        check.True(Built(f, Caller(true, 8), true, Template(true)) is null, "反例：两次写入之间隔着一次调用，编译器删不掉前一次，不是改写");
        // 写入全部对得上的优先；都对不上时，被改写的最少的优先。
        var exact = f.E.AddMethod(f.Node, ".ctor", Constructor, f.E.Void, ("kind", f.E.Int32), ("unused", f.E.Int32));
        (MethodRef, ManagedBody)[] Another(ulong next, bool kind) => [(Env.Ref(exact), Body(Env.Ref(exact), f.Set(1, f.This, f.Next, new ConstantValue(next, f.E.Int32, 32)), f.Set(2, f.This, f.Kind, kind ? x : nine), new ManagedReturn(3, null)))];
        check.True(Built(f, Caller(false, 8), false, Template(false), more: Another(8, true))?.Constructor.Method == exact, "写入全部对得上的构造函数，优先于要靠改写才对得上的");
        check.True(Built(f, Caller(false, 8), false, Template(false), more: Another(7, false))?.Constructor.Method == f.Create, "两个构造函数都要靠改写才对得上：取被改写的字段少的");
        f.Node.Methods = [.. f.Node.Methods.Where(m => m != exact)];

        // 参数少的构造函数也对得上，但会把引用不到的字段的写入留在外面：接着找写全了的那个。
        var full = f.E.AddMethod(f.Node, ".ctor", Constructor, f.E.Void, ("kind", f.E.Int32), ("next", f.E.Int32));
        (MethodRef, ManagedBody)[] Fuller(bool same) => [(Env.Ref(full), Body(Env.Ref(full), f.Set(1, f.This, f.Kind, x), f.Set(2, f.This, f.Next, same ? new ArgumentValue(1, f.E.Int32, 32) : nine), new ManagedReturn(3, null)))];
        ManagedStatement[] fewer = [f.Set(1, f.This, f.Kind, x), new ManagedReturn(2, null)];
        ManagedBody Hidden(bool pending) => Body(Env.Ref(f.Caller), f.Set(0x11, f.Made, f.Kind, x),
            new ManagedStore(0x12, new FieldValue(f.Made, Env.Ref(f.Next), f.E.Int32, 32) { Pending = pending ? Denied(0x12) : null }, new ConstantValue(8, f.E.Int32, 32)), new ManagedReturn(0x13, f.Made));
        check.True(Built(f, Hidden(true), false, fewer, more: Fuller(true))?.Constructor.Method == full && written!.Blocks[0].Statements.OfType<ManagedStore>().Count() == 0, "几个构造函数都对得上：取把引用不到的字段写全的那个");
        check.True(Built(f, Hidden(false), false, fewer, more: Fuller(true))?.Constructor.Method == f.Create, "反例：剩下的是引用得到的字段，本来就可以写在外面，取先对得上的");
        check.True(Built(f, Hidden(true), false, fewer, more: Fuller(false))?.Constructor.Method == f.Create && written!.Blocks[0].Statements.OfType<ManagedStore>().Count() == 1, "反例：写全了的那个对不上，取剩得最少的，剩下的写入留在外面");
        // 剩下的写入属于包着构造的方法：先让它领出那个方法，领不出来才换写全了的构造函数。
        var make = f.E.AddMethod(f.Node, "Make", MethodAttributes.Public | MethodAttributes.Static, Env.Ref(f.Node), ("kind", f.E.Int32));
        (MethodRef, ManagedBody) Making(ulong next) => (Env.Ref(make), Body(Env.Ref(make), new ManagedAssignment(1, f.Made, new NewObjectValue(Env.Ref(f.Create), [x]) { Transparent = true }),
            f.Set(2, f.Made, f.Next, new ConstantValue(next, f.E.Int32, 32)), new ManagedReturn(3, f.Made)));
        MethodDef? Made(ulong next) => Built(f, Hidden(true), false, fewer, more: [.. Fuller(true), Making(next)]) is { } direct ? direct.Constructor.Method
            : written!.Blocks[0].Statements.OfType<ManagedCall>().Select(c => c.Invocation.Method.Method).SingleOrDefault();
        check.True(Made(8) == make, "包着构造的方法写了剩下的字段：先折回它，不换构造函数");
        check.True(Made(7) == full, "反例：那个方法写的值不一样，换写全了的构造函数");
        f.Node.Methods = [.. f.Node.Methods.Where(m => m != full && m != make)];

        // 写得全的那个私有、另一个公开：取公开的；都引用不到时才按剩得最少取。
        const MethodAttributes concealed = MethodAttributes.Private | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
        var whole = f.E.AddMethod(f.Node, ".ctor", concealed, f.E.Void, ("kind", f.E.Int32), ("next", f.E.Int32));
        (MethodRef, ManagedBody) Writes(MethodDef method, bool both) => (Env.Ref(method), Body(Env.Ref(method), [f.Set(1, f.This, f.Kind, x), .. both ? [f.Set(2, f.This, f.Next, new ArgumentValue(1, f.E.Int32, 32))] : Array.Empty<ManagedStatement>(), new ManagedReturn(3, null)]));
        check.True(Built(f, Hidden(true), false, fewer, more: [Writes(whole, true)])?.Constructor.Method == f.Create && written!.Blocks[0].Statements.OfType<ManagedStore>().Count() == 1, "写得全的构造函数引用不到：取引用得到的那个");
        f.Node.Methods = [.. f.Node.Methods.Where(m => m != whole)];

        // 派生类的构造函数：基类构造写的初值被派生类盖掉。
        var leaf = f.E.AddType(f.E.App, "App", "Leaf", TypeAttributes.Public | TypeAttributes.Class, f.Type);
        var derived = f.E.AddMethod(leaf, ".ctor", Constructor, f.E.Void, ("x", f.E.Int32));
        ManagedStatement[] Derived(ulong? next, bool visible)
        {
            var self = new ArgumentValue(-1, Env.Ref(leaf), 64);
            return [.. visible ? [f.Base(1, self)] : Array.Empty<ManagedStatement>(), .. next is { } value ? [f.Set(2, self, f.Next, new ConstantValue(value, f.E.Int32, 32))] : Array.Empty<ManagedStatement>(), f.Set(3, self, f.Kind, x), new ManagedReturn(4, null)];
        }
        bool Chained(ulong? next, bool visible = true)
        {
            written = Fold(f.E, derived, Body(Env.Ref(derived), Derived(next, visible)), (Env.Ref(f.Root), Body(Env.Ref(f.Root), new ManagedReturn(1, null))), (Env.Ref(f.Create), Body(Env.Ref(f.Create), [.. visible ? [f.Base(1, f.This)] : Array.Empty<ManagedStatement>(), f.Set(2, f.This, f.Next, nine), f.Set(3, f.This, f.Kind, x), new ManagedReturn(4, null)]))).Body;
            return written.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Select(c => c.Invocation).ToArray() is [{ Arguments: [ArgumentValue { Index: 0 }], Receiver: ArgumentValue { Index: -1 }, Method.Method: var called }] && called == f.Create;
        }
        check.True(Chained(9) && Left().Length == 0, "基类构造整个内联：写回 base(x)");
        check.True(Chained(8) && Left() is [(var own, 8)] && own == f.Next, "基类构造写的初值被派生类改写：写回 base(x)，派生类的写入留在后面");
        check.True(Chained(8, visible: false) && Left() is [(var last, 8)] && last == f.Next && written!.Blocks[0].Statements is [ManagedCall, ManagedStore, ManagedReturn], "区域里没有调用时，派生类的写入也留在 base(x) 之后，不提到它前面");
        check.True(!Chained(null), "反例：基类构造写的字段没有出现，不能认定调用过它");

        (FieldDef Field, ulong Value)[] Left() => [.. written!.Blocks.SelectMany(b => b.Statements).OfType<ManagedStore>().Select(s => (((FieldValue)s.Target).Field.Field, s.Value is ConstantValue constant ? constant.Bits : ulong.MaxValue))];

        // 构造函数开头是一次内存屏障，它在第一次用到对象之前：区域从分配处算起，屏障收进构造函数，构造之后的那次留在外面。
        var fence = f.E.AddMethod(f.E.AddType(f.E.Core, "System.Threading", "Interlocked", TypeAttributes.Public | TypeAttributes.Class), "MemoryBarrier", MethodAttributes.Public | MethodAttributes.Static, f.E.Void);
        ManagedCall Fence(ulong at) => new(at, new ManagedInvocation(Env.Ref(fence), null, [], false), null);
        check.True(Built(f, Body(Env.Ref(f.Caller), Fence(0x11), f.Set(0x12, f.Made, f.Next, nine), Fence(0x13), f.Set(0x14, f.Made, f.Kind, x), Fence(0x15), f.Set(0x16, f.Made, f.Next, x), new ManagedReturn(0x17, f.Made)), false,
            [Fence(1), f.Set(2, f.This, f.Next, nine), Fence(3), f.Set(4, f.This, f.Kind, x), new ManagedReturn(5, null)])?.Constructor.Method == f.Create
            && written!.Blocks[0].Statements is [ManagedAssignment { Value: NewObjectValue }, ManagedCall, ManagedStore, ManagedReturn], "构造函数开头的屏障收进构造函数，不留在 newobj 之前");

        // 什么也不做的构造函数：内联之后不留痕迹，后面的字段写入照旧留在外面。
        var plain = f.E.AddMethod(f.Node, ".ctor", Constructor, f.E.Void);
        (MethodRef, ManagedBody)[] empty = [(Env.Ref(plain), Body(Env.Ref(plain), f.Base(1, f.This), new ManagedReturn(2, null)))];
        check.True(Built(f, Caller(false, 9), false, Template(false), more: empty)?.Constructor.Method == f.Create, "能把字段写入收进去的构造函数优先于什么也不做的");
        check.True(Built(f, Caller(false, 8), false, Template(false), more: empty)?.Constructor.Method == plain, "收不进去时写成什么也不做的构造函数，字段写入留在外面");
        (MethodRef, ManagedBody)[] writes = [(Env.Ref(plain), Body(Env.Ref(plain), f.Set(1, f.This, f.Kind, nine), new ManagedReturn(2, null)))];
        check.True(Built(f, Body(Env.Ref(f.Caller), f.Set(0x11, f.Made, f.Next, x), new ManagedReturn(0x12, f.Made)), false, Template(false), more: writes) is null, "反例：无参构造函数写了字段，不能当作什么也没做");

        // 0：分配；1：循环，里面第一次用到对象；2：返回。
        ManagedBody Looped(bool inside) => new(Env.Ref(f.Caller),
        [
            new(0, [new ManagedJump(1, new ManagedEdge(0x20, []))]),
            new(0x20, [f.Set(0x21, f.Made, f.Next, nine), new ManagedBranch(0x22, new ArgumentValue(1, f.E.Bool, 8), new ManagedEdge(0x20, []), new ManagedEdge(0x30, []))]),
            new(0x30, [new ManagedReturn(0x31, inside ? new ConstantValue(0, f.Type, 64) : f.Made)]),
        ]);
        check.True(Built(f, Looped(true), false, Template(false), allocation: 0x20, more: empty)?.Constructor.Method == plain, "分配就在循环里：每一轮各有一个对象");
        check.True(Built(f, Looped(false), false, Template(false), allocation: 0, more: empty)?.Constructor.Method == plain && Written(0) && !Written(0x20),
            "循环外只分配一次：newobj 写在分配所在的块，不写进循环；没写过的字段里的零不当作带参构造函数的实参");

        bool Written(ulong block) => written!.Blocks.Single(b => b.Address == block).Statements.OfType<ManagedAssignment>().Any(a => a.Value is NewObjectValue);

        // 同一个条件判了两次：第二次的一侧走不到，那里的构造照样要写回。
        ManagedBranch Zero(ulong at, ulong zero, ulong other) => new(at, new ComparisonValue(Cond.Eq, x, new ConstantValue(0, f.E.Int32, 32), f.E.Bool), new ManagedEdge(zero, []), new ManagedEdge(other, []));
        check.True(Built(f, new(Env.Ref(f.Caller), [new(0, [Zero(1, 0x40, 0x20)]), new(0x20, [Zero(0x21, 0x30, 0x40)]), new(0x30, Caller(false, 9).Blocks[0].Statements), new(0x40, [new ManagedReturn(0x41, new ConstantValue(0, f.Type, 64))])]),
            false, Template(false), allocation: 0x30)?.Constructor.Method == f.Create, "按已知的条件走不到的地方，构造照样写回");

        // 外层对象的构造函数里又分配一个：里面那个先认出来，外层才对得上；外层的构造从分配处算起，里面那个在第一次用到外层之前。
        var holder = f.E.AddType(f.E.App, "App", "Holder", TypeAttributes.Public | TypeAttributes.Class);
        var inner = f.E.AddField(holder, "inner", FieldAttributes.Public, f.Type);
        var (hold, outer) = (f.E.AddMethod(holder, ".ctor", Constructor, f.E.Void), Env.Local(6, Env.Ref(holder)));
        ManagedStore Keep(ulong at, ManagedValue receiver, ManagedValue value) => new(at, new FieldValue(receiver, Env.Ref(inner), f.Type, 64), value);
        var part = new LocalValue(new Variable(Storage.Temp(7), 1), f.Type, 64);
        (MethodRef Method, ManagedBody Body)[] nested = [(Env.Ref(f.Root), Body(Env.Ref(f.Root), new ManagedReturn(1, null))), .. empty,
            (Env.Ref(hold), Body(Env.Ref(hold), new ManagedAssignment(1, part, new NewObjectValue(Env.Ref(plain), [])), Keep(2, new ArgumentValue(-1, Env.Ref(holder), 64), part), new ManagedReturn(3, null)))];
        MethodRecoveryResult? Nested(MethodRef m) => nested.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
        var both = new InlineProof(f.E.Types, Env.Ref(f.Caller), Nested, new InlineEvidence(f.E.Types, Env.Ref(f.Caller), Nested, witnessed: [])).Run(
            new(Env.Ref(f.Caller), [new(0, [new ManagedJump(1, new ManagedEdge(0x10, []))]), new(0x10, [Keep(0x11, outer, f.Made), new ManagedReturn(0x12, new ConstantValue(0, f.Type, 64))])]),
            new Dictionary<Variable, PendingConstruction> { [outer.Variable] = new(0, Env.Ref(holder), null) { Block = 0 }, [f.Made.Variable] = new(8, f.Type, null) { Block = 0 } }, 20);
        check.True(both.Holes.Count == 0 && both.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().Select(a => a.Value).OfType<NewObjectValue>().ToArray() is [{ Constructor.Method: var only }] && only == hold,
            "嵌套的分配由里到外写回，最后只剩外层一个 newobj，里面那个不再算没写回");

        // 构造函数自己调用的 object 构造函数也内联没了：补在入口；入口还会再走到时不补。
        ManagedBody Own(bool looped) => looped
            ? new(Env.Ref(f.Create), [new(0, [f.Set(1, f.This, f.Kind, x), new ManagedBranch(2, new ComparisonValue(Cond.Eq, x, nine, f.E.Bool), new ManagedEdge(0, []), new ManagedEdge(8, []))]), new(8, [new ManagedReturn(9, null)])])
            : Body(Env.Ref(f.Create), f.Set(1, f.This, f.Kind, x), new ManagedReturn(2, null));
        int Initialized(bool looped, bool acts) => Fold(f.E, f.Create, Own(looped), (Env.Ref(f.Root), Body(Env.Ref(f.Root), [.. acts ? [new ManagedCall(1, new ManagedInvocation(Env.Ref(f.E.RunCctor), null, [new TypeHandleValue(f.Type, f.E.Types.RuntimeTypeHandle, 64)], false), null)] : Array.Empty<ManagedStatement>(), new ManagedReturn(2, null)])))
            .Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Count(c => c.Invocation is { Receiver: ArgumentValue { Index: -1 } } && c.Invocation.Method.Method == f.Root);
        check.True(ConstructorInitialization.Check(Body(Env.Ref(f.Root), new ManagedReturn(1, null)), out _) is null && ConstructorInitialization.Check(Body(Env.Ref(f.Create), new ManagedReturn(1, null)), out _) is not null,
            "object 没有基类，它的构造函数直接返回；别的类直接返回就是没有初始化");
        check.Equal(1, Initialized(false, false), "补上内联没了的 object 构造函数");
        check.Equal(0, Initialized(true, false), "反例：入口块在循环里，补在那里会初始化好几次");
        check.Equal(0, Initialized(false, true), "反例：基类的构造函数并不是空的");
    }
}

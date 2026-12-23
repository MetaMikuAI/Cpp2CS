using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>
/// 写回的 newobj 放在哪里才与原来的分配一样。替换的证明从区域开始的地方执行，看不到分配与起点之间，也看不到不经过起点的路径，
/// 这些情形证明照样成立，写出来却不同。
/// </summary>
internal static partial class InlineRulesChecks
{
    private static void ConstructionPlaces(Assertions check)
    {
        var f = BuildConstruction();
        var e = f.E;
        var owner = f.Caller.Owner;
        var (work, compute) = (e.AddMethod(owner, "Work", MethodAttributes.Public | MethodAttributes.Static, e.Void), e.AddMethod(owner, "Compute", MethodAttributes.Public | MethodAttributes.Static, e.Int32));
        var plain = e.AddMethod(f.Node, ".ctor", Constructor, e.Void);
        var last = e.AddField(owner, "Last", FieldAttributes.Public | FieldAttributes.Static, f.Type);
        var (x, zero, one, nine) = (new ArgumentValue(0, e.Int32, 32), new ConstantValue(0, e.Int32, 32), new ConstantValue(1, e.Int32, 32), new ConstantValue(9, e.Int32, 32));
        var tmp = Env.Local(9, e.Int32);
        ManagedCall Work(ulong at) => new(at, new ManagedInvocation(Env.Ref(work), null, [], false), null);
        ManagedCall Compute(ulong at) => new(at, new ManagedInvocation(Env.Ref(compute), null, [], false), tmp);
        ManagedJump To(ulong at, ulong target) => new(at, new ManagedEdge(target, []));
        ManagedBranch If(ulong at, ulong yes, ulong no) => new(at, new ArgumentValue(1, e.Bool, 8), new ManagedEdge(yes, []), new ManagedEdge(no, []));
        ManagedStore Leak(ulong at, ManagedValue value) => new(at, new StaticFieldValue(Env.Ref(last), f.Type, 64), value);
        (MethodRef, ManagedBody) Of(MethodDef m, params ManagedStatement[] body) => (Env.Ref(m), Body(Env.Ref(m), body));
        var empty = Of(plain, f.Base(1, f.This), new ManagedReturn(2, null));
        var takes = Of(f.Create, f.Set(1, f.This, f.Kind, x), new ManagedReturn(2, null));
        var visible = Of(f.Create, f.Base(1, f.This), f.Set(2, f.This, f.Kind, x), new ManagedReturn(3, null));
        ManagedBody Blocks(ManagedRegion[] regions, params (ulong Address, ManagedStatement[] Statements)[] blocks) => new(Env.Ref(f.Caller), blocks.Select(b => new ManagedBlock(b.Address, b.Statements)).ToArray()) { Regions = regions };
        ManagedBody One(params ManagedStatement[] statements) => Blocks([], (0, statements));

        // 写回的 newobj 在哪一块的第几条；留了洞时为 null。分配在 block 块里、地址 0x8 处。
        (ulong Block, int Index)? Place(ManagedBody body, (MethodRef, ManagedBody) constructor, ulong block = 0, bool parent = false)
        {
            (MethodRef Method, ManagedBody Body)[] templates = [Of(f.Root, new ManagedReturn(1, null)), constructor];
            MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
            var result = new InlineProof(e.Types, body.Method, Summary, new InlineEvidence(e.Types, Env.Ref(f.Caller), Summary, witnessed: [])).Run(body,
                new Dictionary<Variable, PendingConstruction> { [f.Made.Variable] = Awaited(body, block, parent) }, 20);
            var made = result.Body.Blocks.SelectMany(b => b.Statements.Select((s, i) => (b.Address, i, s))).Where(p => p.s is ManagedAssignment { Value: NewObjectValue }).ToArray();
            return result.Holes.Count > 0 ? null : (made.Single().Address, made.Single().i);
        }
        PendingConstruction Awaited(ManagedBody body, ulong block, bool parent) => new(parent ? 0x32u : 0x8u, f.Type, parent ? Env.Ref(f.Root) : null)
            { Block = block, Allocation = 0x8, Earlier = body.Blocks.Single(b => b.Address == block).Statements.Select(s => s.Address).Where(a => a < 0x8).ToHashSet() };

        // 分配在 try 外，第一次使用在 try 里，前面的调用会抛出；处理块之后还用这个对象。写在第一次使用之前时，抛出之后读到的是 null。
        ManagedBody Guarded(ManagedStatement[] tried, ManagedStatement[] handler, bool within = false) => Blocks([new(within ? [0, 0x20] : [0x20], 0x30, [0x30], Env.Local(30, Env.Ref(e.Obj)), ManagedRegionKind.Catch)],
            (0, [To(0xf, 0x20)]), (0x20, tried), (0x30, handler), (0x40, [new ManagedReturn(0x41, f.Made)]));
        // 两块都直接返回，没有汇合处。
        ManagedBody Short(ManagedStatement[] tried, ManagedStatement[] handler) => Guarded(tried, handler) with { Blocks = Guarded(tried, handler).Blocks.Take(3).ToArray() };
        check.Equal((0ul, 0), Place(Guarded([Work(0x21), f.Set(0x22, f.Made, f.Next, nine), To(0x23, 0x40)], [To(0x31, 0x40)]), empty), "分配在 try 外、第一次使用在 try 里：newobj 留在 try 外");
        check.True(Place(Guarded([Compute(0x21), f.Set(0x22, f.Made, f.Kind, tmp), To(0x23, 0x40)], [To(0x31, 0x40)]), takes) is null, "反例：带参的构造要用 try 里算出来的值，写不成");
        check.Equal((0ul, 0), Place(Guarded([Work(0x21), To(0x23, 0x40)], [f.Set(0x31, f.Made, f.Next, nine), To(0x32, 0x40)]), empty), "try 里没有用到、处理块里才用到");
        // 重试：try 里累加，抛出之后回来再做。写进 try 就每次都从零开始。
        var count = new FieldValue(f.Made, Env.Ref(f.Next), e.Int32, 32);
        check.Equal((0ul, 0), Place(Guarded([new ManagedStore(0x21, count, new BinaryValue(BinOp.Add, count, one, e.Int32, 32)), Work(0x22), To(0x23, 0x40)], [To(0x31, 0x20)]), empty), "经处理块绕回来的重试：对象只有一个");
        // 分配也在同一个 try 里：异常去向相同，绕回来的路和抛出之后的使用仍然算数。
        check.Equal((0ul, 0), Place(Guarded([new ManagedStore(0x21, count, new BinaryValue(BinOp.Add, count, one, e.Int32, 32)), Work(0x22), To(0x23, 0x40)], [To(0x31, 0x20)], within: true), empty), "同一个 try 里的重试：对象只有一个");
        check.Equal((0ul, 0), Place(Guarded([Work(0x21), f.Set(0x22, f.Made, f.Next, nine), To(0x23, 0x40)], [To(0x31, 0x40)], within: true), empty), "同一个 try 里，第一次使用之前抛出，处理块之后还用这个对象");
        check.True(Place(Short([f.Set(0x21, f.Made, f.Kind, x), new ManagedReturn(0x22, f.Made)], [new ManagedReturn(0x31, new ConstantValue(0, f.Type, 64))]), takes) is not (0x20, _), "反例：分配在 try 外，newobj 不能写进 try：分配自己抛出时不归这个处理块管");
        check.Equal((0x30ul, 0), Place(Short([Work(0x21), new ManagedReturn(0x23, new ConstantValue(0, f.Type, 64))], [f.Set(0x31, f.Made, f.Kind, x), new ManagedReturn(0x32, f.Made)]), takes, block: 0x30), "分配就在处理块里");

        // 基类构造看得见。
        ManagedBody Arms(ManagedStatement[] first, ManagedStatement[] second) => Blocks([], (0, [If(0xf, 0x20, 0x30)]), (0x20, [.. first, To(0x23, 0x40)]), (0x30, [.. second, To(0x34, 0x40)]), (0x40, [new ManagedReturn(0x41, f.Made)]));
        check.True(Place(Arms([f.Base(0x21, f.Made), f.Set(0x22, f.Made, f.Kind, one)], [f.Base(0x32, f.Made), f.Set(0x33, f.Made, f.Kind, nine)]), visible, parent: true) is null, "反例：两条路径各有一次基类构造，不能只写回一条");
        check.True(Place(One(f.Base(0x21, f.Made), f.Set(0x22, f.Made, f.Kind, one), f.Base(0x32, f.Made), f.Set(0x33, f.Made, f.Kind, nine), new ManagedReturn(0x34, f.Made)), visible, parent: true) is null, "反例：同一条路径上构造了两次");
        ManagedBody Later(ManagedStatement before) => Blocks([], (0, [before, If(0xf, 0x20, 0x30)]), (0x20, [To(0x21, 0x30)]), (0x30, [f.Base(0x32, f.Made), f.Set(0x33, f.Made, f.Kind, x), new ManagedReturn(0x34, f.Made)]));
        check.True(Place(Later(f.Set(0xe, f.Made, f.Next, nine)), visible, parent: true) is null, "反例：更早的块里已经写过这个对象，不能在后面才写 newobj");
        check.True(Place(Later(Leak(0xe, f.Made)), visible, parent: true) is null, "反例：更早的块里对象已经露出去");

        // 构造函数把对象露出去之后抛出：抛出之前写了什么，别处看得到。
        ManagedBody Thrower(MethodRef m, LocalValue? made, bool early)
        {
            ManagedValue self = made is null ? f.This : made;
            ManagedStatement next = f.Set(0x10, self, f.Next, nine);
            return new(m, [new(0, [Leak(0x9, self), .. early ? [next] : Array.Empty<ManagedStatement>(), new ManagedBranch(0x11, new ComparisonValue(Cond.Eq, x, zero, e.Bool), new ManagedEdge(0x50, []), new ManagedEdge(0x60, []))]),
                new(0x50, [new ManagedThrow(0x51, new NewObjectValue(Env.Ref(e.NreCtor), []))]), new(0x60, [.. early ? Array.Empty<ManagedStatement>() : [next], f.Set(0x62, self, f.Kind, x), new ManagedReturn(0x63, made)])]);
        }
        check.Equal((0ul, 0), Place(Thrower(Env.Ref(f.Caller), f.Made, true), (Env.Ref(f.Create), Thrower(Env.Ref(f.Create), null, true))), "露出去之后抛出，抛出之前写的内容相同");
        check.True(Place(Thrower(Env.Ref(f.Caller), f.Made, false), (Env.Ref(f.Create), Thrower(Env.Ref(f.Create), null, true))) is null, "反例：露出去之后、抛出之前写的内容不同");

        // 有静态构造的类型：分配触发静态构造，与途中的调用有先后。
        var called = One(Work(0x10), f.Set(0x12, f.Made, f.Next, nine), new ManagedReturn(0x14, f.Made));
        var computed = One(Compute(0x10), f.Set(0x12, f.Made, f.Kind, tmp), new ManagedReturn(0x14, f.Made));
        check.True(Place(computed, takes) == (0, 1), "没有静态构造时，分配放在途中的调用前后都一样");
        // 写自己的字段不会抛出，静态构造却可能读到它。
        var (keeper, seen) = (e.AddMethod(owner, "Keep", MethodAttributes.Public, f.Type, ("x", e.Int32)), e.AddField(owner, "seen", FieldAttributes.Public, e.Int32));
        ManagedBody noted = new(Env.Ref(keeper), [new(0, [f.Set(0x10, new ArgumentValue(-1, Env.Ref(owner), 64), seen, x), f.Set(0x12, f.Made, f.Kind, x), new ManagedReturn(0x14, f.Made)])]);
        check.True(Place(noted, takes) is (0, 0) or (0, 1), "没有静态构造时，分配放在写自己的字段前后都一样");
        // 构造函数自己读这个字段：写在字段之前读到的是旧值，只有之后的那一处写得出。
        var self = new ArgumentValue(-1, Env.Ref(owner), 64);
        var held = e.AddField(f.Node, "held", FieldAttributes.Public, Env.Ref(owner));
        var copy = Of(e.AddMethod(f.Node, ".ctor", Constructor, e.Void, ("from", Env.Ref(owner))), f.Set(0, f.This, held, new ArgumentValue(0, Env.Ref(owner), 64)), f.Set(1, f.This, f.Kind, new FieldValue(new ArgumentValue(0, Env.Ref(owner), 64), Env.Ref(seen), e.Int32, 32)), new ManagedReturn(2, null));
        ManagedBody reread = new(Env.Ref(keeper), [new(0, [f.Set(0x10, self, seen, x), f.Set(0x11, f.Made, held, self), f.Set(0x12, f.Made, f.Kind, new FieldValue(self, Env.Ref(seen), e.Int32, 32)), new ManagedReturn(0x14, f.Made)])]);
        check.Equal((0ul, 1), Place(reread, copy), "没有静态构造时，分配放在写自己的字段之后也一样");
        // 途中读了自己的字段。
        ManagedBody fetched = new(Env.Ref(keeper), [new(0, [new ManagedAssignment(0x10, tmp, new FieldValue(self, Env.Ref(seen), e.Int32, 32)), f.Set(0x12, f.Made, f.Kind, tmp), new ManagedReturn(0x14, f.Made)])]);
        var reads = (copy.Item1, Body(copy.Item1, f.Set(1, f.This, f.Kind, new FieldValue(new ArgumentValue(0, Env.Ref(owner), 64), Env.Ref(seen), e.Int32, 32)), new ManagedReturn(2, null)));
        check.True(Place(fetched, takes) is not null, "没有静态构造时，实参在分配前后读都一样");
        e.AddMethod(f.Node, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, e.Void);
        check.Equal((0ul, 0), Place(called, empty), "有静态构造：分配之后的调用仍在 newobj 之后");
        check.True(Place(computed, takes) is null, "反例：有静态构造，实参在分配之后才由调用算出");
        check.True(Place(noted, takes) is not (0, 1), "反例：有静态构造，分配之后先写了自己的字段");
        check.True(Place(reread, copy) is null, "反例：有静态构造，构造函数读的是分配之后才写的字段");
        check.True(Place(fetched, takes) is null, "反例：有静态构造，分配之后才读的字段不能当作实参，实参在 newobj 之前求值");
        check.Equal((0ul, 0), Place(fetched, reads), "有静态构造：构造函数自己读这个字段");
        check.True(Place(One(Compute(0x4), f.Set(0x12, f.Made, f.Kind, tmp), new ManagedReturn(0x14, f.Made)), Of(plain, Compute(1), f.Set(2, f.This, f.Kind, tmp), new ManagedReturn(3, null))) is null, "反例：有静态构造，分配之前的调用不能当作构造函数里的");
        check.Equal((0ul, 1), Place(One(Compute(0x4), f.Set(0x12, f.Made, f.Kind, tmp), Work(0x13), new ManagedReturn(0x14, f.Made)), takes), "有静态构造，分配与使用之间什么也没有");
        var cast = e.AddMethod(e.AddType(e.Core, "System", "InvalidCastException", TypeAttributes.Public | TypeAttributes.Class), ".ctor", Constructor, e.Void);
        check.Equal((0ul, 1), Place(One(new ManagedCheck(0x10, new ComparisonValue(Cond.Eq, x, zero, e.Bool), Env.Ref(cast)), f.Set(0x12, f.Made, f.Kind, x), new ManagedReturn(0x14, f.Made)), takes), "实参里的强制转换在分配之后才检查，照样写回");
        check.True(Place(One(new ManagedCheck(0x10, new ComparisonValue(Cond.Eq, x, zero, e.Bool), Env.Ref(e.NreCtor)), f.Set(0x12, f.Made, f.Kind, x), new ManagedReturn(0x14, f.Made)), takes) is null, "反例：别的检查抛出之前，静态构造已经做过");
        var started = new ManagedCall(0x3, new ManagedInvocation(Env.Ref(e.RunCctor), null, [new TypeHandleValue(f.Type, e.Types.RuntimeTypeHandle, 64)], false), null);
        check.True(Place(One([started, .. computed.Blocks[0].Statements]), takes) is (0, 2), "分配之前静态构造已经做过，放在哪里都一样");
        check.True(Place(fetched with { Blocks = [new(0, [started, .. fetched.Blocks[0].Statements])] }, takes) is not null, "分配之前静态构造已经做过，之后读的字段照样当作实参");
    }
}

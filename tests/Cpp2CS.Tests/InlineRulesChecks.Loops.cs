using System.Collections.Immutable;
using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>有环的模板：两侧的环一圈对一圈地比较。每个反例都只在某一圈里、进入环之前或离开环之后差一点。</summary>
internal static partial class InlineRulesChecks
{
    private static void Loops(Assertions check)
    {
        Loops_Search(check);
        Loops_StartGiven(check);
        Loops_Effects(check);
        Loops_Counters(check);
        Loops_StructCarriedOver(check);
        Loops_StorageCarriedOver(check);
        Loops_AddressKept(check);
        Loops_FilledByCall(check);
        Loops_Shape(check);
        Loops_Nested(check);
        Loops_Unrolled(check);
        Loops_ObjectMadeInside(check);
        Loops_SameTurn(check);
        Loops_Found(check);
    }

    /// <summary>r = bag.Find(v)：数组里找第一个相等的下标。环里只读，没有事件。</summary>
    private static void Loops_Search(Assertions check)
    {
        foreach (var (name, start, step, bound, expected) in new[] { ("相同", 0, 1, Cond.Slt, true), ("从一开始", 1, 1, Cond.Slt, false), ("每次前进两格", 0, 2, Cond.Slt, false), ("多走一圈", 0, 1, Cond.Sle, false) })
        {
            var f = new Lab();
            var bag = f.Class("Bag");
            var type = Env.Ref(bag);
            var (items, count) = (f.E.AddField(bag, "items", FieldAttributes.Private, new ArrayRef(f.E.Int32, 1)), f.E.AddField(bag, "count", FieldAttributes.Private, f.E.Int32));
            var find = f.Instance(bag, "Find", f.E.Int32, ("v", f.E.Int32));
            ManagedBody Body(MethodDef method, ManagedValue self, int first, int next, Cond condition, bool pending)
            {
                var (n, list, i, x, r) = (f.Local(1, f.E.Int32), f.Local(2, items.Type), f.Local(3, f.E.Int32), f.Local(4, f.E.Int32), f.Local(5, f.E.Int32));
                ManagedValue Next() => new BinaryValue(BinOp.Add, i, f.Int(next), f.E.Int32, 32);
                return f.Blocks(method,
                    (1, [f.Let(1, n, f.Field(self, count, pending ? 1u : 0)), new ManagedBranch(2, f.Equal(n, f.Int(0), Cond.Sle), Lab.To(9, (r, f.Int(0))), Lab.To(3))]),
                    (3, [f.Let(3, list, f.Field(self, items, pending ? 3u : 0)), new ManagedJump(4, Lab.To(5, (i, f.Int(first))))]),
                    (5, [f.Let(5, x, new ArrayElementValue(list, i, f.E.Int32, 32)), new ManagedBranch(6, f.Equal(x, f.Arg(pending ? 1 : 0, f.E.Int32)), Lab.To(9, (r, i)), Lab.To(7))]),
                    (7, [new ManagedBranch(7, f.Equal(Next(), n, condition), Lab.To(5, (i, Next())), Lab.To(9, (r, Next())))]),
                    (9, [new ManagedReturn(9, r)]));
            }
            var caller = f.Caller(f.E.Int32, ("b", type), ("v", f.E.Int32));
            var result = f.Fold(caller, Body(caller, f.Arg(0, type), start, step, bound, true), (find, Body(find, new ArgumentValue(-1, type, 64), 0, 1, Cond.Slt, false)));
            check.Equal(expected, Lab.Found(result, find) is not null && result.Holes.Count == 0, $"环：在数组里查找，{name}");
        }
    }

    /// <summary>Run(from, to)：计数从实参开始，走到环时形参还没有在别处出现过。</summary>
    private static void Loops_StartGiven(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var put = f.Method(f.Pool, "Put", f.E.Void, ("a", f.E.Int32));
            var hidden = f.Hidden(f.Pool, "Begin", f.E.Void);
            var run = f.Method(f.Pool, "Run", f.E.Void, ("from", f.E.Int32), ("to", f.E.Int32));
            ManagedBody Body(MethodDef method, int step, bool pending)
            {
                var i = f.Local(1, f.E.Int32);
                return f.Blocks(method,
                    (1, [pending ? f.Secret(1, hidden, null, null) : f.Call(1, hidden, null, null), new ManagedJump(2, Lab.To(3, (i, f.Arg(0, f.E.Int32))))]),
                    (3, [new ManagedBranch(3, f.Equal(i, f.Arg(1, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [f.Call(5, put, null, null, i), new ManagedJump(6, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(step), f.E.Int32, 32))))]),
                    (9, [new ManagedReturn(9, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32), ("m", f.E.Int32));
            var found = Lab.Found(f.Fold(caller, Body(caller, same ? 1 : 2, true), (run, Body(run, 1, false))), run);
            check.True(same ? found?.Invocation.Arguments is [ArgumentValue { Index: 0 }, ArgumentValue { Index: 1 }] : found is null, same ? "环：计数从实参开始" : "环：计数从实参开始，每次前进两格");
        }
    }

    /// <summary>bag.Each()：每一圈调用一次、改一次字段；进入环之前先清零。</summary>
    private static void Loops_Effects(Assertions check)
    {
        foreach (var (name, cleared, added, late, once, expected) in new[] { ("相同", 0, 1, false, false, true), ("进入环之前写的不同", 5, 1, false, false, false), ("圈里写的不同", 0, 2, false, false, false),
            ("圈里先写再调用", 0, 1, true, false, false), ("上限只在进入之前读一次", 0, 1, false, true, false) })
        {
            var f = new Lab();
            var bag = f.Class("Bag");
            var type = Env.Ref(bag);
            var (total, count) = (f.E.AddField(bag, "total", FieldAttributes.Private, f.E.Int32), f.E.AddField(bag, "count", FieldAttributes.Private, f.E.Int32));
            var each = f.Instance(bag, "Each", f.E.Void);
            ManagedBody Body(MethodDef method, ManagedValue self, int first, int add, bool write, bool early, bool pending)
            {
                var (i, n, t) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32), f.Local(3, f.E.Int32));
                ManagedStatement[] store = [f.Let(5, t, f.Field(self, total, pending ? 5u : 0)), new ManagedStore(6, f.Field(self, total, pending ? 6u : 0, true), new BinaryValue(BinOp.Add, t, f.Int(add), f.E.Int32, 32))];
                var look = f.Call(7, f.Look, null, null);
                ManagedStatement[] limit = [f.Let(3, n, f.Field(self, count, pending ? 3u : 0))];
                return f.Blocks(method,
                    (1, [new ManagedStore(1, f.Field(self, total, pending ? 1u : 0, true), f.Int(first)), .. early ? limit : [], new ManagedJump(2, Lab.To(3, (i, f.Int(0))))]),
                    (3, [.. early ? [] : limit, new ManagedBranch(4, f.Equal(i, n, Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [.. write ? store : [look], .. write ? [look] : store, new ManagedJump(8, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(1), f.E.Int32, 32))))]),
                    (9, [new ManagedReturn(9, null)]));
            }
            var caller = f.Caller(f.E.Void, ("b", type));
            var result = f.Fold(caller, Body(caller, f.Arg(0, type), cleared, added, late, once, true), (each, Body(each, new ArgumentValue(-1, type, 64), 0, 1, false, false, false)));
            check.Equal(expected, Lab.Found(result, each) is not null && result.Holes.Count == 0, $"环：每一圈调用并改字段，{name}");
        }
    }

    /// <summary>两个计数都从零开始，一个每圈加一、一个加二：开头分不出谁对应谁，走一圈才知道。</summary>
    private static void Loops_Counters(Assertions check)
    {
        foreach (var swapped in new[] { false, true })
        {
            var f = new Lab();
            var put = f.Method(f.Pool, "Put", f.E.Void, ("a", f.E.Int32), ("b", f.E.Int32));
            var hidden = f.Hidden(f.Pool, "Done", f.E.Void);
            var run = f.Method(f.Pool, "Run", f.E.Void, ("n", f.E.Int32));
            ManagedBody Body(MethodDef method, bool pending)
            {
                var (one, two) = (f.Local(pending ? 2 : 1, f.E.Int32), f.Local(pending ? 1 : 2, f.E.Int32));
                ManagedValue Plus(LocalValue l, int by) => new BinaryValue(BinOp.Add, l, f.Int(by), f.E.Int32, 32);
                return f.Blocks(method,
                    (1, [new ManagedJump(1, Lab.To(3, (one, f.Int(0)), (two, f.Int(0))))]),
                    (3, [new ManagedBranch(3, f.Equal(one, f.Arg(0, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [pending && swapped ? f.Call(5, put, null, null, two, one) : f.Call(5, put, null, null, one, two), new ManagedJump(8, Lab.To(3, (one, Plus(one, 1)), (two, Plus(two, 2))))]),
                    (9, [pending ? f.Secret(9, hidden, null, null) : f.Call(9, hidden, null, null), new ManagedReturn(10, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            check.Equal(!swapped, Lab.Found(f.Fold(caller, Body(caller, true), (run, Body(run, false))), run) is not null, swapped ? "环：两个计数传反了" : "环：两个计数同时从零开始");
        }
    }

    /// <summary>计数放在结构体局部里。只看第一圈时它是已知的常数，上限不同也看不出来。</summary>
    private static void Loops_StructCarriedOver(Assertions check)
    {
        var f = new Lab();
        var (cursor, fields) = f.Open("Cursor", ("at", f.E.Int32));
        var type = Env.Ref(cursor);
        var hidden = f.Hidden(f.Pool, "Done", f.E.Void);
        var run = f.Method(f.Pool, "Run", f.E.Void, ("stop", f.E.Bool));
        ManagedBody Body(MethodDef method, int limit, bool pending)
        {
            var c = f.Local(1, type);
            ManagedValue At() => f.Field(c, fields[0]);
            return f.Blocks(method,
                (1, [f.Let(1, c, new ComposedValue(type, [])), new ManagedJump(2, Lab.To(3))]),
                (3, [new ManagedBranch(3, f.Equal(At(), f.Int(limit), Cond.Slt), Lab.To(5), Lab.To(9))]),
                (5, [f.Call(5, f.Look, null, null), new ManagedBranch(5, new ArgumentValue(0, f.E.Bool, 8), Lab.To(9), Lab.To(6))]),
                (6, [new ManagedStore(6, f.Field(new AddressValue(c), fields[0]), new BinaryValue(BinOp.Add, At(), f.Int(1), f.E.Int32, 32)), new ManagedJump(8, Lab.To(3))]),
                (9, [pending ? f.Secret(9, hidden, null, null) : f.Call(9, hidden, null, null), new ManagedReturn(10, null)]));
        }
        var caller = f.Caller(f.E.Void, ("stop", f.E.Bool));
        check.True(Lab.Found(f.Fold(caller, Body(caller, 5, true), (run, Body(run, 3, false))), run) is null, "环：结构体局部里的计数带到下一圈，上限不同");
    }

    /// <summary>环外的局部在环里经引用改写：第一圈开始时的内容是已知的，第二圈开始时已经不是它。</summary>
    private static void Loops_StorageCarriedOver(Assertions check)
    {
        foreach (var written in new[] { 0, 1 })
        {
            var f = new Lab();
            var hidden = f.Hidden(f.Pool, "Done", f.E.Void);
            var run = f.Method(f.Pool, "Run", f.E.Void, ("n", f.E.Int32));
            // 内容不是零时调用一次。
            ManagedBody Body(MethodDef method, bool ask, bool pending)
            {
                var (i, c, p, x) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32), f.Local(3, new ByRefRef(f.E.Int32)), f.Local(4, f.E.Int32));
                var at = new IndirectValue(p, f.E.Int32, 32);
                return f.Blocks(method,
                    (1, [f.Let(1, c, f.Int(0)), f.Let(2, p, new AddressValue(c)), new ManagedJump(3, Lab.To(3, (i, f.Int(0))))]),
                    (3, [new ManagedBranch(3, f.Equal(i, f.Arg(0, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [f.Let(5, x, at), new ManagedBranch(5, f.Equal(x, f.Int(0)), Lab.To(7), Lab.To(6))]),
                    (6, [.. ask ? new ManagedStatement[] { f.Call(6, f.Look, null, null) } : [], new ManagedJump(6, Lab.To(7))]),
                    (7, [new ManagedStore(7, at, f.Int(written)), new ManagedJump(8, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(1), f.E.Int32, 32))))]),
                    (9, [pending ? f.Secret(9, hidden, null, null) : f.Call(9, hidden, null, null), new ManagedReturn(10, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            check.Equal(written == 0, Lab.Found(f.Fold(caller, Body(caller, false, true), (run, Body(run, true, false))), run) is not null, written == 0 ? "环：经引用写回环外的局部，内容不变，不调用" : "环：经引用改写环外的局部，从第二圈起才调用");
        }
    }

    /// <summary>环里把局部的地址按指针交出去，下一圈里别的调用就能改它。</summary>
    private static void Loops_AddressKept(Assertions check)
    {
        foreach (var read in new[] { true, false })
        {
            var f = new Lab();
            var hidden = f.Hidden(f.Pool, "Done", f.E.Void);
            var put = f.Method(f.Pool, "Put", f.E.Void, ("a", f.E.Int32));
            var keep = f.Method(f.Pool, "Keep", f.E.Void, ("p", new PointerRef(f.E.Int32)));
            var run = f.Method(f.Pool, "Run", f.E.Void, ("n", f.E.Int32));
            ManagedBody Body(MethodDef method, bool again, bool pending)
            {
                var (i, c, x) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32), f.Local(4, f.E.Int32));
                return f.Blocks(method,
                    (1, [new ManagedJump(1, Lab.To(3, (i, f.Int(0))))]),
                    (3, [new ManagedBranch(3, f.Equal(i, f.Arg(0, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [f.Let(5, c, f.Int(5)), f.Call(6, f.Look, null, null), f.Let(7, x, again ? c : f.Int(5)), f.Call(8, put, null, null, x), f.Call(9, keep, null, null, new AddressValue(c)),
                        new ManagedJump(10, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(1), f.E.Int32, 32))))]),
                    (9, [pending ? f.Secret(9, hidden, null, null) : f.Call(9, hidden, null, null), new ManagedReturn(10, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            check.Equal(read, Lab.Found(f.Fold(caller, Body(caller, read, true), (run, Body(run, true, false))), run) is not null, read ? "环：每一圈把局部的地址按指针交出去" : "环：地址交出去之后，下一圈里读的已经不是写进去的");
        }
    }

    /// <summary>
    /// Run(ref r, n) 每一圈经引用读 r，再由调用填写：第二圈开始时里面是上一圈的调用留下的。guarded：第一圈填完之后查过它的范围，
    /// 第二圈开始时知道它不大；以后各圈有一条路径不查，第三圈开始时未必还是。
    /// </summary>
    private static void Loops_FilledByCall(Assertions check)
    {
        foreach (var guarded in new[] { false, true })
        {
            var f = new Lab();
            var hidden = f.Hidden(f.Pool, "Done", f.E.Void);
            var fill = f.Method(f.Pool, "Fill", f.E.Void, ("r", new ByRefRef(f.E.Int32)));
            var run = f.Method(f.Pool, "Run", f.E.Void, ("r", new ByRefRef(f.E.Int32)), ("n", f.E.Int32));
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            var (i, c, p, x, y) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32), f.Local(3, new ByRefRef(f.E.Int32)), f.Local(4, f.E.Int32), f.Local(5, f.E.Int32));
            ManagedBody Body(MethodDef method, ManagedValue place, ManagedValue n, bool ask, bool pending)
            {
                var at = new IndirectValue(place, f.E.Int32, 32);
                return f.Blocks(method,
                    (1, [.. pending ? new ManagedStatement[] { f.Let(1, p, new AddressValue(c)) } : [], new ManagedStore(2, at, f.Int(0)), new ManagedJump(3, Lab.To(3, (i, f.Int(0))))]),
                    (3, [new ManagedBranch(3, f.Equal(i, n, Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [f.Let(5, x, at), new ManagedBranch(5, f.Equal(x, f.Int(5), Cond.Sgt), Lab.To(6), Lab.To(7))]),
                    (6, [.. ask ? new ManagedStatement[] { f.Call(6, f.Look, null, null) } : [], new ManagedJump(6, Lab.To(7))]),
                    (7, [guarded ? new ManagedBranch(7, f.Equal(x, f.Int(0)), Lab.To(8), Lab.To(10)) : new ManagedJump(7, Lab.To(10))]),
                    (8, [f.Call(8, fill, null, null, place), f.Let(8, y, at), new ManagedBranch(8, f.Equal(y, f.Int(5), Cond.Sgt), Lab.To(9), Lab.To(11))]),
                    (10, [f.Call(10, fill, null, null, place), new ManagedJump(10, Lab.To(11))]),
                    (11, [new ManagedJump(11, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(1), f.E.Int32, 32))))]),
                    (9, [pending ? f.Secret(9, hidden, null, null) : f.Call(9, hidden, null, null), new ManagedReturn(10, null)]));
            }
            var result = f.Fold(caller, Body(caller, p, f.Arg(0, f.E.Int32), false, true), (run, Body(run, f.Arg(0, new ByRefRef(f.E.Int32)), f.Arg(1, f.E.Int32), true, false)));
            check.True(Lab.Found(result, run) is null, guarded ? "环：圈里的调用填写环外的局部，查过的范围只在第二圈开始时成立" : "环：圈里的调用填写环外的局部，从第二圈起才不同");
        }
    }

    /// <summary>while (Next()) { x = Read(); if (x < 0) throw; if (x == 0) return i; i++ } return -1：先判断还是先做、哪个出口、返回什么、抛不抛都要对。</summary>
    private static void Loops_Shape(Assertions check)
    {
        foreach (var (name, early, last, guard, first, expected) in new[] { ("相同", 0, -1, true, false, true), ("从中间出去时多加一", 1, -1, true, false, false), ("走完时返回别的", 0, 0, true, false, false),
            ("少了抛出", 0, -1, false, false, false), ("先做一次再判断", 0, -1, true, true, false) })
        {
            var f = new Lab();
            var (next, read) = (f.Method(f.Pool, "Next", f.E.Bool), f.Method(f.Pool, "Read", f.E.Int32));
            var hidden = f.Hidden(f.Pool, "Begin", f.E.Void);
            var run = f.Method(f.Pool, "Run", f.E.Int32);
            ManagedBody Body(MethodDef method, int offset, int end, bool thrown, bool ahead, bool pending)
            {
                var (i, x, more, r) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32), f.Local(3, f.E.Bool), f.Local(4, f.E.Int32));
                ManagedValue Plus(int by) => new BinaryValue(BinOp.Add, i, f.Int(by), f.E.Int32, 32);
                return f.Blocks(method,
                    (1, [pending ? f.Secret(1, hidden, null, null) : f.Call(1, hidden, null, null), new ManagedJump(2, Lab.To(ahead ? 5ul : 3, (i, f.Int(0))))]),
                    (3, [f.Call(3, next, more, null), new ManagedBranch(4, more, Lab.To(5), Lab.To(9, (r, f.Int(end))))]),
                    (5, [f.Call(5, read, x, null), .. thrown ? new ManagedStatement[] { new ManagedCheck(6, f.Equal(x, f.Int(0), Cond.Slt), Env.Ref(f.E.NreCtor)) } : [],
                        new ManagedBranch(7, f.Equal(x, f.Int(0)), Lab.To(9, (r, offset == 0 ? i : Plus(offset))), Lab.To(8))]),
                    (8, [new ManagedJump(8, Lab.To(3, (i, Plus(1))))]),
                    (9, [new ManagedReturn(9, r)]));
            }
            var caller = f.Caller(f.E.Int32);
            check.Equal(expected, Lab.Found(f.Fold(caller, Body(caller, early, last, guard, first, true), (run, Body(run, 0, -1, true, false, false))), run) is not null, $"环：几个出口，{name}");
        }
    }

    /// <summary>for i { for j { Put(i, j) } }：里层从零开始还是从 i 开始，外层第一圈看不出来。</summary>
    private static void Loops_Nested(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var put = f.Method(f.Pool, "Put", f.E.Void, ("a", f.E.Int32), ("b", f.E.Int32));
            var hidden = f.Hidden(f.Pool, "Done", f.E.Void);
            var run = f.Method(f.Pool, "Run", f.E.Void, ("n", f.E.Int32));
            ManagedBody Body(MethodDef method, bool zero, bool pending)
            {
                var (i, j) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32));
                ManagedValue Next(LocalValue l) => new BinaryValue(BinOp.Add, l, f.Int(1), f.E.Int32, 32);
                return f.Blocks(method,
                    (1, [new ManagedJump(1, Lab.To(3, (i, f.Int(0))))]),
                    (3, [new ManagedBranch(3, f.Equal(i, f.Arg(0, f.E.Int32), Cond.Slt), Lab.To(5, (j, zero ? f.Int(0) : i)), Lab.To(9))]),
                    (5, [new ManagedBranch(5, f.Equal(j, f.Arg(0, f.E.Int32), Cond.Slt), Lab.To(6), Lab.To(8))]),
                    (6, [f.Call(6, put, null, null, i, j), new ManagedJump(7, Lab.To(5, (j, Next(j))))]),
                    (8, [new ManagedJump(8, Lab.To(3, (i, Next(i))))]),
                    (9, [pending ? f.Secret(9, hidden, null, null) : f.Call(9, hidden, null, null), new ManagedReturn(10, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            check.Equal(same, Lab.Found(f.Fold(caller, Body(caller, same, true), (run, Body(run, true, false))), run) is not null, same ? "环：里外两层" : "环：里外两层，里层从外层的计数开始");
        }
    }

    /// <summary>圈数固定的环在调用方里展开成一串调用：次数要相同；圈数多得走不完时不算相符。</summary>
    private static void Loops_Unrolled(Assertions check)
    {
        foreach (var (turns, calls, expected) in new[] { (3, 3, true), (3, 2, false), (3, 4, true), (20, 17, false), (20, 16, false) })
        {
            var f = new Lab();
            var hidden = f.Hidden(f.Pool, "Done", f.E.Void);
            var run = f.Method(f.Pool, "Run", f.E.Void);
            var caller = f.Caller(f.E.Void);
            var i = f.Local(1, f.E.Int32);
            var body = f.One(caller, [.. Enumerable.Range(0, calls).Select(k => f.Call((ulong)(0x10 + k), f.Look, null, null)), f.Secret(0x40, hidden, null, null), new ManagedReturn(0x41, null)]);
            var template = f.Blocks(run, (1, [new ManagedJump(1, Lab.To(3, (i, f.Int(0))))]), (3, [new ManagedBranch(3, f.Equal(i, f.Int(turns), Cond.Slt), Lab.To(5), Lab.To(9))]),
                (5, [f.Call(5, f.Look, null, null), new ManagedJump(6, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(1), f.E.Int32, 32))))]), (9, [f.Call(9, hidden, null, null), new ManagedReturn(10, null)]));
            var result = f.Fold(caller, body, (run, template));
            // 多出来的几次留在外面。
            var left = result.Body.Blocks.SelectMany(b => b.Statements).Count(s => s is ManagedCall { Invocation.Method: var called } && called.Method == f.Look);
            check.True(expected == (Lab.Found(result, run) is not null) && (!expected || left == calls - turns), $"环：固定 {turns} 圈，调用方展开成 {calls} 次");
        }
    }

    /// <summary>每一圈新建一个对象，环外用最后一个：对象里写了什么也要一圈对一圈地相同。</summary>
    private static void Loops_ObjectMadeInside(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var box = f.Class("Box");
            var type = Env.Ref(box);
            var value = f.E.AddField(box, "value", FieldAttributes.Public, f.E.Int32);
            var create = f.E.AddMethod(box, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void);
            var hidden = f.Hidden(f.Pool, "Keep", f.E.Void, ("x", f.Object));
            var run = f.Method(f.Pool, "Run", f.E.Void, ("n", f.E.Int32));
            ManagedBody Body(MethodDef method, int written, bool pending)
            {
                var (i, last, made) = (f.Local(1, f.E.Int32), f.Local(2, type), f.Local(3, type));
                return f.Blocks(method,
                    (1, [new ManagedJump(1, Lab.To(3, (i, f.Int(0)), (last, f.Null(type))))]),
                    (3, [new ManagedBranch(3, f.Equal(i, f.Arg(0, f.E.Int32), Cond.Slt), Lab.To(5), Lab.To(9))]),
                    (5, [f.Let(5, made, new NewObjectValue(Env.Ref(create), [])), new ManagedStore(6, f.Field(made, value), f.Int(written)), new ManagedJump(8, Lab.To(3, (i, new BinaryValue(BinOp.Add, i, f.Int(1), f.E.Int32, 32)), (last, made)))]),
                    (9, [pending ? f.Secret(9, hidden, null, null, last) : f.Call(9, hidden, null, null, last), new ManagedReturn(10, null)]));
            }
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            check.Equal(same, Lab.Found(f.Fold(caller, Body(caller, same ? 1 : 2, true), (run, Body(run, 1, false))), run) is not null, same ? "环：环外用最后一圈新建的对象" : "环：每一圈新建的对象里写的不同");
        }
    }

    /// <summary>走回来时是不是同一次进入的下一圈：离开过环、改了环里不改的局部，或带着别的实参、存储再进来的都不是。</summary>
    private static void Loops_SameTurn(Assertions check)
    {
        var f = new Lab();
        var terms = new TermTable(f.E.Types);
        var (kept, changed) = (new Variable(Storage.Temp(1), 1), new Variable(Storage.Temp(2), 1));
        var none = ImmutableHashSet.Create<DefinitionRef>(InstantiationComparer.Instance);
        var (one, two) = (terms.Constant(1, 32), terms.Constant(2, 32));
        var turn = new Turn(ImmutableDictionary<Variable, Term>.Empty.Add(kept, one).Add(changed, one), [one], none, 3, []);
        var cell = terms.CellRoot(0, kept, FieldPath.Empty);
        bool Same(Turn other, bool effects = false) => turn.Same(other, [kept], effects);
        check.True(Same(turn with { Env = turn.Env.SetItem(changed, two) }), "环：环里改写的局部可以不同");
        check.True(!Same(turn with { Env = turn.Env.SetItem(kept, two) }), "环：环里不改写的局部不同");
        check.True(!Same(turn with { Arguments = [two] }), "环：实参不同");
        check.True(!Same(turn with { Initialized = none.Add(Env.Ref(f.Pool)) }), "环：又初始化了一个类型");
        check.True(!Same(turn with { Version = 4 }) && Same(turn with { Version = 4 }, true), "环：不动存储的环里存储不变，动存储的已经另算");
        check.True(!Same(turn with { Writes = [(terms.StaticRoot(FieldPath.Empty), one)] }), "环：存储里多写了一处");
        check.True(!Same(turn with { Cells = turn.Cells.Add(cell, one) }, true) && !Same(turn with { Open = turn.Open.Add(cell) }, true), "环：自己的单元内容变了，或地址留在了别处");
    }

    /// <summary>环从哪里进、包括哪些块、改写哪些局部；能从两处进入的不算。</summary>
    private static void Loops_Found(Assertions check)
    {
        var f = new Lab();
        var m = f.Method(f.Pool, "M", f.E.Void, ("n", f.E.Int32));
        var (i, j) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32));
        ManagedBranch If(ulong at, ulong yes, ulong no) => new(at, f.Equal(f.Arg(0, f.E.Int32), f.Int(0)), Lab.To(yes), Lab.To(no));
        Recovery.Inlining.Program Of(params (ulong, ManagedStatement[])[] blocks) => Recovery.Inlining.Program.Compile(f.Blocks(m, blocks), f.E.Types);
        var nested = Of((1, [new ManagedJump(1, Lab.To(2, (i, f.Int(0))))]), (2, [f.Let(2, j, f.Int(1)), If(3, 4, 9)]), (4, [If(4, 4, 6)]), (6, [f.Call(6, f.Look, null, null), new ManagedJump(7, Lab.To(2, (i, f.Int(1))))]), (9, [new ManagedReturn(9, null)]));
        check.True(nested.Loops is { Count: 2 } two && two[2].Blocks.SetEquals([2ul, 4, 6]) && two[2].Modified.SetEquals([i.Variable, j.Variable]) && two[2].Effects
            && two[4].Blocks.SetEquals([4ul]) && two[4].Modified.Count == 0 && !two[4].Effects, "环：里外两层");
        check.True(Of((1, [If(1, 2, 3)]), (2, [new ManagedJump(2, Lab.To(3))]), (3, [If(3, 2, 9)]), (9, [new ManagedReturn(9, null)])).Loops is null, "环：能从两处进入");
        check.True(!Of((1, [new ManagedReturn(1, null)])).Cyclic, "环：没有环");
    }
}

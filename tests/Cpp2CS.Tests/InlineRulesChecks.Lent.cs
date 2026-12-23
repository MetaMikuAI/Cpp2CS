using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>
/// 地址交出去之后：谁还拿着它、经它能改到什么、被调方拿它做了什么。每一条都是两段行为不同的代码，折回就是写错；旁边放一条差一点、应当折回的。
/// </summary>
internal static partial class InlineRulesChecks
{
    private static void Lent(Assertions check)
    {
        void Case(string name, bool expected, Func<Lab, (TemplateResult Result, MethodDef Target)> build)
        {
            var (result, target) = build(new Lab());
            check.Equal(expected, Lab.Found(result, target) is not null, "交出的地址：" + name);
        }

        TypeRef Ref(TypeRef t) => new ByRefRef(t);
        ManagedValue Deref(ManagedValue address, TypeRef type, int width) => new IndirectValue(address, type, width);

        // 调用返回过它的引用，之后又经 ref 传给别的方法一次：那个引用还在。
        Case("返回的引用还在，局部又经 ref 传过一次，写入与读取换了次序", false, f =>
        {
            var choose = f.Method(f.Pool, "Choose", Ref(f.E.Int32), ("a", Ref(f.E.Int32)));
            var touch = f.Method(f.Pool, "Touch", f.E.Void, ("a", Ref(f.E.Int32)));
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
            var m = f.Method(f.Pool, "M", f.E.Void, ("p", Ref(f.E.Int32)));
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            var (x, r, v) = (f.Local(1, f.E.Int32), f.Local(2, Ref(f.E.Int32)), f.Local(3, f.E.Int32));
            var (tr, tv) = (f.Local(6, Ref(f.E.Int32)), f.Local(7, f.E.Int32));
            var p = f.Arg(0, Ref(f.E.Int32));
            ManagedStatement read = f.Let(3, tv, Deref(p, f.E.Int32, 32)), write = new ManagedStore(4, Deref(tr, f.E.Int32, 32), f.Int(5));
            return (f.Fold(caller, f.One(caller, f.Let(0xf, x, f.Arg(0, f.E.Int32)), f.Call(0x10, choose, r, null, new AddressValue(x)), f.Call(0x11, touch, null, null, new AddressValue(x)),
                    new ManagedStore(0x12, Deref(r, f.E.Int32, 32), f.Int(5)), f.Let(0x13, v, x), f.Secret(0x14, core, null, null, v), new ManagedReturn(0x15, null)),
                (m, f.One(m, [f.Call(1, choose, tr, null, p), f.Call(2, touch, null, null, p), read, write, f.Call(5, core, null, null, tv), new ManagedReturn(6, null)]))), m);
        });

        // 经 out 参数带出地址。
        foreach (var honest in new[] { true, false })
            Case($"地址经 out 指针带出来，{(honest ? "次序相同" : "读取挪到经指针改写之前")}", honest, f =>
            {
                var native = f.E.Types.Corlib("System.IntPtr");
                var address = f.E.AddMethodWithAttrs(f.Pool, "Address", MethodAttributes.Public | MethodAttributes.Static, f.E.Void, ("a", Ref(f.E.Int32), ParameterAttributes.None), ("q", Ref(native), ParameterAttributes.Out));
                var poke = f.Method(f.Pool, "Poke", f.E.Void, ("q", native));
                var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
                var m = f.Method(f.Pool, "M", f.E.Void, ("p", Ref(f.E.Int32)));
                var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
                LocalValue At(int id) => new(new Variable(Storage.Temp(id), 1), native, 64);
                var (x, q, v) = (f.Local(1, f.E.Int32), At(2), f.Local(3, f.E.Int32));
                var (tq, tv) = (At(6), f.Local(7, f.E.Int32));
                var p = f.Arg(0, Ref(f.E.Int32));
                ManagedStatement read = f.Let(3, tv, Deref(p, f.E.Int32, 32)), write = f.Call(4, poke, null, null, tq);
                return (f.Fold(caller, f.One(caller, f.Let(0xf, x, f.Arg(0, f.E.Int32)), f.Call(0x10, address, null, null, new AddressValue(x), new AddressValue(q)),
                        f.Call(0x12, poke, null, null, q), f.Let(0x13, v, x), f.Secret(0x14, core, null, null, v), new ManagedReturn(0x15, null)),
                    (m, f.One(m, [f.Call(1, address, null, null, p, new AddressValue(tq)), .. honest ? new[] { write, read } : [read, write], f.Call(5, core, null, null, tv), new ManagedReturn(6, null)]))), m);
            });

        // 区域之前就交出过地址，返回的引用还在。
        Case("区域之前返回过它的引用，写入与读取换了次序", false, f =>
        {
            var choose = f.Method(f.Pool, "Choose", Ref(f.E.Int32), ("a", Ref(f.E.Int32)));
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
            var m = f.Method(f.Pool, "M", f.E.Void, ("p", Ref(f.E.Int32)), ("r", Ref(f.E.Int32)));
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            var (x, r, v) = (f.Local(1, f.E.Int32), f.Local(2, Ref(f.E.Int32)), f.Local(3, f.E.Int32));
            var tv = f.Local(7, f.E.Int32);
            ManagedStatement read = f.Let(3, tv, Deref(f.Arg(0, Ref(f.E.Int32)), f.E.Int32, 32)), write = new ManagedStore(4, Deref(f.Arg(1, Ref(f.E.Int32)), f.E.Int32, 32), f.Int(5));
            return (f.Fold(caller, f.One(caller, f.Let(0xf, x, f.Arg(0, f.E.Int32)), f.Call(0x10, choose, r, null, new AddressValue(x)),
                    new ManagedStore(0x12, Deref(r, f.E.Int32, 32), f.Int(5)), f.Let(0x13, v, x), f.Secret(0x14, core, null, null, v), new ManagedReturn(0x15, null)),
                (m, f.One(m, [read, write, f.Call(5, core, null, null, tv), new ManagedReturn(6, null)]))), m);
        });
        foreach (var honest in new[] { true, false })
            Case($"区域之前取过指针，中间的调用经指针改写，{(honest ? "次序相同" : "读取挪到调用之前")}", honest, f =>
            {
                var native = f.E.Types.Corlib("System.IntPtr");
                var address = f.Method(f.Pool, "Address", native, ("a", Ref(f.E.Int32)));
                var poke = f.Method(f.Pool, "Poke", f.E.Void, ("q", native));
                var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
                var m = f.Method(f.Pool, "M", f.E.Void, ("p", Ref(f.E.Int32)), ("q", native));
                var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
                var (x, v, tv) = (f.Local(1, f.E.Int32), f.Local(3, f.E.Int32), f.Local(7, f.E.Int32));
                var q = new LocalValue(new Variable(Storage.Temp(2), 1), native, 64);
                ManagedStatement read = f.Let(3, tv, Deref(f.Arg(0, Ref(f.E.Int32)), f.E.Int32, 32)), write = f.Call(4, poke, null, null, new ArgumentValue(1, native, 64));
                return (f.Fold(caller, f.One(caller, f.Let(0xf, x, f.Arg(0, f.E.Int32)), f.Call(0x10, address, q, null, new AddressValue(x)),
                        f.Call(0x12, poke, null, null, q), f.Let(0x13, v, x), f.Secret(0x14, core, null, null, v), new ManagedReturn(0x15, null)),
                    (m, f.One(m, [.. honest ? new[] { write, read } : [read, write], f.Call(5, core, null, null, tv), new ManagedReturn(6, null)]))), m);
            });

        // 两个 ref 形参，一个声明成 IntPtr：经 Unsafe.As 得到的可以指着对象的位置。
        Case("ref IntPtr 与 ref object 可能指着同一处，读写换了次序", false, f =>
        {
            var native = f.E.Types.Corlib("System.IntPtr");
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("o", f.Object));
            var m = f.Method(f.Pool, "M", f.E.Void, ("p", Ref(native)), ("q", Ref(f.Object)));
            var caller = f.Caller(f.E.Void, ("p", Ref(native)), ("q", Ref(f.Object)));
            var (v, tv) = (f.Local(1, f.Object), f.Local(6, f.Object));
            ManagedStatement Read(ulong at, LocalValue to) => f.Let(at, to, Deref(f.Arg(1, Ref(f.Object)), f.Object, 64));
            ManagedStatement Clear(ulong at) => new ManagedStore(at, Deref(f.Arg(0, Ref(native)), native, 64), new ConstantValue(0, native, 64));
            return (f.Fold(caller, f.One(caller, Clear(0x10), Read(0x11, v), f.Secret(0x12, core, null, null, v), new ManagedReturn(0x13, null)),
                (m, f.One(m, Read(1, tv), Clear(2), f.Call(3, core, null, null, tv), new ManagedReturn(4, null)))), m);
        });

        // 判断过局部之后，又经留着的引用改了它：判断不再成立。
        foreach (var (how, checkedBefore) in new[] { ("分支", false), ("检查", true) })
            Case($"{how}判断过局部不为零，之后经引用清零", false, f =>
            {
                var choose = f.Method(f.Pool, "Choose", Ref(f.E.Int32), ("a", Ref(f.E.Int32)));
                var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
                var take = f.Method(f.Pool, "Take", f.E.Void, ("a", Ref(f.E.Int32)));
                var m = f.Method(f.Pool, "M", f.E.Void, ("p", Ref(f.E.Int32)));
                var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
                var (x, r) = (f.Local(1, f.E.Int32), f.Local(2, Ref(f.E.Int32)));
                var p = f.Arg(0, Ref(f.E.Int32));
                var template = f.Blocks(m, (1, [new ManagedBranch(1, f.Equal(Deref(p, f.E.Int32, 32), f.Int(0)), Lab.To(2), Lab.To(3))]),
                    (2, [f.Call(2, core, null, null, f.Int(2)), new ManagedJump(2, Lab.To(4))]), (3, [f.Call(3, core, null, null, f.Int(1)), new ManagedJump(3, Lab.To(4))]),
                    (4, [f.Call(4, take, null, null, p), new ManagedReturn(5, null)]));
                ManagedStatement[] rest = [new ManagedStore(0x20, Deref(r, f.E.Int32, 32), f.Int(0)), f.Secret(0x21, core, null, null, f.Int(1)), f.Call(0x22, take, null, null, new AddressValue(x)), new ManagedReturn(0x23, null)];
                ManagedStatement[] first = [f.Let(0xf, x, f.Arg(0, f.E.Int32)), f.Call(0x10, choose, r, null, new AddressValue(x))];
                var body = checkedBefore ? f.One(caller, [.. first, new ManagedCheck(0x11, f.Equal(x, f.Int(0)), Env.Ref(f.E.NreCtor)), .. rest])
                    : f.Blocks(caller, (0xf, [.. first, new ManagedBranch(0x11, f.Equal(x, f.Int(0)), Lab.To(0x30), Lab.To(0x20))]), (0x20, rest), (0x30, [new ManagedReturn(0x30, null)]));
                return (f.Fold(caller, body, (m, template)), m);
            });

        // 判断过实参之后，把它按 ref 传给别的方法改了。
        foreach (var (how, checkedBefore) in new[] { ("分支", false), ("检查", true) })
            foreach (var changed in new[] { false, true })
                Case($"{how}判断过实参不为零，{(changed ? "之后按 ref 传出去改了" : "之后没有改")}", !changed, f =>
                {
                    var touch = f.Method(f.Pool, "Touch", f.E.Void, ("a", Ref(f.E.Int32)));
                    var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
                    var show = f.Method(f.Pool, "Show", f.E.Void, ("n", f.E.Int32));
                    var m = f.Method(f.Pool, "M", f.E.Void, ("p", f.E.Int32));
                    var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
                    var n = f.Arg(0, f.E.Int32);
                    var template = f.Blocks(m, (1, [new ManagedBranch(1, f.Equal(n, f.Int(0)), Lab.To(2), Lab.To(3))]),
                        (2, [f.Call(2, core, null, null, f.Int(2)), new ManagedJump(2, Lab.To(4))]), (3, [f.Call(3, core, null, null, f.Int(1)), new ManagedJump(3, Lab.To(4))]),
                        (4, [f.Call(4, show, null, null, n), new ManagedReturn(5, null)]));
                    ManagedStatement[] change = changed ? [f.Call(0x20, touch, null, null, new AddressValue(n))] : [f.Call(0x20, f.Look, null, null)];
                    ManagedStatement[] rest = [.. change, f.Secret(0x21, core, null, null, f.Int(1)), f.Call(0x22, show, null, null, n), new ManagedReturn(0x23, null)];
                    var body = checkedBefore ? f.One(caller, [new ManagedCheck(0x11, f.Equal(n, f.Int(0)), Env.Ref(f.E.NreCtor)), .. rest])
                        : f.Blocks(caller, (0x11, [new ManagedBranch(0x11, f.Equal(n, f.Int(0)), Lab.To(0x30), Lab.To(0x20))]), (0x20, rest), (0x30, [new ManagedReturn(0x30, null)]));
                    return (f.Fold(caller, body, (m, template)), m);
                });
        foreach (var changed in new[] { false, true })
            Case($"局部等于实参，{(changed ? "之后实参按 ref 传出去改了" : "之后没有改")}", !changed, f =>
            {
                var touch = f.Method(f.Pool, "Touch", f.E.Void, ("a", Ref(f.E.Int32)));
                var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32), ("k", f.E.Int32));
                var m = f.Method(f.Pool, "M", f.E.Void, ("p", f.E.Int32));
                var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
                var (n, v) = (f.Arg(0, f.E.Int32), f.Local(1, f.E.Int32));
                return (f.Fold(caller, f.One(caller, f.Let(0x10, v, n), changed ? f.Call(0x11, touch, null, null, new AddressValue(n)) : f.Call(0x11, f.Look, null, null), f.Secret(0x12, core, null, null, v, n), new ManagedReturn(0x13, null)),
                    (m, f.One(m, f.Call(1, core, null, null, n, n), new ManagedReturn(2, null)))), m);
            });

        // 被调方只读，但看的是两个地址是不是同一个。
        foreach (var identity in new[] { false, true })
            Case(identity ? "被调方比较两个地址，传的副本不同" : "被调方比较两处的内容，传副本一样", !identity, f =>
            {
                var same = f.Method(f.Pool, "Same", f.E.Bool, ("a", Ref(f.E.Int32)), ("b", Ref(f.E.Int32)));
                var core = f.Hidden(f.Pool, "Core", f.E.Void, ("s", f.E.Bool));
                var m = f.Method(f.Pool, "M", f.E.Void, ("v", f.E.Int32));
                var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
                var (a, b) = (f.Arg(0, Ref(f.E.Int32)), f.Arg(1, Ref(f.E.Int32)));
                LocalValue Flag(int id) => new(new Variable(Storage.Temp(id), 1), f.E.Bool, 8);
                var x = f.Local(1, f.E.Int32);
                var (c, d) = (f.Local(6, f.E.Int32), f.Local(7, f.E.Int32));
                return (f.Fold(caller, f.One(caller, f.Let(0xf, x, f.Arg(0, f.E.Int32)), f.Call(0x10, same, Flag(2), null, new AddressValue(x), new AddressValue(x)), f.Secret(0x11, core, null, null, Flag(2)), new ManagedReturn(0x12, null)),
                    (same, f.One(same, new ManagedReturn(1, identity ? f.Equal(a, b) : f.Equal(Deref(a, f.E.Int32, 32), Deref(b, f.E.Int32, 32))))),
                    (m, f.One(m, f.Let(1, c, f.Arg(0, f.E.Int32)), f.Let(2, d, f.Arg(0, f.E.Int32)), f.Call(3, same, Flag(8), null, new AddressValue(c), new AddressValue(d)), f.Call(4, core, null, null, Flag(8)), new ManagedReturn(5, null)))), m);
            });

        // 被调方把收到的地址转成指针返回：它也“只读”，但带出来的地址是哪一个有区别。
        foreach (var carries in new[] { false, true })
            Case(carries ? "被调方返回地址本身（IntPtr），副本换成了字段" : "被调方只返回内容，副本换成字段一样", !carries, f =>
            {
                var native = f.E.Types.Corlib("System.IntPtr");
                TypeRef given = carries ? native : f.E.Int32;
                var width = carries ? 64 : 32;
                var (id, parts) = f.Struct("Id", ("first", f.E.Int32));
                var type = Env.Ref(id);
                var get = f.Method(f.Pool, "Get", given, ("a", Ref(f.E.Int32)));
                var send = f.Method(f.Pool, "Send", f.E.Void, ("q", given));
                var m = f.Instance(id, "M", f.E.Void);
                var caller = f.Caller(f.E.Void, ("i", Ref(type)));
                LocalValue At(int at) => new(new Variable(Storage.Temp(at), 1), given, width);
                var a = f.Arg(0, Ref(f.E.Int32));
                var c = f.Local(1, f.E.Int32);
                return (f.Fold(caller, f.One(caller, f.Let(0x10, c, f.Field(f.Arg(0, Ref(type)), parts[0], 0x10)), f.Call(0x11, get, At(2), null, new AddressValue(c)), f.Call(0x12, send, null, null, At(2)), new ManagedReturn(0x13, null)),
                    (get, f.One(get, new ManagedReturn(1, carries ? new ConversionValue(ConvKind.Bitcast, a, native, 64) : Deref(a, f.E.Int32, 32)))),
                    (m, f.One(m, f.Call(2, get, At(7), null, new AddressValue(f.Field(new ArgumentValue(-1, Ref(type), 64), parts[0]))), f.Call(3, send, null, null, At(7)), new ManagedReturn(4, null)))), m);
            });

        // 折回的调用说明了接收者的字段，实参本身又被这次调用换掉。
        foreach (var replacedToo in new[] { false, true })
            Case(replacedToo ? "调用写了 a 的字段，又把 a 换成了别的对象" : "调用写了 a 的字段", !replacedToo, f =>
            {
                var gate = f.Class("Gate");
                var type = Env.Ref(gate);
                var open = f.E.AddField(gate, "open", FieldAttributes.Public, f.E.Int32);
                var enter = f.Method(gate, "Enter", f.E.Void, ("g", type), ("r", Ref(type)));
                var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
                var m = f.Method(f.Pool, "M", f.E.Void, ("g", type));
                var caller = f.Caller(f.E.Void, ("a", type), ("b", type));
                var g = f.Arg(0, type);
                var other = f.Local(1, type);
                var template = f.Blocks(m, (1, [new ManagedBranch(1, f.Equal(f.Field(g, open), f.Int(1)), Lab.To(2), Lab.To(3))]),
                    (2, [f.Call(2, core, null, null, f.Int(1)), new ManagedJump(2, Lab.To(4))]), (3, [f.Call(3, core, null, null, f.Int(2)), new ManagedJump(3, Lab.To(4))]),
                    (4, [f.Call(4, f.Use, null, null, g), new ManagedReturn(5, null)]));
                return (f.Fold(caller, f.One(caller, f.Let(0xf, other, f.Arg(1, type)), Inlined(f.Call(0x10, enter, null, null, g, replacedToo ? new AddressValue(g) : new AddressValue(other))), f.NotNull(0x10, g),
                        f.Secret(0x11, core, null, null, f.Int(1)), f.Call(0x12, f.Use, null, null, g), new ManagedReturn(0x13, null)),
                    (enter, f.One(enter, new ManagedStore(1, new IndirectValue(f.Arg(1, Ref(type)), type, 64), f.Null(type)), new ManagedStore(2, f.Field(g, open), f.Int(1)), new ManagedReturn(3, null))),
                    (m, template)), m);
            });

        // 结构体局部按字段拆开再证：里面一层的字段按引用交出去改了，外面一层的读取也要看得到。
        foreach (var changedInside in new[] { false, true })
            Case(changedInside ? "拆开的结构体，内层字段按 ref 改过之后再读整个内层" : "拆开的结构体，内层没有改过", !changedInside, f =>
            {
                var (inner, ix) = f.Open("Inner", ("x", f.E.Int32));
                var innerRef = Env.Ref(inner);
                var (outer, of) = f.Open("Outer", ("inner", innerRef), ("z", f.E.Int32));
                var outerRef = Env.Ref(outer);
                var make = f.Method(f.Pool, "Make", outerRef);
                var touch = f.Method(f.Pool, "Touch", f.E.Void, ("a", Ref(f.E.Int32)));
                var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
                var m = f.Method(f.Pool, "M", f.E.Void, ("i", innerRef), ("p", Ref(f.E.Int32)));
                var caller = f.Caller(f.E.Void);
                var (v, w, spare) = (f.Local(1, outerRef), f.Local(2, innerRef), f.Local(3, f.E.Int32));
                var place = new AddressValue(changedInside ? f.Field(f.Field(v, of[0]), ix[0]) : spare);
                return (f.Fold(caller, f.One(caller, f.Let(0xe, spare, f.Int(0)), f.Call(0xf, make, v, null), f.Call(0x10, touch, null, null, place), f.Let(0x11, w, f.Field(v, of[0])),
                        f.Secret(0x12, core, null, null, f.Field(w, ix[0])), new ManagedReturn(0x13, null)),
                    (m, f.One(m, f.Call(1, touch, null, null, f.Arg(1, Ref(f.E.Int32))), f.Call(2, core, null, null, f.Field(f.Arg(0, innerRef), ix[0])), new ManagedReturn(3, null)))), m);
            });

        // 被调方从 ref byte 读八个字节：传一个字节的副本，读到的后面七个字节不同。
        foreach (var wide in new[] { false, true })
            Case(wide ? "被调方从 ref byte 读八个字节，传的是一个字节的副本" : "被调方从 ref byte 读一个字节，传副本一样", !wide, f =>
            {
                var small = f.E.Types.Corlib("System.Byte");
                var big = f.E.Types.Corlib("System.Int64");
                var (given, width) = wide ? ((TypeRef)big, 64) : (small, 8);
                var (id, parts) = f.Struct("Id", ("first", small));
                var type = Env.Ref(id);
                var get = f.Method(f.Pool, "Peek", given, ("a", Ref(small)));
                var send = f.Method(f.Pool, "Send", f.E.Void, ("q", given));
                var m = f.Instance(id, "M", f.E.Void);
                var caller = f.Caller(f.E.Void, ("i", Ref(type)));
                LocalValue At(int at) => new(new Variable(Storage.Temp(at), 1), given, width);
                var c = new LocalValue(new Variable(Storage.Temp(1), 1), small, 8);
                return (f.Fold(caller, f.One(caller, f.Let(0x10, c, f.Field(f.Arg(0, Ref(type)), parts[0], 0x10)), f.Call(0x11, get, At(2), null, new AddressValue(c)), f.Call(0x12, send, null, null, At(2)), new ManagedReturn(0x13, null)),
                    (get, f.One(get, new ManagedReturn(1, Deref(f.Arg(0, Ref(small)), given, width)))),
                    (m, f.One(m, f.Call(2, get, At(7), null, new AddressValue(f.Field(new ArgumentValue(-1, Ref(type), 64), parts[0]))), f.Call(3, send, null, null, At(7)), new ManagedReturn(4, null)))), m);
            });

        // 被调方比较的是字段的地址。
        foreach (var identity in new[] { false, true })
            Case(identity ? "被调方比较两个结构体里字段的地址，传的副本不同" : "被调方比较两个结构体里字段的内容，传副本一样", !identity, f =>
            {
                var (pair, px) = f.Open("Pair", ("x", f.E.Int32), ("y", f.E.Int32));
                var type = Env.Ref(pair);
                var same = f.Method(f.Pool, "Same", f.E.Bool, ("a", Ref(type)), ("b", Ref(type)));
                var core = f.Hidden(f.Pool, "Core", f.E.Void, ("s", f.E.Bool));
                var m = f.Method(f.Pool, "M", f.E.Void, ("v", type));
                var caller = f.Caller(f.E.Void, ("n", type));
                LocalValue Flag(int id) => new(new Variable(Storage.Temp(id), 1), f.E.Bool, 8);
                var (x, c, d) = (f.Local(1, type), f.Local(6, type), f.Local(7, type));
                ManagedValue Part(int i) => f.Field(f.Arg(i, Ref(type)), px[0]);
                return (f.Fold(caller, f.One(caller, f.Let(0xf, x, f.Arg(0, type)), f.Call(0x10, same, Flag(2), null, new AddressValue(x), new AddressValue(x)), f.Secret(0x11, core, null, null, Flag(2)), new ManagedReturn(0x12, null)),
                    (same, f.One(same, new ManagedReturn(1, identity ? f.Equal(new AddressValue(Part(0)), new AddressValue(Part(1))) : f.Equal(Part(0), Part(1))))),
                    (m, f.One(m, f.Let(1, c, f.Arg(0, type)), f.Let(2, d, f.Arg(0, type)), f.Call(3, same, Flag(8), null, new AddressValue(c), new AddressValue(d)), f.Call(4, core, null, null, Flag(8)), new ManagedReturn(5, null)))), m);
            });

        // 类型检查之后，局部经 ref 传给别的方法换掉了：同一块里和后面的块里，已知的类型都不再成立。
        {
            var f = new Lab();
            var leaf = Env.Ref(f.Class("Leaf", f.Object));
            var swap = f.Method(f.Pool, "Swap", f.E.Void, ("x", Ref(f.Object)));
            var caller = f.Caller(f.E.Void, ("n", f.Object));
            var x = f.Local(1, f.Object);
            var body = f.Blocks(caller,
                (0x10, [f.Let(0x10, x, f.Arg(0, f.Object)), new ManagedBranch(0x11, f.Equal(new IsInstValue(x, leaf), f.Null(leaf)), Lab.To(0x30), Lab.To(0x20))]),
                (0x20, [f.Call(0x20, swap, null, null, new AddressValue(x)), f.Call(0x21, f.Use, null, null, x), new ManagedJump(0x22, Lab.To(0x24))]),
                (0x24, [f.Call(0x24, f.Use, null, null, x), new ManagedReturn(0x25, null)]), (0x30, [new ManagedReturn(0x30, null)]));
            var viewed = Recovery.Control.ReferenceViews.Run(body, f.E.Types);
            var casts = viewed.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<CheckedCastValue>().ToArray();
            check.Equal(0, casts.Length, "交出的地址：类型检查之后局部经 ref 换掉了，原来的类型不再成立");
        }
    }
}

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
        Residue_MergedCopy(check);
        Residue_HelperAfterMatch(check);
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
}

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
}

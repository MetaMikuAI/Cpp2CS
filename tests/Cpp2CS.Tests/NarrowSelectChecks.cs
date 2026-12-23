using System.Reflection;
using Cpp2CS.Ir;

namespace Cpp2CS.Tests;

/// <summary>几位宽的两个常量按条件取一个，拼进一个整数里。</summary>
internal static class NarrowSelectChecks
{
    internal static void Run(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000760,
            f.Param("target", new ByRefRef(f.Int64)), f.Param("flag", f.Int32), f.Param("value", f.Int64));
        static Expr Argument(int index, int width) => new Use(new Variable(Storage.Gpr(index), 0), width);
        // 写入 {两位的选择 : 62 位的零}；返回写出的值里各个选择的两路，有洞时为 null。
        (ulong, ulong)[]? Written(Expr first, Expr second)
        {
            var bits = new Ir.Convert(ConvKind.ZeroExtend, new Select(new Compare(Cond.Ne, Argument(1, 32), Expr.C(0, 32)), first, second, 2), 64);
            var (statements, holes) = LocationChecks.Lowered(f, caller, new Store(0x10, Argument(0, 64), bits));
            return holes > 0 ? null : [.. statements.SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<ChoiceValue>()
                .Select(c => (c.True, c.False) is (ConstantValue { Width: 64 } yes, ConstantValue { Width: 64 } no) ? (yes.Bits, no.Bits) : (ulong.MaxValue, ulong.MaxValue))];
        }
        check.True(Written(Expr.C(3, 2), Expr.C(0, 2)) is [(3, 0)], "两位宽的 3 : 0 直接在 64 位里选");
        check.True(Written(new Ir.Convert(ConvKind.Truncate, Argument(2, 64), 2), Expr.C(0, 2)) is null or [], "反例：有一路不是常量时不走这一条");
    }
}

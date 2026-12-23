using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>占位值按来历判断，不按说明文字。</summary>
internal static class PlaceholderChecks
{
    internal static void Run(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        const ulong entry = 0x5a00;
        var f = new FoldedCallChecks.Fixture();
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var one = f.AddMethod(host, "Short", shared, f.Void, 0x06000740, f.Param("a", f.Int64));
        var two = f.AddMethod(host, "Long", shared, f.Void, 0x06000741, f.Param("a", f.Int64), f.Param("b", f.Int64));
        var caller = f.AddMethod(host, "Caller", shared, f.Void, 0x06000742);
        // 第二个实参寄存器里是占位值：只有一个形参的候选不读它；要读它的候选还在不在。
        bool Reads(UnknownKind kind, string reason)
        {
            var call = new Call(0x10, CallKind.Direct, Expr.C(entry, 64)) { Arguments = [Expr.C(7, 64), new Unknown(reason, 64, kind), Expr.C(0, 64)], Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)] };
            FoldedCallChecks.AnalyzeFolded(f, entry, [one, two], caller, [call, new Return(0x14)], out var binding, out _);
            return (binding.SurvivingCandidates ?? []).Any(m => m.Method == two);
        }
        check.True(!Reads(UnknownKind.Clobbered, "a") && !Reads(UnknownKind.Undefined, "b") && !Reads(UnknownKind.Entry, "c"), "残值不能当实参：被调用破坏的、没有定义的、入口留下的");
        check.True(Reads(UnknownKind.Unmodeled, "r1 被调用破坏") && Reads(UnknownKind.Unused, "r1 没有定义"), "没有建模的值和去掉的输入不是残值，说明文字写什么都一样");
        var syms = new SymTable();
        check.True(syms.Slice(syms.Unknown("a", 64, UnknownKind.Clobbered), 0, 32) is UnknownSym { Kind: UnknownKind.Clobbered, Width: 32 }
            && !ReferenceEquals(syms.Unknown("a", 64, UnknownKind.Clobbered), syms.Unknown("a", 64)), "取一段之后来历不变；来历不同的不是同一个值");
    }
}

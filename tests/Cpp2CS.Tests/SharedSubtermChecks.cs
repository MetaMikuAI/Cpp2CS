using Cpp2CS.Ir;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>共享子项很多的值按节点处理。深度 64、每层用两次下一层的值：逐路径展开要走 2^64 步，按节点只有 64 步。</summary>
internal static class SharedSubtermChecks
{
    public static void Run(Assertions check)
    {
        const int Depth = 64;
        T? Within<T>(Func<T> body, string message) where T : class
        {
            T? result = null;
            var thread = new Thread(() => result = body(), 64 * 1024 * 1024) { IsBackground = true };
            thread.Start();
            check.True(thread.Join(TimeSpan.FromSeconds(20)), message);
            return result;
        }
        var syms = new SymTable();
        Sym value = syms.Binary(BinOp.UDiv, syms.Arg(0, 64), syms.Arg(1, 64), 64);
        for (var i = 0; i < Depth; i++) value = syms.Binary(BinOp.Mul, value, value, 64);
        var effect = Within<object>(() => MachineEffects.Computation(value, new(ReferenceEqualityComparer.Instance)), "作用按节点汇总");
        check.True(effect is EffectSummary { Exceptions: ExceptionEffect.Other, Kinds: EffectKind.None }, "最深处的除法仍算进作用");
        check.True(Within<object>(() => value.Equals(value), "同一个值不逐路径比较") is true, "值与自己相等");

        var terms = new TermTable(null!);
        var leaf = terms.Constant(7, 32);
        var term = leaf;
        for (var i = 0; i < Depth; i++) term = terms.Operation(OpCode.OutOfRange, 0, 1, null, term, term);
        var text = Within(term.ToString, "诊断文本有上限") ?? "";
        check.True(text.Contains('…') && text.Length < Term.TextNodes * 32, "超长的诊断文本以省略号收尾");
        var small = terms.Operation(OpCode.OutOfRange, 0, 1, null, terms.Operation(OpCode.OutOfRange, 0, 1, null, leaf, leaf), leaf);
        check.Equal("OutOfRange(OutOfRange(7, 7), 7)", small.ToString(), "反例：短的诊断文本完整写出");
    }
}

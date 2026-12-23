using System.Numerics;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>
/// 腰上的唯一写法。两个前端把同一件事提升成不同的形状（比例下标写成乘法还是移位，装入常量时带不带扩展），在这里归成一种，
/// 之后的规则只认这一种，不再分别认各平台的写法。每一步只换写法，不改语义，也不看目标平台。
/// 随传播一起运行，所以每次清理之后仍然成立；<see cref="Violations"/> 列出还不合规的地方。
/// <list type="bullet">
/// <item>只由常量算出的整数就是常量，不留扩展与截断。</item>
/// <item>同一个值的倍数只写一次：x &lt;&lt; 3 而不是 x * 8，x * 24 而不是 (x + (x &lt;&lt; 1)) &lt;&lt; 3。倍数是 2 的幂时写左移，其余写乘法。</item>
/// </list>
/// </summary>
public static class CanonicalForm
{
    /// <summary>各语句的表达式改成规范写法，返回是否有改动。</summary>
    internal static bool Expressions(MachineFunction function)
    {
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                var rewritten = ExprMap.MapOperands(statement, e => ExprMap.Walk(e).Any(Irregular) ? Of(e) : e);
                if (ReferenceEquals(rewritten, statement)) continue;
                block.Statements[i] = rewritten;
                changed = true;
            }
        return changed;
    }

    /// <summary>表达式的规范写法，自下而上。</summary>
    public static Expr Of(Expr expr)
    {
        var result = ExprMap.Map(expr, e => ReferenceEquals(e, expr) ? null : Of(e));
        while (Rewrite(result) is { } next) result = next;
        return result;
    }

    private static bool Irregular(Expr e) => Rewrite(e) is not null;

    /// <summary>这一层还不是规范写法时给出改写，子表达式不看。</summary>
    private static Expr? Rewrite(Expr e)
    {
        switch (e)
        {
            case Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate, Operand: Const, Width: <= 64 } constant:
                return Fold.Convert(constant.Kind, constant.Operand, constant.Width);
            case Binary { Op: BinOp.Mul or BinOp.Shl, Width: <= 64 } product when Multiple(product) is var (value, factor):
                return Times(value, factor, product.Width) is var written && written != product ? written : null;
            case Binary { Op: BinOp.Add or BinOp.Sub, Width: <= 64 } sum:
                {
                    var ((left, first), (right, second)) = (Multiple(sum.Left), Multiple(sum.Right));
                    if (left is Const || left != right || ExprMap.Walk(left).Any(x => x is Load or Intrinsic or Unknown)) return null;
                    return Times(left, sum.Op == BinOp.Add ? first + second : first - second, sum.Width);
                }
            default:
                return null;
        }
    }

    /// <summary>值写成某个值的常数倍；层层相乘、相移的合在一起。</summary>
    private static (Expr Value, ulong Factor) Multiple(Expr e)
    {
        var factor = 1UL;
        while (true)
            switch (e)
            {
                case Binary { Op: BinOp.Mul, Left: not Const, Right: Const by }: (e, factor) = (((Binary)e).Left, factor * by.Value); break;
                case Binary { Op: BinOp.Mul, Left: Const by, Right: not Const }: (e, factor) = (((Binary)e).Right, factor * by.Value); break;
                case Binary { Op: BinOp.Shl, Left: not Const, Right: Const by } when by.Value < (ulong)e.Width: (e, factor) = (((Binary)e).Left, factor << (int)by.Value); break;
                default: return (e, factor);
            }
    }

    private static Expr Times(Expr value, ulong factor, int width) => (factor & Expr.Mask(width)) switch
    {
        0 => Expr.C(0, width),
        1 => value,
        var power when BitOperations.IsPow2(power) => new Binary(BinOp.Shl, value, Expr.C((ulong)BitOperations.Log2(power), width), width),
        var other => new Binary(BinOp.Mul, value, Expr.C(other, width), width),
    };

    /// <summary>核对：规范化之后不该再出现的写法，逐处给出地址、式子与应有的写法；没有时为空。</summary>
    public static List<string> Violations(MachineFunction function)
    {
        var found = new List<string>();
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements))
            foreach (var e in ExprMap.Operands(statement).SelectMany(ExprMap.Walk))
                if (Rewrite(e) is { } expected) found.Add($"0x{statement.Address:x} {e} 应写成 {expected}");
        return found;
    }
}

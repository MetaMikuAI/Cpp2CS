using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class BoundsPass
{
    /// <summary>
    /// 越界条件拆成（索引, 长度）：索引 ≥u 长度才越界。和常量比较时严格不等号先换成不严格的，长度 &lt;u 2 就是 1 ≥u 长度。
    /// 拆不开的为 null：编译器用别的条件代替了原来的检查（如已知 i 不为 0 时，把 n - i ≥u n 化简成 i &gt;u n），说不清是哪个下标，只留条件本身。
    /// </summary>
    internal static Expr[]? Bounds(Compare compare) => compare switch
    {
        { Cond: Cond.Uge } => [compare.Left, compare.Right],
        { Cond: Cond.Ule } => [compare.Right, compare.Left],
        { Cond: Cond.Ult, Right: Const { Value: > 0 } above } => [Expr.C(above.Value - 1, above.Width), compare.Left],
        { Cond: Cond.Ugt, Left: Const { Value: > 0 } above } => [Expr.C(above.Value - 1, above.Width), compare.Right],
        _ => null,
    };
}

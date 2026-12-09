using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Algebra;

/// <summary>机器整数按实际观察位宽取得的无符号上界。SSA 读取只查询先前定义的值。</summary>
internal static class IntegerBounds
{
    // 有界的一侧及包含在内的最大值。先处理严格不等式的零界，避免在 0 或最大无符号数处回绕。
    internal static (bool Taken, ulong Maximum)? BoundedEdge(Cond condition, ulong limit) => condition switch
    {
        Cond.Ult or Cond.Uge when limit != 0 => (condition == Cond.Ult, limit - 1),
        Cond.Ule or Cond.Ugt => (condition == Cond.Ule, limit),
        _ => null,
    };

    internal static UInt128 Maximum(Expr value, Func<Variable, Expr?> definition)
    {
        var remaining = 128;
        return Bound(value);

        UInt128 Bound(Expr expression)
        {
            var limit = expression.Width >= 128 ? UInt128.MaxValue : (UInt128.One << expression.Width) - 1;
            if (--remaining < 0) return limit;
            var maximum = expression switch
            {
                Const constant => constant.Value,
                Use use when definition(use.Variable) is { } source && source.Width >= use.Width => Bound(source),
                Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.Truncate } convert => Bound(convert.Operand),
                Extract { InBounds: true, Operand.Width: <= 128 } slice => Bound(slice.Operand) >> slice.Low,
                Binary { Op: BinOp.And, Right: Const right } mask => UInt128.Min(right.Value, Bound(mask.Left)),
                Binary { Op: BinOp.And, Left: Const left } mask => UInt128.Min(left.Value, Bound(mask.Right)),
                Binary { Op: BinOp.LShr, Width: > 0 and <= 64, Right: Const count } shift when shift.Left.Width == shift.Width
                    => Bound(shift.Left) >> (int)(count.Value % (uint)shift.Width),
                Select choice => UInt128.Max(Bound(choice.True), Bound(choice.False)),
                _ => limit,
            };
            return UInt128.Min(limit, maximum);
        }
    }
}

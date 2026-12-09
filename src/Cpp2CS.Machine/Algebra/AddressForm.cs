using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Algebra;

/// <summary>按指针的实际位宽拆分加法。读取与其他运算保持原来的表达式和 SSA 来源。</summary>
public sealed record AddressForm(Expr? Root, long Offset, List<Expr> Terms)
{
    // 单步常量位移，按操作数实际位宽回绕。常量减基址不能写成基址加位移。
    public static (Expr Basis, ulong Offset)? Displacement(Expr value) => value.Width is <= 0 or > 64 ? null : SameWidthBinary(value, value.Width) switch
    {
        { Op: BinOp.Add, Right: Const c } add => (add.Left, c.Value & Expr.Mask(c.Width)),
        { Op: BinOp.Add, Left: Const c } add => (add.Right, c.Value & Expr.Mask(c.Width)),
        { Op: BinOp.Sub, Right: Const c } sub => (sub.Left, unchecked(0UL - c.Value) & Expr.Mask(sub.Width)),
        _ => null,
    };

    // 成员访问只剥离外层常量偏移；含多个变量的基址整体保留。
    public static (Expr Basis, ulong Offset) Member(Expr address)
    {
        var width = address.Width;
        ulong offset = 0;
        while (Displacement(address) is { } step)
        {
            offset = unchecked(offset + step.Offset);
            address = step.Basis;
        }
        return (address, offset & Expr.Mask(width));
    }

    public static AddressForm Decompose(Expr address, int width, Func<Expr, bool>? root = null, Func<Expr, Expr>? expand = null)
    {
        ulong offset = 0;
        var terms = new List<Expr>();
        var pending = new Stack<Expr>();
        pending.Push(address);
        while (pending.TryPop(out var original))
        {
            var value = expand?.Invoke(original) ?? original;
            if (SameWidthBinary(value, width) is { Op: BinOp.Add } add)
            {
                pending.Push(add.Right);
                pending.Push(add.Left);
            }
            else if (value is Const constant && constant.Width == width)
                offset = unchecked(offset + constant.Value);
            else terms.Add(original);
        }
        var match = root is null ? (terms.Count == 1 ? 0 : -1) : terms.FindIndex(t => root(t));
        var basis = match >= 0 ? terms[match] : null;
        if (match >= 0) terms.RemoveAt(match);
        return new(basis, Expr.C(offset, width).Signed, terms);
    }

    private static Binary? SameWidthBinary(Expr value, int width) => value is Binary binary
        && binary.Width == width && binary.Left.Width == width && binary.Right.Width == width ? binary : null;
}

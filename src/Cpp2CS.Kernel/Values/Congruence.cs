using Cpp2CS.Ir;

namespace Cpp2CS.Recovery.Values;

/// <summary>
/// 两个合流恒等或恒差一个常数。编译器常常给同一个循环变量留几份：一份做越界检查，一份已经乘好步长或加到地址上。
/// 按归纳假设证明：假设这一对成立，各条入边上的来源都对得上，就一直成立。
/// </summary>
internal static class Congruence
{
    /// <summary>a 恒等于 b 加返回的常数（按位宽取模）；证不出时为 null。built 里的合流都与对方差这个常数，别的合流要相等。</summary>
    public static long? Shift(SymTable syms, PhiSym a, PhiSym b, IReadOnlySet<Sym>? built = null)
    {
        if (a.Block != b.Block || a.Width != b.Width) return null;
        ulong shift = 0;
        for (var edge = 0; edge < a.Sources.Length; edge++)
        {
            if (a.Sources[edge] is not { } x || b.Sources[edge] is not { } y) return null;
            var (left, right) = (LinearForm.Of(syms, x), LinearForm.Of(syms, y));
            if (!left.Terms.SequenceEqual(right.Terms)) continue;
            shift = left.Constant - right.Constant & Expr.Mask(a.Width);
            break;
        }
        var assumed = new HashSet<(Sym, Sym)>();
        return Same(a, b, shift) ? new Const(shift, a.Width).Signed : null;

        ulong Between(Sym value) => ReferenceEquals(value, a) || built?.Contains(value) == true ? shift : 0;

        bool Same(Sym x, Sym y, ulong by)
        {
            (x, y) = (SymTable.Resolve(x), SymTable.Resolve(y));
            if (x.Width != y.Width) return false;
            if (ReferenceEquals(x, y)) return by == 0;
            if (x is PhiSym p && y is PhiSym q)
                return by == Between(p) && p.Block == q.Block && (!assumed.Add((p, q)) || assumed.Count <= 32
                    && p.Sources.Zip(q.Sources).All(s => s.First is not null && s.Second is not null && Same(s.First, s.Second, by)));
            if ((x, y) is (OpSym { Op.Kind: OperatorKind.Select, Args: [var when, var first, var second] }, OpSym { Op.Kind: OperatorKind.Select, Args: [var also, var third, var fourth] }))
                return Same(when, also, 0) && Same(first, third, by) && Same(second, fourth, by);
            if (x.Width > 64) return false;
            var (left, right) = (LinearForm.Of(syms, x), LinearForm.Of(syms, y));
            var (more, less) = (left.Terms.Except(right.Terms).ToArray(), right.Terms.Except(left.Terms).ToArray());
            var constant = left.Constant - right.Constant;
            if (more.Length != less.Length || more.Length > 1) return false;
            if (more.Length == 0) return (constant - by & Expr.Mask(x.Width)) == 0;
            var ((atom, factor), (other, times)) = (more[0], less[0]);
            if (factor != times) return false;
            (atom, other) = (syms.Slice(atom, 0, x.Width), syms.Slice(other, 0, x.Width));
            if (!ReferenceEquals(atom, x) || !ReferenceEquals(other, y))
                return (constant + unchecked((ulong)factor) * Between(atom) - by & Expr.Mask(x.Width)) == 0 && Same(atom, other, Between(atom));
            return by == 0 && (x, y) switch
            {
                (OpSym f, OpSym g) => f.Op == g.Op && f.Args.Length == g.Args.Length && f.Args.Zip(g.Args).All(s => Same(s.First, s.Second, 0)),
                (ConcatSym f, ConcatSym g) => f.Parts.Length == g.Parts.Length && f.Parts.Zip(g.Parts).All(s => Same(s.First, s.Second, 0)),
                (SliceSym f, SliceSym g) => f.Low == g.Low && Same(f.Base, g.Base, 0),
                _ => false,
            };
        }
    }
}

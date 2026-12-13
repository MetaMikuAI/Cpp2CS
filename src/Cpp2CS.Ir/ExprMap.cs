
namespace Cpp2CS.Ir;

/// <summary>表达式的通用遍历与重写。重写时子表达式不变则复用原对象。</summary>
public static class ExprMap
{
    private static T[] MapItems<T, TState>(T[] items, TState state, Func<T, TState, T> map) where T : class
    {
        T[]? changed = null;
        for (var i = 0; i < items.Length; i++)
        {
            var value = map(items[i], state);
            if (ReferenceEquals(value, items[i])) continue;
            changed ??= (T[])items.Clone();
            changed[i] = value;
        }
        return changed ?? items;
    }

    /// <summary>沿完整、等宽的 SSA 副本取得来源变量和它的终端定义。定义由调用方提供，读取、计算和 φ 不在这里展开。</summary>
    public static (Use Source, Expr? Definition)? CopySource(Use input, Func<Use, Expr?> definition)
    {
        var width = input.Width;
        HashSet<Variable>? seen = null;
        while (input.Width == width && input.Variable.Width == width && input.Variable.Version >= 0)
        {
            var value = definition(input);
            if (value is not Use copy)
                return value is null || value.Width == width ? (input, value) : null;
            if (!(seen ??= []).Add(input.Variable)) return null;
            input = copy;
        }
        return null;
    }

    // 仅用于比较 SSA 定义；按实际使用位宽截断，允许调用者保留指定读取的 SSA 身份。
    public static Expr Expand(Expr expr, IReadOnlyDictionary<Variable, Expr> definitions, int depth, Variable? preserve = null, Variable? second = null) =>
        depth == 0 ? expr : Fold.Simplify(Map(expr, e =>
            e is Use use && use.Variable != preserve && use.Variable != second && definitions.TryGetValue(use.Variable, out var value)
                ? use.FromDefinition(Expand(value, definitions, depth - 1, preserve, second)) : null));

    /// <summary>自顶向下重写：f 返回非 null 时用其结果替换该节点（不再深入）。</summary>
    public static Expr Map(Expr expr, Func<Expr, Expr?> f)
    {
        if (f(expr) is { } replaced) return replaced;
        switch (expr)
        {
            case Binary b:
                {
                    var l = Map(b.Left, f); var r = Map(b.Right, f);
                    return ReferenceEquals(l, b.Left) && ReferenceEquals(r, b.Right) ? b : b with { Left = l, Right = r };
                }
            case Unary u:
                {
                    var o = Map(u.Operand, f);
                    return ReferenceEquals(o, u.Operand) ? u : u with { Operand = o };
                }
            case Convert c:
                {
                    var o = Map(c.Operand, f);
                    return ReferenceEquals(o, c.Operand) ? c : c with { Operand = o };
                }
            case Compare c:
                {
                    var l = Map(c.Left, f); var r = Map(c.Right, f);
                    return ReferenceEquals(l, c.Left) && ReferenceEquals(r, c.Right) ? c : c with { Left = l, Right = r };
                }
            case Select s:
                {
                    var c = Map(s.Condition, f); var t = Map(s.True, f); var e = Map(s.False, f);
                    return ReferenceEquals(c, s.Condition) && ReferenceEquals(t, s.True) && ReferenceEquals(e, s.False) ? s : s with { Condition = c, True = t, False = e };
                }
            case Logical l:
                {
                    var a = Map(l.Left, f); var b = Map(l.Right, f);
                    return ReferenceEquals(a, l.Left) && ReferenceEquals(b, l.Right) ? l : l with { Left = a, Right = b };
                }
            case Not n:
                {
                    var o = Map(n.Operand, f);
                    return ReferenceEquals(o, n.Operand) ? n : n with { Operand = o };
                }
            case Extract e:
                {
                    var o = Map(e.Operand, f);
                    return ReferenceEquals(o, e.Operand) ? e : e with { Operand = o };
                }
            case Insert i:
                {
                    var b = Map(i.Base, f); var v = Map(i.Value, f);
                    return ReferenceEquals(b, i.Base) && ReferenceEquals(v, i.Value) ? i : new Insert(b, v, i.Low);
                }
            case Load l:
                {
                    var a = Map(l.Address, f);
                    return ReferenceEquals(a, l.Address) ? l : l with { Address = a };
                }
            case Flags fl:
                {
                    var l = Map(fl.Left, f); var r = fl.Right is null ? null : Map(fl.Right, f);
                    return ReferenceEquals(l, fl.Left) && ReferenceEquals(r, fl.Right) ? fl : fl with { Left = l, Right = r };
                }
            case TestFlags t:
                {
                    var o = Map(t.FlagsValue, f);
                    return ReferenceEquals(o, t.FlagsValue) ? t : t with { FlagsValue = o };
                }
            case ConditionalFlags c:
                {
                    var a = Map(c.Condition, f); var b = Map(c.Taken, f);
                    return ReferenceEquals(a, c.Condition) && ReferenceEquals(b, c.Taken) ? c : c with { Condition = a, Taken = b };
                }
            case MergeFlags m:
                {
                    var a = Map(m.BaseFlags, f); var b = Map(m.NewFlags, f);
                    return ReferenceEquals(a, m.BaseFlags) && ReferenceEquals(b, m.NewFlags) ? m : m with { BaseFlags = a, NewFlags = b };
                }
            case ExplicitFlags ef:
                {
                    var n = Map(ef.Neg, f); var z = Map(ef.Zero, f); var c = Map(ef.Carry, f); var v = Map(ef.Overflow, f); var p = Map(ef.Parity, f);
                    return ReferenceEquals(n, ef.Neg) && ReferenceEquals(z, ef.Zero) && ReferenceEquals(c, ef.Carry) && ReferenceEquals(v, ef.Overflow) && ReferenceEquals(p, ef.Parity)
                        ? ef : new ExplicitFlags(n, z, c, v, p);
                }
            case Intrinsic i:
                {
                    var args = MapItems(i.Arguments, f, static (a, rewrite) => Map(a, rewrite));
                    return ReferenceEquals(args, i.Arguments) ? i : i with { Arguments = args };
                }
            default:
                return expr;
        }
    }

    public static IEnumerable<Expr> Children(Expr expr) => expr switch
    {
        Binary b => [b.Left, b.Right],
        Unary u => [u.Operand],
        Convert c => [c.Operand],
        Compare c => [c.Left, c.Right],
        Select s => [s.Condition, s.True, s.False],
        Logical l => [l.Left, l.Right],
        Not n => [n.Operand],
        Extract e => [e.Operand],
        Insert i => [i.Base, i.Value],
        Load l => [l.Address],
        Flags f => f.Right is null ? [f.Left] : [f.Left, f.Right],
        TestFlags t => [t.FlagsValue],
        ConditionalFlags c => [c.Condition, c.Taken],
        MergeFlags m => [m.BaseFlags, m.NewFlags],
        ExplicitFlags ef => [ef.Neg, ef.Zero, ef.Carry, ef.Overflow, ef.Parity],
        Intrinsic i => i.Arguments,
        _ => [],
    };

    // 只在从几个等值表达式中挑一个作为后续来源时使用。实体相同，不能代替物理观察相同。
    public static bool SameSource(Expr left, Expr right)
    {
        if (ReferenceEquals(left, right)) return true;
        if (left != right) return false;
        if (left is Symbol a && right is Symbol b) return a.SameObservation(b);
        if (left is Const or Use or FrameAddress) return true;
        // 表达式结构已相等，两个先序遍历中的符号逐一对应。
        return Walk(left).OfType<Symbol>().Zip(Walk(right).OfType<Symbol>()).All(p => p.First.SameObservation(p.Second));
    }

    /// <summary>先序枚举所有子节点（含自身）。</summary>
    public static IEnumerable<Expr> Walk(Expr expr)
    {
        var stack = new Stack<Expr>();
        stack.Push(expr);
        while (stack.Count > 0)
        {
            var e = stack.Pop();
            yield return e;
            foreach (var child in Children(e)) stack.Push(child);
        }
    }

    /// <summary>语句直接包含的表达式。</summary>
    public static IEnumerable<Expr> Operands(Stmt stmt) => stmt switch
    {
        Assign a => [a.Value],
        Define d => [d.Value],
        Store s => [s.Target, s.Value],
        OrderedAccess m => m.Stored is { } v ? [m.Pointer, v] : [m.Pointer],
        Call c => c.Operands(),
        Branch b => [b.Condition],
        IndirectJump j => [j.Target],
        Return r => [.. r.Value is { } v ? new[] { v } : [], .. r.Pieces.Select(p => p.Value), .. r.Buffer is { } b ? new[] { b } : []],
        Rethrow { Exception: { } ex } => [ex],
        _ => [],
    };

    /// <summary>重写语句中的全部表达式（不改变定义目标）。</summary>
    public static Stmt MapOperands(Stmt stmt, Func<Expr, Expr> f)
    {
        switch (stmt)
        {
            case Assign a: { var v = f(a.Value); return ReferenceEquals(v, a.Value) ? a : a with { Value = v }; }
            case Define d: { var v = f(d.Value); return ReferenceEquals(v, d.Value) ? d : d with { Value = v }; }
            case OrderedAccess access:
                {
                    var pointer = f(access.Pointer);
                    var stored = access.Stored is { } value ? f(value) : null;
                    return ReferenceEquals(pointer, access.Pointer) && ReferenceEquals(stored, access.Stored)
                        ? access : access with { Pointer = pointer, Stored = stored };
                }
            case Store s:
                {
                    var t = f(s.Target); var v = f(s.Value);
                    return ReferenceEquals(t, s.Target) && ReferenceEquals(v, s.Value) ? s : s with { Target = t, Value = v };
                }
            case Call c:
                {
                    var t = f(c.Target);
                    var args = MapItems(c.Arguments, f, static (a, rewrite) => rewrite(a));
                    var receiver = c.DelegateReceiver is { } r ? f(r) : null;
                    var sp = c.StackPointer is { } p ? f(p) : null;
                    return ReferenceEquals(t, c.Target) && ReferenceEquals(receiver, c.DelegateReceiver) && ReferenceEquals(sp, c.StackPointer) && ReferenceEquals(args, c.Arguments)
                        ? c : c with { Target = t, Arguments = args, DelegateReceiver = receiver, StackPointer = sp };
                }
            case Branch b: { var v = f(b.Condition); return ReferenceEquals(v, b.Condition) ? b : b with { Condition = v }; }
            case IndirectJump j: { var v = f(j.Target); return ReferenceEquals(v, j.Target) ? j : j with { Target = v }; }
            case Return r:
                {
                    var v = r.Value is null ? null : f(r.Value);
                    var b = r.Buffer is null ? null : f(r.Buffer);
                    var pieces = MapItems(r.Pieces, f, static (piece, rewrite) =>
                    {
                        var value = rewrite(piece.Value);
                        return ReferenceEquals(value, piece.Value) ? piece : piece with { Value = value };
                    });
                    return ReferenceEquals(v, r.Value) && ReferenceEquals(b, r.Buffer) && ReferenceEquals(pieces, r.Pieces)
                        ? r : r with { Value = v, Buffer = b, Pieces = pieces };
                }
            case Rethrow { Exception: { } ex } rethrow:
                {
                    var v = f(ex);
                    return ReferenceEquals(v, ex) ? rethrow : rethrow with { Exception = v };
                }
            default: return stmt;
        }
    }
}

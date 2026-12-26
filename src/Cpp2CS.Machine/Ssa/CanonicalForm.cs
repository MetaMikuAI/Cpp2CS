using System.Numerics;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>
/// 腰上的唯一写法。两个前端把同一件事提升成不同的形状（比例下标写成乘法还是移位，装入常量时带不带扩展），在这里归成一种，
/// 之后的规则只认这一种，不再分别认各平台的写法。每一步只换写法，不改语义，也不看目标平台。
/// 随传播一起运行，所以每次清理之后仍然成立；<see cref="Violations"/> 列出还不合规的地方。
/// <list type="bullet">
/// <item>只由常量算出的整数就是常量，不留扩展与截断；128 位的零也是一个常量，写进零里的值是零扩展。</item>
/// <item>同一个值的倍数只写一次：x &lt;&lt; 3 而不是 x * 8，x * 24 而不是 (x + (x &lt;&lt; 1)) &lt;&lt; 3。倍数是 2 的幂时写左移，其余写乘法。
/// 减常量写成加，取负写成零减；常量不留在倍数里面，加法里的常量放在最外层：(x &lt;&lt; 3) + 32 而不是 (x + 4) &lt;&lt; 3。</item>
/// <item>算完再截断写成在窄的宽度上算。</item>
/// <item>比较的常量在右，有符号的界不带等号。</item>
/// <item>条件写成数值时是零扩展的一位，不写成 1 与 0 的选择；选择的条件在一对相反的写法里固定取一个。</item>
/// <item>低 8、16、32 位的掩码写成截断再扩展；整字节的位段写成取位段再扩展，到最高位为止的写成右移，其余的先移位再掩码。</item>
/// <item>没有循环左移；移位量不带多余的掩码与扩展。</item>
/// <item>寄存器的部分写不带着没有人读的旧值。有的指令集里 8、16 位写与标量浮点写保留寄存器其余的位，有的总是扩展到整个寄存器；
/// 其余的位没有人读时两者相同，写成零扩展。帧单元的部分写各平台相同，不动。</item>
/// <item>帧地址只写成入口 SP 加偏移。编译器按对齐把加法写成按位或，把向下对齐写成按位与，低四位由偏移和入口 SP 的余数算出。</item>
/// <item>没有定义的寄存器写进自己的帧不算写入。有的平台用一次压栈给局部腾地方，压的是入口时没有意义的寄存器；有的直接移动栈指针。</item>
/// </list>
/// </summary>
public static class CanonicalForm
{
    /// <summary>
    /// 表达式与部分写都改成规范写法，返回是否有改动。传播和每次清理都会调用，多数时候函数没有变：看过的语句按身份记下，
    /// 整个函数没有变过就不再看，有变化时只看新的语句。部分写要对整个函数求被读取的位，只在 first 与表达式都不再变时做：
    /// 头一轮写入的值还是单个变量，改成零扩展之后搬得到使用处，留到最后就搬不动了。
    /// </summary>
    internal static bool Run(MachineFunction function, bool first)
    {
        var known = function.Settled?.Statements;
        var count = function.Blocks.Sum(b => b.Statements.Count);
        if (known is not null && known.Count == count && function.Settled!.Value.Removed == function.Dead.Count
            && function.Blocks.All(b => b.Statements.All(known.Contains))) return false;
        var changed = Expressions(function, known);
        if (first || !changed) changed |= PartialWrites(function);
        if (changed) return true;
        function.Settled = (new(function.Blocks.SelectMany(b => b.Statements), ReferenceEqualityComparer.Instance), function.Dead.Count);
        return false;
    }

    /// <summary>
    /// 入口块里把没有定义的寄存器写进自己的帧：删去。调用会破坏、又不用来传实参的寄存器，入口时没有定义（返回地址除外）。
    /// 需要调用约定，所以只在提升时做一次，不随传播重复。
    /// </summary>
    internal static void DropUndefinedSpills(MachineFunction function, CallingConvention convention)
    {
        var undefined = convention.Clobbered.Except([.. convention.IntegerArguments, .. convention.FloatArguments]).ToHashSet();
        if (convention.IndirectResult is { } buffer) undefined.Remove(buffer);
        if (convention.ReturnLink is { } link) undefined.Remove(link);
        function.EntryBlock.Statements.RemoveAll(s => s is Store { Target: FrameAddress { Offset: < 0 }, Value: Use { Variable: { Version: 0, Storage: var source } } } && undefined.Contains(source));
    }

    /// <summary>
    /// 旧值没有人读的部分写换成零扩展。只看寄存器：帧单元里的旧值是另一次写入的内容，追溯槽里放着什么时要看到它。
    /// 整个没有人读的定义不改，它随后被删去，删去的记录里是原来写入的值。
    /// </summary>
    private static bool PartialWrites(MachineFunction function)
    {
        if (!function.Blocks.Any(b => b.Statements.Any(s => s is Define { Value: Insert }))) return false;
        var observed = ObservedBits.Of(function);
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Define { Value: Insert part } define && Register(define) && observed.Mask(define.Target) is var mask && mask != 0 && Trimmed(part, mask) is { } value)
                {
                    block.Statements[i] = define with { Value = value };
                    changed = true;
                }
        return changed;
    }

    private static bool Register(Define define) => define.Target.Storage.Bank != Bank.Local;

    /// <summary>只要 mask 这些位时，部分写的更简单写法；旧值与新值都有人读时为 null。</summary>
    private static Expr? Trimmed(Insert part, UInt128 mask)
    {
        if (part.Width > 128 || part.Low < 0 || part.Value.Width <= 0 || part.Low + part.Value.Width > part.Width) return null;
        var replaced = ObservedBits.All(part.Value.Width) << part.Low;
        if ((mask & replaced) == 0) return part.Base;
        var rest = mask & ~replaced;
        if (rest != 0) return part.Base is Insert inner && Trimmed(inner, rest) is { } kept ? new Insert(kept, part.Value, part.Low) : null;
        if (part.Low == 0) return Fold.Convert(ConvKind.ZeroExtend, part.Value, part.Width);
        var zero = Fold.Convert(ConvKind.ZeroExtend, Expr.C(0, 64), part.Width);
        return part.Base == zero ? null : new Insert(zero, part.Value, part.Low);
    }

    /// <summary>各语句的表达式改成规范写法，返回是否有改动。</summary>
    private static bool Expressions(MachineFunction function, HashSet<Stmt>? known)
    {
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                if (known is not null && known.Contains(statement)) continue;
                var rewritten = ExprMap.MapOperands(statement, e => Regular(e, function.EntryStackRemainder) ? e : Of(e, function.EntryStackRemainder));
                if (ReferenceEquals(rewritten, statement)) continue;
                block.Statements[i] = rewritten;
                changed = true;
            }
        return changed;
    }

    /// <summary>整个表达式已经是规范写法。</summary>
    private static bool Regular(Expr e, int? entry)
    {
        if (Rewrite(e, entry) is not null) return false;
        switch (e)
        {
            case Use or Const or FrameAddress or Symbol: return true;
            case Binary b: return Regular(b.Left, entry) && Regular(b.Right, entry);
            case Ir.Convert c: return Regular(c.Operand, entry);
            case Load l: return Regular(l.Address, entry);
            default:
                foreach (var child in ExprMap.Children(e))
                    if (!Regular(child, entry)) return false;
                return true;
        }
    }

    /// <summary>表达式的规范写法，自下而上。entry 是入口 SP 除以 16 的余数，不知道时为 null。</summary>
    public static Expr Of(Expr expr, int? entry = null)
    {
        var result = ExprMap.Map(expr, e => ReferenceEquals(e, expr) ? null : Of(e, entry));
        return Rewrite(result, entry) is { } next ? Of(next, entry) : result;
    }

    /// <summary>这一层还不是规范写法时给出改写，子表达式不看。</summary>
    private static Expr? Rewrite(Expr e, int? entry)
    {
        switch (e)
        {
            // 只动低四位的按位运算：地址的低四位是 (入口 SP 的余数 + 偏移) 除以 16 的余数。
            case Binary { Op: BinOp.Or, Width: 64, Left: FrameAddress frame, Right: Const { Value: < 16 } set } when Low(frame) is { } low:
                return new FrameAddress(frame.Offset + (low | (int)set.Value) - low);
            case Binary { Op: BinOp.And, Width: 64, Left: FrameAddress frame, Right: Const { Value: >= unchecked((ulong)-16L) } kept } when Low(frame) is { } low:
                return new FrameAddress(frame.Offset + (low & (int)(kept.Value & 15)) - low);
            case Binary { Op: BinOp.And, Width: 64, Left: FrameAddress frame, Right: Const { Value: < 16 } tested } when Low(frame) is { } low:
                return Expr.C((ulong)low & tested.Value, 64);
            case Ir.Convert { Kind: ConvKind.ZeroExtend, Operand: Const, Width: <= 128 } or Ir.Convert { Kind: ConvKind.SignExtend or ConvKind.Truncate, Operand: Const, Width: <= 64 }:
                return Fold.Convert(((Ir.Convert)e).Kind, ((Ir.Convert)e).Operand, e.Width);
            // 浮点的零由整数零搬过去，两边的位都是零。
            case Ir.Convert { Kind: ConvKind.Bitcast, Operand: Const { Value: 0 } zero } moved when zero.Width == moved.Width:
                return zero;
            case Insert { Base: Const { Value: 0 }, Value: Const { Value: 0 } } zeros:
                return zeros.Base;
            case Insert { Base: Const { Value: 0 }, Low: 0 } widened when widened.Value.Width < widened.Width:
                return Fold.Convert(ConvKind.ZeroExtend, widened.Value, widened.Width);
            case Ir.Convert conversion:
                return Conversion(conversion);
            case Binary { Op: BinOp.And, Width: <= 64 } masked when Masked(masked) is { } narrow:
                return narrow;
            case Binary { Op: BinOp.AShr or BinOp.LShr, Width: 32 or 64, Right: Const } moved when Moved(moved) is { } field:
                return field;
            case Binary { Op: BinOp.Rol } left:
                return new Binary(BinOp.Ror, left.Left, Fold.Binary(BinOp.Sub, Expr.C(0, left.Right.Width), left.Right, left.Right.Width), left.Width);
            case Binary { Op: BinOp.Ror, Right: Const by } right when by.Value >= (ulong)right.Width:
                return new Binary(BinOp.Ror, right.Left, Expr.C(by.Value % (ulong)right.Width, by.Width), right.Width);
            case Binary { Op: BinOp.AShr or BinOp.LShr or BinOp.Shl or BinOp.Ror, Width: 32 or 64, Right: not Const } shift when Amount(shift.Right, shift.Width) is var amount && amount != shift.Right:
                return new Binary(shift.Op, shift.Left, amount, shift.Width);
            case Select choice:
                return Choice(choice);
            case Binary { Op: BinOp.Or or BinOp.And or BinOp.Xor or BinOp.Add or BinOp.Sub, Width: <= 64 } combined when Combined(combined) is { } decided:
                return decided;
            case Compare compare:
                return Comparison(compare);
            case Unary { Op: UnOp.Neg, Width: <= 64 } negated:
                return Fold.Binary(BinOp.Sub, Expr.C(0, negated.Width), negated.Operand, negated.Width);
            case Binary { Op: BinOp.Sub, Left: not Const, Right: Const by, Width: <= 64 } lowered:
                return Fold.Binary(BinOp.Add, lowered.Left, Expr.C(0 - by.Value, lowered.Width), lowered.Width);
            // 常量提到倍数之外，放在一串加法的最外层：(x + 4) << 3 就是 (x << 3) + 32。
            case Binary { Op: BinOp.Mul or BinOp.Shl, Width: <= 64 } scaled when Multiple(scaled) is (Binary { Op: BinOp.Add, Right: Const inner } sum, var times) && times != 1:
                return Fold.Binary(BinOp.Add, Times(sum.Left, times, scaled.Width), Expr.C(inner.Value * times, scaled.Width), scaled.Width);
            case Binary { Op: BinOp.Add, Width: <= 64, Left: Binary { Op: BinOp.Add, Right: Const near } first, Right: Const far } outer:
                return Fold.Binary(BinOp.Add, first.Left, Expr.C(near.Value + far.Value, outer.Width), outer.Width);
            case Binary { Op: BinOp.Add, Width: <= 64, Left: Binary { Op: BinOp.Add, Right: Const near } first, Right: not Const } outer:
                return Fold.Binary(BinOp.Add, Fold.Binary(BinOp.Add, first.Left, outer.Right, outer.Width), near, outer.Width);
            case Binary { Op: BinOp.Add, Width: <= 64, Left: not Const, Right: Binary { Op: BinOp.Add, Right: Const far } second } outer:
                return Fold.Binary(BinOp.Add, Fold.Binary(BinOp.Add, outer.Left, second.Left, outer.Width), far, outer.Width);
            case Binary { Op: BinOp.AShr, Right: Const, Left: Binary { Op: BinOp.Add } } extended when Fold.Binary(extended.Op, extended.Left, extended.Right, extended.Width) is var index && index != extended:
                return index;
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

        int? Low(FrameAddress frame) => entry is { } remainder ? (int)((frame.Offset + remainder) & 15) : null;
    }

    /// <summary>
    /// 位段的写法：整字节的写成取位段再扩展，到最高位为止的写成右移，其余的先移位再掩码。浮点转换从无符号数出发时不经更宽的有符号数。
    /// </summary>
    private static Expr? Conversion(Ir.Convert e) => e switch
    {
        { Kind: ConvKind.ZeroExtend, Operand: Ir.Convert { Kind: ConvKind.ZeroExtend } inner } => Fold.Convert(ConvKind.ZeroExtend, inner.Operand, e.Width),
        { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend, Operand: Extract { Low: > 0 } field, Width: 32 or 64 } when field.Operand.Width == e.Width && field.Low + field.Width == e.Width =>
            new Binary(e.Kind == ConvKind.ZeroExtend ? BinOp.LShr : BinOp.AShr, field.Operand, Expr.C((ulong)field.Low, e.Width), e.Width),
        { Kind: ConvKind.ZeroExtend, Operand: Extract { Low: > 0, Width: not (8 or 16 or 32) } field, Width: <= 64 } => Fold.ScalarExtract(field, e.Width),
        { Kind: ConvKind.SignExtend, Operand: Extract { Low: > 0, Width: not (8 or 16 or 32) } field, Width: 32 or 64 } when field.Operand.Width == e.Width =>
            new Binary(BinOp.AShr, new Binary(BinOp.Shl, field.Operand, Expr.C((ulong)(e.Width - field.Low - field.Width), e.Width), e.Width), Expr.C((ulong)(e.Width - field.Width), e.Width), e.Width),
        { Kind: ConvKind.Truncate, Operand: Binary { Op: BinOp.LShr, Width: <= 64, Right: Const { Value: > 0 } by } shifted, Width: 8 or 16 or 32 } when by.Value < (ulong)shifted.Width && by.Value + (ulong)e.Width <= (ulong)shifted.Width =>
            Fold.Extract(shifted.Left, (int)by.Value, e.Width),
        { Kind: ConvKind.Truncate, Operand: Binary { Width: <= 64 } or Unary { Op: UnOp.Not, Width: <= 64 } } => Narrow(e.Operand, e.Width),
        { Kind: ConvKind.SIntToFloat, Operand: Ir.Convert { Kind: ConvKind.ZeroExtend, Operand.Width: 32 } positive } => e with { Kind = ConvKind.UIntToFloat, Operand = positive.Operand },
        _ => null,
    };

    /// <summary>只留低 8、16、32 位的掩码写成截断再零扩展；掩码盖住全部有效位时没有作用。</summary>
    private static Expr? Masked(Binary e)
    {
        if (e.Right is not Const mask) return null;
        if (e.Left is Ir.Convert { Kind: ConvKind.ZeroExtend } known && known.Operand.Width < 64 && (mask.Value & Expr.Mask(known.Operand.Width)) == Expr.Mask(known.Operand.Width)) return known;
        if (e.Left is Binary { Op: BinOp.LShr, Right: Const { Value: > 0 } by } top && by.Value < (ulong)e.Width && (mask.Value & (Expr.Mask(e.Width) >> (int)by.Value)) == Expr.Mask(e.Width) >> (int)by.Value) return top;
        foreach (var width in (int[])[8, 16, 32])
            if (width < e.Width && mask.Value == Expr.Mask(width)) return Fold.Convert(ConvKind.ZeroExtend, Fold.Convert(ConvKind.Truncate, e.Left, width), e.Width);
        return e is { Left: Unary { Op: UnOp.Not } inverted, Right: Const { Value: 1 } }
            ? new Ir.Convert(ConvKind.ZeroExtend, new Compare(Cond.Eq, new Binary(BinOp.And, inverted.Operand, mask, e.Width), Expr.C(0, e.Width)), e.Width) : null;
    }

    /// <summary>先左移再右移是取一段再扩展。</summary>
    private static Expr? Moved(Binary e)
    {
        if (e.Right is not Const right || right.Value >= (ulong)e.Width || e.Left is not Binary { Op: BinOp.Shl, Right: Const left } raised || left.Value >= (ulong)e.Width) return null;
        var kind = e.Op == BinOp.AShr ? ConvKind.SignExtend : ConvKind.ZeroExtend;
        if (right.Value > left.Value)
            return e.Op == BinOp.AShr && e.Width - (int)right.Value is not (8 or 16 or 32) ? null
                : new Ir.Convert(kind, Fold.Extract(raised.Left, (int)(right.Value - left.Value), e.Width - (int)right.Value), e.Width);
        var kept = e.Width - (int)left.Value;
        return kept is 8 or 16 or 32 ? Fold.Binary(BinOp.Shl, Fold.Convert(kind, Fold.Convert(ConvKind.Truncate, raised.Left, kept), e.Width), Expr.C(left.Value - right.Value, e.Width), e.Width) : null;
    }

    /// <summary>
    /// 算完再截断写成在窄的宽度上算：加减乘、按位运算和左移的低位只取决于操作数的低位。
    /// 有的编译器用 64 位的取址指令算 32 位的式子，有的直接在 32 位上算。有一处不是这几种就不改。
    /// </summary>
    private static Expr? Narrow(Expr e, int width) => e switch
    {
        Const or Use or Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate } => Fold.Convert(ConvKind.Truncate, e, width),
        Binary { Op: BinOp.Shl, Right: Const by } shift when by.Value < (ulong)width => Narrow(shift.Left, width) is { } raised ? Fold.Binary(BinOp.Shl, raised, Expr.C(by.Value, width), width) : null,
        Binary { Op: BinOp.Add or BinOp.Sub or BinOp.Mul or BinOp.And or BinOp.Or or BinOp.Xor } both => Narrow(both.Left, width) is { } left && Narrow(both.Right, width) is { } right ? Fold.Binary(both.Op, left, right, width) : null,
        Unary { Op: UnOp.Not } one => Narrow(one.Operand, width) is { } operand ? Fold.Unary(one.Op, operand, width) : null,
        _ => null,
    };

    /// <summary>移位量只看低 5 或 6 位，机器自己会截断：不带多余的掩码与扩展，宽度与被移的值相同。</summary>
    private static Expr Amount(Expr value, int width)
    {
        var bits = BitOperations.Log2((uint)width);
        while (true)
            if (value is Binary { Op: BinOp.And, Right: Const mask } masked && (mask.Value & Expr.Mask(bits)) == Expr.Mask(bits)) value = masked.Left;
            else if (value is Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate } resized && resized.Operand.Width >= bits && resized.Operand.Width <= 64) value = resized.Operand;
            else break;
        if (value is Binary { Op: BinOp.Sub, Left: Const { Value: 0 } } negated && negated.Width >= bits) return new Binary(BinOp.Sub, Expr.C(0, width), Amount(negated.Right, width), width);
        if (value is Use use && use.Width < width && use.Variable.Width >= width) return use with { Width = width };
        return Fold.Convert(value.Width > width ? ConvKind.Truncate : ConvKind.ZeroExtend, value, width);
    }

    private static bool Pure(Expr e) => !ExprMap.Walk(e).Any(x => x is Load or Intrinsic or Unknown);

    /// <summary>零扩展的 1 位条件：比较写成数值时只有这一种写法。</summary>
    private static bool Boolean(Expr e) => e is Ir.Convert { Kind: ConvKind.ZeroExtend, Operand.Width: 1 };

    /// <summary>选择：两侧是 1 和 0 时就是条件本身；其余的，条件取一对相反写法里固定的那一个。</summary>
    private static Expr? Choice(Select e)
    {
        if (e.Width is > 1 and <= 64 && e is { True: Const yes, False: Const no } && (yes.Value, no.Value) is (1, 0) or (0, 1))
            return new Ir.Convert(ConvKind.ZeroExtend, yes.Value == 1 ? e.Condition : Fold.Not(e.Condition), e.Width);
        return e.Condition is Not or Compare { Cond: Cond.Ne or Cond.Sge or Cond.Sle or Cond.Uge or Cond.Ule or Cond.FNe or Cond.FUne or Cond.FUge or Cond.FUgt or Cond.FUle or Cond.FUlt or Cond.FOrdered }
            ? new Select(Fold.Not(e.Condition), e.False, e.True, e.Width) : null;
    }

    /// <summary>数值形式的条件之间、条件与常量之间的运算。</summary>
    private static Expr? Combined(Binary e) => e switch
    {
        { Op: BinOp.And, Left: Select { True: Const yes, False: Const no } choice, Right: Const mask } => new Select(choice.Condition, Expr.C(yes.Value & mask.Value, e.Width), Expr.C(no.Value & mask.Value, e.Width), e.Width),
        { Op: BinOp.And or BinOp.Or } when Boolean(e.Left) && Boolean(e.Right) && Pure(e.Right) =>
            new Ir.Convert(ConvKind.ZeroExtend, Fold.Logical(e.Op == BinOp.And, ((Ir.Convert)e.Left).Operand, ((Ir.Convert)e.Right).Operand), e.Width),
        { Op: BinOp.Xor, Right: Const { Value: 1 } } when Boolean(e.Left) => new Ir.Convert(ConvKind.ZeroExtend, Fold.Not(((Ir.Convert)e.Left).Operand), e.Width),
        { Op: BinOp.Sub, Left: Const { Value: 0 } } when Boolean(e.Right) => new Select(((Ir.Convert)e.Right).Operand, Expr.C(ulong.MaxValue, e.Width), Expr.C(0, e.Width), e.Width),
        // 只在 32 位上：64 位的多半是常量表的地址加下标，留给认表的规则。
        { Op: BinOp.Add or BinOp.Sub, Width: 32, Right: Const by } when Multiple(e.Left) is var (value, factor) && Boolean(value) && ((Ir.Convert)value).Operand is var condition =>
            new Select(condition, Expr.C(e.Op == BinOp.Add ? factor + by.Value : factor - by.Value, 32), Expr.C(e.Op == BinOp.Add ? by.Value : 0 - by.Value, 32), 32),
        _ => null,
    };

    /// <summary>
    /// 比较：常量在右；有符号的界写成不带等号的一侧（x &gt; 4 而不是 x &gt;= 5），界在 0 上时写 0；
    /// 数值形式的条件与常量比较就是那个条件，单独一位的测试写成与掩码比较，最高位的测试就是与 0 比大小。
    /// </summary>
    private static Expr? Comparison(Compare e)
    {
        if (e.Left is Const && e.Right is not Const) return Fold.Mirror(e.Cond) is { } mirrored ? new Compare(mirrored, e.Right, e.Left) : null;
        if (e.Right is not Const bound || e.Left is Const || e.Left.Width > 64) return null;
        Expr With(Cond cond, long value) => new Compare(cond, e.Left, Expr.C((ulong)value, bound.Width));
        var smallest = -1L << (bound.Width - 1);
        switch (e.Cond)
        {
            case Cond.Sle when bound.Signed != 0 && bound.Signed != ~smallest: return With(Cond.Slt, bound.Signed + 1);
            case Cond.Slt when bound.Signed == 1: return With(Cond.Sle, 0);
            case Cond.Sge when bound.Signed != 0 && bound.Signed != smallest: return With(Cond.Sgt, bound.Signed - 1);
            case Cond.Sgt when bound.Signed == -1: return With(Cond.Sge, 0);
        }
        if (e.Cond is not (Cond.Eq or Cond.Ne)) return null;
        var equal = e.Cond == Cond.Eq;
        return e.Left switch
        {
            Ir.Convert { Kind: ConvKind.ZeroExtend, Operand.Width: 1 } condition when bound.Value <= 1 => bound.Value == 1 == equal ? condition.Operand : Fold.Not(condition.Operand),
            Select { True: Const yes, False: Const no } choice when yes != no && (bound.Value == yes.Value || bound.Value == no.Value) =>
                bound.Value == yes.Value == equal ? choice.Condition : Fold.Not(choice.Condition),
            Binary { Op: BinOp.And, Right: Const sign } tested when bound.Value == 0 && sign.Value == 1UL << (tested.Width - 1) =>
                new Compare(equal ? Cond.Sge : Cond.Slt, tested.Left, Expr.C(0, tested.Width)),
            Binary { Op: BinOp.And, Left: Use { Width: < 32, Variable.Width: >= 32 } part, Right: Const mask } =>
                new Compare(e.Cond, new Binary(BinOp.And, part with { Width = 32 }, Expr.C(mask.Value, 32), 32), Expr.C(bound.Value, 32)),
            Binary { Op: BinOp.And, Left: Binary { Op: BinOp.LShr, Right: Const by } bit, Right: Const { Value: 1 } } when bound.Value <= 1 && by.Value < (ulong)bit.Width =>
                new Compare(bound.Value == 0 == equal ? Cond.Eq : Cond.Ne, new Binary(BinOp.And, bit.Left, Expr.C(1UL << (int)by.Value, bit.Width), bit.Width), Expr.C(0, bit.Width)),
            _ => null,
        };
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
                if (Rewrite(e, function.EntryStackRemainder) is { } expected) found.Add($"0x{statement.Address:x} {e} 应写成 {expected}");
        var observed = ObservedBits.Of(function);
        foreach (var define in function.Blocks.SelectMany(b => b.Statements).OfType<Define>())
            if (define.Value is Insert part && Register(define) && observed.Mask(define.Target) is var mask && mask != 0 && Trimmed(part, mask) is { } trimmed)
                found.Add($"0x{define.Address:x} {part} 带着没有人读的位，应写成 {trimmed}");
        return found;
    }
}

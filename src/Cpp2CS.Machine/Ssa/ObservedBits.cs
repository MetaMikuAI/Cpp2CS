using System.Numerics;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>
/// 每个变量有哪些位被读取，沿正常与异常的全部块反向求出。部分写、移位、掩码与截断只让读到的那些位继续往回要；
/// 拿不准的表达式按全宽读取。宽度不明（0 或超出 128 位）的变量总是全宽。
/// 帧单元的赋值总是整个读取它的值，赋值已经删去也一样：程序不一定再读那个单元，但追溯槽里放着什么时要看到当时写进去的整个值。
/// </summary>
public sealed class ObservedBits
{
    private readonly Dictionary<Variable, Stmt> definitions = [];
    private readonly Dictionary<Variable, UInt128> masks = [];
    private readonly HashSet<Variable> wide = [];
    private readonly Stack<Variable> work = new();
    private readonly HashSet<Variable> queued = [];
    /// <summary>超出 128 位的表达式里也逐层算到各个操作数；否则其中的变量都按全宽。</summary>
    private readonly bool stepwise;

    public static ObservedBits Of(MachineFunction function) => new(function, null);

    /// <summary>
    /// 由调用方说明各条语句读取操作数的多少低位，说不清的（null）按操作数全宽。赋值和 φ 只往回传，已经删去的赋值不算。
    /// 结构体的单元可以超出 128 位，写进其中一个字段的值仍只算写进去的那几位。
    /// </summary>
    public static ObservedBits Of(MachineFunction function, Func<Stmt, IEnumerable<(Expr Operand, int Bits)>?> reads) => new(function, reads);

    private ObservedBits(MachineFunction function, Func<Stmt, IEnumerable<(Expr Operand, int Bits)>?>? reads)
    {
        stepwise = reads is not null;
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements))
            if (statement is Define define) definitions.Add(define.Target, statement);
            else if (statement is Phi phi) definitions.Add(phi.Target, statement);
        foreach (var (_, removed) in function.Dead) definitions.TryAdd(removed.Target, removed);
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements).Concat(reads is null ? function.Dead.Select(d => d.Define) : []))
            if (statement is not (Define or Phi) && reads?.Invoke(statement) is { } known) Add(known);
            else if (statement is not (Define { Target.Storage.Bank: not Bank.Local } or Phi) && (reads is null || statement is not Define))
                foreach (var operand in ExprMap.Operands(statement)) Read(operand, All(operand.Width));
        Propagate();
    }

    /// <summary>补上另外几处读取。</summary>
    public void Observe(IEnumerable<(Expr Operand, int Bits)> reads)
    {
        Add(reads);
        Propagate();
    }

    private void Add(IEnumerable<(Expr Operand, int Bits)> reads)
    {
        foreach (var (operand, bits) in reads) Read(operand, All(Math.Min(bits, operand.Width)));
    }

    private void Propagate()
    {
        while (work.TryPop(out var variable))
        {
            queued.Remove(variable);
            var mask = Mask(variable);
            if (definitions[variable] is Define { Value: var value }) Read(value, mask);
            else foreach (var source in ((Phi)definitions[variable]).Sources) Read(source, mask);
        }
    }

    /// <summary>被读取的位；没有人读时为 0。</summary>
    public UInt128 Mask(Variable variable) => wide.Contains(variable) ? UInt128.MaxValue : masks.GetValueOrDefault(variable);

    /// <summary>低 width 位；宽度不明时为全部。</summary>
    public static UInt128 All(int width) => width is <= 0 or >= 128 ? UInt128.MaxValue : (UInt128.One << width) - 1;

    /// <summary>进位、借位与乘法只从低位往高位传：读到第 n 位，操作数也只要到第 n 位。</summary>
    private static UInt128 Below(UInt128 mask) => All(128 - (int)UInt128.LeadingZeroCount(mask));

    private void Read(Variable variable, UInt128 mask)
    {
        if (mask == 0) return;
        if (variable.Width is <= 0 or > 128 ? !wide.Add(variable) : !Widen(variable, mask & All(variable.Width))) return;
        if (definitions.ContainsKey(variable) && queued.Add(variable)) work.Push(variable);
    }

    private bool Widen(Variable variable, UInt128 mask)
    {
        var known = masks.GetValueOrDefault(variable);
        if ((known | mask) == known) return false;
        masks[variable] = known | mask;
        return true;
    }

    private void Read(Expr e, UInt128 mask)
    {
        if (mask == 0) return;
        if (e.Width is <= 0 or > 128) { Whole(e); return; }
        switch (e)
        {
            case Use use: Read(use.Variable, mask & All(use.Width)); break;
            case Insert { Low: >= 0, Value.Width: > 0 } insert when insert.Low + insert.Value.Width <= insert.Width:
                var replaced = All(insert.Value.Width);
                Read(insert.Value, (mask >> insert.Low) & replaced);
                Read(insert.Base, mask & ~(replaced << insert.Low));
                break;
            case Extract { Low: >= 0 } part when part.Operand.Width is > 0 and <= 128 && part.Low + part.Width <= part.Operand.Width:
                Read(part.Operand, (mask & All(part.Width)) << part.Low);
                break;
            case Ir.Convert { Kind: ConvKind.Truncate } low: Read(low.Operand, mask & All(low.Width)); break;
            case Ir.Convert { Kind: ConvKind.ZeroExtend, Operand.Width: > 0 and <= 128 } wider: Read(wider.Operand, mask & All(wider.Operand.Width)); break;
            case Binary { Op: BinOp.And, Right: Const kept } and: Read(and.Left, mask & kept.Value); break;
            case Binary { Op: BinOp.Or, Right: Const set } or: Read(or.Left, mask & ~(UInt128)set.Value); break;
            case Binary { Op: BinOp.Shl, Right: Const by, Width: <= 64 } shl when by.Value < (ulong)shl.Width: Read(shl.Left, (mask & All(shl.Width)) >> (int)by.Value); break;
            case Binary { Op: BinOp.LShr, Right: Const by, Width: <= 64 } shr when by.Value < (ulong)shr.Width: Read(shr.Left, (mask << (int)by.Value) & All(shr.Width)); break;
            case Binary { Op: BinOp.And or BinOp.Or or BinOp.Xor } bitwise: Read(bitwise.Left, mask); Read(bitwise.Right, mask); break;
            case Binary { Op: BinOp.Add or BinOp.Sub or BinOp.Mul, Width: <= 64 } sum: Read(sum.Left, Below(mask)); Read(sum.Right, Below(mask)); break;
            case Unary { Op: UnOp.Not } not: Read(not.Operand, mask); break;
            case Select select: Read(select.Condition, All(select.Condition.Width)); Read(select.True, mask); Read(select.False, mask); break;
            default:
                foreach (var child in ExprMap.Children(e)) Read(child, All(child.Width));
                break;
        }
    }

    private void Whole(Expr e)
    {
        if (stepwise && e is not Use)
        {
            foreach (var child in ExprMap.Children(e)) Read(child, All(child.Width));
            return;
        }
        foreach (var use in ExprMap.Walk(e).OfType<Use>()) Read(use.Variable, All(use.Width));
    }
}

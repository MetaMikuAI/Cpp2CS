using Cpp2CS.Diagnostics;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Ssa;

/// <summary>
/// 核对腰上的不变量（docs/重构.md“腰”一节的编号）。只看有没有不该出现的写法，不调用归一的代码，归一漏掉的才看得见。
/// 提升之后必跑，违例只计数，不影响恢复；某一条在各平台的语料上归零之后，才让违例成为未恢复。
/// </summary>
public static class WaistCheck
{
    public static List<WaistViolation> Run(MachineFunction function)
    {
        var found = new List<WaistViolation>();
        var observed = ObservedBits.Of(function);
        var flagBlocks = new Dictionary<Variable, Block>();
        foreach (var block in function.Blocks)
            foreach (var define in block.Statements.OfType<Define>().Where(d => d.Target.Storage.Bank == Bank.Flags)) flagBlocks[define.Target] = block;
        foreach (var block in function.Blocks)
        {
            foreach (var statement in block.Statements)
            {
                void Report(int invariant, string shape, object text) => found.Add(new(invariant, shape, statement.Address, text.ToString()!));
                if (statement is Define { Value: Insert part, Target.Storage.Bank: not Bank.Local } define && Unread(part, observed.Mask(define.Target))) Report(2, "部分写带着没有人读的位", part);
                if (statement is Call { Kind: CallKind.Indirect or CallKind.TailIndirect, Target: not (Use or Const or Load { Address: Const }) } call) Report(3, "间接调用的目标不是变量", call.Target);
                if (statement is Phi { Target.Storage.Bank: Bank.Flags } merged) Report(4, "标志位跨块", merged);
                foreach (var e in ExprMap.Operands(statement).SelectMany(ExprMap.Walk))
                {
                    if (Arithmetic(e) is { } shape) Report(3, shape, e);
                    if (e is Binary { Op: BinOp.And or BinOp.Or, Left: FrameAddress, Right: Const bits } && (bits.Value < 16 || bits.Value >= unchecked((ulong)-16L))) Report(5, "栈地址按位运算", e);
                    if (e is Use { Variable: { Storage.Bank: Bank.Flags } flags } && flagBlocks.GetValueOrDefault(flags) != block) Report(4, "标志位跨块", e);
                }
            }
            if (block.Statements.LastOrDefault() is Branch branch)
                if (branch.Condition is Const) found.Add(new(4, "常量分支", branch.Address, branch.Condition.ToString()));
                else if (ControlFlow.Idle(block)) found.Add(new(4, "两侧都空的分支", branch.Address, branch.Condition.ToString()));
        }
        return found;
    }

    /// <summary>旧值里保留的位，或者写入的位，没有一位有人读。</summary>
    private static bool Unread(Insert part, UInt128 mask)
    {
        if (part.Width > 128 || part.Low < 0 || part.Low + part.Value.Width > part.Width) return false;
        var written = ObservedBits.All(part.Value.Width) << part.Low;
        return (mask & written) == 0 || (mask & ~written) == 0 && !IsZero(part.Base);
    }

    /// <summary>第 3 条：算式不该出现的写法。</summary>
    private static string? Arithmetic(Expr e) => e switch
    {
        Binary { Op: BinOp.Mul, Width: <= 64 } product when (product.Left as Const ?? product.Right as Const) is { } factor && System.Numerics.BitOperations.IsPow2(factor.Value) => "乘 2 的幂没有写成左移",
        Binary { Op: BinOp.Mul or BinOp.Shl, Width: <= 64, Left: Binary { Op: BinOp.Add, Right: Const }, Right: Const by } inner when inner.Op == BinOp.Mul || by.Value < (ulong)inner.Width => "倍数里面有常量",
        Binary { Op: BinOp.Sub, Right: Const, Width: <= 64 } => "减常量没有写成加",
        Unary { Op: UnOp.Neg, Width: <= 64 } => "取负没有写成零减",
        Select { True: Const yes, False: Const no, Width: > 1 and <= 64 } when (yes.Value, no.Value) is (1, 0) or (0, 1) => "条件写成了选择",
        Compare { Cond: Cond.Eq or Cond.Ne, Left: Binary { Op: BinOp.And, Width: <= 64, Right: Const sign } tested, Right: Const { Value: 0 } } when sign.Value == 1UL << (tested.Width - 1) => "符号位的测试没有写成与零比较",
        Binary { Op: BinOp.And, Right: Const { Value: 0xff or 0xffff or 0xffffffff } mask, Width: <= 64 } low when mask.Value != Expr.Mask(low.Width) => "低位掩码没有写成扩展",
        Binary { Op: BinOp.Rol } => "循环左移",
        Binary { Op: BinOp.Shl or BinOp.LShr or BinOp.AShr or BinOp.Ror, Width: 32 or 64, Right: Binary { Op: BinOp.And, Right: Const kept } } shift when (kept.Value & (ulong)(shift.Width - 1)) == (ulong)(shift.Width - 1) => "移位量带着多余的掩码",
        Binary { Op: BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem, Width: < 32 } => "8、16 位除法",
        Compare { Left: Const } => "比较的常量在左",
        Compare { Cond: Cond.Sle or Cond.Sge, Right: Const { Width: <= 64 } bound } compare when bound.Signed != 0 && bound.Signed != (compare.Cond == Cond.Sge ? -1L << (bound.Width - 1) : ~(-1L << (bound.Width - 1))) => "有符号的界带等号",
        Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate, Operand: Const, Width: <= 64 } => "常量没有折到底",
        { Width: 128 } when e is not Const && IsZero(e) => "宽零的另一种写法",
        _ => null,
    };

    private static bool IsZero(Expr e) => e switch
    {
        Const c => c.Value == 0,
        Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate or ConvKind.Bitcast } c => IsZero(c.Operand),
        Insert i => IsZero(i.Base) && IsZero(i.Value),
        Binary { Op: BinOp.Xor } same => same.Left == same.Right,
        Binary { Op: BinOp.And } both => IsZero(both.Left) || IsZero(both.Right),
        _ => false,
    };
}

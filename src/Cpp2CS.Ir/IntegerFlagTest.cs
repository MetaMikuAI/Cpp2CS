namespace Cpp2CS.Ir;

internal enum FlagSubject { Operands, Result, Clear, Set }

/// <summary>条件检查原来的两个操作数、定宽结果与零，或直接由已知标志决定。</summary>
internal readonly record struct IntegerFlagTest(FlagSubject Subject, Cond Condition = Cond.Eq)
{
    internal static BinOp ResultOperation(FlagKind producer) => producer switch
    {
        FlagKind.Add => BinOp.Add, FlagKind.Sub => BinOp.Sub, FlagKind.Logic => BinOp.And,
        _ => throw new ArgumentOutOfRangeException(nameof(producer)),
    };

    // 无符号条件按减法关系命名。逻辑指令清空进位：x86 CF 表示借位，ARM C 表示没有借位。
    internal static IntegerFlagTest? Of(FlagKind producer, FlagCondition code, bool carryIsBorrow = false)
    {
        if (producer is not (FlagKind.Add or FlagKind.Sub or FlagKind.Logic)
            || producer == FlagKind.Add && code is not (FlagCondition.Eq or FlagCondition.Ne or FlagCondition.Mi or FlagCondition.Pl)) return null;
        if (producer == FlagKind.Logic)
        {
            switch (code)
            {
                case FlagCondition.Vs: return new(FlagSubject.Clear);
                case FlagCondition.Vc: return new(FlagSubject.Set);
                case FlagCondition.Hs: return new(carryIsBorrow ? FlagSubject.Set : FlagSubject.Clear);
                case FlagCondition.Lo: return new(carryIsBorrow ? FlagSubject.Clear : FlagSubject.Set);
                case FlagCondition.Hi: return carryIsBorrow ? new(FlagSubject.Result, Cond.Ne) : new(FlagSubject.Clear);
                case FlagCondition.Ls: return carryIsBorrow ? new(FlagSubject.Result, Cond.Eq) : new(FlagSubject.Set);
            }
        }
        var subject = producer == FlagKind.Sub ? FlagSubject.Operands : FlagSubject.Result;
        return code switch
        {
            FlagCondition.Eq => new(subject, Cond.Eq), FlagCondition.Ne => new(subject, Cond.Ne),
            FlagCondition.Lt => new(subject, Cond.Slt), FlagCondition.Le => new(subject, Cond.Sle),
            FlagCondition.Gt => new(subject, Cond.Sgt), FlagCondition.Ge => new(subject, Cond.Sge),
            FlagCondition.Lo => new(subject, Cond.Ult), FlagCondition.Ls => new(subject, Cond.Ule),
            FlagCondition.Hi => new(subject, Cond.Ugt), FlagCondition.Hs => new(subject, Cond.Uge),
            FlagCondition.Mi => new(FlagSubject.Result, Cond.Slt), FlagCondition.Pl => new(FlagSubject.Result, Cond.Sge),
            _ => null,
        };
    }
}

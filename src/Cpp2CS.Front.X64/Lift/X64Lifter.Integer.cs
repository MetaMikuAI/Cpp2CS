using Cpp2CS.Ir;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using Storage = Cpp2CS.Ir.Storage;
using IcedOpKind = Iced.Intel.OpKind;

internal sealed partial class X64LiftEmitter
{
    private bool TryEmitInteger()
    {
        var m = ins.Mnemonic;
        // 拒绝任何非 GPR 寄存器（例如 XMM 交给 Vector，YMM/MMX/段寄存器退回 Opaque）
        for (var i = 0; i < ins.OpCount; i++)
        {
            if (ins.GetOpKind(i) == IcedOpKind.Register && !X64Registers.IsGpr(ins.GetOpRegister(i)))
                return false;
        }

        switch (m)
        {
            case Mnemonic.Mov:
                return TryOperandWidth(0, out var movW) && TryReadOperand(1, movW, out var movVal) && TryWriteOperand(0, movVal);

            case Mnemonic.Lea:
                if (!TryOperandWidth(0, out var leaW) || !TryAddressOffset(out var leaAddr)) return false;
                return TryWriteOperand(0, Resize(leaAddr, leaW));

            case Mnemonic.Movzx:
            case Mnemonic.Movsx:
            case Mnemonic.Movsxd:
                {
                    if (!TryOperandWidth(0, out var dstW) || !TryOperandWidth(1, out var srcW)) return false;
                    if (!TryReadOperand(1, srcW, out var srcVal)) return false;
                    return TryWriteOperand(0, Resize(srcVal, dstW, signed: m != Mnemonic.Movzx));
                }

            case Mnemonic.Cbw:
                return TryReadReg(Register.AL, out var al) && TryWriteReg(Register.AX, Resize(al, 16, signed: true));
            case Mnemonic.Cwde:
                return TryReadReg(Register.AX, out var ax) && TryWriteReg(Register.EAX, Resize(ax, 32, signed: true));
            case Mnemonic.Cdqe:
                return TryReadReg(Register.EAX, out var eax) && TryWriteReg(Register.RAX, Resize(eax, 64, signed: true));

            case Mnemonic.Cwd:
            case Mnemonic.Cdq:
            case Mnemonic.Cqo:
                {
                    var w = m == Mnemonic.Cwd ? 16 : m == Mnemonic.Cdq ? 32 : 64;
                    if (!TryReadReg(AccumulatorReg(w), out var acc)) return false;
                    var fill = Resize(SignBit(acc), w, signed: true);
                    return TryWriteReg(HighReg(w), fill);
                }

            case Mnemonic.Push:
            case Mnemonic.Pop:
                return TryEmitStack();

            case Mnemonic.Leave:
                {
                    // leave 等价于 mov rsp, rbp; pop rbp
                    var rbp = new Read(X64Registers.GprRbp, 64);
                    var savedRbp = SaveTemp(new Load(rbp, 64));
                    Emit(new Assign(pc, X64Registers.GprRsp, new Binary(BinOp.Add, rbp, C(8, 64), 64)));
                    Emit(new Assign(pc, X64Registers.GprRbp, savedRbp));
                    return true;
                }

            case Mnemonic.Add:
            case Mnemonic.Sub:
            case Mnemonic.Cmp:
            case Mnemonic.Test:
            case Mnemonic.And:
            case Mnemonic.Or:
            case Mnemonic.Xor:
            case Mnemonic.Inc:
            case Mnemonic.Dec:
            case Mnemonic.Neg:
                return TryEmitAlu();

            case Mnemonic.Adc:
            case Mnemonic.Sbb:
                return TryEmitWithCarry();

            case Mnemonic.Not:
                if (!TryOperandWidth(0, out var notW) || !TryPrepareReadModifyWrite(0, notW, out var notVal, out var writeNot))
                    return false;
                writeNot(new Unary(UnOp.Not, notVal, notW));
                return true;

            case Mnemonic.Shl:
            case Mnemonic.Sal:
            case Mnemonic.Shr:
            case Mnemonic.Sar:
                return TryEmitShift();

            case Mnemonic.Rol:
            case Mnemonic.Ror:
                return TryEmitRotate();

            case Mnemonic.Shld:
            case Mnemonic.Shrd:
                return TryEmitDoubleShift();

            case Mnemonic.Imul:
            case Mnemonic.Mul:
                return TryEmitMultiply();

            case Mnemonic.Div:
            case Mnemonic.Idiv:
                return TryEmitDivide();

            case Mnemonic.Xchg:
                return TryEmitXchg();

            case Mnemonic.Bswap:
                {
                    if (!TryOperandWidth(0, out var bsW) || bsW is not (32 or 64)) return false;
                    if (!TryReadOperand(0, bsW, out var bsVal)) return false;
                    return TryWriteOperand(0, new Unary(UnOp.Bswap, bsVal, bsW));
                }

            case Mnemonic.Bt:
            case Mnemonic.Bts:
            case Mnemonic.Btr:
            case Mnemonic.Btc:
                return TryEmitBitTest();

            case Mnemonic.Bsf:
            case Mnemonic.Bsr:
            case Mnemonic.Tzcnt:
            case Mnemonic.Lzcnt:
            case Mnemonic.Popcnt:
                return TryEmitBitCount();

            case Mnemonic.Clc:
                SetFlags(new MergeFlags(FlagsRead, new ExplicitFlags(C(0, 1), C(0, 1), C(1, 1), C(0, 1), C(0, 1)), FlagBits.All & ~FlagBits.C));
                return true;

            case Mnemonic.Stc:
                SetFlags(new MergeFlags(FlagsRead, new ExplicitFlags(C(0, 1), C(0, 1), C(0, 1), C(0, 1), C(0, 1)), FlagBits.All & ~FlagBits.C));
                return true;

            case Mnemonic.Cmc:
                // CF_new = !CF_old => C_ir_new = !C_ir_old = TestFlags(Lo)
                SetFlags(new MergeFlags(FlagsRead, new ExplicitFlags(C(0, 1), C(0, 1), CurrentCf(), C(0, 1), C(0, 1)), FlagBits.All & ~FlagBits.C));
                return true;
        }

        // setcc r/m8 与 cmovcc r16/32/64, r/m16/32/64
        if (ins.ConditionCode != ConditionCode.None && ins.FlowControl == FlowControl.Next)
        {
            if (ins.OpCount == 1 && TryOperandWidth(0, out var setW) && setW == 8)
            {
                if (!TryConditionExpr(out var cond)) return false;
                return TryWriteOperand(0, Resize(cond, 8));
            }
            if (ins.OpCount == 2 && ins.GetOpKind(0) == IcedOpKind.Register && TryOperandWidth(0, out var cmovW) && cmovW is 16 or 32 or 64)
            {
                if (!TryConditionExpr(out var cond) || !TryReadOperand(1, cmovW, out var src) || !TryReadOperand(0, cmovW, out var cur))
                    return false;
                var savedSrc = SaveTemp(src);
                // 注意：32 位 cmovcc 即使条件不成立也会将目标 32 位寄存器零扩展到 64 位，TryWriteReg 自动保证该硬件语义
                return TryWriteOperand(0, new Select(cond, savedSrc, cur, cmovW));
            }
        }

        return false;
    }

    private bool TryEmitStack()
    {
        var bytes = Math.Abs(ins.StackPointerIncrement);
        if (bytes is not (2 or 8)) return false;
        var bits = bytes * 8;
        var sp = new Read(X64Registers.GprRsp, 64);

        if (ins.Mnemonic == Mnemonic.Push)
        {
            if (!TryReadOperand(0, bits, out var val)) return false;
            var savedVal = SaveTemp(val);
            var nextSp = SaveTemp(new Binary(BinOp.Sub, sp, C((ulong)bytes, 64), 64));
            Emit(new Assign(pc, X64Registers.GprRsp, nextSp));
            Emit(new Store(pc, nextSp, savedVal));
            return true;
        }
        else
        {
            var loaded = SaveTemp(new Load(sp, bits));
            Emit(new Assign(pc, X64Registers.GprRsp, new Binary(BinOp.Add, sp, C((ulong)bytes, 64), 64)));
            return TryWriteOperand(0, loaded);
        }
    }

    private bool TryEmitAlu()
    {
        if (!TryOperandWidth(0, out var w)) return false;
        var m = ins.Mnemonic;

        if (m == Mnemonic.Cmp)
        {
            if (!TryReadOperand(0, w, out var a) || !TryReadOperand(1, w, out var b)) return false;
            SetFlags(new Flags(FlagKind.Sub, a, b, w));
            return true;
        }
        if (m == Mnemonic.Test)
        {
            if (!TryReadOperand(0, w, out var a) || !TryReadOperand(1, w, out var b)) return false;
            SetFlags(new Flags(FlagKind.LogicSetCarry, a, b, w));
            return true;
        }

        if (!TryPrepareReadModifyWrite(0, w, out var lhsRaw, out var writeBack))
            return false;

        if (m == Mnemonic.Neg)
        {
            var a = SaveTemp(lhsRaw);
            var res = SaveTemp(new Binary(BinOp.Sub, C(0, w), a, w));
            writeBack(res);
            SetFlags(new Flags(FlagKind.Sub, C(0, w), a, w));
            return true;
        }

        if (m is Mnemonic.Inc or Mnemonic.Dec)
        {
            var a = SaveTemp(lhsRaw);
            var one = C(1, w);
            var isInc = m == Mnemonic.Inc;
            var res = SaveTemp(new Binary(isInc ? BinOp.Add : BinOp.Sub, a, one, w));
            writeBack(res);
            // inc / dec 保留原 CF（即保留 C_ir 位），其余标志位按加/减 1 更新
            var newFlags = new Flags(isInc ? FlagKind.AddInvertedCarry : FlagKind.Sub, a, one, w);
            SetFlags(new MergeFlags(FlagsRead, newFlags, FlagBits.C));
            return true;
        }

        if (!TryReadOperand(1, w, out var rhsRaw)) return false;
        // 识别常见清零惯用法 xor r, r -> 0，便于上游常量折叠与 SSA 清晰化
        if (m == Mnemonic.Xor && ins.GetOpKind(0) == IcedOpKind.Register && ins.GetOpKind(1) == IcedOpKind.Register
            && ins.GetOpRegister(0) == ins.GetOpRegister(1))
        {
            var zero = C(0, w);
            writeBack(zero);
            SetFlags(new Flags(FlagKind.LogicSetCarry, zero, null, w));
            return true;
        }

        var left = SaveTemp(lhsRaw);
        var right = SaveTemp(rhsRaw);
        var binOp = m switch
        {
            Mnemonic.Add => BinOp.Add,
            Mnemonic.Sub => BinOp.Sub,
            Mnemonic.And => BinOp.And,
            Mnemonic.Or => BinOp.Or,
            Mnemonic.Xor => BinOp.Xor,
            _ => throw new InvalidOperationException(),
        };
        var result = SaveTemp(new Binary(binOp, left, right, w));
        writeBack(result);

        var flags = m switch
        {
            Mnemonic.Add => new Flags(FlagKind.AddInvertedCarry, left, right, w),
            Mnemonic.Sub => new Flags(FlagKind.Sub, left, right, w),
            _ => new Flags(FlagKind.LogicSetCarry, result, null, w),
        };
        SetFlags(flags);
        return true;
    }

    private bool TryEmitWithCarry()
    {
        if (!TryOperandWidth(0, out var w)) return false;
        if (!TryPrepareReadModifyWrite(0, w, out var lhsRaw, out var writeBack)) return false;
        if (!TryReadOperand(1, w, out var rhsRaw)) return false;

        var a = SaveTemp(lhsRaw);
        var b = SaveTemp(rhsRaw);
        var cfIn = SaveTemp(CurrentCf());
        var cfWide = Resize(cfIn, w);
        var isAdc = ins.Mnemonic == Mnemonic.Adc;

        Read res;
        Expr cfOut;
        Expr ovf;
        if (isAdc)
        {
            var sum1 = SaveTemp(new Binary(BinOp.Add, a, b, w));
            res = SaveTemp(new Binary(BinOp.Add, sum1, cfWide, w));
            cfOut = new Logical(false, new Compare(Cond.Ult, sum1, a), new Compare(Cond.Ult, res, sum1));
            var sameInputSign = new Compare(Cond.Eq, SignBit(a), SignBit(b));
            var signChanged = new Compare(Cond.Ne, SignBit(res), SignBit(a));
            ovf = new Logical(true, sameInputSign, signChanged);
        }
        else
        {
            var diff1 = SaveTemp(new Binary(BinOp.Sub, a, b, w));
            res = SaveTemp(new Binary(BinOp.Sub, diff1, cfWide, w));
            cfOut = new Logical(false, new Compare(Cond.Ult, a, b), new Compare(Cond.Ult, diff1, cfWide));
            var diffInputSign = new Compare(Cond.Ne, SignBit(a), SignBit(b));
            var signChanged = new Compare(Cond.Ne, SignBit(res), SignBit(a));
            ovf = new Logical(true, diffInputSign, signChanged);
        }

        writeBack(res);
        SetFlags(new ExplicitFlags(SignBit(res), IsZero(res), BitNot(cfOut), ovf, EvenParity(res)));
        return true;
    }

    private bool TryEmitShift()
    {
        if (!TryOperandWidth(0, out var w)) return false;
        if (!TryPrepareReadModifyWrite(0, w, out var valRaw, out var writeBack)) return false;
        if (!TryReadOperand(1, 8, out var countRaw)) return false;

        var mask = w == 64 ? 63UL : 31UL;
        var m = ins.Mnemonic;
        var binOp = m == Mnemonic.Shr ? BinOp.LShr : m == Mnemonic.Sar ? BinOp.AShr : BinOp.Shl;
        var oldVal = SaveTemp(valRaw);

        // 常量移位量路径（占编译器产物绝大多数）：直接展开常量移位，避免生成冗余条件分支
        if (countRaw is Const cRaw)
        {
            var cnt = (int)(cRaw.Value & mask);
            if (cnt == 0)
                return true;

            Expr resExpr;
            Expr cfExpr;
            if (cnt >= w)
            {
                if (m == Mnemonic.Sar)
                {
                    resExpr = Resize(SignBit(oldVal), w, signed: true);
                    cfExpr = SignBit(oldVal);
                }
                else
                {
                    resExpr = C(0, w);
                    cfExpr = cnt == w
                        ? (m == Mnemonic.Shr ? SignBit(oldVal) : Slice(oldVal, 0, 1))
                        : C(0, 1);
                }
            }
            else
            {
                resExpr = new Binary(binOp, oldVal, C((ulong)cnt, w), w);
                cfExpr = m is Mnemonic.Shl or Mnemonic.Sal
                    ? Slice(oldVal, w - cnt, 1)
                    : Slice(oldVal, cnt - 1, 1);
            }

            var res = SaveTemp(resExpr);
            var cf = SaveTemp(cfExpr);
            writeBack(res);

            Expr ofExpr = cnt == 1
                ? m switch
                {
                    Mnemonic.Shl or Mnemonic.Sal => new Compare(Cond.Ne, SignBit(res), cf),
                    Mnemonic.Shr => SignBit(oldVal),
                    _ => C(0, 1),
                }
                : new TestFlags(FlagsRead, FlagCondition.Vs); // cnt > 1 时 OF 在 SDM 中未定义
            SetFlags(new ExplicitFlags(SignBit(res), IsZero(res), BitNot(cf), ofExpr, EvenParity(res)));
            return true;
        }

        // 变量移位量（CL）
        var count = SaveTemp(new Binary(BinOp.And, Resize(countRaw, w), C(mask, w), w));
        var isZeroCount = SaveTemp(IsZero(count));
        var isOneCount = new Compare(Cond.Eq, count, C(1, w));
        var beyond = new Compare(Cond.Uge, count, C((ulong)w, w));
        var rawShift = new Binary(binOp, oldVal, count, w);
        // 32 位和 64 位操作数的计数掩码后不会越界，计数为 0 时结果等于移 0 位，值直接写成移位；8 位和 16 位保留三路选择。
        Expr shiftedExpr;
        if (w is 32 or 64)
        {
            shiftedExpr = rawShift;
        }
        else
        {
            var fill = m == Mnemonic.Sar ? Resize(SignBit(oldVal), w, signed: true) : C(0, w);
            shiftedExpr = new Select(isZeroCount, oldVal, new Select(beyond, fill, rawShift, w), w);
        }
        var shifted = SaveTemp(shiftedExpr);
        writeBack(shifted);

        var lastBitPos = m is Mnemonic.Shl or Mnemonic.Sal
            ? new Binary(BinOp.Sub, C((ulong)w, w), count, w)
            : new Binary(BinOp.Sub, count, C(1, w), w);
        var computedCf = new Select(
            beyond,
            m == Mnemonic.Sar ? SignBit(oldVal) : C(0, 1),
            Slice(new Binary(BinOp.LShr, oldVal, lastBitPos, w), 0, 1),
            1);
        var savedCf = SaveTemp(computedCf);
        var newC = new Select(isZeroCount, new TestFlags(FlagsRead, FlagCondition.Hs), BitNot(savedCf), 1);
        var singleOf = m switch
        {
            Mnemonic.Shl or Mnemonic.Sal => new Compare(Cond.Ne, SignBit(shifted), savedCf),
            Mnemonic.Shr => SignBit(oldVal),
            _ => C(0, 1),
        };
        var newV = new Select(isOneCount, singleOf, new TestFlags(FlagsRead, FlagCondition.Vs), 1);
        var newN = new Select(isZeroCount, new TestFlags(FlagsRead, FlagCondition.Mi), SignBit(shifted), 1);
        var newZ = new Select(isZeroCount, new TestFlags(FlagsRead, FlagCondition.Eq), IsZero(shifted), 1);
        var newP = new Select(isZeroCount, new TestFlags(FlagsRead, FlagCondition.Parity), EvenParity(shifted), 1);
        SetFlags(new ExplicitFlags(newN, newZ, newC, newV, newP));
        return true;
    }

    private bool TryEmitRotate()
    {
        if (!TryOperandWidth(0, out var w)) return false;
        if (!TryPrepareReadModifyWrite(0, w, out var valRaw, out var writeBack)) return false;
        if (!TryReadOperand(1, 8, out var countRaw)) return false;

        var isRol = ins.Mnemonic == Mnemonic.Rol;
        var mask = w == 64 ? 63UL : 31UL;
        var oldVal = SaveTemp(valRaw);
        var rawCnt = SaveTemp(new Binary(BinOp.And, Resize(countRaw, w), C(mask, w), w));
        var effCnt = w is 8 or 16
            ? SaveTemp(new Binary(BinOp.And, rawCnt, C((ulong)(w - 1), w), w))
            : rawCnt;
        var isZeroRaw = SaveTemp(IsZero(rawCnt));
        var res = SaveTemp(new Binary(isRol ? BinOp.Rol : BinOp.Ror, oldVal, effCnt, w));
        writeBack(res);

        var rotCf = SaveTemp(isRol ? Slice(res, 0, 1) : SignBit(res));
        var newC = new Select(isZeroRaw, new TestFlags(FlagsRead, FlagCondition.Hs), BitNot(rotCf), 1);
        var isOne = new Compare(Cond.Eq, rawCnt, C(1, w));
        var singleOf = isRol
            ? new Compare(Cond.Ne, SignBit(res), rotCf)
            : new Compare(Cond.Ne, SignBit(res), Slice(res, w - 2, 1));
        var newV = new Select(isOne, singleOf, new TestFlags(FlagsRead, FlagCondition.Vs), 1);
        // ROL/ROR 不修改 SF/ZF/PF
        SetFlags(new MergeFlags(
            FlagsRead,
            new ExplicitFlags(C(0, 1), C(0, 1), newC, newV, C(0, 1)),
            FlagBits.N | FlagBits.Z | FlagBits.P));
        return true;
    }

    private bool TryEmitDoubleShift()
    {
        if (!TryOperandWidth(0, out var w) || w is not (16 or 32 or 64)) return false;
        if (!TryPrepareReadModifyWrite(0, w, out var dstRaw, out var writeBack)) return false;
        if (!TryReadOperand(1, w, out var srcRaw) || !TryReadOperand(2, 8, out var countRaw)) return false;

        var isLeft = ins.Mnemonic == Mnemonic.Shld;
        var mask = w == 64 ? 63UL : 31UL;
        var dst = SaveTemp(dstRaw);
        var src = SaveTemp(srcRaw);

        // 常见常量计数（如 clang 用 shld r, r, imm 做 32 位旋转）
        if (countRaw is Const cRaw)
        {
            var cnt = (int)(cRaw.Value & mask);
            if (cnt == 0) return true;
            if (w == 16 && cnt >= 16) return false; // 16 位 cnt>=16 在硬件上结果未定义

            Expr resExpr;
            Expr cfExpr;
            if (isLeft)
            {
                var hi = new Binary(BinOp.Shl, dst, C((ulong)cnt, w), w);
                var lo = new Binary(BinOp.LShr, src, C((ulong)(w - cnt), w), w);
                resExpr = new Binary(BinOp.Or, hi, lo, w);
                cfExpr = Slice(dst, w - cnt, 1);
            }
            else
            {
                var lo = new Binary(BinOp.LShr, dst, C((ulong)cnt, w), w);
                var hi = new Binary(BinOp.Shl, src, C((ulong)(w - cnt), w), w);
                resExpr = new Binary(BinOp.Or, lo, hi, w);
                cfExpr = Slice(dst, cnt - 1, 1);
            }

            var res = SaveTemp(resExpr);
            var cf = SaveTemp(cfExpr);
            writeBack(res);
            Expr ofExpr = cnt == 1
                ? (Expr)new Compare(Cond.Ne, SignBit(res), SignBit(dst))
                : new TestFlags(FlagsRead, FlagCondition.Vs);
            SetFlags(new ExplicitFlags(SignBit(res), IsZero(res), BitNot(cf), ofExpr, EvenParity(res)));
            return true;
        }

        if (w == 16) return false; // 16 位变量移位超出位宽在硬件上未定义
        var count = SaveTemp(new Binary(BinOp.And, Resize(countRaw, w), C(mask, w), w));
        var isZeroCount = SaveTemp(IsZero(count));
        var comp = new Binary(BinOp.Sub, C((ulong)w, w), count, w);
        var shifted = isLeft
            ? new Binary(BinOp.Or, new Binary(BinOp.Shl, dst, count, w), new Binary(BinOp.LShr, src, comp, w), w)
            : new Binary(BinOp.Or, new Binary(BinOp.LShr, dst, count, w), new Binary(BinOp.Shl, src, comp, w), w);
        var resVar = SaveTemp(new Select(isZeroCount, dst, shifted, w));
        writeBack(resVar);

        var cfBitPos = isLeft ? comp : new Binary(BinOp.Sub, count, C(1, w), w);
        var cfVar = SaveTemp(Slice(new Binary(BinOp.LShr, dst, cfBitPos, w), 0, 1));
        var newC = new Select(isZeroCount, new TestFlags(FlagsRead, FlagCondition.Hs), BitNot(cfVar), 1);
        var newV = new Select(new Compare(Cond.Eq, count, C(1, w)),
            new Compare(Cond.Ne, SignBit(resVar), SignBit(dst)),
            new TestFlags(FlagsRead, FlagCondition.Vs), 1);
        var newN = new Select(isZeroCount, new TestFlags(FlagsRead, FlagCondition.Mi), SignBit(resVar), 1);
        var newZ = new Select(isZeroCount, new TestFlags(FlagsRead, FlagCondition.Eq), IsZero(resVar), 1);
        var newP = new Select(isZeroCount, new TestFlags(FlagsRead, FlagCondition.Parity), EvenParity(resVar), 1);
        SetFlags(new ExplicitFlags(newN, newZ, newC, newV, newP));
        return true;
    }

    private bool TryEmitMultiply()
    {
        var isSigned = ins.Mnemonic == Mnemonic.Imul;

        // 单操作数 mul / imul r/m
        if (ins.OpCount == 1)
        {
            if (!TryOperandWidth(0, out var w)) return false;
            if (!TryReadReg(AccumulatorReg(w), out var accRaw) || !TryReadOperand(0, w, out var srcRaw))
                return false;
            var acc = SaveTemp(accRaw);
            var src = SaveTemp(srcRaw);

            if (w == 8)
            {
                var prod = SaveTemp(new Binary(BinOp.Mul, Resize(acc, 16, isSigned), Resize(src, 16, isSigned), 16));
                TryWriteReg(Register.AX, prod);
                var ovf = isSigned
                    ? new Compare(Cond.Ne, prod, Resize(Slice(prod, 0, 8), 16, signed: true))
                    : new Compare(Cond.Ne, Slice(prod, 8, 8), C(0, 8));
                var savedOvf = SaveTemp(ovf);
                SetFlags(new ExplicitFlags(C(0, 1), C(0, 1), BitNot(savedOvf), savedOvf, C(0, 1)));
                return true;
            }
            if (w is 16 or 32)
            {
                var dw = w * 2;
                var prod = SaveTemp(new Binary(BinOp.Mul, Resize(acc, dw, isSigned), Resize(src, dw, isSigned), dw));
                var lo = SaveTemp(Slice(prod, 0, w));
                var hi = SaveTemp(Slice(prod, w, w));
                TryWriteReg(AccumulatorReg(w), lo);
                TryWriteReg(HighReg(w), hi);
                var ovf = isSigned
                    ? new Compare(Cond.Ne, hi, Resize(SignBit(lo), w, signed: true))
                    : new Compare(Cond.Ne, hi, C(0, w));
                var savedOvf = SaveTemp(ovf);
                SetFlags(new ExplicitFlags(C(0, 1), C(0, 1), BitNot(savedOvf), savedOvf, C(0, 1)));
                return true;
            }
            if (w == 64)
            {
                var lo = SaveTemp(new Binary(BinOp.Mul, acc, src, 64));
                var hi = SaveTemp(new Binary(isSigned ? BinOp.MulHighS : BinOp.MulHighU, acc, src, 64));
                TryWriteReg(Register.RAX, lo);
                TryWriteReg(Register.RDX, hi);
                var ovf = isSigned
                    ? new Compare(Cond.Ne, hi, Resize(SignBit(lo), 64, signed: true))
                    : new Compare(Cond.Ne, hi, C(0, 64));
                var savedOvf = SaveTemp(ovf);
                SetFlags(new ExplicitFlags(C(0, 1), C(0, 1), BitNot(savedOvf), savedOvf, C(0, 1)));
                return true;
            }
            return false;
        }

        // 二操作数 / 三操作数 imul dst, a [, b]
        if (!isSigned || ins.OpCount is not (2 or 3) || !TryOperandWidth(0, out var iw) || iw is not (16 or 32 or 64))
            return false;
        if (!TryReadOperand(ins.OpCount == 2 ? 0 : 1, iw, out var lhsRaw)) return false;
        if (!TryReadOperand(ins.OpCount == 2 ? 1 : 2, iw, out var rhsRaw)) return false;

        var a = SaveTemp(lhsRaw);
        var b = SaveTemp(rhsRaw);
        var res = SaveTemp(new Binary(BinOp.Mul, a, b, iw));
        TryWriteOperand(0, res);

        Expr ovfExpr;
        if (iw is 16 or 32)
        {
            var dw = iw * 2;
            var full = new Binary(BinOp.Mul, Resize(a, dw, signed: true), Resize(b, dw, signed: true), dw);
            ovfExpr = new Compare(Cond.Ne, full, Resize(res, dw, signed: true));
        }
        else
        {
            var hi = new Binary(BinOp.MulHighS, a, b, 64);
            ovfExpr = new Compare(Cond.Ne, hi, Resize(SignBit(res), 64, signed: true));
        }
        var ovfSaved = SaveTemp(ovfExpr);
        SetFlags(new ExplicitFlags(C(0, 1), C(0, 1), BitNot(ovfSaved), ovfSaved, C(0, 1)));
        return true;
    }

    private bool TryEmitDivide()
    {
        if (!TryOperandWidth(0, out var w) || w is not (8 or 16 or 32 or 64)) return false;
        if (!TryReadOperand(0, w, out var divRaw)) return false;
        var isSigned = ins.Mnemonic == Mnemonic.Idiv;
        var divisor = SaveTemp(divRaw);
        var divOp = isSigned ? BinOp.SDiv : BinOp.UDiv;
        var remOp = isSigned ? BinOp.SRem : BinOp.URem;

        if (w == 8)
        {
            if (!TryReadReg(Register.AX, out var ax)) return false;
            var dividend = SaveTemp(ax);
            // 32 位除法算出的商和余数相同，C 里也没有更窄的除法。
            var extDividend = SaveTemp(Resize(dividend, 32, isSigned));
            var extDivisor = SaveTemp(Resize(divisor, 32, isSigned));
            var q = SaveTemp(Slice(new Binary(divOp, extDividend, extDivisor, 32), 0, 8));
            var r = SaveTemp(Slice(new Binary(remOp, extDividend, extDivisor, 32), 0, 8));
            TryWriteReg(Register.AL, q);
            TryWriteReg(Register.AH, r);
            return true;
        }

        if (!TryReadReg(AccumulatorReg(w), out var loRaw) || !TryReadReg(HighReg(w), out var hiRaw))
            return false;
        var dw = w * 2;
        var lo = SaveTemp(loRaw);
        var hi = SaveTemp(hiRaw);
        Expr dividendWide = dw <= 64
            ? new Binary(BinOp.Or, Resize(lo, dw), new Binary(BinOp.Shl, Resize(hi, dw), C((ulong)w, dw), dw), dw)
            : new Insert(new Ir.Convert(ConvKind.ZeroExtend, lo, 128), hi, 64);
        var savedDividend = SaveTemp(dividendWide);
        var wideDivisor = SaveTemp(Resize(divisor, dw, isSigned));
        var quot = SaveTemp(Slice(new Binary(divOp, savedDividend, wideDivisor, dw), 0, w));
        var rem = SaveTemp(Slice(new Binary(remOp, savedDividend, wideDivisor, dw), 0, w));
        TryWriteReg(AccumulatorReg(w), quot);
        TryWriteReg(HighReg(w), rem);
        return true;
    }

    private bool TryEmitXchg()
    {
        if (!TryOperandWidth(0, out var w)) return false;
        // xchg ax, ax / xchg eax, eax 常用作多字节 nop
        if (ins.GetOpKind(0) == IcedOpKind.Register && ins.GetOpKind(1) == IcedOpKind.Register
            && ins.GetOpRegister(0) == ins.GetOpRegister(1))
        {
            if (w == 32 && TryReadOperand(0, 32, out var v32))
                return TryWriteOperand(0, v32); // 保持 32 位写入零扩展语义
            Emit(new Nop(pc, "xchg"));
            return true;
        }
        // 含内存操作数的 xchg 隐含硬件总线锁
        if (ins.GetOpKind(0) == IcedOpKind.Memory || ins.GetOpKind(1) == IcedOpKind.Memory)
        {
            var memOp = ins.GetOpKind(0) == IcedOpKind.Memory ? 0 : 1;
            var regOp = 1 - memOp;
            if (!TryAddress(out var addr) || !TryReadOperand(regOp, w, out var regVal)) return false;
            var savedAddr = SaveTemp(addr);
            var savedReg = SaveTemp(regVal);
            var oldTemp = new Storage(Bank.Temp, nextTemp++, w);
            Emit(new OrderedAccess(pc, savedAddr, w, MemoryOrder.AcquireRCsc, null, oldTemp));
            Emit(new OrderedAccess(pc, savedAddr, w, MemoryOrder.Release, savedReg, null));
            return TryWriteOperand(regOp, new Read(oldTemp, w));
        }
        if (!TryReadOperand(0, w, out var a) || !TryReadOperand(1, w, out var b)) return false;
        var ta = SaveTemp(a);
        var tb = SaveTemp(b);
        return TryWriteOperand(0, tb) && TryWriteOperand(1, ta);
    }

    private bool TryEmitBitTest()
    {
        if (!TryOperandWidth(0, out var w) || w is not (16 or 32 or 64)) return false;
        if (!TryOperandWidth(1, out var bitOpW) || !TryReadOperand(1, bitOpW, out var bitRaw)) return false;

        var m = ins.Mnemonic;
        if (ins.GetOpKind(0) == IcedOpKind.Register)
        {
            if (!TryReadOperand(0, w, out var valRaw)) return false;
            var val = SaveTemp(valRaw);
            var bitIdx = SaveTemp(new Binary(BinOp.And, Resize(bitRaw, w), C((ulong)(w - 1), w), w));
            var bitVal = SaveTemp(Slice(new Binary(BinOp.LShr, val, bitIdx, w), 0, 1));
            var bitMask = new Binary(BinOp.Shl, C(1, w), bitIdx, w);

            if (m == Mnemonic.Bts) TryWriteOperand(0, new Binary(BinOp.Or, val, bitMask, w));
            else if (m == Mnemonic.Btr) TryWriteOperand(0, new Binary(BinOp.And, val, new Unary(UnOp.Not, bitMask, w), w));
            else if (m == Mnemonic.Btc) TryWriteOperand(0, new Binary(BinOp.Xor, val, bitMask, w));

            // BT* 更新 CF，保持 ZF 不变
            SetFlags(new MergeFlags(FlagsRead, new ExplicitFlags(C(0, 1), C(0, 1), BitNot(bitVal), C(0, 1), C(0, 1)), FlagBits.All & ~FlagBits.C));
            return true;
        }

        if (ins.GetOpKind(0) == IcedOpKind.Memory)
        {
            if (!TryAddress(out var baseAddr)) return false;
            Expr effAddr;
            Expr bitIdx;
            if (ins.GetOpKind(1) == IcedOpKind.Immediate8)
            {
                effAddr = baseAddr;
                bitIdx = C(ins.Immediate8 & (ulong)(w - 1), w);
            }
            else
            {
                // 内存操作数配寄存器位偏移：有符号字偏移加到基址
                var signedBit = SaveTemp(Resize(bitRaw, 64, signed: true));
                var shiftLog = w == 16 ? 4UL : w == 32 ? 5UL : 6UL;
                var wordOffset = new Binary(BinOp.AShr, signedBit, C(shiftLog, 64), 64);
                var byteOffset = new Binary(BinOp.Mul, wordOffset, C((ulong)(w / 8), 64), 64);
                effAddr = SaveTemp(new Binary(BinOp.Add, baseAddr, byteOffset, 64));
                bitIdx = SaveTemp(Resize(new Binary(BinOp.And, signedBit, C((ulong)(w - 1), 64), 64), w));
            }

            var val = SaveTemp(new Load(effAddr, w));
            var bitVal = SaveTemp(Slice(new Binary(BinOp.LShr, val, bitIdx, w), 0, 1));
            var bitMask = new Binary(BinOp.Shl, C(1, w), bitIdx, w);
            if (m == Mnemonic.Bts) Emit(new Store(pc, effAddr, new Binary(BinOp.Or, val, bitMask, w)));
            else if (m == Mnemonic.Btr) Emit(new Store(pc, effAddr, new Binary(BinOp.And, val, new Unary(UnOp.Not, bitMask, w), w)));
            else if (m == Mnemonic.Btc) Emit(new Store(pc, effAddr, new Binary(BinOp.Xor, val, bitMask, w)));

            SetFlags(new MergeFlags(FlagsRead, new ExplicitFlags(C(0, 1), C(0, 1), BitNot(bitVal), C(0, 1), C(0, 1)), FlagBits.All & ~FlagBits.C));
            return true;
        }
        return false;
    }

    private bool TryEmitBitCount()
    {
        if (!TryOperandWidth(0, out var w) || w is not (16 or 32 or 64)) return false;
        if (!TryReadOperand(1, w, out var srcRaw)) return false;
        var src = SaveTemp(srcRaw);
        var srcZero = SaveTemp(IsZero(src));

        switch (ins.Mnemonic)
        {
            case Mnemonic.Popcnt:
                {
                    var cnt = SaveTemp(new Unary(UnOp.PopCount, src, w));
                    TryWriteOperand(0, cnt);
                    SetFlags(new ExplicitFlags(C(0, 1), srcZero, C(1, 1), C(0, 1), C(0, 1)));
                    return true;
                }

            case Mnemonic.Tzcnt:
            case Mnemonic.Lzcnt:
                {
                    var cnt = SaveTemp(new Unary(ins.Mnemonic == Mnemonic.Tzcnt ? UnOp.Ctz : UnOp.Clz, src, w));
                    TryWriteOperand(0, cnt);
                    // TZCNT/LZCNT：CF = (src == 0)，ZF = (result == 0)
                    SetFlags(new ExplicitFlags(C(0, 1), IsZero(cnt), BitNot(srcZero), C(0, 1), C(0, 1)));
                    return true;
                }

            case Mnemonic.Bsf:
            case Mnemonic.Bsr:
                {
                    if (!TryReadOperand(0, w, out var curDst)) return false;
                    Expr idx = ins.Mnemonic == Mnemonic.Bsf
                        ? new Unary(UnOp.Ctz, src, w)
                        : new Binary(BinOp.Sub, C((ulong)(w - 1), w), new Unary(UnOp.Clz, src, w), w);
                    // src == 0 时按硬件惯例保持目标原值（32 位零扩展）并置 ZF = 1
                    TryWriteOperand(0, new Select(srcZero, curDst, idx, w));
                    SetFlags(new ExplicitFlags(C(0, 1), srcZero, C(1, 1), C(0, 1), C(0, 1)));
                    return true;
                }

            default:
                return false;
        }
    }
}

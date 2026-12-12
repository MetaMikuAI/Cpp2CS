using Cpp2CS.Ir;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using IcedOpKind = Iced.Intel.OpKind;

internal sealed partial class X64LiftEmitter
{
    private bool TryEmitVector()
    {
        var m = ins.Mnemonic;
        // 确保所有寄存器操作数均在支持范围内（GPR 或 XMM0..15；YMM/ZMM/XMM16+ 一律退回 Opaque）
        for (var i = 0; i < ins.OpCount; i++)
        {
            if (ins.GetOpKind(i) == IcedOpKind.Register && X64Registers.TryMap(ins.GetOpRegister(i)) is null)
                return false;
        }

        switch (m)
        {
            case Mnemonic.Movd:
            case Mnemonic.Movq:
                {
                    var bits = m == Mnemonic.Movq ? 64 : 32;
                    if (!TryReadOperand(1, bits, out var val)) return false;
                    if (ins.GetOpKind(0) == IcedOpKind.Register && X64Registers.IsXmm(ins.GetOpRegister(0)))
                        return TryWriteXmmZeroExtended(ins.GetOpRegister(0), val);
                    return TryWriteOperand(0, val);
                }

            case Mnemonic.Movaps:
            case Mnemonic.Movups:
            case Mnemonic.Movapd:
            case Mnemonic.Movupd:
            case Mnemonic.Movdqa:
            case Mnemonic.Movdqu:
                return TryReadOperand(1, 128, out var v128) && TryWriteOperand(0, v128);

            case Mnemonic.Movss:
            case Mnemonic.Movsd:
                {
                    if (ins.OpCount != 2) return false;
                    var isXmm0 = ins.GetOpKind(0) == IcedOpKind.Register && X64Registers.IsXmm(ins.GetOpRegister(0));
                    var isXmm1 = ins.GetOpKind(1) == IcedOpKind.Register && X64Registers.IsXmm(ins.GetOpRegister(1));
                    if (!isXmm0 && !isXmm1) return false;
                    var bits = m == Mnemonic.Movss ? 32 : 64;
                    if (!TryReadOperand(1, bits, out var scalar)) return false;
                    // 从内存加载到 XMM 时高位置零；XMM 间传送保持目标高位不变
                    if (isXmm0 && ins.GetOpKind(1) == IcedOpKind.Memory)
                        return TryWriteXmmZeroExtended(ins.GetOpRegister(0), scalar);
                    return TryWriteOperand(0, scalar);
                }

            case Mnemonic.Movlps:
            case Mnemonic.Movlpd:
            case Mnemonic.Movhps:
            case Mnemonic.Movhpd:
                {
                    var isHigh = m is Mnemonic.Movhps or Mnemonic.Movhpd;
                    if (ins.GetOpKind(0) == IcedOpKind.Memory)
                    {
                        if (!TryReadOperand(1, 128, out var src)) return false;
                        return TryWriteOperand(0, Slice(src, isHigh ? 64 : 0, 64));
                    }
                    if (!TryReadOperand(0, 128, out var cur) || !TryReadOperand(1, 64, out var half)) return false;
                    return TryWriteOperand(0, new Insert(cur, half, isHigh ? 64 : 0));
                }

            case Mnemonic.Movhlps:
            case Mnemonic.Movlhps:
                {
                    var isHl = m == Mnemonic.Movhlps;
                    if (!TryReadOperand(0, 128, out var dst) || !TryReadOperand(1, 128, out var src)) return false;
                    var moved = Slice(src, isHl ? 64 : 0, 64);
                    return TryWriteOperand(0, new Insert(dst, moved, isHl ? 0 : 64));
                }

            case Mnemonic.Movshdup:
            case Mnemonic.Movsldup:
                {
                    if (!TryReadOperand(1, 128, out var srcRaw)) return false;
                    var src = SaveTemp(srcRaw);
                    var odd = m == Mnemonic.Movshdup;
                    var lo = Slice(src, odd ? 32 : 0, 32);
                    var hi = Slice(src, odd ? 96 : 64, 32);
                    return TryWriteOperand(0, PackLanes([lo, lo, hi, hi]));
                }

            case Mnemonic.Movddup:
                {
                    if (!TryReadOperand(1, 64, out var srcRaw)) return false;
                    var lo = SaveTemp(srcRaw);
                    return TryWriteOperand(0, PackLanes([lo, lo]));
                }

            case Mnemonic.Xorps:
            case Mnemonic.Xorpd:
            case Mnemonic.Pxor:
                // 识别常见向量清零惯用法 xorps xmm, xmm -> 0
                if (ins.GetOpKind(0) == IcedOpKind.Register && ins.GetOpKind(1) == IcedOpKind.Register
                    && ins.GetOpRegister(0) == ins.GetOpRegister(1))
                    return TryWriteXmmZeroExtended(ins.GetOpRegister(0), C(0, 64));
                goto case Mnemonic.Orps;

            case Mnemonic.Orps:
            case Mnemonic.Orpd:
            case Mnemonic.Por:
            case Mnemonic.Andps:
            case Mnemonic.Andpd:
            case Mnemonic.Pand:
            case Mnemonic.Andnps:
            case Mnemonic.Andnpd:
            case Mnemonic.Pandn:
                {
                    if (!TryReadOperand(0, 128, out var lhs) || !TryReadOperand(1, 128, out var rhs)) return false;
                    if (m is Mnemonic.Andnps or Mnemonic.Andnpd or Mnemonic.Pandn)
                        lhs = new Unary(UnOp.Not, lhs, 128);
                    var op = m is Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor ? BinOp.Xor
                        : m is Mnemonic.Orps or Mnemonic.Orpd or Mnemonic.Por ? BinOp.Or
                        : BinOp.And;
                    return TryWriteOperand(0, new Binary(op, lhs, rhs, 128));
                }

            case Mnemonic.Addss: case Mnemonic.Subss: case Mnemonic.Mulss: case Mnemonic.Divss:
            case Mnemonic.Minss: case Mnemonic.Maxss: case Mnemonic.Sqrtss:
            case Mnemonic.Addsd: case Mnemonic.Subsd: case Mnemonic.Mulsd: case Mnemonic.Divsd:
            case Mnemonic.Minsd: case Mnemonic.Maxsd: case Mnemonic.Sqrtsd:
                return TryEmitScalarFloat();

            case Mnemonic.Addps: case Mnemonic.Subps: case Mnemonic.Mulps: case Mnemonic.Divps:
            case Mnemonic.Minps: case Mnemonic.Maxps: case Mnemonic.Sqrtps:
            case Mnemonic.Addpd: case Mnemonic.Subpd: case Mnemonic.Mulpd: case Mnemonic.Divpd:
            case Mnemonic.Minpd: case Mnemonic.Maxpd: case Mnemonic.Sqrtpd:
                return TryEmitPackedFloat();

            case Mnemonic.Haddps:
            case Mnemonic.Hsubps:
            case Mnemonic.Haddpd:
            case Mnemonic.Hsubpd:
                return TryEmitHorizontalFloat();

            case Mnemonic.Ucomiss:
            case Mnemonic.Ucomisd:
            case Mnemonic.Comiss:
            case Mnemonic.Comisd:
                {
                    var bits = m is Mnemonic.Ucomiss or Mnemonic.Comiss ? 32 : 64;
                    if (!TryReadOperand(0, bits, out var a) || !TryReadOperand(1, bits, out var b)) return false;
                    SetFlags(new Flags(FlagKind.FloatUnorderedCompare, a, b, bits));
                    return true;
                }

            case Mnemonic.Cmpss:
            case Mnemonic.Cmpsd:
            case Mnemonic.Cmpps:
            case Mnemonic.Cmppd:
                return TryEmitFloatCmpMask();

            case Mnemonic.Cvtsi2ss:
            case Mnemonic.Cvtsi2sd:
                {
                    var dstBits = m == Mnemonic.Cvtsi2ss ? 32 : 64;
                    if (!TryOperandWidth(1, out var srcW) || srcW is not (32 or 64)) return false;
                    if (!TryReadOperand(1, srcW, out var src)) return false;
                    return TryWriteOperand(0, new Ir.Convert(ConvKind.SIntToFloat, src, dstBits));
                }

            case Mnemonic.Cvtss2si:
            case Mnemonic.Cvtsd2si:
            case Mnemonic.Cvttss2si:
            case Mnemonic.Cvttsd2si:
                {
                    var srcBits = m is Mnemonic.Cvtss2si or Mnemonic.Cvttss2si ? 32 : 64;
                    var roundToEven = m is Mnemonic.Cvtss2si or Mnemonic.Cvtsd2si;
                    if (!TryOperandWidth(0, out var dstW) || dstW is not (32 or 64)) return false;
                    if (!TryReadOperand(1, srcBits, out var src)) return false;
                    // 图纸 5.2：x64 浮点转整数越界/NaN 返回固定未定值（0x8000...），由提升器写入转换节点
                    var conv = new Ir.Convert(ConvKind.FloatToSInt, src, dstW)
                    {
                        FloatOverflow = FloatOverflowMode.Indefinite,
                        RoundToEven = roundToEven,
                    };
                    return TryWriteOperand(0, conv);
                }

            case Mnemonic.Cvtss2sd:
            case Mnemonic.Cvtsd2ss:
                {
                    var srcBits = m == Mnemonic.Cvtss2sd ? 32 : 64;
                    var dstBits = m == Mnemonic.Cvtss2sd ? 64 : 32;
                    if (!TryReadOperand(1, srcBits, out var src)) return false;
                    return TryWriteOperand(0, new Ir.Convert(ConvKind.FloatToFloat, src, dstBits));
                }

            case Mnemonic.Cvtps2pd:
                {
                    if (!TryReadOperand(1, 64, out var srcRaw)) return false;
                    var src = SaveTemp(srcRaw);
                    var d0 = new Ir.Convert(ConvKind.FloatToFloat, Slice(src, 0, 32), 64);
                    var d1 = new Ir.Convert(ConvKind.FloatToFloat, Slice(src, 32, 32), 64);
                    return TryWriteOperand(0, PackLanes([d0, d1]));
                }

            case Mnemonic.Cvtpd2ps:
                {
                    if (!TryReadOperand(1, 128, out var srcRaw)) return false;
                    var src = SaveTemp(srcRaw);
                    var f0 = new Ir.Convert(ConvKind.FloatToFloat, Slice(src, 0, 64), 32);
                    var f1 = new Ir.Convert(ConvKind.FloatToFloat, Slice(src, 64, 64), 32);
                    return TryWriteOperand(0, PackLanes([f0, f1, C(0, 32), C(0, 32)]));
                }

            case Mnemonic.Cvtdq2pd:
                {
                    if (!TryReadOperand(1, 64, out var srcRaw)) return false;
                    var src = SaveTemp(srcRaw);
                    var d0 = new Ir.Convert(ConvKind.SIntToFloat, Slice(src, 0, 32), 64);
                    var d1 = new Ir.Convert(ConvKind.SIntToFloat, Slice(src, 32, 32), 64);
                    return TryWriteOperand(0, PackLanes([d0, d1]));
                }

            case Mnemonic.Cvtdq2ps:
                {
                    if (!TryReadOperand(1, 128, out var srcRaw)) return false;
                    var src = SaveTemp(srcRaw);
                    var f0 = new Ir.Convert(ConvKind.SIntToFloat, Slice(src, 0, 32), 32);
                    var f1 = new Ir.Convert(ConvKind.SIntToFloat, Slice(src, 32, 32), 32);
                    var f2 = new Ir.Convert(ConvKind.SIntToFloat, Slice(src, 64, 32), 32);
                    var f3 = new Ir.Convert(ConvKind.SIntToFloat, Slice(src, 96, 32), 32);
                    return TryWriteOperand(0, PackLanes([f0, f1, f2, f3]));
                }

            case Mnemonic.Cvttpd2dq:
            case Mnemonic.Cvtpd2dq:
                {
                    if (!TryReadOperand(1, 128, out var srcRaw)) return false;
                    var src = SaveTemp(srcRaw);
                    var round = m == Mnemonic.Cvtpd2dq;
                    var i0 = new Ir.Convert(ConvKind.FloatToSInt, Slice(src, 0, 64), 32) { FloatOverflow = FloatOverflowMode.Indefinite, RoundToEven = round };
                    var i1 = new Ir.Convert(ConvKind.FloatToSInt, Slice(src, 64, 64), 32) { FloatOverflow = FloatOverflowMode.Indefinite, RoundToEven = round };
                    return TryWriteOperand(0, PackLanes([i0, i1, C(0, 32), C(0, 32)]));
                }

            case Mnemonic.Roundss:
            case Mnemonic.Roundsd:
                {
                    var bits = m == Mnemonic.Roundss ? 32 : 64;
                    var mode = ins.Immediate8 & 3;
                    var unOp = mode switch
                    {
                        0 => UnOp.FRoundEven,
                        1 => UnOp.FFloor,
                        2 => UnOp.FCeil,
                        _ => UnOp.FTrunc,
                    };
                    if (!TryReadOperand(1, bits, out var src)) return false;
                    return TryWriteOperand(0, new Unary(unOp, src, bits));
                }

            case Mnemonic.Insertps:
                return TryEmitInsertPs();

            case Mnemonic.Shufps:
            case Mnemonic.Shufpd:
            case Mnemonic.Pshufd:
            case Mnemonic.Pshuflw:
            case Mnemonic.Pshufhw:
                return TryEmitShuffle();

            case Mnemonic.Unpcklps: case Mnemonic.Unpckhps:
            case Mnemonic.Unpcklpd: case Mnemonic.Unpckhpd:
            case Mnemonic.Punpcklbw: case Mnemonic.Punpckhbw:
            case Mnemonic.Punpcklwd: case Mnemonic.Punpckhwd:
            case Mnemonic.Punpckldq: case Mnemonic.Punpckhdq:
            case Mnemonic.Punpcklqdq: case Mnemonic.Punpckhqdq:
                return TryEmitUnpack();

            case Mnemonic.Blendps:
            case Mnemonic.Blendpd:
                return TryEmitBlend();

            case Mnemonic.Pextrb:
            case Mnemonic.Pextrw:
            case Mnemonic.Pextrd:
            case Mnemonic.Pextrq:
                return TryEmitPextr();

            case Mnemonic.Pinsrb:
            case Mnemonic.Pinsrw:
            case Mnemonic.Pinsrd:
            case Mnemonic.Pinsrq:
                return TryEmitPinsr();

            case Mnemonic.Paddb: case Mnemonic.Paddw: case Mnemonic.Paddd: case Mnemonic.Paddq:
            case Mnemonic.Psubb: case Mnemonic.Psubw: case Mnemonic.Psubd: case Mnemonic.Psubq:
                return TryEmitPackedIntAddSub();

            case Mnemonic.Phaddd:
                {
                    if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
                    var a = SaveTemp(aRaw);
                    var b = SaveTemp(bRaw);
                    return TryWriteOperand(0, PackLanes([
                        new Binary(BinOp.Add, Slice(a, 0, 32), Slice(a, 32, 32), 32),
                        new Binary(BinOp.Add, Slice(a, 64, 32), Slice(a, 96, 32), 32),
                        new Binary(BinOp.Add, Slice(b, 0, 32), Slice(b, 32, 32), 32),
                        new Binary(BinOp.Add, Slice(b, 64, 32), Slice(b, 96, 32), 32),
                    ]));
                }

            case Mnemonic.Pcmpeqb: case Mnemonic.Pcmpeqw: case Mnemonic.Pcmpeqd: case Mnemonic.Pcmpeqq:
            case Mnemonic.Pcmpgtb: case Mnemonic.Pcmpgtw: case Mnemonic.Pcmpgtd: case Mnemonic.Pcmpgtq:
                return TryEmitPackedIntCompare();

            case Mnemonic.Pmaxuw:
                return TryEmitPackedIntMinMax(16, Cond.Ugt);

            case Mnemonic.Pmovzxbw: return TryEmitPackedExtend(8, 16, signed: false);
            case Mnemonic.Pmovzxbd: return TryEmitPackedExtend(8, 32, signed: false);
            case Mnemonic.Pmovzxbq: return TryEmitPackedExtend(8, 64, signed: false);
            case Mnemonic.Pmovzxwd: return TryEmitPackedExtend(16, 32, signed: false);
            case Mnemonic.Pmovzxwq: return TryEmitPackedExtend(16, 64, signed: false);
            case Mnemonic.Pmovzxdq: return TryEmitPackedExtend(32, 64, signed: false);
            case Mnemonic.Pmovsxbw: return TryEmitPackedExtend(8, 16, signed: true);
            case Mnemonic.Pmovsxbd: return TryEmitPackedExtend(8, 32, signed: true);
            case Mnemonic.Pmovsxbq: return TryEmitPackedExtend(8, 64, signed: true);
            case Mnemonic.Pmovsxwd: return TryEmitPackedExtend(16, 32, signed: true);
            case Mnemonic.Pmovsxwq: return TryEmitPackedExtend(16, 64, signed: true);
            case Mnemonic.Pmovsxdq: return TryEmitPackedExtend(32, 64, signed: true);

            case Mnemonic.Psrldq:
            case Mnemonic.Pslldq:
                {
                    if (!TryReadOperand(0, 128, out var src)) return false;
                    var shiftBytes = ins.Immediate8;
                    if (shiftBytes >= 16) return TryWriteOperand(0, new Ir.Convert(ConvKind.ZeroExtend, C(0, 64), 128));
                    var op = m == Mnemonic.Psrldq ? BinOp.LShr : BinOp.Shl;
                    return TryWriteOperand(0, new Binary(op, src, C((ulong)shiftBytes * 8, 128), 128));
                }

            case Mnemonic.Movmskps:
            case Mnemonic.Movmskpd:
                {
                    var laneBits = m == Mnemonic.Movmskps ? 32 : 64;
                    var count = 128 / laneBits;
                    if (!TryOperandWidth(0, out var dstW) || !TryReadOperand(1, 128, out var srcRaw)) return false;
                    var src = SaveTemp(srcRaw);
                    Expr mask = C(0, dstW);
                    for (var i = 0; i < count; i++)
                    {
                        var sign = Resize(Slice(src, (i + 1) * laneBits - 1, 1), dstW);
                        var shifted = i == 0 ? sign : new Binary(BinOp.Shl, sign, C((ulong)i, dstW), dstW);
                        mask = i == 0 ? shifted : new Binary(BinOp.Or, mask, shifted, dstW);
                    }
                    return TryWriteOperand(0, mask);
                }

            default:
                return false;
        }
    }

    private static Expr PackLanes(IReadOnlyList<Expr> lanes)
    {
        Expr acc = new Ir.Convert(ConvKind.ZeroExtend, C(0, 64), 128);
        var bit = 0;
        for (var i = 0; i < lanes.Count; i++)
        {
            acc = new Insert(acc, lanes[i], bit);
            bit += lanes[i].Width;
        }
        return acc;
    }

    private Expr ScalarFloatOp(Mnemonic m, Expr a, Expr b, int bits) => m switch
    {
        Mnemonic.Addss or Mnemonic.Addsd or Mnemonic.Addps or Mnemonic.Addpd => new Binary(BinOp.FAdd, a, b, bits),
        Mnemonic.Subss or Mnemonic.Subsd or Mnemonic.Subps or Mnemonic.Subpd => new Binary(BinOp.FSub, a, b, bits),
        Mnemonic.Mulss or Mnemonic.Mulsd or Mnemonic.Mulps or Mnemonic.Mulpd => new Binary(BinOp.FMul, a, b, bits),
        Mnemonic.Divss or Mnemonic.Divsd or Mnemonic.Divps or Mnemonic.Divpd => new Binary(BinOp.FDiv, a, b, bits),
        // SSE min/max 语义：a < b ? a : b（或 a > b ? a : b），NaN 或 ±0 相等时返回第二操作数 b
        Mnemonic.Minss or Mnemonic.Minsd or Mnemonic.Minps or Mnemonic.Minpd => new Select(new Compare(Cond.FLt, a, b), a, b, bits),
        Mnemonic.Maxss or Mnemonic.Maxsd or Mnemonic.Maxps or Mnemonic.Maxpd => new Select(new Compare(Cond.FGt, a, b), a, b, bits),
        _ => throw new InvalidOperationException(),
    };

    private bool TryEmitScalarFloat()
    {
        var m = ins.Mnemonic;
        var bits = m is Mnemonic.Addss or Mnemonic.Subss or Mnemonic.Mulss or Mnemonic.Divss
            or Mnemonic.Minss or Mnemonic.Maxss or Mnemonic.Sqrtss ? 32 : 64;
        if (m is Mnemonic.Sqrtss or Mnemonic.Sqrtsd)
        {
            if (!TryReadOperand(1, bits, out var src)) return false;
            return TryWriteOperand(0, new Unary(UnOp.FSqrt, src, bits));
        }
        if (!TryReadOperand(0, bits, out var a) || !TryReadOperand(1, bits, out var b)) return false;
        var sa = SaveTemp(a);
        var sb = SaveTemp(b);
        return TryWriteOperand(0, ScalarFloatOp(m, sa, sb, bits));
    }

    private bool TryEmitPackedFloat()
    {
        var m = ins.Mnemonic;
        var laneBits = m is Mnemonic.Addps or Mnemonic.Subps or Mnemonic.Mulps or Mnemonic.Divps
            or Mnemonic.Minps or Mnemonic.Maxps or Mnemonic.Sqrtps ? 32 : 64;
        var count = 128 / laneBits;
        if (m is Mnemonic.Sqrtps or Mnemonic.Sqrtpd)
        {
            if (!TryReadOperand(1, 128, out var srcRaw)) return false;
            var src = SaveTemp(srcRaw);
            var lanes = new Expr[count];
            for (var i = 0; i < count; i++)
                lanes[i] = new Unary(UnOp.FSqrt, Slice(src, i * laneBits, laneBits), laneBits);
            return TryWriteOperand(0, PackLanes(lanes));
        }
        if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
        var a = SaveTemp(aRaw);
        var b = SaveTemp(bRaw);
        var results = new Expr[count];
        for (var i = 0; i < count; i++)
            results[i] = ScalarFloatOp(m, Slice(a, i * laneBits, laneBits), Slice(b, i * laneBits, laneBits), laneBits);
        return TryWriteOperand(0, PackLanes(results));
    }

    private bool TryEmitHorizontalFloat()
    {
        var m = ins.Mnemonic;
        var isDouble = m is Mnemonic.Haddpd or Mnemonic.Hsubpd;
        var op = m is Mnemonic.Haddps or Mnemonic.Haddpd ? BinOp.FAdd : BinOp.FSub;
        if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
        var a = SaveTemp(aRaw);
        var b = SaveTemp(bRaw);
        if (isDouble)
        {
            return TryWriteOperand(0, PackLanes([
                new Binary(op, Slice(a, 0, 64), Slice(a, 64, 64), 64),
                new Binary(op, Slice(b, 0, 64), Slice(b, 64, 64), 64),
            ]));
        }
        return TryWriteOperand(0, PackLanes([
            new Binary(op, Slice(a, 0, 32), Slice(a, 32, 32), 32),
            new Binary(op, Slice(a, 64, 32), Slice(a, 96, 32), 32),
            new Binary(op, Slice(b, 0, 32), Slice(b, 32, 32), 32),
            new Binary(op, Slice(b, 64, 32), Slice(b, 96, 32), 32),
        ]));
    }

    private bool TryEmitFloatCmpMask()
    {
        var m = ins.Mnemonic;
        var pred = ins.Immediate8 & 7;
        var cond = pred switch
        {
            0 => Cond.FEq,
            1 => Cond.FLt,
            2 => Cond.FLe,
            3 => Cond.FUnordered,
            4 => Cond.FUne,
            5 => Cond.FUge,
            6 => Cond.FUgt,
            _ => Cond.FOrdered,
        };
        var laneBits = m is Mnemonic.Cmpss or Mnemonic.Cmpps ? 32 : 64;
        var allOnes = C(Expr.Mask(laneBits), laneBits);
        var zero = C(0, laneBits);

        if (m is Mnemonic.Cmpss or Mnemonic.Cmpsd)
        {
            if (!TryReadOperand(0, laneBits, out var a) || !TryReadOperand(1, laneBits, out var b)) return false;
            return TryWriteOperand(0, new Select(new Compare(cond, a, b), allOnes, zero, laneBits));
        }
        if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
        var sa = SaveTemp(aRaw);
        var sb = SaveTemp(bRaw);
        var count = 128 / laneBits;
        var lanes = new Expr[count];
        for (var i = 0; i < count; i++)
            lanes[i] = new Select(new Compare(cond, Slice(sa, i * laneBits, laneBits), Slice(sb, i * laneBits, laneBits)), allOnes, zero, laneBits);
        return TryWriteOperand(0, PackLanes(lanes));
    }

    private bool TryEmitInsertPs()
    {
        var imm = ins.Immediate8;
        var countS = (imm >> 6) & 3;
        var countD = (imm >> 4) & 3;
        var zmask = imm & 0xF;
        if (!TryReadOperand(0, 128, out var dstRaw)) return false;
        Expr selected;
        if (ins.GetOpKind(1) == IcedOpKind.Memory)
        {
            if (!TryReadOperand(1, 32, out var memVal)) return false;
            selected = SaveTemp(memVal);
        }
        else
        {
            if (!TryReadOperand(1, 128, out var srcRaw)) return false;
            selected = SaveTemp(Slice(srcRaw, countS * 32, 32));
        }

        var dst = SaveTemp(dstRaw);
        var lanes = new Expr[4];
        for (var i = 0; i < 4; i++)
        {
            if ((zmask & (1 << i)) != 0)
                lanes[i] = C(0, 32);
            else if (i == countD)
                lanes[i] = selected;
            else
                lanes[i] = Slice(dst, i * 32, 32);
        }
        return TryWriteOperand(0, PackLanes(lanes));
    }

    private bool TryEmitShuffle()
    {
        var m = ins.Mnemonic;
        var imm = ins.Immediate8;
        if (m is Mnemonic.Pshuflw or Mnemonic.Pshufhw)
        {
            if (!TryReadOperand(1, 128, out var srcRaw)) return false;
            var src = SaveTemp(srcRaw);
            var isHigh = m == Mnemonic.Pshufhw;
            var baseBit = isHigh ? 64 : 0;
            var lanes = new Expr[8];
            for (var i = 0; i < 4; i++)
            {
                var idx = (imm >> (i * 2)) & 3;
                lanes[isHigh ? 4 + i : i] = Slice(src, baseBit + idx * 16, 16);
                lanes[isHigh ? i : 4 + i] = Slice(src, (isHigh ? 0 : 64) + i * 16, 16);
            }
            return TryWriteOperand(0, PackLanes(lanes));
        }

        var isDouble = m == Mnemonic.Shufpd;
        var laneBits = isDouble ? 64 : 32;
        var count = 128 / laneBits;
        if (!TryReadOperand(1, 128, out var srcVecRaw)) return false;
        var srcVec = SaveTemp(srcVecRaw);
        Expr dstVec;
        if (m == Mnemonic.Pshufd)
        {
            dstVec = srcVec;
        }
        else
        {
            if (!TryReadOperand(0, 128, out var dstVecRaw)) return false;
            dstVec = SaveTemp(dstVecRaw);
        }

        var shiftStep = isDouble ? 1 : 2;
        var laneMask = count - 1;
        var outLanes = new Expr[count];
        for (var i = 0; i < count; i++)
        {
            var sel = (imm >> (i * shiftStep)) & laneMask;
            var from = i < count / 2 ? dstVec : srcVec;
            outLanes[i] = Slice(from, sel * laneBits, laneBits);
        }
        return TryWriteOperand(0, PackLanes(outLanes));
    }

    private bool TryEmitUnpack()
    {
        var m = ins.Mnemonic;
        var laneBits = m switch
        {
            Mnemonic.Punpcklbw or Mnemonic.Punpckhbw => 8,
            Mnemonic.Punpcklwd or Mnemonic.Punpckhwd => 16,
            Mnemonic.Unpcklps or Mnemonic.Unpckhps or Mnemonic.Punpckldq or Mnemonic.Punpckhdq => 32,
            _ => 64,
        };
        var startBit = m is Mnemonic.Unpckhps or Mnemonic.Unpckhpd
            or Mnemonic.Punpckhbw or Mnemonic.Punpckhwd or Mnemonic.Punpckhdq or Mnemonic.Punpckhqdq ? 64 : 0;
        if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
        var a = SaveTemp(aRaw);
        var b = SaveTemp(bRaw);
        var count = 128 / laneBits;
        var lanes = new Expr[count];
        for (var i = 0; i < count; i++)
            lanes[i] = Slice((i & 1) == 0 ? a : b, startBit + (i / 2) * laneBits, laneBits);
        return TryWriteOperand(0, PackLanes(lanes));
    }

    private bool TryEmitBlend()
    {
        var laneBits = ins.Mnemonic == Mnemonic.Blendps ? 32 : 64;
        var count = 128 / laneBits;
        var imm = ins.Immediate8;
        if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
        var a = SaveTemp(aRaw);
        var b = SaveTemp(bRaw);
        var lanes = new Expr[count];
        for (var i = 0; i < count; i++)
            lanes[i] = Slice(((imm >> i) & 1) != 0 ? b : a, i * laneBits, laneBits);
        return TryWriteOperand(0, PackLanes(lanes));
    }

    private bool TryEmitPextr()
    {
        var elemBits = ins.Mnemonic switch
        {
            Mnemonic.Pextrb => 8,
            Mnemonic.Pextrw => 16,
            Mnemonic.Pextrd => 32,
            _ => 64,
        };
        var laneCount = 128 / elemBits;
        var lane = ins.Immediate8 & (laneCount - 1);
        if (!TryOperandWidth(0, out var dstW) || !TryReadOperand(1, 128, out var src)) return false;
        var extracted = Slice(src, lane * elemBits, elemBits);
        return TryWriteOperand(0, Resize(extracted, dstW));
    }

    private bool TryEmitPinsr()
    {
        var elemBits = ins.Mnemonic switch
        {
            Mnemonic.Pinsrb => 8,
            Mnemonic.Pinsrw => 16,
            Mnemonic.Pinsrd => 32,
            _ => 64,
        };
        var laneCount = 128 / elemBits;
        var lane = ins.Immediate8 & (laneCount - 1);
        if (!TryReadOperand(0, 128, out var dst)) return false;
        var readW = ins.GetOpKind(1) == IcedOpKind.Memory ? elemBits : (elemBits == 64 ? 64 : 32);
        if (!TryReadOperand(1, readW, out var src)) return false;
        return TryWriteOperand(0, new Insert(dst, Resize(src, elemBits), lane * elemBits));
    }

    private bool TryEmitPackedIntAddSub()
    {
        var m = ins.Mnemonic;
        var laneBits = m switch
        {
            Mnemonic.Paddb or Mnemonic.Psubb => 8,
            Mnemonic.Paddw or Mnemonic.Psubw => 16,
            Mnemonic.Paddd or Mnemonic.Psubd => 32,
            _ => 64,
        };
        var op = m is Mnemonic.Paddb or Mnemonic.Paddw or Mnemonic.Paddd or Mnemonic.Paddq ? BinOp.Add : BinOp.Sub;
        if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
        var a = SaveTemp(aRaw);
        var b = SaveTemp(bRaw);
        var count = 128 / laneBits;
        var lanes = new Expr[count];
        for (var i = 0; i < count; i++)
            lanes[i] = new Binary(op, Slice(a, i * laneBits, laneBits), Slice(b, i * laneBits, laneBits), laneBits);
        return TryWriteOperand(0, PackLanes(lanes));
    }

    private bool TryEmitPackedIntCompare()
    {
        var m = ins.Mnemonic;
        var laneBits = m switch
        {
            Mnemonic.Pcmpeqb or Mnemonic.Pcmpgtb => 8,
            Mnemonic.Pcmpeqw or Mnemonic.Pcmpgtw => 16,
            Mnemonic.Pcmpeqd or Mnemonic.Pcmpgtd => 32,
            _ => 64,
        };
        var cond = m is Mnemonic.Pcmpeqb or Mnemonic.Pcmpeqw or Mnemonic.Pcmpeqd or Mnemonic.Pcmpeqq ? Cond.Eq : Cond.Sgt;
        if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
        var a = SaveTemp(aRaw);
        var b = SaveTemp(bRaw);
        var count = 128 / laneBits;
        var allOnes = C(Expr.Mask(laneBits), laneBits);
        var zero = C(0, laneBits);
        var lanes = new Expr[count];
        for (var i = 0; i < count; i++)
            lanes[i] = new Select(new Compare(cond, Slice(a, i * laneBits, laneBits), Slice(b, i * laneBits, laneBits)), allOnes, zero, laneBits);
        return TryWriteOperand(0, PackLanes(lanes));
    }

    private bool TryEmitPackedIntMinMax(int laneBits, Cond pickFirst)
    {
        if (!TryReadOperand(0, 128, out var aRaw) || !TryReadOperand(1, 128, out var bRaw)) return false;
        var a = SaveTemp(aRaw);
        var b = SaveTemp(bRaw);
        var count = 128 / laneBits;
        var lanes = new Expr[count];
        for (var i = 0; i < count; i++)
        {
            var la = Slice(a, i * laneBits, laneBits);
            var lb = Slice(b, i * laneBits, laneBits);
            lanes[i] = new Select(new Compare(pickFirst, la, lb), la, lb, laneBits);
        }
        return TryWriteOperand(0, PackLanes(lanes));
    }

    private bool TryEmitPackedExtend(int srcBits, int dstBits, bool signed)
    {
        var count = 128 / dstBits;
        var readBits = count * srcBits;
        if (!TryReadOperand(1, readBits, out var srcRaw)) return false;
        var src = SaveTemp(srcRaw);
        var lanes = new Expr[count];
        for (var i = 0; i < count; i++)
            lanes[i] = Resize(Slice(src, i * srcBits, srcBits), dstBits, signed);
        return TryWriteOperand(0, PackLanes(lanes));
    }
}

using Cpp2CS.Ir;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using Storage = Cpp2CS.Ir.Storage;
using IcedOpKind = Iced.Intel.OpKind;

/// <summary>
/// x64 单条指令提升器：
/// 使用 Iced 解码，按统一 IR 语义生成语句；不认识的指令（含 YMM/AVX 高半部分、复杂串指令等）一律写出 Opaque，不猜。
/// 标志位采用统一 5 位惰性模型，其中 x64 的 CF 按反极性映射为 C_ir = !CF（使 Sub/Cmp、Jae/Jb/Ja/Jbe 与统一 FlagCondition 一致）。
/// </summary>
public static class X64Lifter
{
    /// <summary>从字节切片解码 address 处的一条 x64 指令并提升到 output，返回指令字节长度；无法解码时返回 0。</summary>
    public static int Lift(ulong address, ReadOnlySpan<byte> bytes, List<Stmt> output)
    {
        if (bytes.IsEmpty) return 0;
        var reader = new ByteArrayCodeReader(bytes.ToArray());
        var decoder = Decoder.Create(64, reader, address);
        decoder.Decode(out var ins);
        if (ins.IsInvalid || ins.Length == 0 || ins.Length > bytes.Length)
            return 0;

        Lift(ins, output);
        return ins.Length;
    }

    /// <summary>从映像中读取并提升 address 处的一条 x64 指令，返回字节长度；不可读或无效指令返回 0。</summary>
    public static int Lift(ImageDocument image, ulong address, List<Stmt> output)
    {
        var slice = image.ReadUpTo(address, 15);
        if (slice.IsEmpty) return 0;
        return Lift(address, slice, output);
    }

    /// <summary>提升已解码的 Iced 指令。</summary>
    public static void Lift(in Instruction instruction, List<Stmt> output)
    {
        var startCount = output.Count;
        var emitter = new X64LiftEmitter(instruction, output);
        if (!emitter.TryEmit())
        {
            // 若提升中途失败，回滚已写入的半成品语句并写出单条 Opaque
            if (output.Count > startCount)
                output.RemoveRange(startCount, output.Count - startCount);
            output.Add(new Opaque(instruction.IP, instruction.ToString()));
        }
    }
}

internal sealed partial class X64LiftEmitter(Instruction ins, List<Stmt> output)
{
    private readonly ulong pc = ins.IP;
    private readonly ulong nextPc = ins.NextIP;
    private int nextTemp;

    private static Expr C(ulong value, int width) => Expr.C(value, width);
    private static Read FlagsRead => new(Storage.Flags, 0);

    private void Emit(Stmt stmt) => output.Add(stmt);
    private void SetFlags(Expr value)
    {
        // 把标志位表达式中嵌套的 Load 提升到当前指令处的临时变量，既保持访存严格发生在比较/测试点，
        // 又使惰性标志位不含 Load，确保 SSA 传播把全部 TestFlags 归一为 Compare。
        if (ExprMap.Walk(value).Any(e => e is Load))
            value = ExprMap.Map(value, e => e is Load load ? SaveTemp(load) : null);
        Emit(new Assign(pc, Storage.Flags, value));
    }

    private Read SaveTemp(Expr expr)
    {
        var temp = new Storage(Bank.Temp, nextTemp++, expr.Width);
        Emit(new Assign(pc, temp, expr));
        return new Read(temp, expr.Width);
    }

    private static Expr Resize(Expr value, int width, bool signed = false)
    {
        if (value.Width == width) return value;
        if (value.Width > width) return new Ir.Convert(ConvKind.Truncate, value, width);
        return new Ir.Convert(signed ? ConvKind.SignExtend : ConvKind.ZeroExtend, value, width);
    }

    private static Expr Slice(Expr value, int low, int width)
    {
        if (low == 0 && value.Width == width) return value;
        if (low == 0 && value.Width > width) return new Ir.Convert(ConvKind.Truncate, value, width);
        return new Extract(value, low, width);
    }

    private static Expr EvenParity(Expr value)
    {
        var lowByte = Resize(value, 8);
        var pop = new Unary(UnOp.PopCount, lowByte, 8);
        return new Compare(Cond.Eq, new Binary(BinOp.And, pop, C(1, 8), 8), C(0, 8));
    }

    private static Expr SignBit(Expr value) => Slice(value, value.Width - 1, 1);
    private static Expr IsZero(Expr value) => new Compare(Cond.Eq, value, C(0, value.Width));
    private static Expr BitNot(Expr bit) => new Not(bit);

    private static bool TryReadReg(Register reg, out Expr expr)
    {
        if (X64Registers.TryMap(reg) is not { } slice)
        {
            expr = null!;
            return false;
        }
        var raw = new Read(slice.Slot, slice.Slot.Width);
        expr = slice.BitOffset == 0 && slice.BitWidth == slice.Slot.Width
            ? raw
            : Slice(raw, slice.BitOffset, slice.BitWidth);
        return true;
    }

    private bool TryWriteReg(Register reg, Expr value)
    {
        if (X64Registers.TryMap(reg) is not { } slice) return false;
        if (slice.Slot.Bank == Bank.Gpr)
        {
            if (slice.BitWidth == 64)
            {
                Emit(new Assign(pc, slice.Slot, Resize(value, 64)));
                return true;
            }
            if (slice.ZeroExtendsFullGpr)
            {
                // x64 写入 32 位通用寄存器时自动零扩展到完整 64 位
                Emit(new Assign(pc, slice.Slot, new Ir.Convert(ConvKind.ZeroExtend, Resize(value, 32), 64)));
                return true;
            }
            // 8 位 / 16 位通用寄存器写入保持其余位不变
            var current = new Read(slice.Slot, 64);
            Emit(new Assign(pc, slice.Slot, new Insert(current, Resize(value, slice.BitWidth), slice.BitOffset)));
            return true;
        }

        // XMM 寄存器写入
        if (value.Width == 128)
        {
            Emit(new Assign(pc, slice.Slot, value));
            return true;
        }
        var curVec = new Read(slice.Slot, 128);
        Emit(new Assign(pc, slice.Slot, new Insert(curVec, value, 0)));
        return true;
    }

    private bool TryWriteXmmZeroExtended(Register reg, Expr value)
    {
        if (X64Registers.TryMap(reg) is not { Slot.Bank: Bank.Vec } slice) return false;
        Emit(new Assign(pc, slice.Slot, value.Width == 128 ? value : new Ir.Convert(ConvKind.ZeroExtend, value, 128)));
        return true;
    }

    private bool TryAddressOffset(out Expr address)
    {
        if (ins.IsIPRelativeMemoryOperand)
        {
            address = C(ins.IPRelativeMemoryAddress, 64);
            return true;
        }

        var is32 = ins.MemoryBase.IsGPR32() || ins.MemoryIndex.IsGPR32()
            || (ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None && ins.MemoryDisplSize == 4);
        var addrBits = is32 ? 32 : 64;

        Expr? result = null;
        if (ins.MemoryBase != Register.None)
        {
            if (!TryReadReg(ins.MemoryBase, out var baseExpr))
            {
                address = null!;
                return false;
            }
            result = Resize(baseExpr, addrBits);
        }

        if (ins.MemoryIndex != Register.None)
        {
            if (!TryReadReg(ins.MemoryIndex, out var idxExpr))
            {
                address = null!;
                return false;
            }
            var scaled = Resize(idxExpr, addrBits);
            if (ins.MemoryIndexScale != 1)
                scaled = new Binary(BinOp.Shl, scaled, C((ulong)System.Numerics.BitOperations.Log2((uint)ins.MemoryIndexScale), addrBits), addrBits);
            result = result is null ? scaled : new Binary(BinOp.Add, result, scaled, addrBits);
        }

        var disp = is32 ? (uint)ins.MemoryDisplacement64 : ins.MemoryDisplacement64;
        if (result is null)
        {
            address = C(disp, 64);
            return true;
        }
        if (disp != 0)
            result = new Binary(BinOp.Add, result, C(disp, addrBits), addrBits);

        address = addrBits == 64 ? result : new Ir.Convert(ConvKind.ZeroExtend, result, 64);
        return true;
    }

    private bool TryAddress(out Expr address)
    {
        if (!TryAddressOffset(out var offset))
        {
            address = null!;
            return false;
        }

        switch (ins.SegmentPrefix)
        {
            case Register.None:
            case Register.DS:
            case Register.SS:
            case Register.ES:
            case Register.CS:
                address = offset;
                return true;
            case Register.FS:
                address = new Binary(BinOp.Add, new Intrinsic("fs_base", [], 64), offset, 64);
                return true;
            case Register.GS:
                address = new Binary(BinOp.Add, new Intrinsic("gs_base", [], 64), offset, 64);
                return true;
            default:
                address = null!;
                return false;
        }
    }

    private bool TryOperandWidth(int operand, out int width)
    {
        var kind = ins.GetOpKind(operand);
        if (kind == IcedOpKind.Register)
        {
            if (X64Registers.TryMap(ins.GetOpRegister(operand)) is not { } slice)
            {
                width = 0;
                return false;
            }
            width = slice.BitWidth;
            return true;
        }
        if (kind == IcedOpKind.Memory)
        {
            width = ins.MemorySize.GetSize() * 8;
            return width is 8 or 16 or 32 or 64 or 128;
        }
        width = kind switch
        {
            IcedOpKind.Immediate8 => 8,
            IcedOpKind.Immediate16 or IcedOpKind.Immediate8to16 => 16,
            IcedOpKind.Immediate32 or IcedOpKind.Immediate8to32 => 32,
            IcedOpKind.Immediate64 or IcedOpKind.Immediate8to64 or IcedOpKind.Immediate32to64 => 64,
            _ => 0,
        };
        return width != 0;
    }

    private bool TryReadOperand(int operand, int width, out Expr value)
    {
        var kind = ins.GetOpKind(operand);
        switch (kind)
        {
            case IcedOpKind.Register:
                if (!TryReadReg(ins.GetOpRegister(operand), out var regExpr))
                {
                    value = null!;
                    return false;
                }
                value = regExpr.Width == width ? regExpr : Slice(regExpr, 0, width);
                return true;

            case IcedOpKind.Memory:
                if (!TryAddress(out var addr))
                {
                    value = null!;
                    return false;
                }
                value = new Load(addr, width);
                return true;

            case IcedOpKind.Immediate8:
            case IcedOpKind.Immediate16:
            case IcedOpKind.Immediate32:
            case IcedOpKind.Immediate64:
            case IcedOpKind.Immediate8to16:
            case IcedOpKind.Immediate8to32:
            case IcedOpKind.Immediate8to64:
            case IcedOpKind.Immediate32to64:
                value = C(ins.GetImmediate(operand), width);
                return true;

            default:
                value = null!;
                return false;
        }
    }

    private bool TryWriteOperand(int operand, Expr value)
    {
        var kind = ins.GetOpKind(operand);
        if (kind == IcedOpKind.Register)
            return TryWriteReg(ins.GetOpRegister(operand), value);
        if (kind == IcedOpKind.Memory)
        {
            if (!TryAddress(out var addr)) return false;
            Emit(new Store(pc, addr, value));
            return true;
        }
        return false;
    }

    /// <summary>同时准备读改写同一操作数（避免内存地址表达式重复计算）。</summary>
    private bool TryPrepareReadModifyWrite(int operand, int width, out Expr current, out Action<Expr> writeBack)
    {
        var kind = ins.GetOpKind(operand);
        if (kind == IcedOpKind.Register)
        {
            var reg = ins.GetOpRegister(operand);
            if (!TryReadReg(reg, out var regVal))
            {
                current = null!;
                writeBack = null!;
                return false;
            }
            current = regVal.Width == width ? regVal : Slice(regVal, 0, width);
            writeBack = v => TryWriteReg(reg, v);
            return true;
        }
        if (kind == IcedOpKind.Memory)
        {
            if (!TryAddress(out var addr))
            {
                current = null!;
                writeBack = null!;
                return false;
            }
            var savedAddr = addr is Const ? addr : SaveTemp(addr);
            current = SaveTemp(new Load(savedAddr, width));
            writeBack = v => Emit(new Store(pc, savedAddr, Resize(v, width)));
            return true;
        }
        current = null!;
        writeBack = null!;
        return false;
    }

    private static bool TryMapCondition(ConditionCode cc, out FlagCondition cond)
    {
        switch (cc)
        {
            case ConditionCode.e: cond = FlagCondition.Eq; return true;
            case ConditionCode.ne: cond = FlagCondition.Ne; return true;
            case ConditionCode.ae: cond = FlagCondition.Hs; return true; // !CF <=> C_ir == 1
            case ConditionCode.b: cond = FlagCondition.Lo; return true;  // CF <=> C_ir == 0
            case ConditionCode.a: cond = FlagCondition.Hi; return true;  // !CF && !ZF <=> C_ir && !Z
            case ConditionCode.be: cond = FlagCondition.Ls; return true; // CF || ZF <=> !C_ir || Z
            case ConditionCode.s: cond = FlagCondition.Mi; return true;
            case ConditionCode.ns: cond = FlagCondition.Pl; return true;
            case ConditionCode.o: cond = FlagCondition.Vs; return true;
            case ConditionCode.no: cond = FlagCondition.Vc; return true;
            case ConditionCode.ge: cond = FlagCondition.Ge; return true;
            case ConditionCode.l: cond = FlagCondition.Lt; return true;
            case ConditionCode.g: cond = FlagCondition.Gt; return true;
            case ConditionCode.le: cond = FlagCondition.Le; return true;
            case ConditionCode.p: cond = FlagCondition.Parity; return true;
            case ConditionCode.np: cond = FlagCondition.NoParity; return true;
            default: cond = default; return false;
        }
    }

    private bool TryConditionExpr(out Expr cond)
    {
        if (!TryMapCondition(ins.ConditionCode, out var fc))
        {
            cond = null!;
            return false;
        }
        cond = new TestFlags(FlagsRead, fc);
        return true;
    }

    /// <summary>读当前 CF（x86 进位/借位，等于 C_ir == 0 即 TestFlags(Lo)）。</summary>
    private static Expr CurrentCf() => new TestFlags(FlagsRead, FlagCondition.Lo);

    public bool TryEmit()
    {
        // 不支持带 rep/repne 前缀的复杂串指令（pause / 0xF2 与 0xF3 编码的 SSE 标量指令没有 HasRepPrefix）
        if ((ins.HasRepPrefix || ins.HasRepnePrefix) && ins.Mnemonic is not (Mnemonic.Pause or Mnemonic.Nop))
            return false;

        if (ins.HasLockPrefix)
            return TryEmitAtomic();

        if (ins.IsJccShortOrNear)
        {
            if (!TryConditionExpr(out var cond)) return false;
            Emit(new Branch(pc, cond, ins.NearBranchTarget, nextPc));
            return true;
        }

        switch (ins.Mnemonic)
        {
            case Mnemonic.Nop:
            case Mnemonic.Pause:
            case Mnemonic.Endbr64:
                Emit(new Nop(pc, ins.Mnemonic.ToString().ToLowerInvariant()));
                return true;

            case Mnemonic.Int3:
                Emit(new Trap(pc, "breakpoint"));
                return true;

            case Mnemonic.Ud2:
                Emit(new Trap(pc, "ud2"));
                return true;

            case Mnemonic.Lfence:
            case Mnemonic.Sfence:
            case Mnemonic.Mfence:
                Emit(new Fence(pc, FenceKind.FullMemory, ins.Mnemonic.ToString().ToLowerInvariant()));
                return true;

            case Mnemonic.Jmp:
                if (ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                {
                    Emit(new Jump(pc, ins.NearBranchTarget));
                    return true;
                }
                if (ins.Code == Code.Jmp_rm64 && TryReadOperand(0, 64, out var jmpTarget))
                {
                    Emit(new IndirectJump(pc, jmpTarget));
                    return true;
                }
                return false;

            case Mnemonic.Call:
                if (ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                {
                    Emit(new Call(pc, CallKind.Direct, C(ins.NearBranchTarget, 64)));
                    return true;
                }
                if (ins.Code == Code.Call_rm64 && TryReadOperand(0, 64, out var callTarget))
                {
                    Emit(new Call(pc, CallKind.Indirect, callTarget is Load { Address: not Const } ? SaveTemp(callTarget) : callTarget));
                    return true;
                }
                return false;

            case Mnemonic.Ret:
                if (ins.Code == Code.Retnq || (ins.Code == Code.Retnq_imm16 && ins.Immediate16 == 0))
                {
                    Emit(new Return(pc));
                    return true;
                }
                return false;

            case Mnemonic.Jrcxz:
            case Mnemonic.Jecxz:
                {
                    var reg = ins.Mnemonic == Mnemonic.Jrcxz ? Register.RCX : Register.ECX;
                    if (!TryReadReg(reg, out var counter)) return false;
                    Emit(new Branch(pc, IsZero(counter), ins.NearBranchTarget, nextPc));
                    return true;
                }
        }

        return TryEmitInteger() || TryEmitVector();
    }

    private bool TryEmitAtomic()
    {
        switch (ins.Mnemonic)
        {
            case Mnemonic.Cmpxchg:
                {
                    if (ins.Op0Kind != IcedOpKind.Memory || !TryOperandWidth(0, out var width) || width is not (8 or 16 or 32 or 64))
                        return false;
                    var acc = AccumulatorReg(width);
                    if (!TryAddress(out var addr) || !TryReadReg(acc, out var expected) || !TryReadOperand(1, width, out var desired))
                        return false;
                    var savedAddr = SaveTemp(addr);
                    var savedExpected = SaveTemp(expected);
                    var savedDesired = SaveTemp(desired);
                    var oldTemp = new Storage(Bank.Temp, nextTemp++, width);
                    Emit(new OrderedAccess(pc, savedAddr, width, MemoryOrder.AcquireRCsc, null, oldTemp));
                    var oldVal = new Read(oldTemp, width);
                    SetFlags(new Flags(FlagKind.Sub, savedExpected, oldVal, width));
                    var eq = new Compare(Cond.Eq, savedExpected, oldVal);
                    Emit(new OrderedAccess(pc, savedAddr, width, MemoryOrder.Release, new Select(eq, savedDesired, oldVal, width), null));
                    // 相等时 accumulator 保持原值；不等时 accumulator 更新为内存旧值（32 位写零扩展到 64 位）
                    TryWriteReg(acc, new Select(eq, savedExpected, oldVal, width));
                    return true;
                }

                case Mnemonic.Xadd:
                {
                    if (ins.Op0Kind != IcedOpKind.Memory || !TryOperandWidth(0, out var width) || width is not (8 or 16 or 32 or 64))
                        return false;
                    if (!TryAddress(out var addr) || !TryReadOperand(1, width, out var delta))
                        return false;
                    var savedAddr = SaveTemp(addr);
                    var savedDelta = SaveTemp(delta);
                    var oldTemp = new Storage(Bank.Temp, nextTemp++, width);
                    Emit(new OrderedAccess(pc, savedAddr, width, MemoryOrder.AcquireRCsc, null, oldTemp));
                    var oldVal = new Read(oldTemp, width);
                    Emit(new OrderedAccess(pc, savedAddr, width, MemoryOrder.Release, new Binary(BinOp.Add, oldVal, savedDelta, width), null));
                    TryWriteOperand(1, oldVal);
                    SetFlags(new Flags(FlagKind.AddInvertedCarry, oldVal, savedDelta, width));
                    return true;
                }

            case Mnemonic.Or:
                {
                    // MSVC 等编译器以 lock or [rsp], 0 表达全内存屏障。
                    if (ins.Op0Kind != IcedOpKind.Memory || !TryOperandWidth(0, out var width) || width is not (8 or 16 or 32 or 64))
                        return false;
                    if (!TryReadOperand(1, width, out var mask) || mask is not Const { Value: 0 })
                        return false;
                    Emit(new Fence(pc, FenceKind.FullMemory, "lock or"));
                    return true;
                }

            default:
                return false;
        }
    }

    private static Register AccumulatorReg(int width) => width switch
    {
        8 => Register.AL,
        16 => Register.AX,
        32 => Register.EAX,
        64 => Register.RAX,
        _ => Register.None,
    };

    private static Register HighReg(int width) => width switch
    {
        8 => Register.AH,
        16 => Register.DX,
        32 => Register.EDX,
        64 => Register.RDX,
        _ => Register.None,
    };
}

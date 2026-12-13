using Cpp2CS.Ir;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>原生标量运算的 CIL 展开。输入各求值一次。</summary>
public static class NativeArithmetic
{
    /// <summary>
    /// 浮点转整数按转换节点上的溢出模式展开（图纸 K3）：
    /// - Saturate：NaN 为零，越界饱和；
    /// - Indefinite：严格在 (-2^(w-1), 2^(w-1)) 之间用 conv，其余（含 NaN）得 0x80000000 或 0x8000000000000000。
    /// </summary>
    public static void FloatToInteger(ILProcessor il, int from, int width, bool signed, FloatOverflowMode overflow = FloatOverflowMode.Saturate, Func<string, TypeReference>? corlib = null)
    {
        if (from is not (32 or 64) || width is not (32 or 64)) throw new ArgumentOutOfRangeException(nameof(width));
        if (overflow == FloatOverflowMode.Indefinite && !signed) throw new NotSupportedException("FloatToUInt.Indefinite");
        var module = il.Body.Method.Module;
        var floating = corlib?.Invoke(from == 32 ? "System.Single" : "System.Double")
            ?? (from == 32 ? module.TypeSystem.Single : module.TypeSystem.Double);
        var input = new VariableDefinition(floating);
        il.Body.Variables.Add(input);
        void Bits(ulong value)
        {
            if (width == 32) il.Emit(OpCodes.Ldc_I4, unchecked((int)value));
            else il.Emit(OpCodes.Ldc_I8, unchecked((long)value));
        }
        void Bound(double value)
        {
            if (from == 32) il.Emit(OpCodes.Ldc_R4, (float)value);
            else il.Emit(OpCodes.Ldc_R8, value);
        }
        if (overflow == FloatOverflowMode.Indefinite)
        {
            var upper = Math.Pow(2, width - 1);
            var indefinite = Instruction.Create(OpCodes.Nop);
            var done = Instruction.Create(OpCodes.Nop);
            il.Emit(OpCodes.Stloc, input);
            // CIL clt/cgt 在任一操作数为 NaN 时返回 0，因此用 brfalse 即可将 NaN 与越界一并导向整型不定值。
            il.Emit(OpCodes.Ldloc, input); Bound(upper); il.Emit(OpCodes.Clt); il.Emit(OpCodes.Brfalse, indefinite);
            il.Emit(OpCodes.Ldloc, input); Bound(-upper); il.Emit(OpCodes.Cgt); il.Emit(OpCodes.Brfalse, indefinite);
            il.Emit(OpCodes.Ldloc, input);
            il.Emit(width == 32 ? OpCodes.Conv_I4 : OpCodes.Conv_I8);
            il.Emit(OpCodes.Br, done);
            il.Append(indefinite);
            Bits(1UL << (width - 1));
            il.Append(done);
            return;
        }
        var number = Instruction.Create(OpCodes.Nop);
        var belowUpper = Instruction.Create(OpCodes.Nop);
        var convert = Instruction.Create(OpCodes.Nop);
        var satDone = Instruction.Create(OpCodes.Nop);
        il.Emit(OpCodes.Stloc, input);
        il.Emit(OpCodes.Ldloc, input); il.Emit(OpCodes.Ldloc, input); il.Emit(OpCodes.Ceq); il.Emit(OpCodes.Brtrue, number);
        Bits(0); il.Emit(OpCodes.Br, satDone); il.Append(number);
        var satUpper = Math.Pow(2, signed ? width - 1 : width);
        il.Emit(OpCodes.Ldloc, input); Bound(satUpper); il.Emit(OpCodes.Clt); il.Emit(OpCodes.Brtrue, belowUpper);
        Bits(signed ? (1UL << (width - 1)) - 1 : width == 64 ? ulong.MaxValue : uint.MaxValue);
        il.Emit(OpCodes.Br, satDone); il.Append(belowUpper);
        il.Emit(OpCodes.Ldloc, input); Bound(signed ? -satUpper : 0); il.Emit(OpCodes.Cgt); il.Emit(OpCodes.Brtrue, convert);
        Bits(signed ? 1UL << (width - 1) : 0); il.Emit(OpCodes.Br, satDone); il.Append(convert);
        il.Emit(OpCodes.Ldloc, input);
        il.Emit((width, signed) switch
        {
            (32, true) => OpCodes.Conv_I4,
            (32, false) => OpCodes.Conv_U4,
            (64, true) => OpCodes.Conv_I8,
            _ => OpCodes.Conv_U8
        });
        il.Append(satDone);
    }

    public static void Emit(ILProcessor il, BinOp operation, int width, Func<string, TypeReference>? corlib = null,
        ulong? rightConstant = null, bool canCallBitConverter = false)
    {
        if (width is not (32 or 64)) throw new ArgumentOutOfRangeException(nameof(width));
        // 已知非零且不会触发有符号溢出的除数不需要原生异常行为的保护分支。
        if (operation is BinOp.SRem or BinOp.URem && rightConstant is { } remConst
            && (remConst & Expr.Mask(width)) != 0
            && (operation == BinOp.URem || (remConst & Expr.Mask(width)) != Expr.Mask(width)))
        {
            il.Emit(operation == BinOp.SRem ? OpCodes.Rem : OpCodes.Rem_Un);
            return;
        }
        if (operation is BinOp.SDiv or BinOp.UDiv && rightConstant is { } constant
            && (constant & Expr.Mask(width)) != 0
            && (operation == BinOp.UDiv || (constant & Expr.Mask(width)) != Expr.Mask(width)))
        {
            il.Emit(operation == BinOp.SDiv ? OpCodes.Div : OpCodes.Div_Un);
            return;
        }
        var module = il.Body.Method.Module;
        var integer = corlib?.Invoke(width == 32 ? "System.UInt32" : "System.UInt64") ?? (width == 32 ? module.TypeSystem.UInt32 : module.TypeSystem.UInt64);
        var floating = corlib?.Invoke(width == 32 ? "System.Single" : "System.Double") ?? (width == 32 ? module.TypeSystem.Single : module.TypeSystem.Double);
        VariableDefinition Local(TypeReference type)
        {
            var local = new VariableDefinition(type);
            il.Body.Variables.Add(local);
            return local;
        }
        void Bits(ulong value)
        {
            if (width == 32) il.Emit(OpCodes.Ldc_I4, unchecked((int)value));
            else il.Emit(OpCodes.Ldc_I8, unchecked((long)value));
        }
        var done = Instruction.Create(OpCodes.Nop);
        if (operation is BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem)
        {
            var isSigned = operation is BinOp.SDiv or BinOp.SRem;
            var isRem = operation is BinOp.SRem or BinOp.URem;
            var type = isSigned ? corlib?.Invoke(width == 32 ? "System.Int32" : "System.Int64") ?? (width == 32 ? module.TypeSystem.Int32 : module.TypeSystem.Int64) : integer;
            var left = Local(type); var right = Local(type);
            il.Emit(OpCodes.Stloc, right); il.Emit(OpCodes.Stloc, left);
            var nonzero = Instruction.Create(OpCodes.Nop);
            il.Emit(OpCodes.Ldloc, right); il.Emit(OpCodes.Brtrue, nonzero);
            Bits(0); il.Emit(OpCodes.Br, done); il.Append(nonzero);
            if (isSigned)
            {
                var divide = Instruction.Create(OpCodes.Nop);
                il.Emit(OpCodes.Ldloc, right); Bits(ulong.MaxValue); il.Emit(OpCodes.Ceq); il.Emit(OpCodes.Brfalse, divide);
                // 最小整数 / -1 回绕（余数为 0）；CIL div/rem 会抛出，因此避开溢出分支。
                if (isRem) Bits(0);
                else { il.Emit(OpCodes.Ldloc, left); il.Emit(OpCodes.Neg); }
                il.Emit(OpCodes.Br, done); il.Append(divide);
            }
            il.Emit(OpCodes.Ldloc, left); il.Emit(OpCodes.Ldloc, right);
            il.Emit(operation switch
            {
                BinOp.SDiv => OpCodes.Div,
                BinOp.UDiv => OpCodes.Div_Un,
                BinOp.SRem => OpCodes.Rem,
                _ => OpCodes.Rem_Un,
            });
            il.Append(done);
            return;
        }
        if (operation is not (BinOp.FMin or BinOp.FMax or BinOp.FMinNumber or BinOp.FMaxNumber)) throw new ArgumentOutOfRangeException(nameof(operation));
        var minimum = operation is BinOp.FMin or BinOp.FMinNumber;
        var numberPreferred = operation is BinOp.FMinNumber or BinOp.FMaxNumber;
        var x = Local(floating); var y = Local(floating);
        var xb = Local(integer); var yb = Local(integer);
        var fromBits = Instruction.Create(OpCodes.Stloc, xb);
        il.Emit(OpCodes.Stloc, y); il.Emit(OpCodes.Stloc, x);
        BitConversions.LoadLocal(il, x, width, floating: false, canCallBitConverter); il.Emit(OpCodes.Stloc, xb);
        BitConversions.LoadLocal(il, y, width, floating: false, canCallBitConverter); il.Emit(OpCodes.Stloc, yb);
        var unequal = Instruction.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldloc, x); il.Emit(OpCodes.Ldloc, y); il.Emit(OpCodes.Ceq); il.Emit(OpCodes.Brfalse, unequal);
        // 相等的有限数位型相同；对 ±0，min 取符号位 OR，max 取 AND。
        il.Emit(OpCodes.Ldloc, xb); il.Emit(OpCodes.Ldloc, yb);
        il.Emit(minimum ? OpCodes.Or : OpCodes.And);
        il.Emit(OpCodes.Br, fromBits); il.Append(unequal);
        var absolute = width == 32 ? 0x7fffffffUL : 0x7fffffffffffffffUL;
        var infinity = width == 32 ? 0x7f800000UL : 0x7ff0000000000000UL;
        var quiet = width == 32 ? 0x00400000UL : 0x0008000000000000UL;
        // Arm FPProcessNaNs：先左 sNaN，再右 sNaN，再左 qNaN，最后右 qNaN，保留载荷并置 quiet 位。
        foreach (var signaling in new[] { true, false })
            foreach (var bits in new[] { xb, yb })
            {
                var next = Instruction.Create(OpCodes.Nop);
                il.Emit(OpCodes.Ldloc, bits); Bits(absolute); il.Emit(OpCodes.And); Bits(infinity); il.Emit(OpCodes.Cgt_Un); il.Emit(OpCodes.Brfalse, next);
                if (signaling) { il.Emit(OpCodes.Ldloc, bits); Bits(quiet); il.Emit(OpCodes.And); il.Emit(OpCodes.Brtrue, next); }
                else if (numberPreferred)
                {
                    // 两侧 sNaN 已排除；仅一侧 qNaN 时返回另一侧数值。
                    var bothNaN = Instruction.Create(OpCodes.Nop);
                    var other = bits == xb ? yb : xb;
                    il.Emit(OpCodes.Ldloc, other); Bits(absolute); il.Emit(OpCodes.And); Bits(infinity); il.Emit(OpCodes.Cgt_Un); il.Emit(OpCodes.Brtrue, bothNaN);
                    il.Emit(OpCodes.Ldloc, other); il.Emit(OpCodes.Br, fromBits); il.Append(bothNaN);
                }
                il.Emit(OpCodes.Ldloc, bits); Bits(quiet); il.Emit(OpCodes.Or); il.Emit(OpCodes.Br, fromBits); il.Append(next);
            }
        var second = Instruction.Create(OpCodes.Nop);
        il.Emit(OpCodes.Ldloc, x); il.Emit(OpCodes.Ldloc, y);
        il.Emit(minimum ? OpCodes.Clt : OpCodes.Cgt); il.Emit(OpCodes.Brfalse, second);
        il.Emit(OpCodes.Ldloc, x); il.Emit(OpCodes.Br, done); il.Append(second); il.Emit(OpCodes.Ldloc, y); il.Emit(OpCodes.Br, done);
        il.Append(fromBits); BitConversions.LoadLocal(il, xb, width, floating: true, canCallBitConverter); il.Append(done);
    }
}

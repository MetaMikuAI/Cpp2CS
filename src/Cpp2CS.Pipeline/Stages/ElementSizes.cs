using Cpp2CS.Ir;

namespace Cpp2CS.Pipeline;

/// <summary>
/// 泛型定义取自一个实例，源码里的 sizeof(T) 在那个实例的机器码里已经折成常量，写进定义后对别的实例不成立。
/// 两个实例的方法体除了几个整数常量之外写出相同的指令，这些常量又都能写成 k×sizeof(T)+c 时，说明那里原来是 sizeof(T)；
/// 对不对由调用方拿登记的每个实例核对。
/// </summary>
internal static class ElementSizes
{
    /// <summary>类型实参的存储大小；引用是一个指针。类型形参按绑定的原生布局算，看不出时为 null。</summary>
    public static int? Bytes(TypeRef type, ManagedTypes types) => type switch
    {
        GenericParameterRef { NativeShared: true } => null,
        GenericParameterRef { IsReference: true } => 8,
        GenericParameterRef { Binding.Layout: { } layout } => Bytes(layout, types),
        GenericParameterRef => null,
        _ when type.ContainsGenericParameter() => null,
        _ when ManagedTypes.IsReferenceType(type) => 8,
        _ => types.Kind(type) is null ? null : types.Size(type) is > 0 and var size ? size : null,
    };

    /// <summary>
    /// 两份见证合成的定义体：以 first 为准，与 second 不同的常量换成 sizeof(parameter) 的式子。sizes 是 parameter 在两份见证里的大小。
    /// 除常量外还有别的不同，或常量不随大小成比例变化时为 null。
    /// </summary>
    public static ManagedBody? Unify(ManagedBody first, ManagedBody second, (int First, int Second) sizes, TypeRef parameter, ManagedTypes types, Func<ManagedBody, ManagedBody, bool> sameCode)
    {
        (first, second) = (Folded(first, types), Folded(second, types));
        var (left, right) = (new List<ConstantValue>(), new List<ConstantValue>());
        var (a, b) = (Masked(first, left, types), Masked(second, right, types));
        if (left.Count != right.Count || !sameCode(a, b)) return null;
        var written = new Dictionary<int, ManagedValue>();
        for (var i = 0; i < left.Count; i++)
        {
            if (left[i].Bits == right[i].Bits && left[i].Width == right[i].Width) continue;
            if (left[i].Width is not (32 or 64) || right[i].Width != left[i].Width) return null;
            long Signed(ConstantValue constant) => constant.Width == 32 ? (int)constant.Bits : (long)constant.Bits;
            var (change, step) = (Signed(left[i]) - Signed(right[i]), sizes.First - sizes.Second);
            if (change % step != 0 || change / step is not (> 0 and var factor)) return null;
            written[i] = Expression(left[i], factor, Signed(left[i]) - factor * sizes.First, parameter, types);
        }
        return written.Count == 0 ? null : Rewritten(first, written, types);
    }

    /// <summary>
    /// 代入实参之后，大小成为常量，乘法和移位随之化成机器码里的写法；移出去的高位先不先清掉没有差别，清的位数却随大小变，去掉这种掩码。
    /// 两份方法体都化过才能逐条比较。
    /// </summary>
    public static ManagedBody Folded(ManagedBody body, ManagedTypes types)
    {
        ManagedValue Value(ManagedValue value)
        {
            value = ManagedValues.Map(value, Value);
            switch (value)
            {
                case SizeOfValue size when !size.Target.ContainsGenericParameter() && Bytes(size.Target, types) is { } bytes:
                    return new ConstantValue((ulong)bytes, size.Type, 32);
                case ConversionValue { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate, Operand: ConstantValue operand } conversion when Integer(operand, types) && types.Kind(conversion.Type) == TypeKind.Int:
                    var bits = operand.Bits & Expr.Mask(operand.Width);
                    if (conversion.Kind == ConvKind.SignExtend && (bits >> (operand.Width - 1) & 1) != 0) bits |= ~Expr.Mask(operand.Width);
                    return new ConstantValue(bits & Expr.Mask(conversion.Width), conversion.Type, conversion.Width);
                case BinaryValue { Op: BinOp.Mul or BinOp.Add, Left: ConstantValue x, Right: ConstantValue y } both when Integer(x, types) && Integer(y, types):
                    return new ConstantValue((both.Op == BinOp.Mul ? x.Bits * y.Bits : x.Bits + y.Bits) & Expr.Mask(both.Width), both.Type, both.Width);
                case BinaryValue { Op: BinOp.Mul, Right: ConstantValue { Bits: 1 } } once when Integer((ConstantValue)once.Right, types): return once.Left;
                case BinaryValue { Op: BinOp.Mul, Right: ConstantValue { Bits: var factor } } scaled when Integer((ConstantValue)scaled.Right, types) && System.Numerics.BitOperations.IsPow2(factor):
                    return Value(scaled with { Op = BinOp.Shl, Right = new ConstantValue((ulong)System.Numerics.BitOperations.Log2(factor), types.Int32, 32) });
                case BinaryValue { Op: BinOp.Shl, Right: ConstantValue { Bits: var by } } shift when by < (ulong)shift.Width: return shift with { Left = Low(shift.Left, shift.Width - (int)by) };
                case ConversionValue { Kind: ConvKind.Truncate } cut when types.Kind(cut.Operand.Type) == TypeKind.Int: return cut with { Operand = Low(cut.Operand, cut.Width) };
                default: return value;
            }
        }
        return ManagedValues.Map(body, Value);
    }

    /// <summary>只用到低 bits 位时的值：盖住这些位的掩码不起作用。</summary>
    private static ManagedValue Low(ManagedValue value, int bits) => value switch
    {
        BinaryValue { Op: BinOp.And, Right: ConstantValue { Bits: var mask } } masked when (mask & Expr.Mask(bits)) == Expr.Mask(bits) => Low(masked.Left, bits),
        ConversionValue { Kind: ConvKind.Truncate } cut when bits <= cut.Width => cut with { Operand = Low(cut.Operand, bits) },
        _ => value,
    };

    private static bool Integer(ConstantValue constant, ManagedTypes types) => types.Kind(constant.Type) == TypeKind.Int;

    /// <summary>左移常数位就是乘 2 的幂：元素大小是 2 的幂的实例写成左移，别的实例写成乘法。</summary>
    private static bool Shift(ManagedValue value, ManagedTypes types, out BinaryValue shift, out ConstantValue factor)
    {
        (shift, factor) = (null!, null!);
        if (value is not BinaryValue { Op: BinOp.Shl, Right: ConstantValue { Bits: var by } } found || types.Kind(found.Type) != TypeKind.Int || by >= (ulong)found.Width) return false;
        (shift, factor) = (found, new ConstantValue(1UL << (int)by, found.Type, found.Width));
        return true;
    }

    /// <summary>整数常量都换成零的方法体；常量按出现的次序记下来。</summary>
    private static ManagedBody Masked(ManagedBody body, List<ConstantValue> constants, ManagedTypes types)
    {
        ManagedValue Value(ManagedValue value)
        {
            if (Shift(value, types, out var shift, out var factor)) value = shift with { Op = BinOp.Mul, Right = factor };
            if (value is not ConstantValue constant || !Integer(constant, types)) return ManagedValues.Map(value, Value);
            constants.Add(constant);
            return constant with { Bits = 0 };
        }
        return ManagedValues.Map(body, Value);
    }

    private static ManagedBody Rewritten(ManagedBody body, Dictionary<int, ManagedValue> written, ManagedTypes types)
    {
        var next = 0;
        ManagedValue Value(ManagedValue value)
        {
            if (Shift(value, types, out var shift, out _))
            {
                var operand = Value(shift.Left);
                return written.TryGetValue(next++, out var size) ? shift with { Op = BinOp.Mul, Left = operand, Right = size } : shift with { Left = operand };
            }
            return value is ConstantValue constant && Integer(constant, types) ? written.GetValueOrDefault(next++, constant) : ManagedValues.Map(value, Value);
        }
        return ManagedValues.Map(body, Value);
    }

    private static ManagedValue Expression(ConstantValue constant, long factor, long offset, TypeRef parameter, ManagedTypes types)
    {
        ManagedValue size = new SizeOfValue(parameter, types.Int32);
        if (constant.Width == 64) size = new ConversionValue(ConvKind.ZeroExtend, size, constant.Type, 64);
        ManagedValue Constant(long value) => new ConstantValue((ulong)value & Expr.Mask(constant.Width), constant.Type, constant.Width);
        if (factor != 1) size = new BinaryValue(BinOp.Mul, size, Constant(factor), constant.Type, constant.Width);
        return offset == 0 ? size : new BinaryValue(BinOp.Add, size, Constant(offset), constant.Type, constant.Width);
    }
}

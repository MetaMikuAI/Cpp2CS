using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Values;
using Cpp2CS.Recovery.Calls;

namespace Cpp2CS.Recovery.Typing;

public sealed record OperationTypes(TypeRef? Result, IReadOnlyList<TypeRef?> Inputs);
public enum ArgumentSupply { Content, This, Default }

public sealed partial class TypeOracle
{
    /// <summary>运算的结果与各操作数的托管类型，供约束收集和下降共用。</summary>
    public OperationTypes OperationTypes(OpSym op, TypeRef? expected)
    {
        var natural = TypeOf(op);
        switch (op.Op.Kind)
        {
            case OperatorKind.Compare:
                var hint = TypeOf(op.Args[0]) ?? TypeOf(op.Args[1]);
                if (hint is not null && types.Kind(hint) == TypeKind.Struct && op.Args[1].Width == op.Args[0].Width
                    && types.Size(hint) * 8 == op.Args[0].Width && Innermost(hint).Type is var scalar
                    && (types.Kind(scalar) is TypeKind.Int or TypeKind.Bool || ManagedTypes.IsReferenceType(scalar))) hint = scalar;
                // 比的是对象里面的位置（fixed 得到的指针走到头没有）：按指针比，对象加整数不是值。
                if ((Interior(op.Args[0]) ?? Interior(op.Args[1])) is { } item) hint = new PointerRef(item);
                return new(types.Boolean, [hint, hint]);
            case OperatorKind.And or OperatorKind.Or: return new(types.Boolean, [types.Boolean, types.Boolean]);
            case OperatorKind.Not: return new(types.Boolean, [types.Boolean]);
            case OperatorKind.Select:
                var selected = Defined(op) ?? expected ?? types.Integer(op.Width is 8 or 16 or 32 or 64 ? op.Width : 64, true);
                return new(selected, [types.Boolean, selected, selected]);
            case OperatorKind.Binary when op.Width == 1 && op.Op.Binary is BinOp.And or BinOp.Or or BinOp.Xor:
                return new(types.Boolean, [types.Boolean, types.Boolean]);
            // 浮点运算的类型由运算决定：期望同宽整数时是结果的位重解释，运算本身仍是浮点的。
            case OperatorKind.Binary when natural is not null && types.Kind(natural) is TypeKind.Float or TypeKind.Double:
                return new(natural, [natural, natural]);
            case OperatorKind.Binary:
                var pointerBinary = op.Op.Binary is BinOp.Add or BinOp.Sub
                    && (expected is ByRefRef or PointerRef || natural is ByRefRef or PointerRef);
                var binary = expected is not null && (types.Kind(expected) == TypeKind.Int && types.ValueWidth(expected) == op.Width
                        || expected is ByRefRef or PointerRef && op.Op.Binary is BinOp.Add or BinOp.Sub)
                    ? expected : natural ?? Unconstrained(op.Width);
                if (pointerBinary && binary is ByRefRef or PointerRef)
                {
                    var leftType = TypeOf(op.Args[0]);
                    var rightType = TypeOf(op.Args[1]);
                    if (op.Op.Binary == BinOp.Add && leftType is not (ByRefRef or PointerRef) && rightType is ByRefRef or PointerRef)
                        return new(binary, [types.Int64, binary]);
                    if (op.Op.Binary == BinOp.Sub && rightType is ByRefRef or PointerRef)
                        return new(binary, [binary, binary]);
                    return new(binary, [binary, types.Int64]);
                }
                return new(binary, [binary, op.Op.Binary is BinOp.Shl or BinOp.LShr or BinOp.AShr ? types.Int32 : binary]);
            case OperatorKind.Unary:
                var unary = natural ?? (expected is not null && types.Kind(expected) == TypeKind.Int && types.ValueWidth(expected) == op.Width
                    ? expected : Unconstrained(op.Width));
                return new(unary, [unary]);
            case OperatorKind.Convert:
                var result = natural ?? (expected is not null && types.ValueWidth(expected) == op.Width ? expected : null);
                var width = op.Args[0].Width;
                var source = op.Op.Conversion switch
                {
                    ConvKind.SignExtend when width is not (8 or 16 or 32 or 64) => op.Width > 32 ? types.Int64 : types.Int32,
                    ConvKind.FloatToFloat or ConvKind.FloatToSInt or ConvKind.FloatToUInt => width == 32 ? types.Single : types.Double,
                    ConvKind.SIntToFloat or ConvKind.SignExtend when width is 8 or 16 or 32 or 64 => TypeOf(op.Args[0]) is { } t && types.Kind(t) == TypeKind.Int ? t : types.Integer(width, true),
                    ConvKind.UIntToFloat when width is 8 or 16 or 32 or 64 => types.Integer(width, false),
                    _ => TypeOf(op.Args[0]),
                };
                return new(result, [source]);
            default: return new(natural, op.Args.Select(TypeOf).ToArray());
        }
    }

    /// <summary>字符串或数组的引用加上偏移，指着其中一个字符或元素时，那个字符或元素的类型。</summary>
    private TypeRef? Interior(Sym address) => SymTable.Resolve(address) is OpSym { Width: 64, Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } }
        && (TypeOf(Decompose(address).Root) switch { ArrayRef { IsVector: true } array => array.Element, var type when types.String.Equals(type) => types.Char, _ => null }) is { } item
        && Pointed(address, item) is { Kind: LocationKind.StringChar or LocationKind.Element, Path.Count: 0 } ? item : null;

    /// <summary>调用中实参的类型；受约束调用的接收者是约束类型的托管地址。</summary>
    public static TypeRef ArgumentType(Call call, MethodRef callee, int index) => index < 0 && ConstraintOf(call) is { } constraint
        ? new ByRefRef(constraint) : ArgumentType(callee, index);

    public static TypeRef? ConstraintOf(Call call) => call.Op is { Kind: OpKind.InvokeConstrainedGeneric or OpKind.CallConstrained, Operand: ValueTuple<TypeRef, MethodRef> constrained } ? constrained.Item1 : null;

    public static TypeRef ArgumentType(MethodRef callee, int index) => index < 0
        ? callee.Method.Owner.IsValueType ? new ByRefRef(callee.DeclaringType) : callee.DeclaringType
        : callee.Concrete(callee.Method.Parameters[index].Type);

    /// <summary>
    /// 原生被调方不读取的位置，只有无法按签名解释时才用类型正确的无关值。寄存器被前一次调用破坏之后没有再写过，也说明被调方不读它：
    /// C++ 里实参总是有值的，只有编译器查过被调方的代码、知道它不用这个形参，才会不给。
    /// </summary>
    public ArgumentSupply Supply(CallShape shape, MachineValue value, TypeRef type, Sym content)
    {
        var parts = SymTable.Segments(content);
        var missing = parts.All(p => p is UndefSym or UnknownSym { Kind: UnknownKind.Clobbered });
        var registers = value.Pieces.Select(p => p.Register).ToArray();
        // 只有一部分没有定义的（按窄类型返回的高位）仍要给，不算省掉。
        var omitted = missing && !parts.Any(p => p is UndefSym) && shape.Call is { Op: null, Kind: CallKind.Direct or CallKind.Tail };
        if (value.Transfer is not (Transfer.Value or Transfer.Reference) || registers.Length == 0 || !omitted && !registers.All(shape.Unused.Contains)) return ArgumentSupply.Content;
        // ref 实参：寄存器里不是哪个变量的地址时，随便哪个那种类型的变量都一样。值类型的接收者也是 ref。
        if (value.Transfer == Transfer.Reference)
            return value.Size > 0 && type is ByRefRef { Element: var element } && !SharedTypes.IsVariableSized(element)
                && SymTable.Resolve(content) is not LocalSym && TypeOf(content) is not (ByRefRef or PointerRef)
                && Locate(content, Math.Max(8, value.Size * 8)) is null && Pointed(content, element) is null
                    ? value.Index < 0 && !method.Method.IsStatic && type.Equals(Parameter(-1)) ? ArgumentSupply.This : ArgumentSupply.Default : ArgumentSupply.Content;
        if (!missing && Interpretable(content, type, [])) return ArgumentSupply.Content;
        if (value.Index < 0 && !method.Method.IsStatic && Parameter(-1) is { } self && (self.Equals(type) || types.IsAssignable(self, type))) return ArgumentSupply.This;
        return ManagedTypes.IsReferenceType(type) || types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Pointer or TypeKind.Struct
            ? ArgumentSupply.Default : ArgumentSupply.Content;
    }

    /// <summary>值的每条路径都能按类型解释。φ 的下界略过没有类型的来源（寄存器里的残值），这里逐路径核对。</summary>
    private bool Interpretable(Sym content, TypeRef type, HashSet<Sym> seen)
    {
        content = SymTable.Resolve(content);
        if (!seen.Add(content) || content is UndefSym) return true;
        if (content is ConstSym) return true;
        // 零扩展的窄值（例如机器按字宽传递的 bool）高位全零，低位能按目标类型解释时整体就是该类型的零扩展值。
        if (content is ConcatSym concat && concat.Parts.Skip(1).All(p => p is ConstSym { Value: 0 } or UndefSym)
            && TypeOf(concat.Parts[0]) is { } low && Compatible(low, type)) return true;
        if (content is PhiSym { Projection: null } phi) return phi.Sources.All(s => s is null || Interpretable(s, type, seen));
        return TypeOf(content) is { } actual && Compatible(actual, type) || type is PointerRef && Interior(content) is not null;
    }

    private bool Compatible(TypeRef actual, TypeRef expected) =>
        actual.Equals(expected) || types.IsAssignable(actual, expected)
        || types.Kind(actual) == TypeKind.Bool && types.Kind(expected) == TypeKind.Bool;

    public (Sym Owner, TypeRef Type)? ClassIdentity(Sym left, Sym right)
    {
        foreach (var (a, b) in new[] { (left, right), (right, left) })
            if (ClassOwner(a) is { } owner && SymTable.Resolve(b) is EntitySym { Symbol: { Kind: SymbolKind.Class, Value: DefinitionRef type } }
                && (type.Definition.Attributes & System.Reflection.TypeAttributes.Sealed) != 0) return (owner, type);
        return null;
    }

    /// <summary>
    /// 跳转表的选择值：目标中唯一一次读取的下标，二级索引表时是内层读取的下标。地址归一时，下标的倍数会并进比例、偏置会并进常量偏移，
    /// 因此按识别时的表地址与步长换算回第几项；不能整除或表的地址不是常量时为 null。
    /// </summary>
    public Sym? TableIndex(Sym target, JumpTable table)
    {
        var stack = new Stack<Sym>();
        stack.Push(target);
        ReadSym? found = null;
        while (stack.TryPop(out var next))
        {
            switch (SymTable.Resolve(next))
            {
                case ReadSym read:
                    if (found is not null) return null;
                    found = read;
                    break;
                case SliceSym slice: stack.Push(slice.Base); break;
                case ConcatSym concat: foreach (var part in concat.Parts) stack.Push(part); break;
                case OpSym op: foreach (var arg in op.Args) stack.Push(arg); break;
            }
        }
        if (found is null || !table.TwoLevel) return found is null ? null : Selector(found);
        return Terms(found) is var (outer, _, _) && StripTableExtension(outer) is ReadSym inner ? Selector(inner) : null;

        // 地址写成 常量 + 下标 * 比例。
        (Sym Index, int Scale, ulong Constant)? Terms(ReadSym read)
        {
            var address = SymTable.Resolve(read.Address);
            var (root, offset, index, scale) = Decompose(address);
            if (index is null) return root is ConstSym || ReferenceEquals(root, address) ? null : (root, 1, (ulong)offset);
            return root is ConstSym constant ? (index, scale, constant.Value + (ulong)offset) : ReferenceEquals(root, address) ? (index, scale, (ulong)offset) : null;
        }

        Sym? Selector(ReadSym read)
        {
            if (table.Stride <= 0 || Terms(read) is not var (index, scale, constant)) return null;
            var bias = (long)(constant - table.Address);
            if (scale % table.Stride != 0 || bias % table.Stride != 0) return null;
            var (times, first) = (scale / table.Stride, bias / table.Stride);
            if (times == 1 && first == 0) return index;
            var scaled = values.Syms.Binary(BinOp.Mul, values.Syms.ZeroExtend(index, 64), values.Syms.Const((ulong)times, 64), 64);
            return values.Syms.Slice(values.Syms.Binary(BinOp.Add, scaled, values.Syms.Const((ulong)first, 64), 64), 0, 32);
        }

        static Sym StripTableExtension(Sym value)
        {
            while (true)
            {
                value = SymTable.Resolve(value);
                if (value is OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend or ConvKind.ZeroExtend or ConvKind.Truncate }, Args: [var inner] }) value = inner;
                else if (value is ConcatSym { Parts: [var low, ConstSym { Value: 0 }] }) value = low;
                else if (value is SliceSym { Low: 0 } slice) value = slice.Base;
                else return value;
            }
        }
    }
}

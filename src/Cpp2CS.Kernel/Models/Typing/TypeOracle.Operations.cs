using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Kernel.Models.Calls;

namespace Cpp2CS.Kernel.Models.Typing;

public sealed record OperationTypes(TypeRef? Result, IReadOnlyList<TypeRef?> Inputs);
public enum ArgumentSupply { Content, Default, UnprovenReceiver }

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
                // 整数谓词比较同宽的位表示。即使切片的来源未知，缺口也须保留这段位宽。
                if (hint is null && op.Op.Cond <= Cond.Uge && op.Args[0].Width == op.Args[1].Width && op.Args.All(BitRepresentation))
                    hint = Unconstrained(op.Args[0].Width);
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
                var binary = expected is not null && types.Kind(expected) == TypeKind.Int && types.ValueWidth(expected) == op.Width
                    ? expected : natural ?? Unconstrained(op.Width);
                return new(binary, [binary, op.Op.Binary is BinOp.Shl or BinOp.LShr or BinOp.AShr or BinOp.Ror ? types.Int32 : binary]);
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

    // 其它结果槽代表未建模的寄存器输出，不能提供 newobj 的接收者。
    internal static ResultSym? AllocatedReceiver(MethodRef constructor, MachineSignature signature, IReadOnlyList<Sym> contents) =>
        constructor.Method.IsReferenceConstructor && signature.Arguments is [{ Index: -1, Transfer: Transfer.Value }, ..]
        && contents is [var self, ..] && SymTable.Resolve(self) is ResultSym { IsAllocatedObject: true } allocated ? allocated : null;

    /// <summary>调用中实参的类型；受约束调用的接收者是约束类型的托管地址。</summary>
    public static TypeRef ArgumentType(Call call, MethodRef callee, int index) => index < 0 && ConstraintOf(call) is { } constraint
        ? new ByRefRef(constraint) : ArgumentType(callee, index);

    public static TypeRef? ConstraintOf(Call call) => call.Op is { Kind: OpKind.InvokeConstrainedGeneric or OpKind.CallConstrained, Operand: ValueTuple<TypeRef, MethodRef> constrained } ? constrained.Item1 : null;

    public static TypeRef ArgumentType(MethodRef callee, int index) => callee.Argument(index).Type;

    /// <summary>原生被调方不读取的按值槽。接收者须有实例来源，普通形参才可用未观察的默认值。</summary>
    public ArgumentSupply Supply(CallShape shape, MachineValue value, TypeRef type, Sym content)
    {
        if (value.Transfer != Transfer.Value || value.Pieces.Length == 0 || !value.Pieces.All(p => shape.Unused.Contains(p.Register))) return ArgumentSupply.Content;
        var receiver = value.Index < 0;
        if (Interpretable(content, type, receiver)) return ArgumentSupply.Content;
        if (receiver) return ArgumentSupply.UnprovenReceiver;
        return ManagedTypes.IsReferenceType(type) || types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Pointer or TypeKind.Struct
            ? ArgumentSupply.Default : ArgumentSupply.Content;
    }

    /// <summary>值的每条路径都能按类型解释。φ 的下界略过没有类型的来源（寄存器里的残值），这里逐路径核对。</summary>
    private bool Interpretable(Sym content, TypeRef type, bool receiver)
    {
        bool Compatible(Sym source)
        {
            source = SymTable.Resolve(source);
            if (source is UndefSym) return !receiver;
            if (source is UnknownSym) return false;
            if (!receiver && source is ConstSym c)
                return types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Pointer
                    || c.Value == 0 && ManagedTypes.IsReferenceType(type);
            if (!receiver && source is ConcatSym { Parts: [var low, ..] } concat
                && concat.Parts.Skip(1).All(static p => p is ConstSym { Value: 0 } or UndefSym))
                return Compatible(low);
            return TypeOf(source) is { } actual && types.IsAssignable(actual, type);
        }
        content = SymTable.Resolve(content);
        return content is PhiSym phi && (receiver || phi.Projection is null)
            ? phi.AllSources(Compatible, requireEverySource: receiver) : Compatible(content);
    }

    // 另一条边缺少来源时，完整传入的托管参数仍可在自己的边上使用。参数值在合流之后读取无副作用。
    internal (Sym When, ArgSym Argument)? ReceiverEdge(Call call, TypeRef type, Sym content)
    {
        if (!ManagedTypes.IsReferenceType(type) || SymTable.Resolve(content) is not PhiSym { Sources.Length: 2 } phi
            || !NormalChoice(phi, values.BlockOf(call))) return null;
        for (var i = 0; i < phi.Sources.Length; i++)
            if (SymTable.Resolve(phi.Sources[i]!) is ArgSym argument && argument.Width == Layout.PointerBits
                && Parameter(argument.Index) is { } actual && types.IsAssignable(actual, type))
                return (FromEdge(phi, i), argument);
        return null;
    }

    public (Sym Owner, TypeRef Type)? ClassIdentity(Sym left, Sym right)
    {
        foreach (var (a, b) in new[] { (left, right), (right, left) })
            if (ClassOwner(a) is { } owner && SymTable.Resolve(b) is EntitySym { Symbol: { Kind: SymbolKind.Class, Value: DefinitionRef type } }
                && (type.Definition.Attributes & System.Reflection.TypeAttributes.Sealed) != 0) return (owner, type);
        return null;
    }

    /// <summary>密封类相等或内联继承检查结果的条件选择（Select(match, obj, 0) / Select(!match, 0, obj)），等价于 isinst T。</summary>
    public (Sym Object, TypeRef Type)? IsInstSelect(OpSym select)
    {
        if (select.Width != Layout.PointerBits
            || select is not { Op.Kind: OperatorKind.Select, Args: [var condition, var whenTrue, var whenFalse] })
            return null;
        var t = SymTable.Resolve(whenTrue);
        var f = SymTable.Resolve(whenFalse);
        Sym candidate;
        bool trueArm;
        if (f is ConstSym { Value: 0 }) { candidate = t; trueArm = true; }
        else if (t is ConstSym { Value: 0 }) { candidate = f; trueArm = false; }
        else return null;

        var cond = SymTable.Resolve(condition);
        while (cond is OpSym { Op.Kind: OperatorKind.Not, Args: [var inner] })
        {
            cond = SymTable.Resolve(inner);
            trueArm = !trueArm;
        }

        if (cond is OpSym { Op: { Kind: OperatorKind.Compare, Cond: Cond.Eq or Cond.Ne }, Args: [var left, var right] } cmp)
        {
            if (ClassIdentity(left, right) is var (owner, sealedType)
                && ReferenceEquals(SymTable.Resolve(owner), candidate)
                && (cmp.Op.Cond == Cond.Eq) == trueArm)
                return (candidate, sealedType);

            Sym? nonZero = SymTable.Resolve(right) is ConstSym { Value: 0 } ? left
                : SymTable.Resolve(left) is ConstSym { Value: 0 } ? right : null;
            if (nonZero is not null && TypeCheckOwner(nonZero) is var (tcOwner, tcType)
                && ReferenceEquals(SymTable.Resolve(tcOwner), candidate)
                && (cmp.Op.Cond == Cond.Ne) == trueArm)
                return (candidate, tcType);
        }
        else if (trueArm && TypeCheckOwner(cond) is var (directOwner, directType)
            && ReferenceEquals(SymTable.Resolve(directOwner), candidate))
        {
            return (candidate, directType);
        }
        return null;
    }

    /// <summary>剥离零扩展与低位切片后，若值来自 OpKind.TypeCheck，返回被检对象与目标类型。</summary>
    internal (Sym Owner, TypeRef Type)? TypeCheckOwner(Sym value)
    {
        for (var depth = 0; depth < 8; depth++)
        {
            value = SymTable.Resolve(value);
            if (value is SliceSym { Low: 0 } slice) { value = slice.Base; continue; }
            if (value is ConcatSym { Parts: [var low, ..] } concat && concat.Parts.Skip(1).All(static p => p is ConstSym { Value: 0 }))
            { value = low; continue; }
            if (value is OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.ZeroExtend or ConvKind.Truncate }, Args: [var inner] })
            { value = inner; continue; }
            if (value is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.And }, Args: [var masked, ConstSym { Value: 1 }] })
            { value = masked; continue; }
            break;
        }
        if (value is ResultSym { Index: 0, Site: { Op: { Kind: OpKind.TypeCheck, Operand: TypeRef target } } check }
            && values.Operands(check) is [_, var klass] && ClassOwner(klass) is { } owner)
            return (owner, target);
        return null;
    }

    /// <summary>跳转表目标中唯一一次读取的比例下标（支持常量基址缩放表与两级字节索引表）。</summary>
    public Sym? TableIndex(Sym target)
    {
        var stack = new Stack<Sym>();
        stack.Push(target);
        Sym? found = null;
        while (stack.TryPop(out var next))
        {
            switch (SymTable.Resolve(next))
            {
                case ReadSym read:
                    if (found is not null) return null;
                    if (ExtractTableReadIndex(read) is not { } index) return null;
                    found = index;
                    break;
                case SliceSym slice: stack.Push(slice.Base); break;
                case ConcatSym concat: foreach (var part in concat.Parts) stack.Push(part); break;
                case OpSym op: foreach (var arg in op.Args) stack.Push(arg); break;
            }
        }
        return found;
    }

    private Sym? ExtractTableReadIndex(ReadSym read, int depth = 0)
    {
        if (depth > 2) return null;
        var (root, _, index, _) = Decompose(read.Address);
        if (index is null && AddressTerms(read.Address) is { Root: null, Index: { } scaledIndex })
            index = scaledIndex;
        index ??= root is ConstSym || ReferenceEquals(root, SymTable.Resolve(read.Address)) ? null : root;
        if (index is null) return null;
        if (UnwrapZeroExtendedRead(index) is { Width: 8 or 16 } innerRead)
            return ExtractTableReadIndex(innerRead, depth + 1);
        return index;
    }

    private static ReadSym? UnwrapZeroExtendedRead(Sym sym) => SymTable.Resolve(sym) switch
    {
        ReadSym read => read,
        ConcatSym { Parts: [var low, ConstSym { Value: 0 }] } => UnwrapZeroExtendedRead(low),
        OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.ZeroExtend }, Args: [var inner] } => UnwrapZeroExtendedRead(inner),
        _ => null,
    };
}

using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

public sealed partial class TypeOracle
{
    /// <summary>字段内部的位片先回到完整标量字段，再做移位与掩码；不跨字段或读取填充。</summary>
    public (Sym Value, TypeRef Type, int Low)? EnclosingScalar(SliceSym slice)
    {
        IEnumerable<(int Bit, int Width, TypeRef Type)> fields = slice.Base is ReadSym read && Parts(read) is { } parts
            ? parts.Select(p => (p.Bit, p.Width, p.Leaf.Type))
            : TypeOf(slice.Base) is DefinitionRef structure && types.Kind(structure) == TypeKind.Struct
                ? types.Projections(structure).Select(p => (p.Bit, p.Width, p.Type)) : [];
        foreach (var (bit, width, type) in fields)
            if (types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double
                && slice.Low >= bit && slice.Low + slice.Width <= bit + width
                && (slice.Low != bit || slice.Width != width))
                return (values.Syms.Slice(slice.Base, bit, width), type, slice.Low - bit);
        return null;
    }

    /// <summary>
    /// 跨多个字段的位片按字段边界分段：每段是一个字段内的位片，Bit 是它在位片中的位置。
    /// 位片落到填充或布局未知时为 null，不解释没有字段的位。
    /// </summary>
    public IReadOnlyList<(int Bit, Sym Piece)>? FieldPieces(SliceSym slice) => FieldPieces(slice.Base, slice.Low, slice.Width);

    /// <summary>值 source 的 [low, low+width) 位按字段边界分段；相邻字段合并的读取本身就是这种值。</summary>
    public IReadOnlyList<(int Bit, Sym Piece)>? FieldPieces(Sym source, int low, int width)
    {
        IEnumerable<(int Bit, int Width)> fields = source is ReadSym read && Parts(read) is { } parts
            ? parts.Select(p => (p.Bit, p.Width))
            : TypeOf(source) is DefinitionRef structure && types.Kind(structure) == TypeKind.Struct
                ? types.Projections(structure).Select(p => (p.Bit, p.Width)) : [];
        var pieces = new List<(int, Sym)>();
        var (at, end) = (low, low + width);
        foreach (var (bit, size) in fields.OrderBy(f => f.Bit))
        {
            if (at == end || bit >= end) break;
            if (bit + size <= at) continue;
            if (bit > at) return null;
            var stop = Math.Min(end, bit + size);
            pieces.Add((at - low, values.Syms.Slice(source, at, stop - at)));
            at = stop;
        }
        return at == end && pieces.Count > 1 ? pieces : null;
    }

    /// <summary>合流投影已有完整结构体载体时保留该整体，让后续字段访问共用同一接收者。</summary>
    public (PhiSym Whole, TypeRef WholeType, IReadOnlyList<FieldRef> Path, TypeRef Type)? ProjectedField(PhiSym phi) =>
        phi.Projection is var (whole, low) && TypeOf(whole) is DefinitionRef structure
        && types.Project(structure, low, phi.Width) is { } field
            ? (whole, structure, field.Path, field.Type) : null;

    /// <summary>标量合流的投影复用完整载体，避免为循环中的每一级截断建立新的合流。</summary>
    public (PhiSym Whole, TypeRef Type, int Low)? ProjectedScalar(PhiSym phi) =>
        phi.Width is > 1 and < 64 and not (8 or 16 or 32)
        && phi.Projection is var (whole, low) && ScalarBits(whole, []) && IntegerRepresentation(whole) is var (source, integer)
        && low + phi.Width <= types.Bits(integer) ? (whole, source, low) : null;

    /// <summary>
    /// 各入边都是相邻字段合并的宽读取、自身没有类型的合流只是搬运；它的片按各入边的片合流，类型由字段给出。
    /// 64 位的合并读取也可能含填充（ldp 成对读出带填充的结构体），不能拼成整数，同样按片合流。
    /// </summary>
    public PhiSym? UntypedWidePhiPiece(SliceSym slice) =>
        slice.Base is PhiSym { Projection: null, Width: >= 64 } phi && TypeOf(phi) is null
        && phi.Sources.All(s => s is not null && SymTable.Resolve(s) is ReadSym read && Parts(read) is not null)
            ? values.Syms.Projection(phi, slice.Low, slice.Width) : null;

    private bool ScalarBits(Sym value, HashSet<Sym> seen)
    {
        value = SymTable.Resolve(value);
        if (!seen.Add(value)) return true;
        return value switch
        {
            ConstSym => true,
            PhiSym phi => phi.Sources.Length > 0 && phi.Sources.All(s => s is not null && ScalarBits(s, seen)),
            ConcatSym concat => concat.Parts.All(p => ScalarBits(p, seen)),
            SliceSym slice => ScalarBits(slice.Base, seen),
            OpSym operation when ModularArithmetic(operation) is not null => operation.Args.All(a => ScalarBits(a, seen)),
            _ => TypeOf(value) is { } type
                && types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Pointer,
        };
    }

    /// <summary>标量位型的整数载体；浮点位片先按同宽整数解释，保留 NaN、符号与负零的原始位。</summary>
    public (TypeRef Source, TypeRef Integer)? IntegerRepresentation(Sym value)
    {
        var source = TypeOf(value) ?? (value is PhiSym ? Unconstrained(value.Width) : null);
        if (source is null) return null;
        return types.Kind(source) switch
        {
            TypeKind.Int or TypeKind.Bool or TypeKind.Pointer => (source, source),
            TypeKind.Float => (source, types.Int32),
            TypeKind.Double => (source, types.Int64),
            _ => null,
        };
    }

    /// <summary>类指针所属的对象：引用类型对象偏移 0 处的 64 位读取；对象的类指针不可变，各入边读同一对象的合流仍是它。</summary>
    public Sym? ClassOwner(Sym klass)
    {
        klass = SymTable.Resolve(klass);
        if (klass is PhiSym { Projection: null } phi)
        {
            Sym? owner = null;
            foreach (var source in phi.Sources)
            {
                if (source is null || SymTable.Resolve(source) is not ReadSym read || ClassOwner(read) is not { } root || owner is not null && !ReferenceEquals(owner, root)) return null;
                owner = root;
            }
            return owner;
        }
        return klass is ReadSym { Width: 64 } direct && Decompose(direct.Address) is (var address, 0, null, _)
            && TypeOf(address) is { } type && ManagedTypes.IsReferenceType(type) ? address : null;
    }

    /// <summary>
    /// 访问用的下标就是检查过的那个。元素按 64 位下标访问时，检查可以只看它的低 32 位；反过来，检查看了 64 位而元素只用低 32 位，界外的情形不同。
    /// 检查和寻址各用一个计数器时，要证明它们每一步都相等。
    /// </summary>
    public static bool SameIndex(SymTable syms, Sym used, Sym tested)
    {
        (used, tested) = (ArrayIndex(syms, used), ArrayIndex(syms, tested));
        return ReferenceEquals(used, tested) || used.Width is 32 or 64 && tested.Width == 32 && syms.Slice(used, 0, 32) is var low
            && (ReferenceEquals(low, tested) || low is PhiSym counter && tested is PhiSym other && Congruence.Shift(syms, counter, other) == 0);
    }

    /// <summary>
    /// 托管数组下标的来源：去掉比例寻址丢弃的高位与 32 位扩展，供元素访问和边界检查共同使用。
    /// 截到 32 位是源码里的转换（a[(int)x]），下标就是截断之后的值，不能换成截断之前的；截自更宽的结构体时取的是它的字段，只补回丢掉的高位。
    /// 这些表示仅在数组的越界语义下等价，不用于非托管指针的字节偏移。
    /// </summary>
    public static Sym ArrayIndex(SymTable syms, Sym index)
    {
        while (true)
        {
            index = Restored(syms, index);
            if (index is OpSym { Op: { Kind: OperatorKind.Convert } op, Args: [{ Width: 32 } narrow] } && op.Conversion == ConvKind.SignExtend) index = narrow;
            else if (index is ConcatSym { Parts: [{ Width: 32 } low, ConstSym { Value: 0 }] }) index = low;
            else return index;
        }
    }

    /// <summary>
    /// 比例寻址把下标左移，移出 64 位的高位不在下标里：补回原来的 64 位值，乘上倍数之后按 2^64 取模不变。
    /// 几个倍数归并、几个下标相加之后倍数变小，不补回来就丢掉了负数的高位。
    /// </summary>
    private static Sym Restored(SymTable syms, Sym index) => SymTable.Resolve(index) switch
    {
        SliceSym { Low: 0, Width: > 32 and < 64, Base.Width: >= 64 } slice => SymTable.Resolve(syms.Slice(slice.Base, 0, 64)),
        PhiSym { Projection: { Low: 0, Whole.Width: >= 64 } projection, Width: > 32 and < 64 } => SymTable.Resolve(syms.Slice(projection.Whole, 0, 64)),
        var other => other,
    };

    /// <summary>数组长度的来源：长度是 32 位的，读成 64 位再截断、或者扩展到 64 位都是同一个值。</summary>
    public static Sym LengthSource(Sym index)
    {
        while (true)
        {
            index = SymTable.Resolve(index);
            if (index is SliceSym { Low: 0, Width: >= 32 } slice && slice.Base.Width > slice.Width) index = slice.Base;
            else if (index is PhiSym { Projection: { Low: 0 } projection, Width: >= 32 } phi && projection.Whole.Width > phi.Width) index = projection.Whole;
            else if (index is OpSym { Op: { Kind: OperatorKind.Convert } op, Args: [{ Width: 32 } narrow] } && op.Conversion == ConvKind.SignExtend) index = narrow;
            else if (index is ConcatSym { Parts: [{ Width: 32 } low, ConstSym { Value: 0 }] }) index = low;
            else return index;
        }
    }
}

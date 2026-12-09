using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

public sealed partial class TypeOracle
{
    private IReadOnlyList<(ValueProjection Field, int Bit, int Width)>? LoadedFields(Sym source, int low, int width)
    {
        IEnumerable<ValueProjection> fields;
        if (source is ReadSym read && Parts(read) is { } parts)
            fields = parts.Select(p => new ValueProjection(p.Leaf.Path, p.Leaf.Type, p.Bit, p.Width));
        else if (TypeOf(source) is DefinitionRef structure && types.Kind(structure) == TypeKind.Struct)
            fields = types.Projections(structure);
        else return null;
        return ValueProjection.Cover(fields, low, width, source.Width);
    }

    /// <summary>字段内部的位片先回到完整标量字段，再做移位与掩码。</summary>
    public (Sym Value, TypeRef Type, int Low)? EnclosingScalar(SliceSym slice) =>
        LoadedFields(slice.Base, slice.Low, slice.Width) is [{ Field: var field }]
        && field.Width != slice.Width && types.Kind(field.Type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double
            ? (values.Syms.Slice(slice.Base, field.Bit, field.Width), field.Type, slice.Low - field.Bit) : null;

    /// <summary>跨字段的位片按相邻字段边界分段，Bit 是片段在位片中的起点。</summary>
    public IReadOnlyList<(int Bit, Sym Piece)>? FieldPieces(SliceSym slice) => FieldPieces(slice.Base, slice.Low, slice.Width);

    public IReadOnlyList<(int Bit, Sym Piece)>? FieldPieces(Sym source, int low, int width) =>
        LoadedFields(source, low, width) is { Count: > 1 } pieces
            ? pieces.Select(p => (p.Bit - low, values.Syms.Slice(source, p.Bit, p.Width))).ToArray() : null;

    /// <summary>合流投影已有完整结构体载体时保留该整体，让后续字段访问共用同一接收者。</summary>
    public (PhiSym Whole, TypeRef WholeType, IReadOnlyList<FieldRef> Path, TypeRef Type)? ProjectedField(PhiSym phi) =>
        phi.Projection is var (whole, low) && TypeOf(whole) is DefinitionRef structure
        && types.Project(structure, low, phi.Width) is { } field && HasAggregateOrigins(whole, structure)
            ? (whole, structure, field.Path, field.Type) : null;

    /// <summary>整体类型是各入边的共同来源时才借用其字段。栈槽或寄存器复用时，一路完整结构体不能替另一路标量证明布局。</summary>
    private bool HasAggregateOrigins(PhiSym whole, DefinitionRef structure)
    {
        var found = false;
        var nativeOuter = false;
        var wrapped = false;
        var width = types.StorageBits(structure);
        foreach (var value in SymTable.ChoiceLeaves(whole, throughSelect: true))
        {
            if (value is null || value.Width != width) return false;
            if (value is not ConstSym { Value: 0 })
            {
                var origin = TypeOf(value);
                if (TypeRefs.Representations.Equals(structure, origin)) nativeOuter = true;
                // 同一表示链上的内层结构体已覆盖外层的全部位；入边仍由 Coerce 证明合法的托管构造。
                else if (origin is DefinitionRef inner && types.Kind(inner) == TypeKind.Struct && Representation(structure).Any(layer => TypeRefs.Representations.Equals(layer.Type, inner)))
                    wrapped = true;
                else return false;
            }
            found = true;
        }
        return found && (!wrapped || nativeOuter);
    }

    /// <summary>标量合流的投影复用完整载体，避免为循环中的每一级截断建立新的合流。</summary>
    public (PhiSym Whole, TypeRef Type, int Low)? ProjectedScalar(PhiSym phi) =>
        phi.Width is > 1 and < 64 and not (8 or 16 or 32)
        && phi.Projection is var (whole, low) && ScalarBits(whole, []) && IntegerRepresentation(whole) is var (source, integer)
        && low + phi.Width <= types.Bits(integer) ? (whole, source, low) : null;

    /// <summary>
    /// 混用标量与结构体的合流按实际读取的片在各入边取值。无类型的相邻字段宽读取也按片合流，避免解释字段间的填充。
    /// </summary>
    public PhiSym? PhiPiece(SliceSym slice)
    {
        if (slice.Base is not PhiSym { Projection: null } phi) return null;
        var byEdge = TypeOf(phi) switch
        {
            DefinitionRef structure when types.Kind(structure) == TypeKind.Struct => !HasAggregateOrigins(phi, structure),
            null when phi.Width >= 64 => phi.Sources.All(s => s is not null && SymTable.Resolve(s) is ReadSym read && Parts(read) is not null),
            _ => false,
        };
        return byEdge ? values.Syms.Projection(phi, slice.Low, slice.Width) : null;
    }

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
    public (TypeRef Source, TypeRef Integer)? IntegerRepresentation(Sym value) =>
        IntegerRepresentation(TypeOf(value) ?? (value is PhiSym ? Unconstrained(value.Width) : null));

    internal (TypeRef Source, TypeRef Integer)? IntegerRepresentation(TypeRef? source)
    {
        if (source is null) return null;
        return types.Kind(source) switch
        {
            TypeKind.Int or TypeKind.Bool or TypeKind.Pointer => (source, source),
            TypeKind.Float => (source, types.Int32),
            TypeKind.Double => (source, types.Int64),
            _ => null,
        };
    }

    // 即使不能在原址消除实际解引用，所有来源仍可能共同指名一条注册行。
    internal (RgctxTable? Table, RgctxSlot? Slot)? UnverifiedRgctxRead(ReadSym read)
    {
        var (pointer, offset, index, _) = AddressTerms(read.Address);
        if (pointer is not (ReadSym or PhiSym { Projection: null } or OpSym { Op.Kind: OperatorKind.Select })) return null;
        RgctxTable? known = null;
        var agreed = true;
        foreach (var source in SymTable.ChoiceLeaves(pointer, throughSelect: true, requireWhole: true))
        {
            if (source is not ReadSym load || load.Width != Layout.PointerBits
                || AddressTerms(load.Address) is not (EntitySym owner, var field, null, _)
                || RgctxTable.At(RuntimeLayout, owner.Symbol, field) is not { } table) agreed = false;
            else if (known is null) known = table;
            else if (!known.Value.Owner.Equals(table.Owner)) agreed = false;
        }
        if (known is null) return null;
        if (!agreed) return (null, null);
        return (known, index is null ? known.Value.Registered(facts.Registrations, offset, read.Width, Layout) : null);
    }

    internal static string DescribeUnverifiedRead((RgctxTable? Table, RgctxSlot? Slot) read) => read switch
    {
        { Slot: { } slot } => $"泛型表 {slot.Table.Owner.Value} 字节偏移 {slot.Offset} 登记为 {slot.Definition}，实际表项的读取仍未核实",
        { Table: { } table } => $"泛型上下文表项读取未证实，可能的表来源为 {table.Owner.Value}",
        _ => "泛型上下文表项读取未证实，各条路径未确定同一张表",
    };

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
    /// 托管数组下标的来源：去掉比例寻址丢弃的高位与 32 位扩展，供元素访问和边界检查共同使用。
    /// 这些表示仅在数组的越界语义下等价，不用于非托管指针的字节偏移。
    /// </summary>
    public static Sym ArrayIndex(Sym index)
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

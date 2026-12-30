using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

/// <summary>区域表：基址的类型决定它指向的内存怎么排。定位、合流地址的类型和填充的判断都从这里取。</summary>
public sealed partial class TypeOracle
{
    /// <summary>
    /// 基址之后 Start 字节处放着 Element；Repeats 时一个接一个排下去，长度不由这里给出。Kind 是落在里面的位置的种类。
    /// 对象的 Element 是它自己，Start 是对象头之后，字段沿基类链找。Through：基址要按这个类型看待。Outer：先进入基址这个值的这条字段链。
    /// </summary>
    private readonly record struct Region(LocationKind Kind, TypeRef Element, int Start, bool Repeats)
    {
        public TypeRef? Through { get; init; }
        public IReadOnlyList<FieldRef> Outer { get; init; } = [];
        /// <summary>多维数组的维数。</summary>
        public int Rank { get; init; }
    }

    private Region? RegionOf(Sym root)
    {
        var type = TypeOf(root);
        if (Referent(type) is { } referent) return new(LocationKind.Reference, referent, 0, true) { Through = new ByRefRef(referent) };
        // 只包住一个数组引用的结构体值：它的位就是这个引用，内联的取值化简后直接按数组访问。
        if (ArrayView(root) is { } array)
            return new(array.IsVector ? LocationKind.Element : LocationKind.MultiElement, array.Element, Layout.ArrayData, true)
            { Rank = array.Rank, Through = type is ArrayRef ? null : array };
        switch (type)
        {
            case DefinitionRef { Definition.FullName: "System.String" }:
                return new(LocationKind.StringChar, types.Char, Layout.StringChars, true);
            case DefinitionRef reference when ManagedTypes.IsReferenceType(reference):
                return new(LocationKind.Instance, reference, Layout.ObjectHeaderSize, false);
            // 约束到基类的类型参数：实例字段按基类的布局。
            case GenericParameterRef { ReferenceBase: { } constraint }:
                return new(LocationKind.Instance, Substitute(constraint), Layout.ObjectHeaderSize, false);
            // 只有一个引用字段的结构体值：它的位就是这个引用，内联的取值方法化简后直接从它解引用。
            case DefinitionRef wrapper when types.Kind(wrapper) == TypeKind.Struct && types.Size(wrapper) == 8
                && FieldAt(wrapper, Layout.ObjectHeaderSize, 64, false, false) is var (only, held)
                && held is DefinitionRef { Definition.FullName: not "System.String" } inner && ManagedTypes.IsReferenceType(inner):
                return new(LocationKind.Instance, inner, Layout.ObjectHeaderSize, false) { Outer = only };
            case PointerRef pointer:
                return new(LocationKind.Reference, ManagedTypes.IsVoid(pointer.Element) && BufferElement(root) is { } buffered ? buffered : pointer.Element, 0, true);
            case ByRefRef reference:
                // 栈上的一个局部、结构体自己的 this 只有一个，后面排着的不是同类的元素。
                return new(LocationKind.Reference, reference.Element, 0, root is not (LocalSym or ArgSym { Index: < 0 }));
        }
        return null;
    }

    /// <summary>void* 指着的内容：没有声明类型，按访问的宽度当成整数。</summary>
    public bool Untyped(Location location) => ManagedTypes.IsVoid(location.Type)
        || location is { Reinterpreted: true, Base: { } root } && TypeOf(root) is PointerRef { Element: var pointee } && ManagedTypes.IsVoid(pointee);

    /// <summary>值本身就是一个 ref T 的库类型：所指的类型；其他类型为 null。</summary>
    public static TypeRef? Referent(TypeRef? type) => LibraryContracts.Referent(type);

    /// <summary>无类型指针按库的约定指向的元素类型：指针是登记过的字段的读取，或结构体值里这个字段的片。</summary>
    public TypeRef? BufferElement(Sym address)
    {
        var field = SymTable.Resolve(Decompose(address).Root) switch
        {
            ReadSym read when Locate(read.Address, read.Width) is { Path: [.., var last] } => last,
            SliceSym { Low: var low, Width: var width } slice when TypeOf(slice.Base) is DefinitionRef owner && types.Kind(owner) == TypeKind.Struct
                && types.Project(owner, low, width) is { Path: [var only] } => only,
            _ => null,
        };
        return field is not null && LibraryContracts.Pointee(field) is { } element and not GenericParameterRef ? element : null;
    }

    /// <summary>离第一个元素 offset 字节的地方是第几个元素、元素内第几个字节。有变量下标或基址在中间时，常量部分可以是负的。</summary>
    private static (long Element, int Inside)? ElementOffset(long offset, int size, bool signed)
    {
        if (size <= 0 || offset < 0 && !signed) return null;
        var inside = (int)((offset % size + size) % size);
        return ((offset - inside) / size, inside);
    }

    /// <summary>落在区域里第几个元素（变量下标加常量）、元素内第几个字节。步长不是元素大小的整倍数时没有这样的位置。</summary>
    private (Sym? Index, long Constant, int Inside)? Within(in Region region, Sym root, long offset, Sym? index, int scale, int width)
    {
        if (!region.Repeats) return index is null && offset >= region.Start && offset <= int.MaxValue ? (null, 0, (int)(offset - region.Start)) : null;
        // 可变大小的元素：codegen 按数组类的 element_size 计算下标，只按位置访问。
        if (width < 0 && index is not null && SharedTypes.IsVariableSized(region.Element) && offset == region.Start && scale == 1)
            return (RuntimeScaledIndex(root, index) ?? RuntimeScaledIndex(root, Commuted(index))) is { } scaled ? (scaled, 0, 0) : null;
        // 第一个元素的开头，元素多大都一样。
        if (index is null && offset == region.Start) return (null, 0, 0);
        var size = ElementSize(region.Element);
        if (size > 0 && index is not null) (index, scale) = Rescaled(index, scale, size);
        return (index is null || scale == size)
            && ElementOffset(offset - region.Start, size, index is not null || region.Kind == LocationKind.Reference) is var (constant, inside) ? (index, constant, inside) : null;
    }

    /// <summary>
    /// 元素内 inside 字节处正好 width 位的部分：整个元素，或恰好一个字段；只有其中几个字节时没有这样的部分。first：它是引用或指针直接指着的那个元素，
    /// 其中的标量可以按别的宽度访问，类型换成同宽的整数（Reinterpreted）；合流的引用只按被指类型的宽度访问。
    /// </summary>
    private (IReadOnlyList<FieldRef> Path, TypeRef Type, bool Reinterpreted)? Part(in Region region, Sym root, bool first, int inside, int width)
    {
        var element = region.Element;
        if (inside == 0 && region.Kind != LocationKind.Instance)
        {
            var (single, kind) = (first && TypeOf(root) is ByRefRef or PointerRef, types.Kind(element));
            // 只有一个引用字段的结构体：机器读取得到的引用就是这个字段，它随后被当作对象指针使用。
            if (single && kind == TypeKind.Struct && width == 64 && types.Size(element) == 8
                && FieldAt(element, Layout.ObjectHeaderSize, 64, false, false) is var (only, held) && ManagedTypes.IsReferenceType(held)) return (only, held, false);
            // void* 没有说指着什么：读写多宽就当多宽的整数，步长是一个字节。
            if (kind == TypeKind.Void && region.Kind == LocationKind.Reference && width is 8 or 16 or 32 or 64) return ([], types.Integer(width, false), true);
            if (kind == TypeKind.Void && width > 64) return null;
            if (Whole(element, width) || single && kind is null or TypeKind.Void) return ([], element, false);
            if (single && root is not PhiSym && kind is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double && width is 8 or 16 or 32 or 64)
                return ([], types.Integer(width, false), true);
        }
        return (types.Kind(element) == TypeKind.Struct || region.Kind == LocationKind.Instance)
            && FieldAt(element, inside + Layout.ObjectHeaderSize, width, false, false) is var (path, type) ? (path, type, false) : null;
    }

    private Location? Place(in Region region, Sym root, long offset, Sym? index, int scale, int width)
    {
        // 头里的长度。
        if (index is null && region.Kind is LocationKind.Element or LocationKind.MultiElement && offset == Layout.ArrayMaxLength && width is 32 or 64)
            return new(LocationKind.Length, root, null, 0, null, [], types.Integer(width, true)) { Through = region.Through };
        if (index is null && region.Kind == LocationKind.StringChar && offset == Layout.StringLength && width == 32)
            return new(LocationKind.StringLength, root, null, 0, null, [], types.Int32);
        if (Within(region, root, offset, index, scale, width) is not var (at, constant, inside) || Part(region, root, at is null && constant == 0, inside, width) is not var (path, type, reinterpreted)) return null;
        var syms = values.Syms;
        // 有变量下标时常量并进下标。
        if (at is not null)
        {
            if (region.Kind == LocationKind.Element && constant != 0)
            {
                while (at is SliceSym { Low: 0, Width: >= 32 } slice) at = SymTable.Resolve(slice.Base);
                if (at is PhiSym { Projection: { Low: 0 } projection, Width: >= 32 }) at = projection.Whole;
            }
            if (constant != 0 || region.Kind == LocationKind.Reference) at = syms.Convert(ConvKind.SignExtend, at, 64);
            if (constant != 0) at = syms.Binary(BinOp.Add, at, syms.Const(unchecked((ulong)constant), 64), 64);
            constant = 0;
        }
        switch (region.Kind)
        {
            case LocationKind.MultiElement:
                return at is not null && MultiIndices(root, region.Rank, at) is { } indices
                    ? new(region.Kind, root, null, 0, null, path, type) { Indices = indices, Through = region.Through } : null;
            case LocationKind.Reference:
                if (at is null && constant != 0) at = syms.Const(unchecked((ulong)constant), 64);
                return new(region.Kind, root, at, 0, null, path, type)
                {
                    Reinterpreted = reinterpreted,
                    Through = region.Through, Strided = at is not null, Element = at is not null ? region.Element : null,
                    ElementBytes = at is not null && TypeOf(root) is PointerRef { Element: var declared } && declared.Equals(region.Element) ? ElementSize(declared) : null,
                };
            default:
                return new(region.Kind, root, at, constant, null, [.. region.Outer, .. path], type) { Through = region.Through };
        }
    }
}

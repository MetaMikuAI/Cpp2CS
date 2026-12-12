using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Lowering;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>位置与局部：读取、字段链、可寻址局部与局部的分配。</summary>
internal sealed partial class BodyBuilder
{
    /// <summary>地址逃逸的单元对应的可寻址局部。</summary>
    private LocalValue CellLocal(LocalSym root)
    {
        if (!locals.TryGetValue(root, out var local))
        {
            var cell = analysis.Memory.Find(root.Space, root.Offset, 1)!;
            locals[root] = local = NewLocal(oracle.CellType(cell)!);
        }
        return local;
    }

    private LocalValue NewLocal(TypeRef type) => new(new Variable(Storage.Temp(1000 + nextLocal++), 1), type, Width(type));

    private LocalValue Local(Sym sym, TypeRef type)
    {
        sym = SymTable.Resolve(sym);
        if (!locals.TryGetValue(sym, out var local))
        {
            if (sym is ResultSym && uses.SnapshotTypes.TryGetValue(sym, out var boxedView)) type = boxedView;
            locals[sym] = local = NewLocal(type);
        }
        return local;
    }

    private int Width(TypeRef type) => types.ValueWidth(type);

    private Dictionary<Call, HashSet<TypeRef>>? caughtTypes;

    /// <summary>
    /// 每个 catch 的异常类型：处理块里对异常对象的类型判断（il2cpp_class_is_assignable_from）的目标类型；
    /// 判断通过后的字段读取按其中在该偏移处有字段的类型解释；没有判断的 catch 不在其中。
    /// </summary>
    private Dictionary<Call, HashSet<TypeRef>> CaughtTypes()
    {
        if (caughtTypes is not null) return caughtTypes;
        var found = new Dictionary<Call, HashSet<TypeRef>>();
        foreach (var call in analysis.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Where(c => c.Op?.Kind == OpKind.IsAssignableFrom))
        {
            var operands = values.Operands(call);
            if (operands.Count < 3 || SymTable.Resolve(operands[1]) is not EntitySym { Symbol: { Kind: SymbolKind.Class, Value: TypeRef target } }
                || oracle.ClassOwner(operands[2]) is not { } owner || SymTable.Resolve(owner) is not ReadSym holder
                || oracle.Decompose(holder.Address) is not (ResultSym { Site: { Op.Kind: OpKind.BeginCatch } begin }, 0, null, _)) continue;
            if (!found.TryGetValue(begin, out var set)) found[begin] = set = [];
            set.Add(target);
        }
        return caughtTypes = found;
    }

    /// <summary>异常包装对象之上的托管异常对象的字段：包装里的指针是被捕获的对象，类型由 catch 的类型判断给出。</summary>
    private ManagedValue? CaughtFieldRead(ReadSym read, ulong address)
    {
        if (oracle.Decompose(read.Address) is not (ReadSym holder, var offset, null, _)
            || oracle.Decompose(holder.Address) is not (ResultSym { Site: { Op.Kind: OpKind.BeginCatch } begin }, 0, null, _)
            || !exceptions.TryGetValue(begin, out var exception) || !CaughtTypes().TryGetValue(begin, out var tested)) return null;
        // 被判断的类型中，只有一个在这个偏移处恰有一个字段时，读取按它解释。
        var matches = tested.OfType<DefinitionRef>()
            .Select(t => (Type: t, Field: types.FieldAt(t, offset, read.Width)))
            .Where(m => m.Field is { Path.Count: 1 }).ToArray();
        if (matches.Length != 1) return null;
        var (caught, (path, fieldType)) = (matches[0].Type, matches[0].Field!.Value);
        return FieldAccess(new CheckedCastValue(exception, caught), path[0], fieldType, false, address);
    }

    private static string AccessLocation(Sym address, int width) =>
        $"{(address is ConstSym c ? $"0x{c.Value:x}" : address.ToString())}（地址 {address.Width} 位，访问 {width} 位）";

    // 未知位置的标记也必须保留实际读取的位数，供后续位运算使用。
    private TypeRef? RawReadType(ReadSym read) => read.Width is 8 or 16 or 32 or 64 ? types.Integer(read.Width, false) : null;

    private TypeRef? UnresolvedReadType(ReadSym read) => uses.SnapshotTypes.GetValueOrDefault(read) ?? RawReadType(read);

    // 按 K3，元数据守卫由上游模板族 F1 整段消去，下降阶段不再做元数据守卫投影。
    private (string Detail, MetadataCacheAccess Source)? GuardAccess(ulong site, Sym address, int width, bool write) => null;

    private ManagedValue Read(ReadSym read, ulong address)
    {
        if (oracle.UnverifiedRgctxRead(read) is { } context)
            return Hole(read.Site.Address, TypeOracle.DescribeUnverifiedRead(context), UnresolvedReadType(read), "recovery.GenericContext");
        if (oracle.StackSlotSizeRead(read) is { } layout)
            return Hole(read.Site.Address, $"运行时类 {layout} +0x{oracle.RuntimeLayout.ClassStackSlotSize:x} 的 32 位原生读取未核实", types.UInt32, "recovery.ReadLocation");
        if (oracle.Decompose(read.Address) is (ResultSym { Site: { Op.Kind: OpKind.BeginCatch } begin }, 0, null, _) && exceptions.TryGetValue(begin, out var exception))
            return exception;
        if (oracle.ValueTypeFlagsRead(read) is { } classified)
            return Hole(read.Site.Address, $"运行时类 {classified} 的 byval_arg 标志读取未核实", types.UInt32, "recovery.ReadLocation");
        if (CaughtFieldRead(read, address) is { } caught) return caught;
        var readSite = SiteOf(read.Site);
        if (oracle.ReadChoices(read) is { } choices)
        {
            var result = LocationValue(choices[^1].Place, address, site: readSite);
            for (var i = choices.Count - 2; i >= 0; i--)
                result = new ChoiceValue(View(choices[i].When!, types.Boolean, address), LocationValue(choices[i].Place, address, site: readSite),
                    result, result.Type, read.Width);
            return result;
        }
        if ((oracle.Locate(read.Address, read.Width) ?? oracle.ViewLocate(read.Address, read.Width, read.Site)) is not { } location)
        {
            // 从已有快照提取位片由 Slice 处理。此处仍是一次实际内存读取，必须保留其宽度。
            var raw = UnresolvedReadType(read);
            var guard = GuardAccess(read.Site.Address, read.Address, read.Width, false);
            var reason = guard?.Detail ?? $"内存 读取位置 {AccessLocation(read.Address, read.Width)}";
            if (guard is null && oracle.PartialRead(read) is { Leaf.Path: [.., var field] } part)
                reason += $"；本次访存覆盖字段 {field} 的位区间 [{part.FieldBit}, {part.FieldBit + part.Width})，该字段全宽 {types.StorageBits(part.Leaf.Type)} 位";
            return Hole(read.Site.Address, reason, raw, "recovery.ReadLocation",
                missing: RawReadType(read) is null ? read : null, metadataCache: guard?.Source);
        }
        return LocationValue(location, address, site: readSite);
    }

    private (Block Block, int Index) SiteOf(Stmt statement)
    {
        var block = values.BlockOf(statement);
        return (block, block.Statements.IndexOf(statement));
    }

    /// <summary>取得实际存储的地址。指针转交保留其原有类型，取字段地址不能通过访问器或重叠字段的拼值代替。</summary>
    private ManagedValue LocationAddress(Location location, ulong address) => StorageAddress(LocationValue(location, address, store: true, forAddress: true), address);

    private ManagedValue StorageAddress(ManagedValue storage, ulong address)
    {
        var missing = storage switch
        {
            FieldValue { Pending: not null } f => MissingFieldStorage(f.Field, storage.Type, address, f.Receiver),
            StaticFieldValue { Pending: not null } f => MissingFieldStorage(f.Field, storage.Type, address),
            // 不带 readonly. 前缀的 ldelema / 多维数组 Address 在运行时要求数组的精确元素类型一致（ECMA-335 III.4.9）；
            // 原生指针运算没有这一检查，仅当元素类型无法被协变数组替代（值类型或非接口的 sealed 类）时才安全。
            ArrayElementValue { Type: var elem } when MayHaveCovariantArray(elem) =>
                Hole(address, $"数组元素取址 {elem} 缺少精确元素类型证明", elem, RecoveryCategories.UncheckedAccess),
            MultiArrayElementValue { Type: var elem } when MayHaveCovariantArray(elem) =>
                Hole(address, $"多维数组元素取址 {elem} 缺少精确元素类型证明", elem, RecoveryCategories.UncheckedAccess),
            HoleValue hole => hole,
            _ => null,
        };
        if (missing is not null) return missing with { Type = new ByRefRef(storage.Type), Width = types.Layouts.DataLayout.PointerBits };
        return storage is IndirectValue indirect ? indirect.Address : new AddressValue(storage);
    }

    private static bool MayHaveCovariantArray(TypeRef elementType) => elementType is not DefinitionRef { Definition: var def }
        || (!def.IsValueType && (def.IsInterface || (def.Attributes & System.Reflection.TypeAttributes.Sealed) == 0));

    /// <summary>
    /// 位置的托管值。内嵌字段的读写从存储地址到达叶子，按值访问存储本身时才取出整个值。
    /// </summary>
    private ManagedValue LocationValue(Location location, ulong address, bool store = false, (Block Block, int Index)? site = null,
        bool forAddress = false, Sym? storedValue = null)
    {
        var path = location.Path;
        ManagedValue InStorage(ManagedValue storage) => path.Count == 0 ? storage
            : Nest(new AddressValue(storage), path, location.Type, store, address);
        switch (location.Kind)
        {
            case LocationKind.Argument:
                return View(location.Base!, location.Type, address);
            case LocationKind.Static or LocationKind.ThreadStatic:
                return Nest(null, path, location.Type, store, address);
            case LocationKind.Instance:
                {
                    var receiver = View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address);
                    if (location.View is { } viewed) receiver = new CheckedCastValue(receiver, viewed);
                    return Nest(receiver, path, location.Type, store, address);
                }
            case LocationKind.Reference:
                {
                    var pointer = View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address);
                    if (location.ByteOffset is { } offset)
                        pointer = new PointerOffsetValue(pointer, View(offset, types.Int64, address));
                    if (location is { Strided: true, Index: { } stride })
                        pointer = new PointerOffsetValue(pointer, new BinaryValue(BinOp.Mul, View(stride, types.Int64, address),
                            new ConversionValue(ConvKind.ZeroExtend, new SizeOfValue(location.Element ?? location.Type, types.Int32), types.Int64, 64), types.Int64, 64));
                    // 无类型指针上已按原生步长确定元素；其存储地址可直接进入字段。
                    if (location is { Strided: true, Element: { } element } && path.Count > 0)
                        return InStorage(new IndirectValue(pointer, element, Width(element)));
                    return path.Count == 0 ? new IndirectValue(pointer, location.Type, Width(location.Type)) : Nest(pointer, path, location.Type, store, address);
                }
            case LocationKind.Element:
                {
                    var at = site ?? currentSite;
                    if (at is null || location.Base is null
                        || !effects.HasProvenNonNull(at.Value.Block, at.Value.Index, location.Base)
                        || !effects.HasProvenBounds(at.Value.Block, at.Value.Index, location.Base, location.Index, location.ConstantIndex, dimension: null))
                        return Hole(address, "未检查的访问", location.Type, RecoveryCategories.UncheckedAccess);
                    var array = View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address);
                    var index = location.Index is { } i ? ElementIndex(i, address) : new ConstantValue((ulong)location.ConstantIndex, types.Int32, 32);
                    var element = array.Type is ArrayRef a ? a.Element : location.Type;
                    if (store && !forAddress && path.Count == 0 && Cpp2CS.Kernel.Models.Effects.EffectAnalysis.RequiresArrayElementTypeProof(element)
                        && (storedValue is null || !effects.HasProvenArrayElementType(at.Value.Block, at.Value.Index, location.Base, storedValue)))
                        return Hole(address, "未检查的引用数组元素类型写入", location.Type, RecoveryCategories.UncheckedAccess);
                    return InStorage(new ArrayElementValue(array, index, element, Width(element)));
                }
            case LocationKind.MultiElement:
                {
                    var at = site ?? currentSite;
                    if (at is null || location.Base is null || location.Indices is null
                        || !effects.HasProvenNonNull(at.Value.Block, at.Value.Index, location.Base)
                        || !Enumerable.Range(0, location.Indices.Count).All(d =>
                            effects.HasProvenBounds(at.Value.Block, at.Value.Index, location.Base, location.Indices[d], 0, dimension: d)))
                        return Hole(address, "未检查的访问", location.Type, RecoveryCategories.UncheckedAccess);
                    var array = View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address);
                    var indices = location.Indices!.Select(i => View(i, types.Int32, address)).ToArray();
                    var element = array.Type is ArrayRef a ? a.Element : location.Type;
                    if (store && !forAddress && path.Count == 0 && Cpp2CS.Kernel.Models.Effects.EffectAnalysis.RequiresArrayElementTypeProof(element)
                        && (storedValue is null || !effects.HasProvenArrayElementType(at.Value.Block, at.Value.Index, location.Base, storedValue)))
                        return Hole(address, "未检查的引用数组元素类型写入", location.Type, RecoveryCategories.UncheckedAccess);
                    return InStorage(new MultiArrayElementValue(array, indices, element, Width(element)));
                }
            case LocationKind.Dimension or LocationKind.LowerBound:
                {
                    var at = site ?? currentSite;
                    if (at is null || location.Base is null
                        || !effects.HasProvenNonNull(at.Value.Block, at.Value.Index, location.Base))
                        return Hole(address, "未检查的访问", types.Int32, RecoveryCategories.UncheckedAccess);
                    return new ArrayBoundValue(View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address), (int)location.ConstantIndex,
                        location.Kind == LocationKind.LowerBound, types.Int32);
                }
            case LocationKind.Length:
                {
                    var at = site ?? currentSite;
                    if (at is null || location.Base is null
                        || !effects.HasProvenNonNull(at.Value.Block, at.Value.Index, location.Base))
                        return Hole(address, "未检查的访问", types.Int32, RecoveryCategories.UncheckedAccess);
                    return new ArrayLengthValue(View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address), types.Int32, 32);
                }
            case LocationKind.StringLength:
                return fields.StringLength(View(location.Base!, types.String, address), store)
                    ?? Hole(address, "内存 字符串长度位置缺少可直接访问的实例字段", types.Int32, store ? "recovery.WriteLocation" : "recovery.ReadLocation");
            case LocationKind.Local:
                return InStorage(CellLocal((LocalSym)location.Base!));
        }
        return Hole(address, $"内存 位置 {location.Kind} 尚未接入", location.Type);
    }

    /// <summary>
    /// 元素下标（ECMA-335 III.4.7）：下标是 int32 或 native int，int32 按符号扩展参与寻址，界外访问抛出 IndexOutOfRangeException。
    /// 按比例寻址时丢弃的高位、32 位下标的符号或零扩展都只影响界外访问，下标取其来源；仍为 64 位时按 int64 写出，由写出转为 native int。
    /// </summary>
    private ManagedValue ElementIndex(Sym index, ulong address)
    {
        index = TypeOracle.ArrayIndex(index);
        return index.Width == 32 ? View(index, types.Int32, address) : View(index, types.Int64, address);
    }

    private TypeRef FieldType(FieldRef field, TypeRef? leaf) => leaf ?? field.Type;

    /// <summary>
    /// 原生字段路径只观察叶子的存储宽度。中间结构必须能直接取址，叶子的访问器仍可单独证明。
    /// </summary>
    private ManagedValue Nest(ManagedValue? receiver, IReadOnlyList<FieldRef> path, TypeRef leaf, bool store, ulong address)
    {
        (FieldRef Field, ManagedValue? Receiver)? denied = null;
        var result = ManagedProjections.FieldPath(types, receiver, path, leaf, store ? FieldUse.Write : FieldUse.Read, (owner, field, type, use) =>
        {
            if (!store && use == FieldUse.Read && owner is not null && OverlappingPieces(owner, field, type, address) is { } parts) return parts;
            var bound = ManagedProjections.BindField(types, fields.Caller, owner, field, type, use, deferAt: address);
            if (bound is null) denied = (field, owner);
            return bound;
        });
        return result ?? MissingFieldStorage(denied!.Value.Field, leaf, address, denied.Value.Receiver, path);
    }

    private HoleValue MissingFieldStorage(FieldRef field, TypeRef leaf, ulong address, ManagedValue? receiver = null, IReadOnlyList<FieldRef>? path = null)
    {
        var component = path is { Count: > 1 } ? $" {string.Join(".", path.Select(f => f.Field.Name))}" : "";
        var hole = Hole(address, $"内存 字段 {field} 无法直接取址以访问 {types.StorageBits(leaf)} 位叶子{component}", leaf, RecoveryCategories.InlineFieldAccess);
        if (receiver is null) return hole;
        // 保留到达该位置的求值；可取址的结构只求地址，避免在洞的输入中再次扩大访问。
        if (types.Kind(receiver.Type) == TypeKind.Struct
            && receiver is StaticFieldValue or FieldValue or ArrayElementValue or MultiArrayElementValue or IndirectValue)
            receiver = new AddressValue(receiver);
        return hole with { Inputs = [receiver] };
    }

    /// <summary>
    /// 显式布局中不可访问的整数字段，其位同时由可访问的整数字段连续覆盖（联合体式的结构）时，读取它等于按小端把这些字段拼起来。
    /// </summary>
    private ManagedValue? OverlappingPieces(ManagedValue receiver, FieldRef field, TypeRef type, ulong address)
    {
        if (fields.Accessible(field, receiver.Type) || types.Kind(type) != TypeKind.Int
            || types.IntegerFieldCover(field, f => fields.Accessible(f, receiver.Type)) is not { } pieces) return null;
        // 从多个字段拼接时只能复用已取得的值类型副本，不能把堆上的一次整值读取拆成多次读取。
        if (pieces.Count > 1 && !(receiver is LocalValue or ArgumentValue && types.Kind(receiver.Type) == TypeKind.Struct)) return null;
        var start = pieces[0].Bit;
        ManagedValue? packed = null;
        foreach (var piece in pieces)
        {
            var part = Resize(FieldAccess(receiver, piece.Path[0], piece.Type, false, address), type, address);
            if (piece.Bit > start) part = new BinaryValue(BinOp.Shl, part, new ConstantValue((ulong)(piece.Bit - start), types.Int32, 32), type, Width(type));
            packed = packed is null ? part : new BinaryValue(BinOp.Or, packed, part, type, Width(type));
        }
        return packed;
    }
}

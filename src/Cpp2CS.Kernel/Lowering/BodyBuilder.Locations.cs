using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Lowering;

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
            if (cell.Space.Kind == LocalKind.Argument && cell.Start == 0
                && oracle.Parameter(cell.Space.Argument) is { } paramType
                && local.Type.Equals(paramType))
                argumentCopyLocals.TryAdd(cell.Space.Argument, local);
            // 经栈传进来的实参，它自己的那个槽就是形参的存储：进入时已经有内容。
            else if (analysis.Environment.StackArgument(cell) is { } incoming && oracle.Parameter(incoming) is { } passed && local.Type.Equals(passed))
                stackArgumentLocals.TryAdd(incoming, local);
        }
        return local;
    }

    /// <summary>从入口起，有路径在整个赋值之前就用到 variable：读它，或者取它的地址。异常可能从块里任何一处离开。</summary>
    private static bool UsedOnEntry(IReadOnlyList<ManagedBlock> blocks, IReadOnlyList<ManagedRegion> regions, Variable variable)
    {
        var byAddress = blocks.ToDictionary(b => b.Address);
        var pending = new Stack<ulong>([blocks[0].Address]);
        var seen = new HashSet<ulong>();
        bool Uses(IEnumerable<ManagedValue> values) => values.SelectMany(ManagedValues.Walk).Any(v => v is LocalValue local && local.Variable.Equals(variable));
        while (pending.TryPop(out var at))
        {
            if (!seen.Add(at) || !byAddress.TryGetValue(at, out var block)) continue;
            foreach (var region in regions.Where(r => r.Try.Contains(at))) pending.Push(region.HandlerEntry);
            var assigned = false;
            foreach (var statement in block.Statements)
            {
                if (Uses(statement is ManagedAssignment a ? [a.Value] : ManagedValues.Of(statement)) || Uses(ManagedValues.CopiedValues(statement))) return true;
                if (statement is ManagedAssignment { Target: var target } && target.Variable.Equals(variable) || statement is ManagedCall { Result: { } result } && result.Variable.Equals(variable)) { assigned = true; break; }
                foreach (var edge in ManagedValues.Edges(statement))
                    if (!edge.Copies.Any(c => c.Target.Variable.Equals(variable))) pending.Push(edge.Target);
            }
            if (assigned) continue;
        }
        return false;
    }

    private LocalValue NewLocal(TypeRef type) => new(new Variable(Storage.Temp(1000 + nextLocal++), 1), type, Width(type));

    private LocalValue Local(Sym sym, TypeRef type)
    {
        sym = SymTable.Resolve(sym);
        if (!locals.TryGetValue(sym, out var local)) locals[sym] = local = NewLocal(type);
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
            .Select(t => (Type: t, Field: oracle.FieldAt(t, (int)offset, read.Width, false, false)))
            .Where(m => m.Field is { Path.Count: 1 }).ToArray();
        if (matches.Length != 1) return null;
        var (caught, (path, fieldType)) = (matches[0].Type, matches[0].Field!.Value);
        return FieldAccess(new CheckedCastValue(exception, caught), path[0], fieldType, false, address);
    }

    private ManagedValue? Read(ReadSym read, ulong address)
    {
        if (oracle.Decompose(read.Address) is (ResultSym { Site: { Op.Kind: OpKind.BeginCatch } begin }, 0, null, _) && exceptions.TryGetValue(begin, out var exception))
            return exception;
        if (CaughtFieldRead(read, address) is { } caught) return caught;
        if ((oracle.Locate(read.Address, read.Width) ?? oracle.ViewLocate(read.Address, read.Width, read.Site)) is not { } location)
        {
            if (oracle.NarrowRead(read) is not { } part) return Hole(address, $"内存 读取位置{oracle.Unlocated(read.Address, read.Width)}{read.Address}", null);
            var value = LocationValue(part.Leaf, address);
            // 指针先当整数看，移位和截断都在整数上做。
            if (types.Kind(value.Type) == TypeKind.Pointer) value = new ConversionValue(ConvKind.ZeroExtend, value, types.Integer(64, false), 64);
            if (part.FieldBit != 0)
                value = new BinaryValue(BinOp.LShr, value, new ConstantValue((ulong)part.FieldBit, types.Int32, 32), value.Type, Width(value.Type));
            return Coerce(value, types.Integer(read.Width, true), address);
        }
        // 引用所指标量的低位：读出整个标量再截断，不必换掉引用的类型。
        if (location.Reinterpreted && oracle.TypeOf(location.Base!) switch { ByRefRef r => r.Element, PointerRef p => p.Element, _ => null } is { } held && read.Width < StorageBits(held))
            return new ConversionValue(ConvKind.Truncate, LocationValue(location with { Type = held }, address), location.Type, read.Width);
        return LocationValue(location, address);
    }

    private int StorageBits(TypeRef type) => types.StorageBits(type);

    /// <summary>
    /// 位置的托管值。写入目标（store）中值类型的根与中间字段以地址给出：stfld 需要对象引用或托管地址。reference：只取它的地址。
    /// </summary>
    private ManagedValue LocationValue(Location location, ulong address, bool store = false, bool reference = false)
    {
        var path = location.Path;
        switch (location.Kind)
        {
            case LocationKind.Argument:
                return View(location.Base!, location.Type, address);
            case LocationKind.Static or LocationKind.ThreadStatic:
                {
                    var type = FieldType(path[0], path.Count == 1 ? location.Type : null);
                    var root = StaticFieldAccess(path[0], type, store && path.Count == 1, address);
                    return path.Count == 1 ? root : Nest(store ? new AddressValue(root) : root, path.Skip(1).ToArray(), location.Type, store, address);
                }
            case LocationKind.Instance:
                {
                    var receiver = View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address);
                    if (location.View is { } viewed) receiver = new CheckedCastValue(receiver, viewed);
                    return Nest(receiver, path, location.Type, store, address);
                }
            case LocationKind.Reference:
                {
                    var pointer = View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address);
                    if (location is { Strided: true, Index: { } stride })
                        pointer = new PointerOffsetValue(pointer, location.ElementBytes is { } bytes
                            ? View(values.Syms.Binary(BinOp.Mul, stride, values.Syms.Const((ulong)bytes, 64), 64), types.Int64, address)
                            : Elements(stride, location.Element!, address));
                    // 无类型指针上元素的字段：先按元素类型解引用，再进入字段。
                    if (location is { Strided: true, Element: { } element } && path.Count > 0)
                    {
                        ManagedValue item = new IndirectValue(pointer, element, Width(element));
                        return Nest(store ? new AddressValue(item) : item, path, location.Type, store, address);
                    }
                    return path.Count == 0 ? new IndirectValue(pointer, location.Type, Width(location.Type)) : Nest(pointer, path, location.Type, store, address);
                }
            case LocationKind.Element:
                {
                    var value = ElementAccess(location, store, reference, address);
                    return path.Count == 0 ? value : Nest(store ? new AddressValue(value) : value, path, location.Type, store, address);
                }
            case LocationKind.MultiElement:
                {
                    var array = View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address);
                    var indices = location.Indices!.Select(i => View(i, types.Int32, address)).ToArray();
                    var element = array.Type is ArrayRef a ? a.Element : location.Type;
                    ManagedValue value = new MultiArrayElementValue(array, indices, element, Width(element));
                    return path.Count == 0 ? value : Nest(store ? new AddressValue(value) : value, path, location.Type, store, address);
                }
            // 长度取出来是 int；按 64 位读的扩展到 64 位，两边的运算和比较才一样宽。
            case LocationKind.Dimension or LocationKind.LowerBound:
                return Coerce(new ArrayBoundValue(View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address), (int)location.ConstantIndex,
                    location.Kind == LocationKind.LowerBound, types.Int32), location.Type, address);
            case LocationKind.Length:
                return Coerce(new ArrayLengthValue(View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address), types.Int32, 32), location.Type, address);
            // 字符串的第 i 个字符：ref 首字符再加下标，源码的 get_Chars 和 GetRawStringData 就是这样写的。
            case LocationKind.StringChar when oracle.FieldAt(types.String, oracle.Layout.StringChars, 16, false, false) is ([var first], var character):
                {
                    // 字段引用不到、GetRawStringData 引用得到时直接调用它：它做的就是判空再取首字符的引用。
                    var text = View(location.Base!, types.String, address);
                    var start = !fields.Accessible(first, types.String) && UnsafeMethods.StringData(types, analysis.Method.Method.Owner) is { } data
                        ? new IndirectValue(new FieldValue(text, first, new ByRefRef(character), 64) { Accessor = new(data, first, new ByRefRef(character), 64, false) }, character, Width(character))
                        : FieldAccess(text, first, character, store, address);
                    if (location.Index is null && location.ConstantIndex == 0) return start;
                    var at = location.Index ?? values.Syms.Const(unchecked((ulong)location.ConstantIndex), 64);
                    return new IndirectValue(new PointerOffsetValue(start is IndirectValue { Address: var held } ? held : new AddressValue(start), Elements(values.Syms.Convert(ConvKind.SignExtend, at, 64), character, address)), character, Width(character));
                }
            case LocationKind.StringLength:
                return new StringLengthValue(View(location.Base!, types.String, address), types.Int32);
            case LocationKind.Local:
                {
                    var local = CellLocal((LocalSym)location.Base!);
                    return path.Count == 0 ? local : Nest(store ? new AddressValue(local) : local, path, location.Type, store, address);
                }
        }
        return Hole(address, $"内存 位置 {location.Kind} 尚未接入", location.Type);
    }

    /// <summary>count 个元素的字节数，元素大小写成 sizeof。</summary>
    private BinaryValue Elements(Sym count, TypeRef element, ulong address) => new(BinOp.Mul, View(count, types.Int64, address),
        new ConversionValue(ConvKind.ZeroExtend, new SizeOfValue(element, types.Int32), types.Int64, 64), types.Int64, 64);

    /// <summary>
    /// 元素下标（ECMA-335 III.4.7）：下标是 int32 或 native int，int32 按符号扩展参与寻址，界外访问抛出 IndexOutOfRangeException。
    /// 按比例寻址时丢弃的高位、32 位下标的符号或零扩展都只影响界外访问，下标取其来源；仍为 64 位时按 int64 写出，由写出转为 native int。
    /// </summary>
    private ManagedValue ElementIndex(Sym index, ulong address)
    {
        index = TypeOracle.ArrayIndex(values.Syms, index);
        return index.Width == 32 ? View(index, types.Int32, address) : View(index, types.Int64, address);
    }

    private TypeRef FieldType(FieldRef field, TypeRef? leaf) => leaf ?? field.Field.Type.Substitute(((DefinitionRef)field.DeclaringType).Arguments, []);

    /// <summary>
    /// 字段链：写入目标中值类型的中间字段以地址给出；每一级按可访问性取字段或被内联的访问器。
    /// 写入经过的不可访问中间字段没有访问器可以代替（取不到它的地址）：记为待证，由内联的逆证明覆盖；和调用方同一程序集时按原生代码直接取址，见 <see cref="FieldValue.Unfolded"/>。
    /// </summary>
    private ManagedValue Nest(ManagedValue receiver, IReadOnlyList<FieldRef> path, TypeRef leaf, bool store, ulong address)
    {
        var value = receiver;
        for (var i = 0; i < path.Count; i++)
        {
            var last = i == path.Count - 1;
            var type = FieldType(path[i], last ? leaf : null);
            // 中间是引用时取出来就行，写的是它指的对象：不可访问也有 getter 可以代替。中间是值类型才需要它的地址。
            if (store && !last && types.Kind(type) == TypeKind.Struct && !fields.Accessible(path[i], value.Type))
            {
                var reason = $"内存 写入经过不可访问的值类型字段 {path[i].Field.Name}";
                if (path[i].Field.Owner.Assembly != analysis.Method.Method.Owner.Assembly
                    || Inlining.InlineProof.SharedArgument(analysis.Method, path[i].DeclaringType))
                {
                    // 只能来自被内联的方法（如构建器写自己的字段）：待内联的逆证明覆盖，证明不成立时记为洞。
                    value = new FieldValue(value, path[i], type, Width(type)) { Pending = new(address, reason, true) };
                    if (types.Kind(type) == TypeKind.Struct) value = new AddressValue(value);
                    continue;
                }
                unfolded.Add(new Cpp2CS.Diagnostics.RuleTrace(Inlining.InlineProof.UnfoldedRule, address, Cpp2CS.Diagnostics.RewriteStatus.Applied, "same-assembly-path", reason, null));
                value = new FieldValue(value, path[i], type, Width(type)) { Unfolded = true };
                if (types.Kind(type) == TypeKind.Struct) value = new AddressValue(value);
                continue;
            }
            value = (store ? null : OverlappingPieces(value, path[i], type, address)) ?? FieldAccess(value, path[i], type, store && last, address);
            if (store && !last && types.Kind(type) == TypeKind.Struct) value = new AddressValue(value);
        }
        return value;
    }

    /// <summary>
    /// 显式布局中不可访问的整数字段，其位同时由可访问的整数字段连续覆盖（联合体式的结构）时，读取它等于按小端把这些字段拼起来。
    /// </summary>
    private ManagedValue? OverlappingPieces(ManagedValue receiver, FieldRef field, TypeRef type, ulong address)
    {
        if (fields.Accessible(field, receiver.Type) || types.Kind(type) != TypeKind.Int || !ExplicitLayout(field, out var owner)) return null;
        var slots = types.Fields(owner).ToArray();
        if (slots.FirstOrDefault(f => f.Path[0].Equals(field)) is not { } self) return null;
        var bit = self.Bit;
        ManagedValue? packed = null;
        foreach (var piece in slots.Where(f => !f.Path[0].Equals(field) && self.Contains(f.Bit, f.Width) && fields.Accessible(f.Path[0], receiver.Type)
            && types.Kind(f.Type) is TypeKind.Int or TypeKind.Bool).OrderBy(f => f.Bit))
        {
            if (piece.Bit != bit) return null;
            var part = Resize(FieldAccess(receiver, piece.Path[0], piece.Type, false, address), type);
            if (bit > self.Bit) part = new BinaryValue(BinOp.Shl, part, new ConstantValue((ulong)(bit - self.Bit), types.Int32, 32), type, Width(type));
            packed = packed is null ? part : new BinaryValue(BinOp.Or, packed, part, type, Width(type));
            bit += piece.Width;
        }
        return bit == self.Bit + self.Width ? packed : null;
    }

    private static bool ExplicitLayout(FieldRef field, out DefinitionRef owner)
    {
        owner = (DefinitionRef)field.DeclaringType;
        return (owner.Definition.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.ExplicitLayout;
    }
}

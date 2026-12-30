using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Lowering;

/// <summary>符号值在期望类型下的托管视图：运算、切片、拼接与位组合。</summary>
internal sealed partial class BodyBuilder
{
    /// <summary>符号值在期望类型下的托管视图。</summary>
    private ManagedValue View(Sym sym, TypeRef? expected, ulong address)
    {
        RecoveryBudget.Check();
        sym = oracle.Distance(sym) ?? SymTable.Resolve(sym);
        // 折叠决胜不能靠跨类型字段复制补出原生没有的调用。迟至下降才暴露的冲突保留缺口。
        if (sym is OutSym { Argument: -1 } output && expected is DefinitionRef target && types.Kind(target) == TypeKind.Struct
            && analysis.FoldedCalls.GetValueOrDefault(output.Site.Site) is { Tier: FoldTier.Ambiguous or FoldTier.Settled, Method: { } chosen }
            && chosen.Method is { Name: ".ctor", Owner.IsValueType: true }
            && !TypeRefs.SameInstantiation(chosen.DeclaringType, target))
        {
            analysis.Misused.Add((output.Site.Site, target));
            return Hole(address, $"构造 折叠决胜后的 {chosen.DeclaringType} 不能原样用作 {target}", target);
        }
        // 取址须能写入该位置，不接受只读的访问器证明。
        if (oracle.AddressArm(sym, expected) is { } addressed) return AddressOf(addressed, address, store: true);
        // 那里放的是别的类型：先取它的地址，元素类型由写出换（Unsafe.As）。
        if (expected is ByRefRef { Element: var wanted } && sym is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } } && !locals.ContainsKey(sym)
            && oracle.Pointed(sym, wanted) is { } pointed) return AddressOf(pointed, address, store: true);
        // 字符串里的字符、数组里的元素当指针用（fixed）：取它的引用再转成指针。对象加整数在 IL 里没有意义。
        if (expected is PointerRef && sym is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } } && !locals.ContainsKey(sym)
            && oracle.Decompose(sym).Root is { } root && Item(oracle.TypeOf(root)) is { } item && oracle.Pointed(sym, item) is { Kind: LocationKind.StringChar or LocationKind.Element, Path.Count: 0 } slot)
            return AddressOf(slot, address);
        if (TypeOracle.Referent(expected) is { } referent && SymTable.Resolve(sym) is not ConstSym && !expected!.Equals(oracle.TypeOf(sym)) && types.Fields((DefinitionRef)expected).FirstOrDefault() is { } inner
            && View(sym, new ByRefRef(referent), address) is { Type: ByRefRef or PointerRef } reference and not HoleValue)
            return Composed((DefinitionRef)expected, [(inner.Path, reference)], address);
        if (expected is DefinitionRef structure && types.Kind(expected) == TypeKind.Struct && sym is not ConcatSym && oracle.BitRepresentation(sym))
            return StructBits(sym, structure, address);
        if (expected is GenericParameterRef { IsReferenceConstrained: false } parameter && NullStandsForDefault(sym) is { } typed
            && View(sym, typed, address) is LocalValue held && held.Type.Equals(typed))
        {
            var unboxed = new UnboxValue(held, parameter, Width(parameter));
            // 支配这里的分支已经判过非空时直接拆箱。
            return currentOutput is not null && currentBlock is { } at && oracle.NonNullAt(sym, at, currentIndex) ? unboxed
                : new ChoiceValue(new ComparisonValue(Cond.Ne, held, new ConstantValue(0, typed, 64), types.Boolean), unboxed, new ComposedValue(parameter, []), parameter, Width(parameter));
        }
        if (BorrowedZero(sym, expected)) return new ConstantValue(0, expected!, Width(expected!));
        if (sym is not LocalSym && locals.TryGetValue(sym, out var known) && (sym is not OpSym || Computed(sym))) return Coerce(known, expected, address);
        if (shared.Count > 0 && sym is OpSym narrow && (oracle.ModularArithmetic(narrow) ?? oracle.TypeOf(narrow)) is { } carrier && types.Kind(carrier) == TypeKind.Int && Cut(sym, carrier, address) is { } cut)
            return Coerce(cut, expected, address);
        // 用作浮点值的位置和浮点运算的操作数一样，改写最高位就是取绝对值或相反数。
        if (expected is not null && types.Kind(expected) is TypeKind.Float or TypeKind.Double) sym = values.Syms.Floating(sym, Width(expected));
        switch (sym)
        {
            case ArgSym arg:
                {
                    var type = oracle.Parameter(arg.Index)!;
                    return Coerce(new ArgumentValue(arg.Index, type, Width(type)), expected, address);
                }
            case ConstSym constant:
                return Constant(constant, expected);
            case EntitySym { Symbol: { Kind: SymbolKind.String, Value: string text } }:
                return new StringValue(text, types.String);
            // MethodInfo 指针在 IL 中只有作为方法句柄实参时才是值（表达式树的 ldtoken）。
            case EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef handle } } when types.RuntimeMethodHandle.Equals(expected):
                return new MethodHandleValue(handle, types.RuntimeMethodHandle, 64);
            case EntitySym { Symbol: { Kind: SymbolKind.Type, Value: TypeRef token } }:
                return new TypeHandleValue(token, types.RuntimeTypeHandle, 64);
            case EntitySym { Symbol: { Kind: SymbolKind.Field, Value: FieldRef field } }:
                return new FieldHandleValue(field, types.RuntimeFieldHandle, 64);
            // 相邻字段合并的读取作为一个整数使用（寄存器搬运之后才取其中的片）。
            case ReadSym { Width: <= 64 } merged when oracle.Locate(merged.Address, merged.Width) is null && oracle.FieldPieces(merged, 0, merged.Width) is not null:
                {
                    var bits = expected is not null && types.Kind(expected) is TypeKind.Int or TypeKind.Pointer && Width(expected) >= merged.Width ? expected
                        : types.Integer(merged.Width <= 32 ? 32 : 64, false);
                    return Coerce(IntegerBits(merged, bits, address) ?? Hole(address, $"值 跨字段的读取 {merged}", bits), expected, address);
                }
            case ReadSym read:
                return Read(read, address) is { } value ? Coerce(value, expected, address) : Hole(address, "内存 读取", expected);
            case ResultSym result when constructions.ContainsKey(result):
                return Hole(address, "构造 对象在构造函数调用前被使用", expected);
            // 受保护区域的块排在一起，下降的次序不一定先定义后使用：定义还没有下降，先给它一个局部，轮到定义时写进去。
            case ResultSym { Index: 0, Site: { Op.Kind: not OpKind.NewObject } or { Op: null } } later when Waiting(later.Site) && oracle.TypeOf(later) is { } resultType:
                early.TryAdd(Local(later, resultType).Variable, address);
                return Coerce(Local(later, resultType), expected, address);
            case PhiSym phi:
                {
                    if (oracle.ProjectedField(phi) is var (whole, wholeType, path, fieldType))
                        return Coerce(Nest(View(whole, wholeType, address), path, fieldType, false, address), expected, address);
                    if (oracle.ProjectedScalar(phi) is var (scalar, scalarType, low))
                        return Coerce(IntegerSlice(View(scalar, scalarType, address), low, phi.Width,
                            oracle.Unconstrained(phi.Width) ?? types.Integer(phi.Width <= 32 ? 32 : 64, false), address), expected, address);
                    var type = oracle.TypeOf(phi) ?? expected ?? oracle.Unconstrained(phi.Width);
                    if (type is null) return Hole(address, "类型 φ 没有类型", expected);
                    phis.Add(phi);
                    return Coerce(Local(phi, type.Equals(types.Int64) && MergesLengths(phi, []) ? types.Int32 : type), expected, address);
                }
            // 条件选择的一路是类型测试的结果时，各路分别转成 T：合成对象引用之后就分不出哪一路该取默认值。
            case OpSym { Op.Kind: OperatorKind.Select, Args: [var condition, var first, var second] }
                when expected is GenericParameterRef { IsReferenceConstrained: false } && (TypeTested(first, []) || TypeTested(second, [])):
                return new ChoiceValue(View(condition, types.Boolean, address), View(first, expected, address), View(second, expected, address), expected, Width(expected));
            case OpSym op:
                return Coerce(Operation(op, expected, address), expected, address);
            case SliceSym slice:
                return Slice(slice, expected, address);
            case ConcatSym concat:
                return Composite(concat, expected, address);
            case LocalSym local when analysis.Memory.Find(local.Space, local.Offset, 1) is { Promoted: false } cell
                && cell.Start == local.Offset && oracle.CellType(cell) is not null:
                return new AddressValue(CellLocal(local));
            case LocalSym local when analysis.Memory.Find(local.Space, local.Offset, 1) is { Promoted: false } && oracle.Locate(local, 8) is { } place:
                return new AddressValue(LocationValue(place, address));
            case UndefSym:
                return Hole(address, "值 未定义", expected);
            case UnknownSym unknown:
                return Hole(address, $"值 {unknown.Reason}", expected);
        }
        return Hole(address, $"值 {sym}", expected);
    }

    /// <summary>
    /// 源码写的是 0、0f 或 null，寄存器里却是别的变量：支配这里的分支已经判定那个变量为零，编译器就拿它当零用。
    /// 两者的类型分属整数、浮点与引用中不同的两类时才这样看；同一类的照原样写变量。
    /// </summary>
    private bool BorrowedZero(Sym sym, TypeRef? expected)
    {
        // 32 位的变量零扩展之后当引用用。
        if (sym is ConcatSym { Parts: [var low, .. var rest] } && rest.All(SymTable.IsZero)) sym = SymTable.Resolve(low);
        if (expected is null || currentBlock is not { } block || sym is ConstSym || oracle.TypeOf(sym) is not { } natural) return false;
        int Class(TypeRef type) => ManagedTypes.IsReferenceType(type) ? 3 : types.Kind(type) switch { TypeKind.Int => 1, TypeKind.Float or TypeKind.Double => 2, _ => 0 };
        var (from, to) = (Class(natural), Class(expected));
        return from != 0 && to != 0 && from != to && oracle.ZeroAt(sym, block);
    }

    /// <summary>
    /// 结构体的一个叶子写在哪、写什么。ByReference&lt;T&gt; 里的字段声明成 IntPtr，放的是引用：按 ref T 取值。
    /// </summary>
    private (IReadOnlyList<FieldRef> Path, ManagedValue Value) Leaf(ProjectedSym field, ulong address) =>
        (field.Projection.Path, View(field.Value, Stored(field.Projection.Path, field.Projection.Type, field.Value), address));

    private TypeRef Stored(IReadOnlyList<FieldRef> path, TypeRef type, Sym value) =>
        path.Count > 0 && TypeOracle.Referent(path[^1].DeclaringType) is { } referent && SymTable.Resolve(value) is not ConstSym ? new ByRefRef(referent) : type;

    /// <summary>
    /// 显式布局里占着同一段字节的几个字段是同一处的几种看法：取要的那种类型的一个（value 是字段的地址时取那一个的地址，located）。没有时为 null。
    /// 读出来的值要一样宽：窄字段的值放宽着用时补的是零或符号，宽字段多出来的字节里是别的内容。
    /// </summary>
    private ManagedValue? Overlaid(ManagedValue value, TypeRef expected, ulong address, bool located = false)
    {
        if (value is AddressValue { Target: var held }) return expected is ByRefRef { Element: var element } && !held.Type.Equals(element) && Overlaid(held, element, address, located: true) is { } there ? new AddressValue(there) : null;
        return value is FieldValue { Accessor: null } seen && ExplicitLayout(seen.Field, out var union) && types.Fields(union).FirstOrDefault(f => f.Path[0].Equals(seen.Field)) is { } place
            && types.Fields(union).FirstOrDefault(f => f.Bit == place.Bit && (located || f.Width == place.Width) && f.Type.Equals(expected) && fields.Accessible(f.Path[0], seen.Receiver.Type)) is { } other
            ? FieldAccess(seen.Receiver, other.Path[0], expected, false, address) : null;
    }

    private ManagedValue Coerce(ManagedValue value, TypeRef? expected, ulong address = 0)
    {
        if (expected is null || value.Type.Equals(expected) || value is HoleValue) return value;
        if (Overlaid(value, expected, address) is { } twin) return twin;
        if (expected is ByRefRef && value is FieldValue { Accessor: null } inside && TypeOracle.Referent(inside.Field.DeclaringType) is not null)
            return Coerce(inside.Receiver, expected, address);
        // ByReference<T> 里的引用经它的 Value 取出：字段本身声明成 IntPtr，不能直接当引用用。
        if (expected is ByRefRef or PointerRef && TypeOracle.Referent(value.Type) is { } referent && value.Type is DefinitionRef holder
            && types.Fields(holder).FirstOrDefault() is { Path: [var held] } && holder.Definition.Methods.FirstOrDefault(m => m is { Name: "get_Value", IsStatic: false, Parameters.Count: 0 }) is { } getter)
        {
            var reference = new ByRefRef(referent);
            return new FieldValue(value, held, reference, 64) { Accessor = new(new MethodRef(getter, holder.Arguments, []), held, reference, 64, false) };
        }
        // 表示链上的同一段位：进入单字段结构体的字段；最内层为整数时按整数宽度一致的期望取值；外层按字段组成。
        if (oracle.Inside(value.Type, expected) is var (contained, _))
            return Nest(value, contained, expected, false, address);
        if (oracle.Representation(value.Type) is [_, _, ..] && oracle.Innermost(value.Type) is var (path, scalar)
            && (types.Kind(scalar) is TypeKind.Int or TypeKind.Bool && types.Kind(expected) is TypeKind.Int or TypeKind.Bool && types.Size(value.Type) == types.Size(expected)
                || ManagedTypes.IsReferenceType(scalar) && ManagedTypes.IsReferenceType(expected) && types.IsAssignable(scalar, expected)))
            return Coerce(Nest(value, path, scalar, false, address), expected, address);
        if (expected is DefinitionRef wrapper && oracle.Inside(wrapper, value.Type) is var (wrapped, _))
            return Composed(wrapper, [(wrapped, value)], address);
        if (Repeatable(value) && value.Type is DefinitionRef source && expected is DefinitionRef target
            && oracle.FieldCopy(source, target) is { } copy)
            return Composed(target, copy.Select(f => (f.Target,
                Coerce(Nest(value, f.Source, f.SourceType, false, address), f.TargetType, address))).ToList(), address);
        if (ManagedTypes.IsReferenceType(value.Type) && ManagedTypes.IsReferenceType(expected)) return value;
        var (from, to) = (types.Kind(value.Type), types.Kind(expected));
        if (Width(value.Type) == Width(expected) && value.Width is 32 or 64
            && (from == TypeKind.Int && to is TypeKind.Float or TypeKind.Double
                || to == TypeKind.Int && from is TypeKind.Float or TypeKind.Double))
            return new ConversionValue(ConvKind.Bitcast, value, expected, value.Width);
        if (from is TypeKind.Int or TypeKind.Bool && to is TypeKind.Int or TypeKind.Bool)
        {
            var (a, b) = (Width(value.Type), Width(expected));
            if (to == TypeKind.Bool && value.Width == 1) return value;
            // 1 位的真值（比较、逻辑运算）作为整数使用时须显式零扩展，即使布尔与目标整数的存储宽度相同。
            if (a == b && !(from == TypeKind.Bool && to == TypeKind.Int && value.Width < b)) return value;
            // 扩展之后又截回来：取的是扩展之前的低位。
            if (a > b && value is ConversionValue { Kind: ConvKind.SignExtend or ConvKind.ZeroExtend, Operand: var narrow } && types.Kind(narrow.Type) == TypeKind.Int && Width(narrow.Type) >= b)
                return Coerce(narrow, expected, address);
            return new ConversionValue(a < b ? (ManagedTypes.IsSigned(value.Type) ? ConvKind.SignExtend : ConvKind.ZeroExtend) : ConvKind.Truncate, value, expected, b);
        }
        // 同样大小、不含引用的两个结构体：同一处内存按另一个类型读。
        if (from == TypeKind.Struct && to == TypeKind.Struct && types.Unmanaged(value.Type) && types.Unmanaged(expected) && types.Size(value.Type) == types.Size(expected)
            && value is LocalValue or ArgumentValue { Index: >= 0 } && UnsafeMethods.Casts(types, analysis.Method.Method.Owner))
            return new IndirectValue(new AddressValue(value), expected, Width(expected));
        return value;
    }

    /// <summary>
    /// 类型测试的结果（以及它与空值的合流）保留为对象引用，用作没有引用约束的 T 时不能直接拆箱：引用共享的机器码里 default(T) 就是空指针，
    /// 而写出的定义同样由值类型的实例执行，对空引用 unbox.any 会抛出。空值在 T 的位置上只能来自 default(T)。
    /// 返回这个值的引用类型；不属于这种来源时为 null。
    /// </summary>
    private TypeRef? NullStandsForDefault(Sym sym)
    {
        sym = SymTable.Resolve(sym);
        return sym is ResultSym or PhiSym && TypeTested(sym, []) && oracle.TypeOf(sym) is DefinitionRef type && ManagedTypes.IsReferenceType(type) ? type : null;
    }

    /// <summary>值是对没有引用约束的类型形参的类型测试结果，或在某条路径上是。</summary>
    private bool TypeTested(Sym value, HashSet<Sym> seen)
    {
        value = SymTable.Resolve(value);
        return value switch
        {
            ResultSym { Index: 0, Site: { Op.Kind: OpKind.IsInst } site } => oracle.ClassOperand(site) is GenericParameterRef { IsReferenceConstrained: false },
            PhiSym phi => seen.Add(phi) && phi.Sources.Any(s => s is not null && TypeTested(s, seen)),
            OpSym { Op.Kind: OperatorKind.Select, Args: [_, var first, var second] } => TypeTested(first, seen) || TypeTested(second, seen),
            _ => false,
        };
    }

    /// <summary>字符串里装的是字符，一维数组里装的是元素；别的类型为 null。</summary>
    private TypeRef? Item(TypeRef? type) => type is ArrayRef { IsVector: true } array ? array.Element : types.String.Equals(type) ? types.Corlib("System.Char") : null;

    /// <summary>重复求值不改变结果也没有副作用的值：局部、参数以及它们的字段或解引用。</summary>
    private static bool Repeatable(ManagedValue value) => value switch
    {
        ArgumentValue or LocalValue => true,
        FieldValue { Accessor: null } field => Repeatable(field.Receiver),
        IndirectValue indirect => Repeatable(indirect.Address),
        AddressValue address => Repeatable(address.Target),
        _ => false,
    };

    /// <summary>各来源都是数组的长度，或放得进 int 的常量：局部与长度的局部一样是 int，按 64 位使用时再扩展。</summary>
    private bool MergesLengths(PhiSym phi, HashSet<PhiSym> seen)
    {
        if (!seen.Add(phi)) return true;
        var measured = false;
        foreach (var source in phi.Sources)
            switch (source is null ? null : TypeOracle.LengthSource(source))
            {
                case ReadSym read when oracle.Locate(read.Address, read.Width) is { Kind: LocationKind.Length or LocationKind.Dimension }: measured = true; break;
                case ConstSym { Signed: >= int.MinValue and <= int.MaxValue }: break;
                case PhiSym inner when seen.Contains(inner): break;
                case PhiSym inner when MergesLengths(inner, seen): measured = true; break;
                default: return false;
            }
        return measured;
    }

    /// <summary>值是 int 的符号扩展，或放得进 int 的常量时，扩展之前的 int。符号扩展保持有符号和无符号两种次序，两边都这样时在 32 位上比，结果相同。</summary>
    private ManagedValue? Unextended(ManagedValue value) => value switch
    {
        ConversionValue { Kind: ConvKind.SignExtend, Width: 64, Operand: { Width: 32 } narrow } when narrow.Type.Equals(types.Int32) => narrow,
        ConstantValue { Width: 64 } constant when types.Kind(constant.Type) == TypeKind.Int && (long)constant.Bits is >= int.MinValue and <= int.MaxValue =>
            new ConstantValue(constant.Bits & uint.MaxValue, types.Int32, 32),
        _ => null,
    };

    private ManagedValue Constant(ConstSym constant, TypeRef? expected)
    {
        if (expected is not null)
        {
            if ((ManagedTypes.IsReferenceType(expected) || expected is PointerRef or ByRefRef) && constant.Value == 0) return new ConstantValue(0, expected, 64);
            if (expected is GenericParameterRef && constant.Value == 0) return new ComposedValue(expected, []);
            switch (types.Kind(expected))
            {
                case TypeKind.Bool: return new ConstantValue(constant.Value != 0 ? 1UL : 0UL, expected, 8);
                case TypeKind.Int or TypeKind.Float or TypeKind.Double or TypeKind.Pointer:
                    return new ConstantValue(constant.Value & Expr.Mask(Width(expected)), expected, Width(expected));
            }
        }
        return constant.Width switch
        {
            1 => new ConstantValue(constant.Value, types.Boolean, 8),
            8 or 16 or 32 or 64 => new ConstantValue(constant.Value, types.Integer(constant.Width, true), constant.Width),
            _ => new ConstantValue(constant.Value, types.Int64, 64),
        };
    }

    /// <summary>走到这里时，路上的判空说明这个值是空引用。</summary>
    private bool KnownNull(Sym value)
    {
        value = SymTable.Resolve(value);
        if (currentBlock is not { } block) return false;
        dominance ??= Dominators.Compute(analysis.Function);
        while (true)
        {
            if (block.Predecessors is [var before] && !block.IsLandingPad && before.Statements.LastOrDefault() is Ir.Branch branch && branch.Target != branch.Fallthrough
                && SymTable.Resolve(values.Operands(branch)[0]) is OpSym { Op: { Kind: OperatorKind.Compare, Cond: Cond.Eq or Cond.Ne } compare, Args: [var left, var right] }
                && (SymTable.IsZero(right) && ReferenceEquals(SymTable.Resolve(left), value) || SymTable.IsZero(left) && ReferenceEquals(SymTable.Resolve(right), value))
                && compare.Cond == Cond.Eq == (branch.Target == block.Start)) return true;
            var parent = dominance.Idom[block.Index];
            if (parent < 0 || parent == block.Index) return false;
            block = values.Function.Blocks[parent];
        }
    }

    private Dominators? dominance;

    private ManagedValue Operation(OpSym op, TypeRef? expected, ulong address)
    {
        if (oracle.ModularArithmetic(op) is { } carrier)
            return IntegerBits(op, carrier, address) ?? Hole(address, $"值 模整数运算 {op.Op}", expected);
        var typing = oracle.OperationTypes(op, expected);
        switch (op.Op.Kind)
        {
            case OperatorKind.Compare when op.Op.Cond is Cond.Eq or Cond.Ne && oracle.ClassIdentity(op.Args[0], op.Args[1]) is var (owner, sealedType):
                {
                    // 对象的类指针与密封类比较：等价于对象是否为该类型（读取类指针蕴含对象非空）。
                    var instance = new IsInstValue(View(owner, types.Object, address), sealedType);
                    return new ComparisonValue(op.Op.Cond == Cond.Eq ? Cond.Ne : Cond.Eq, instance, new ConstantValue(0, types.Object, 64), types.Boolean);
                }
            case OperatorKind.Compare:
                {
                    // 整段位的比较使用结构体所包住的标量或引用。
                    var hint = typing.Inputs[0];
                    var (left, right) = (View(op.Args[0], hint, address), View(op.Args[1], hint, address));
                    // 机器按操作数的位宽比较：一边的局部类型比操作数窄（另一边带着显式扩展）时，按操作数位宽取值，两边位宽一致。
                    if (types.Kind(left.Type) == TypeKind.Int && types.Kind(right.Type) == TypeKind.Int && Width(left.Type) != Width(right.Type) && op.Args[0].Width is 32 or 64)
                    {
                        var wide = types.Integer(op.Args[0].Width, ManagedTypes.IsSigned(hint ?? left.Type));
                        (left, right) = (Coerce(left, wide, address), Coerce(right, wide, address));
                    }
                    // 编译器常用路上已经知道为空的寄存器代替立即数 0：和整数比较的那个引用就是 0。
                    if (types.Kind(left.Type) == TypeKind.Int && ManagedTypes.IsReferenceType(right.Type) && KnownNull(op.Args[1])) right = new ConstantValue(0, left.Type, left.Width);
                    else if (types.Kind(right.Type) == TypeKind.Int && ManagedTypes.IsReferenceType(left.Type) && KnownNull(op.Args[0])) left = new ConstantValue(0, right.Type, right.Width);
                    if (Unextended(left) is { } low && Unextended(right) is { } other) (left, right) = (low, other);
                    return new ComparisonValue(op.Op.Cond, left, right, types.Boolean);
                }
            case OperatorKind.And or OperatorKind.Or:
                return new BooleanValue(op.Op.Kind == OperatorKind.And, View(op.Args[0], types.Boolean, address), View(op.Args[1], types.Boolean, address), types.Boolean);
            case OperatorKind.Not:
                return new NegatedValue(View(op.Args[0], types.Boolean, address), types.Boolean);
            case OperatorKind.Select when oracle.PinnedArray(op) is var (array, arrayType):
                return new PinnedArrayValue(View(array, arrayType, address), arrayType);
            case OperatorKind.Select:
                {
                    // 各路都没有定义类型（常量之间的选择）时按期望类型解释，常量取其位型。
                    var type = typing.Result!;
                    return new ChoiceValue(View(op.Args[0], types.Boolean, address), View(op.Args[1], type, address), View(op.Args[2], type, address), type, Width(type));
                }
            case OperatorKind.Binary:
                {
                    if (op.Width == 1 && op.Op.Binary is BinOp.And or BinOp.Or or BinOp.Xor)
                    {
                        var left = View(op.Args[0], types.Boolean, address);
                        var right = View(op.Args[1], types.Boolean, address);
                        return op.Op.Binary == BinOp.Xor ? new ComparisonValue(Cond.Ne, left, right, types.Boolean)
                            : new BooleanValue(op.Op.Binary == BinOp.And, left, right, types.Boolean);
                    }
                    var type = typing.Result;
                    if (type is null) return Hole(address, $"类型 运算 {op.Op}", expected);
                    // 引用加减偏移；指针加减常量也写成偏移，按字节。
                    if (type is ByRefRef && op.Op.Binary is BinOp.Add or BinOp.Sub && op.Width == 64)
                    {
                        var (from, by) = op.Op.Binary == BinOp.Add && oracle.TypeOf(op.Args[0]) is not ByRefRef ? (op.Args[1], op.Args[0]) : (op.Args[0], op.Args[1]);
                        return new PointerOffsetValue(View(from, type, address), View(op.Op.Binary == BinOp.Add ? by : values.Syms.Unary(UnOp.Neg, by, 64), types.Int64, address));
                    }
                    if (type is PointerRef && op.Op.Binary is BinOp.Add or BinOp.Sub && SymTable.Resolve(op.Args[1]) is ConstSym step)
                        return new PointerOffsetValue(View(op.Args[0], type, address), new ConstantValue(op.Op.Binary == BinOp.Add ? step.Value : unchecked(0 - step.Value), types.Int64, 64));
                    return new BinaryValue(op.Op.Binary, View(op.Args[0], type, address), View(op.Args[1], typing.Inputs[1], address), type, op.Width);
                }
            case OperatorKind.Unary:
                {
                    var type = typing.Result;
                    if (type is null) return Hole(address, $"类型 运算 {op.Op}", expected);
                    if (MathFunctions.Name(op.Op.Unary) is { } function && MathFunctions.Target(types, op.Op.Unary, op.Width) is null)
                        return Hole(address, $"运算 核心库没有 Math.{function} 的对应重载", expected);
                    return new UnaryValue(op.Op.Unary, View(op.Args[0], type, address), type, op.Width);
                }
            case OperatorKind.Convert:
                {
                    var type = typing.Result;
                    if (type is null) return Hole(address, $"类型 转换 {op.Op}", expected);
                    var operandWidth = op.Args[0].Width;
                    // 非标准宽度的片不能交给 conv.i*：先把该片的符号位移到 IL 整数最高位，再算术右移。
                    if (op.Op.Conversion == ConvKind.SignExtend && operandWidth is not (8 or 16 or 32 or 64))
                    {
                        var integer = op.Width > 32 ? types.Int64 : types.Int32;
                        var bits = Width(integer);
                        var shift = new ConstantValue((ulong)(bits - operandWidth), types.Int32, 32);
                        var aligned = new BinaryValue(BinOp.Shl, View(op.Args[0], integer, address), shift, integer, bits);
                        return Coerce(new BinaryValue(BinOp.AShr, aligned, shift, integer, bits), type);
                    }
                    if (op.Op.Conversion == ConvKind.FloatToUInt && op.Op.FloatOverflow == FloatOverflowMode.Indefinite)
                        return Hole(address, "无符号浮点转整数不定值模式尚未接入", expected);
                    var source = typing.Inputs[0];
                    return new ConversionValue(op.Op.Conversion, View(op.Args[0], source, address), type, op.Width, op.Op.FloatOverflow);
                }
        }
        return Hole(address, $"运算 {op.Op} 尚未接入", expected);
    }

    /// <summary>原子的一段：值类型的字段；整数的低位截断；bool 的低位即自身。</summary>
    private ManagedValue Slice(SliceSym slice, TypeRef? expected, ulong address)
    {
        if (oracle.UntypedWidePhiPiece(slice) is { } widePiece) return View(widePiece, expected, address);
        if (oracle.EnclosingScalar(slice) is { } scalar)
        {
            var target = expected is not null && types.Kind(expected) is TypeKind.Int or TypeKind.Bool or TypeKind.Pointer ? expected
                : types.Integer(oracle.StorageBits(scalar.Type), false);
            return Coerce(IntegerBits(slice, target, address)!, expected, address);
        }
        if (slice.Base is ReadSym merged && oracle.Part(merged, slice.Low, slice.Width) is { } part)
        {
            return Coerce(LocationValue(part, address), expected);
        }
        var baseType = oracle.TypeOf(slice.Base) ?? (slice.Base is PhiSym ? oracle.Unconstrained(slice.Base.Width) : null);
        if (slice.Low % 8 == 0 && baseType is not null && types.Kind(baseType) == TypeKind.Struct
            && oracle.FieldAt(baseType, slice.Low / 8 + oracle.Layout.ObjectHeaderSize, slice.Width, false, false) is var (path, type))
            return Coerce(Nest(View(slice.Base, baseType, address), path, type, false, address), expected);
        // 跨多个字段的位片（相邻字段合并的读取、按整数使用的结构体）按字段移位与或；模运算的片在载体整数上取。
        if (slice.Width <= 64 && (oracle.FieldPieces(slice) is not null || slice.Base is OpSym modular && oracle.ModularArithmetic(modular) is not null))
        {
            var bits = expected is not null && types.Kind(expected) is TypeKind.Int or TypeKind.Pointer && Width(expected) >= slice.Width ? expected
                : types.Integer(slice.Width <= 32 ? 32 : 64, false);
            return Coerce(IntegerBits(slice, bits, address) ?? Hole(address, $"值 跨字段的片 {slice}", bits), expected, address);
        }
        if (baseType is null) return Hole(address, $"类型 切片的来源 {slice.Base}", expected);
        var source = View(slice.Base, baseType, address);
        switch (types.Kind(baseType))
        {
            case TypeKind.Struct:
                return Hole(address, $"值 结构体 {baseType} 的片 [{slice.Low}:{slice.Width}]", expected);
            case TypeKind.Bool when slice.Low == 0:
                return Coerce(source, expected, address);
            case TypeKind.Int or TypeKind.Pointer or TypeKind.Float or TypeKind.Double:
                {
                    var carrier = oracle.IntegerRepresentation(slice.Base)!.Value.Integer;
                    var target = expected is not null && types.Kind(expected) is TypeKind.Int or TypeKind.Bool && Width(expected) >= slice.Width ? expected
                        : slice.Width is 8 or 16 or 32 or 64 ? types.Integer(slice.Width, false) : carrier;
                    if (target.Equals(types.Boolean) || slice.Width == 1 && types.Kind(target) == TypeKind.Bool)
                        return new ComparisonValue(Cond.Ne, IntegerBits(slice, carrier, address) ?? Hole(address, "值 位", carrier), new ConstantValue(0, carrier, Width(carrier)), types.Boolean);
                    return Coerce(IntegerBits(slice, target, address) ?? Hole(address, $"值 {baseType} 的片 [{slice.Low}:{slice.Width}]", expected), expected, address);
                }
        }
        return Hole(address, $"值 {baseType} 的片 [{slice.Low}:{slice.Width}]", expected);
    }

    /// <summary>拼接按期望类型解释：结构体按字段组成；整数为零扩展；bool 的零扩展即自身。</summary>
    private ManagedValue Composite(ConcatSym concat, TypeRef? expected, ulong address)
    {
        // 整体读取的类型与期望的结构体不同（布局相同的另一个值类型）时，按字段组成。
        if (oracle.CompositeRead(concat) is { } whole
            && !(expected is not null && types.Kind(expected) == TypeKind.Struct && oracle.TypeOf(whole) is { } read && !read.Equals(expected) && oracle.Inside(read, expected) is null && oracle.Inside(expected, read) is null))
            return View(whole, expected, address);
        expected ??= oracle.Unconstrained(concat.Width);
        if (expected is null) return Hole(address, $"类型 拼接没有期望类型 {concat}", null);
        if (oracle.OpenWholeRead(concat, expected) is { } entire) return View(entire, expected, address);
        if (types.Kind(expected) == TypeKind.Struct && oracle.JoinedSelect(concat) is { } selected) return View(selected, expected, address);
        // 全零的位是任何类型的默认值：泛型参数的实例在这里有确定的大小，但写出时仍按泛型参数，即 default(T)。
        if (expected is GenericParameterRef && concat.Parts.Any(p => p is ConstSym { Value: 0 }) && concat.Parts.All(p => p is ConstSym { Value: 0 } or UndefSym))
            return new ComposedValue(expected, []);
        // 无类型指针上的字节访问（位置为 void）：bool 的零扩展即自身，按 bool 写出。
        if (ManagedTypes.IsVoid(expected) && concat.Parts.Skip(1).All(p => p is ConstSym { Value: 0 } or UndefSym)
            && oracle.TypeOf(concat.Parts[0]) is { } boolType && types.Kind(boolType) == TypeKind.Bool)
            return View(concat.Parts[0], boolType, address);
        switch (types.Kind(expected))
        {
            case TypeKind.Struct when expected is DefinitionRef structure:
                return StructBits(concat, structure, address);
            // 按位拼出来的浮点数：先拼成同宽的整数，再按位解释。
            case TypeKind.Float or TypeKind.Double when concat.Width == Width(expected):
                return Coerce(Composite(concat, types.Integer(concat.Width, false), address), expected, address);
            case TypeKind.Int or TypeKind.Bool or TypeKind.Pointer:
                {
                    var parts = concat.Parts;
                    var low = parts[0];
                    // bool 的零扩展即自身（C++ bool 只用低位）。
                    if (parts.Skip(1).All(p => p is ConstSym { Value: 0 } or UndefSym) && oracle.TypeOf(low) is { } lowType && types.Kind(lowType) == TypeKind.Bool)
                        return View(low, expected, address);
                    if (Width(expected) > 64) break;
                    // 各段零扩展、移位、按位或；运算按目标位宽截断，目标范围之外及未定义的位不参与。
                    ManagedValue? result = null;
                    var at = 0;
                    // 同一个运算的各段换了次序：都从那个运算取。
                    var (origin, lows) = values.Syms.Rearranged(concat) ?? default;
                    var (originType, originBits) = origin is null ? default : oracle.IntegerRepresentation(origin) ?? default;
                    if (originBits is null) lows = null;
                    foreach (var (index, part) in parts.Index())
                    {
                        var bit = at;
                        at += part.Width;
                        if (part is ConstSym { Value: 0 } or UndefSym || bit >= Width(expected)) continue;
                        if ((lows is not null ? IntegerSlice(Coerce(View(origin!, originType, address), originBits!, address), lows[index], part.Width, expected, address)
                            : IntegerBits(part, expected, address)) is not { } bits) return Hole(address, $"值 拼接段 {part} 作为 {expected}", expected);
                        if (bit > 0) bits = new BinaryValue(BinOp.Shl, bits, new ConstantValue((ulong)bit, types.Int32, 32), expected, Width(expected));
                        result = result is null ? bits : new BinaryValue(BinOp.Or, result, bits, expected, Width(expected));
                    }
                    return result ?? new ConstantValue(0, expected, Width(expected));
                }
        }
        return Hole(address, $"值 拼接 {concat} 作为 {expected}", expected);
    }

    /// <summary>
    /// 结构体值由一段标量位给出（常量、寄存器中按值传递或返回的结构体）：按运行时布局，每个叶子是对应位置的位段；
    /// 为零的叶子由 initobj 给出，全零即 default。
    /// </summary>
    private ManagedValue StructBits(Sym bits, DefinitionRef structure, ulong address)
    {
        if (oracle.Aggregate(bits, structure) is not { } plan) return Hole(address, $"值 {structure} 超出位宽 {bits.Width}", structure);
        if (plan.Whole is { } whole) return View(whole, structure, address);
        if (plan.Snapshot is { } snapshot) return SnapshotUpdate(structure, snapshot, plan.Fields, address);
        return StructPhi(structure, plan) ?? Composed(structure, plan.Fields.Select(f => Leaf(f, address)).ToList(), address);
    }

    /// <summary>快照改写（<see cref="TypeOracle.UpdatedRead"/>）：复制快照，再写改动的直接字段。</summary>
    private ManagedValue SnapshotUpdate(DefinitionRef structure, Sym snapshot, IReadOnlyList<ProjectedSym> changed, ulong address)
    {
        var writes = changed.Select(c => (Field: c.Projection.Path[0], Value: View(c.Value, c.Projection.Type, address))).ToArray();
        if (!CanEmitBefore(writes.Select(w => w.Value))) return Hole(address, $"值 {structure} 由快照改写，改写语句不能写在值之前", structure);
        var copy = NewLocal(structure);
        currentOutput!.Add(new ManagedAssignment(address, copy, View(snapshot, structure, address)));
        foreach (var (field, value) in writes)
            currentOutput.Add(new ManagedStore(address, FieldAccess(new AddressValue(copy), field, value.Type, true, address), value));
        return copy;
    }

    /// <summary>叶子都是同一块的 φ 时还原出的结构体 φ。Leaves 是各叶子在 φ 中的位段。</summary>
    private sealed record StructPhiPlan(LocalValue Local, DefinitionRef Structure, Block Block, IReadOnlyList<(ValueProjection Projection, PhiSym Phi, int Low)> Leaves);

    private readonly Dictionary<string, StructPhiPlan> structPhis = [];

    /// <summary>
    /// clang 把结构体局部拆成叶子的 φ（SROA），之后按叶子组成时会碰到私有字段。叶子都是同一块的 φ 时还原成一个结构体 φ：
    /// 每条入边上按这条边的叶子组成（默认值、整体复制或构造函数），不需要访问字段。只在有不可访问的叶子时这样做，其余情况逐字段写法同样成立。
    /// </summary>
    private LocalValue? StructPhi(DefinitionRef structure, AggregatePlan plan)
    {
        if (oracle.StructPhiLeaves(plan) is not { } leaves) return null;
        var block = leaves[0].Phi.Block;
        var key = $"{structure}|{string.Join(",", leaves.Select(l => $"{l.Item2.Id}:{l.Item3}:{l.Item1.Bit}"))}";
        if (!structPhis.TryGetValue(key, out var known)) structPhis[key] = known = new(NewLocal(structure), structure, block, leaves);
        return known.Local;
    }

    /// <summary>结构体 φ 在第 index 条入边上的值：叶子取该边的来源，为零或未定义的叶子由默认值给出。</summary>
    private ManagedValue StructPhiSource(StructPhiPlan plan, int index, ulong address)
    {
        // 入边上的值能整体取得（同一个值的对应位段，或对同一位置的相邻读取）时整体复制，不逐个求叶子（求叶子要读私有字段）。
        if (oracle.StructPhiWhole(plan.Leaves, plan.Structure, index) is { } whole) return View(whole, plan.Structure, address);
        var fields = new List<ProjectedSym>();
        foreach (var (projection, phi, low) in plan.Leaves)
        {
            if (phi.Sources[index] is not { } source) continue;
            var part = values.Syms.Slice(source, low, projection.Width);
            if (SymTable.Resolve(part) is not (ConstSym { Value: 0 } or UndefSym)) fields.Add(new(projection, part));
        }
        // 来源还是一层 φ 时接着还原，不在这里展开成字段。
        return StructPhi(plan.Structure, new AggregatePlan(null, fields))
            ?? Composed(plan.Structure, fields.Select(f => Leaf(f, address)).ToList(), address);
    }

    /// <summary>
    /// 对位置的整体写入是否按字段分解：值由位片组成，非零叶子中有不可访问的字段，而该类型没有可能证明这个值的构造函数时
    /// （<see cref="Composed"/> 不能成立），整体写入等于对每个字段的写入（结构体的全部字节都被覆盖，填充不可观察），
    /// 每个字段按字段访问，可经访问器或内联证明。判定只看位片与类型，不求叶子的值，没有副作用。
    /// </summary>
    private bool Leafwise(Sym bits, TypeRef type)
    {
        if (type is not DefinitionRef structure || oracle.FieldStores(bits, type) is not { } leaves) return false;
        var hidden = leaves.Any(l => l.Path.Any(f => !fields.Accessible(f, f.DeclaringType) && !Overlapped(f)));
        return hidden && !templates.CanConstructValue(structure);
    }

    /// <summary>显式布局中的字段，它的每一位都被可访问的其他字段覆盖：写这些字段就写全了它，组成值时不必再写它。</summary>
    private bool Overlapped(FieldRef field) =>
        ExplicitLayout(field, out var owner) && types.Fields(owner).FirstOrDefault(f => f.Path[0].Equals(field)) is { } self
        && types.Fields(owner).Where(f => !f.Path[0].Equals(field) && self.Contains(f.Bit, f.Width) && fields.Accessible(f.Path[0], f.Path[0].DeclaringType)).Sum(f => f.Width) == self.Width;

    /// <summary>
    /// 按叶子组成结构体值；不可访问的字段由模板层证明构造。同程序集或因发布核对未折回的字段按原生代码逐个写入。
    /// </summary>
    private ManagedValue Composed(DefinitionRef structure, List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves, ulong address)
    {
        if (TryCompose(structure, leaves, address) is { } composed) return composed;
        var hidden = leaves.SelectMany(l => l.Path)
            .Where(f => !fields.Accessible(f, f.DeclaringType) || (f.Field.Attributes & System.Reflection.FieldAttributes.InitOnly) != 0).ToArray();
        var reason = hidden[0].Field.Owner.Assembly == analysis.Method.Method.Owner.Assembly
            ? $"内存 字段 {hidden[0].Field.Owner.FullName}.{hidden[0].Field.Name} 不可直接写入，结构体值按叶子组成"
            : $"内存 字段 {hidden[0].Field.Owner.FullName}.{hidden[0].Field.Name} 对调用方不可访问，结构体值按叶子组成";
        if (hidden.All(f => f.Field.Owner.Assembly == analysis.Method.Method.Owner.Assembly || templates.Retain(f))
            && !Inlining.InlineProof.SharedArgument(analysis.Method, [structure, .. leaves.SelectMany(l => l.Path).Select(f => f.DeclaringType)]))
            return new ComposedValue(structure, leaves) { Unfolded = true, Pending = new(address, reason, true) };
        // 跨程序集或含共享 object 实参的值类型组成同样留待内联证明；收尾未证明时在 Seal 转为洞，不直接写出。
        return new ComposedValue(structure, leaves) { Unfolded = false, Pending = new(address, reason, true) };
    }

    /// <summary>
    /// 结构体值的托管写法：字段都可访问时逐字段组成；否则依次尝试构造函数证明、同一结构体的复制，
    /// 再把内层结构体的叶子收拢成直接字段的值后重试，最后是对象初始化器。不能写出时为 null，不记洞。
    /// </summary>
    private ManagedValue? TryCompose(DefinitionRef structure, List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves, ulong address)
    {
        if (!leaves.Any(l => l.Path.Any(f => !fields.Accessible(f, f.DeclaringType)
            || (f.Field.Attributes & System.Reflection.FieldAttributes.InitOnly) != 0))) return new ComposedValue(structure, leaves);
        // 显式布局中重叠的同一段位按可访问的字段组成，不可访问的字段不必再写。
        if (leaves.Where(l => l.Path[^1] is var field && !fields.Accessible(field, field.DeclaringType) && Overlapped(field)).ToArray() is { Length: > 0 } covered)
            return TryCompose(structure, leaves.Except(covered).ToList(), address);
        // 叶子全部取自同一个结构体时就是整体复制，先于构造函数证明：后者的实参仍要逐个读私有字段。
        if (StructUpdate(structure, leaves, address, copyOnly: true) is { } copied) return copied;
        if (templates.ProveValueConstruction(structure, leaves) is { } construction)
        {
            var arguments = construction.Arguments.Select((value, i) => value is AddressValue ? value
                : Coerce(value, construction.Constructor.Concrete(construction.Constructor.Method.Parameters[i].Type), address)).ToArray();
            if (!construction.Factory) return new NewObjectValue(construction.Constructor, arguments)
            {
                Transparent = true, ProofBody = construction.Body, Pending = Inaccessible(construction.Constructor, address),
            };
            if (CanEmitBefore(arguments))
            {
                var made = NewLocal(structure);
                currentOutput!.Add(construction.Call(address, arguments, made));
                return made;
            }
        }
        if (StructUpdate(structure, leaves, address) is { } updated) return updated;
        if (leaves.All(l => l.Path.Count == 1)) return StructInitializer(structure, leaves, address);
        var direct = new List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)>();
        foreach (var group in leaves.GroupBy(l => l.Path[0]))
        {
            if (group.Count() == 1 && group.First().Path.Count == 1) { direct.Add(group.First()); continue; }
            if (FieldType(group.Key, null) is not DefinitionRef nested || TryCompose(nested,
                group.Select(l => ((IReadOnlyList<FieldRef>)l.Path.Skip(1).ToArray(), l.Value)).ToList(), address) is not { } whole) return null;
            direct.Add(([group.Key], whole));
        }
        return TryCompose(structure, direct, address);
    }

    /// <summary>
    /// 对象初始化器 new S { A = a, B = b } 的逆：initobj 之后逐个写字段，不可访问的字段经证明过的 setter。
    /// setter 内联后只留下字段写入，因此逐个写入与按叶子组成等价；要在值之前写出语句，需要有当前语句序列。
    /// </summary>
    private ManagedValue? StructInitializer(DefinitionRef structure, List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves, ulong address)
    {
        if (!CanEmitBefore(leaves.Select(l => l.Value))) return null;
        var receiver = new ByRefRef(structure);
        var writes = leaves.Select(l => (Field: l.Path[0], Type: FieldType(l.Path[0], null), l.Value)).ToArray();
        if (writes.Any(w => (w.Field.Field.Attributes & System.Reflection.FieldAttributes.InitOnly) != 0
            || !fields.Accessible(w.Field, w.Field.DeclaringType) && templates.Accessor(w.Field, w.Type, true, receiver) is null)) return null;
        var copy = NewLocal(structure);
        currentOutput!.Add(new ManagedAssignment(address, copy, new ComposedValue(structure, [])));
        foreach (var (field, type, value) in writes)
            currentOutput.Add(new ManagedStore(address, FieldAccess(new AddressValue(copy), field, type, true, address), Coerce(value, type, address)));
        return copy;
    }

    /// <summary>
    /// 叶子取自同一个结构体时，不必逐个访问私有字段：全部相同就是整体复制；只有个别字段不同时，先整体复制再写这些字段（写入照常接受访问器证明）。
    /// </summary>
    private ManagedValue? StructUpdate(DefinitionRef structure, List<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves, ulong address, bool copyOnly = false)
    {
        ManagedValue? source = null;
        var changed = new List<(FieldRef Field, ManagedValue Value)>();
        foreach (var (path, value) in leaves)
        {
            var root = value;
            for (var i = path.Count - 1; i >= 0 && root is not null; i--)
                root = root is FieldValue field && field.Field.Equals(path[i]) ? field.Receiver : null;
            // 来源是同一个结构体位置（局部、形参、静态或实例字段、元素）：在这里整体读取和在这里逐个读叶子读到的是同一组值。
            if (root is LocalValue or ArgumentValue or StaticFieldValue or FieldValue or ArrayElementValue && root.Type.Equals(structure) && (source is null || source.Equals(root))) source = root;
            else if (path is [var direct]) changed.Add((direct, value));
            else return null;
        }
        if (source is null) return null;
        // 没有列出的叶子为零（或未定义，按默认值写出），来源上的这些叶子不一定如此：整个直接字段都没列出时，复制后把它写成零；
        // 只缺一部分叶子时不是一次复制加字段写入。
        var written = leaves.Select(l => types.Project(structure, l.Path)).OfType<ValueProjection>().ToArray();
        foreach (var missing in types.Projections(structure).Where(p => !leaves.Any(l => p.Path.Take(l.Path.Count).SequenceEqual(l.Path))).GroupBy(p => p.Path[0]))
        {
            // 显式布局里与已列出的字段重叠的，是同一段字节的另一种看法，不是零。
            if (missing.Any(p => written.Any(w => w.Overlaps(p))))
            {
                if (missing.All(p => written.Any(w => w.Contains(p.Bit, p.Width)))) continue;
                return null;
            }
            var field = missing.Key;
            var type = FieldType(field, null);
            if (leaves.Any(l => l.Path[0].Equals(field))) return null;
            changed.Add((field, types.Kind(type) == TypeKind.Struct ? new ComposedValue(type, []) : new ConstantValue(0, type, Width(type))));
        }
        if (changed.Count == 0) return source;
        if (copyOnly || !CanEmitBefore(changed.Select(c => c.Value))) return null;
        var copy = NewLocal(structure);
        currentOutput!.Add(new ManagedAssignment(address, copy, source));
        foreach (var (field, value) in changed)
            currentOutput.Add(new ManagedStore(address, FieldAccess(new AddressValue(copy), field, value.Type, true, address), value));
        return copy;
    }

    /// <summary>构造函数对调用方不可访问，或是别的方法的状态机：源码写的是别的构造函数、工厂方法或启动方法，等内联的逆来认。</summary>
    private PendingAccess? Inaccessible(MethodRef constructor, ulong address) =>
        !ManagedAccess.Method(types, analysis.Method.Method.Owner, constructor, null) ? new PendingAccess(address, $"内存 构造 {constructor.Method} 对调用方不可访问", false)
        : IteratorForms.StartedElsewhere(constructor, analysis.Method) ? new PendingAccess(address, $"内存 构造 {constructor.DeclaringType} 只由启动方法新建", false) : null;

    /// <summary>
    /// 能否在求值这个值之前写出语句。入边上的值在前驱末尾写出；前驱还有其他出边时，语句在那些路径上也会执行，
    /// 写入的是新的局部，只要被写的值求值时没有效果就不可观察。
    /// </summary>
    private bool CanEmitBefore(IEnumerable<ManagedValue> values) =>
        currentOutput is not null && (!sharedEdge || values.All(NoEffect));

    private bool NoEffect(ManagedValue value) => value switch
    {
        LocalValue or ArgumentValue or ConstantValue or StringValue => true,
        FieldValue { Receiver: var receiver } when types.Kind(receiver.Type) == TypeKind.Struct => NoEffect(receiver),
        ComposedValue composed => composed.Leaves.All(l => NoEffect(l.Value)),
        NewObjectValue { Transparent: true } created => created.Arguments.All(NoEffect),
        // 不检查溢出的算术、比较与转换不抛异常（ECMA-335 III.3）；除法和取余会抛 DivideByZero/Arithmetic。
        BinaryValue { Op: not (BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem or BinOp.MulHighS or BinOp.MulHighU) } binary => NoEffect(binary.Left) && NoEffect(binary.Right),
        // 除数是 0 和 -1 以外的常量时，除法和取余也不会抛出。
        BinaryValue { Op: BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem, Right: ConstantValue divisor } division
            when (divisor.Bits & Expr.Mask(division.Width)) is not 0 and var bits && bits != Expr.Mask(division.Width) => NoEffect(division.Left),
        UnaryValue unary => NoEffect(unary.Operand),
        ConversionValue conversion => NoEffect(conversion.Operand),
        ComparisonValue comparison => NoEffect(comparison.Left) && NoEffect(comparison.Right),
        _ => false,
    };

    private bool sharedEdge;
    private List<ManagedStatement>? currentOutput;

    /// <summary>值是哪个合流的一段，从第几位开始。</summary>
    private static (PhiSym Merge, int Low)? Merged(Sym part) => part switch
    {
        SliceSym { Base: PhiSym { Projection: null } merge } slice => (merge, slice.Low),
        PhiSym { Projection: var (whole, low) } => (whole, low),
        _ => null,
    };

    /// <summary>
    /// 一段位作为整数类型 target 的值（零扩展）：常量；整数原子；整数原子的切片为右移与掩码。
    /// 运算在来源的类型中进行，最后按宽度转换到 target。不能表达时为 null。
    /// </summary>
    private ManagedValue? IntegerBits(Sym part, TypeRef target, ulong address)
    {
        part = SymTable.Resolve(part);
        if (Cut(part, target, address) is { } cut) return cut;
        var targetWidth = Width(target);
        switch (part)
        {
            case OpSym operation when oracle.ModularArithmetic(operation) is { } carrier:
                {
                    if (IntegerBits(operation.Args[0], carrier, address) is not { } left) return null;
                    ManagedValue computed;
                    if (operation.Op.Kind == OperatorKind.Unary) computed = new UnaryValue(operation.Op.Unary, left, carrier, Width(carrier));
                    else if (IntegerBits(operation.Args[1], carrier, address) is { } right) computed = new BinaryValue(operation.Op.Binary, left, right, carrier, Width(carrier));
                    else return null;
                    var masked = new BinaryValue(BinOp.And, computed, new ConstantValue(Expr.Mask(operation.Width), carrier, Width(carrier)), carrier, Width(carrier));
                    return Resize(masked, target);
                }
            case ConcatSym concat:
                return Composite(concat, target, address);
            case ConstSym c:
                return new ConstantValue(c.Value & Expr.Mask(targetWidth), target, targetWidth);
            // 几位宽的两个常量按条件取一个（一段标志位）：没有这么窄的整数类型，直接在目标类型里选。
            case OpSym { Op.Kind: OperatorKind.Select, Width: not (1 or 8 or 16 or 32 or 64), Args: [var condition, ConstSym first, ConstSym second] }:
                return new ChoiceValue(View(condition, types.Boolean, address), IntegerBits(first, target, address)!, IntegerBits(second, target, address)!, target, targetWidth);
            // 已落成局部的读取（位置可能来自类型判断之后的视图，与位置无关的类型推断看不到）：按局部的类型取整数位。
            case ReadSym read when locals.TryGetValue(read, out var known) && types.Kind(known.Type) is TypeKind.Int or TypeKind.Bool or TypeKind.Pointer:
                return Resize(known, target);
            // 合流出来的值里的几位（没有这么窄的整数类型），都在低 32 位里：低 32 位单独合流，从那里取。
            case SliceSym or PhiSym when part.Width is not (1 or 8 or 16 or 32) && Merged(part) is var (merge, from) && merge.Width >= 32 && from + part.Width <= 32
                && (merge.Width == 32 ? merge : values.Syms.Projection(merge, 0, 32)) is var half && oracle.IntegerRepresentation(half) is var (held, bits):
                if (types.Kind(bits) == TypeKind.Pointer) (held, bits) = (types.Integer(32, false), types.Integer(32, false));
                return IntegerSlice(Coerce(View(half, held, address), bits, address), from, part.Width, target, address);
            case PhiSym phi when oracle.ProjectedScalar(phi) is var (scalar, scalarType, low):
                return IntegerSlice(View(scalar, scalarType, address), low, phi.Width, target, address);
            case SliceSym slice when oracle.UntypedWidePhiPiece(slice) is { } widePiece:
                return IntegerBits(widePiece, target, address);
            case SliceSym slice when oracle.EnclosingScalar(slice) is var (scalar, scalarType, low):
                return IntegerSlice(View(scalar, scalarType, address), low, slice.Width, target, address);
            case SliceSym slice when oracle.FieldPieces(slice) is { } pieces:
                return PackedFields(pieces, target, address);
            case ReadSym merged when oracle.Locate(merged.Address, merged.Width) is null && oracle.FieldPieces(merged, 0, merged.Width) is { } parts:
                return PackedFields(parts, target, address);
            case SliceSym { Base: OpSym modular } slice when oracle.ModularArithmetic(modular) is { } wider:
                return IntegerBits(modular, wider, address) is { } whole ? IntegerSlice(whole, slice.Low, slice.Width, target, address) : null;
            case SliceSym slice when oracle.IntegerRepresentation(slice.Base) is var (sourceType, integerType):
                return IntegerSlice(Coerce(View(slice.Base, sourceType, address), integerType, address), slice.Low, slice.Width, target, address);
            case not ConcatSym when oracle.IntegerRepresentation(part) is var (atomType, integerType):
                return Resize(Coerce(View(part, atomType, address), integerType, address), target);
            case not (SliceSym or ConcatSym) when oracle.TypeOf(part) is DefinitionRef structure && types.Kind(structure) == TypeKind.Struct && part.Width <= targetWidth:
                {
                    // 只有全部位都由整数叶子覆盖时，结构体的机器位型才能用字段移位与或表示；不猜测填充字节。
                    if (types.StorageBits(structure) != part.Width || types.IntegerPieces(structure) is not { } leaves) return null;
                    var source = View(part, structure, address);
                    ManagedValue? packed = null;
                    foreach (var leaf in leaves)
                    {
                        var value = Resize(Nest(source, leaf.Path, leaf.Type, false, address), target);
                        if (leaf.Bit > 0) value = new BinaryValue(BinOp.Shl, value, new ConstantValue((ulong)leaf.Bit, types.Int32, 32), target, targetWidth);
                        packed = packed is null ? value : new BinaryValue(BinOp.Or, packed, value, target, targetWidth);
                    }
                    return packed;
                }
        }
        return null;
    }

    /// <summary>按字段分段的位作为整数类型 target 的值：各段移位后按位或。</summary>
    private ManagedValue? PackedFields(IReadOnlyList<(int Bit, Sym Piece)> pieces, TypeRef target, ulong address)
    {
        var targetWidth = Width(target);
        ManagedValue? packed = null;
        foreach (var (bit, piece) in pieces)
        {
            if (bit >= targetWidth) break;
            if (IntegerBits(piece, target, address) is not { } value) return null;
            if (bit > 0) value = new BinaryValue(BinOp.Shl, value, new ConstantValue((ulong)bit, types.Int32, 32), target, targetWidth);
            packed = packed is null ? value : new BinaryValue(BinOp.Or, packed, value, target, targetWidth);
        }
        return packed;
    }

    private ManagedValue IntegerSlice(ManagedValue source, int low, int width, TypeRef target, ulong address)
    {
        // 只取扩展之前就有的那几位。
        if (source is ConversionValue { Kind: ConvKind.SignExtend or ConvKind.ZeroExtend, Operand: var narrow } && types.Kind(narrow.Type) == TypeKind.Int && Width(narrow.Type) >= low + width)
            return IntegerSlice(narrow, low, width, target, address);
        var sourceWidth = Width(source.Type);
        // 指针和引用不能参加位运算，也没有那种类型的常量：按地址的整数取。
        var pointer = types.Kind(source.Type) == TypeKind.Pointer && low + width < sourceWidth;
        var integer = pointer || types.Kind(source.Type) is TypeKind.Float or TypeKind.Double ? types.Integer(sourceWidth, false) : source.Type;
        var value = pointer ? source : Coerce(source, integer, address);
        if (low > 0) value = new BinaryValue(BinOp.LShr, value, new ConstantValue((ulong)low, types.Int32, 32), integer, sourceWidth);
        if (width < sourceWidth && low + width < sourceWidth)
            value = new BinaryValue(BinOp.And, value, new ConstantValue(Expr.Mask(width), integer, sourceWidth), integer, sourceWidth);
        return Resize(value, target);
    }

    /// <summary>整数值按宽度零扩展或截断到 target。</summary>
    private ManagedValue Resize(ManagedValue value, TypeRef target)
    {
        var (from, to) = (Width(value.Type), Width(target));
        if (from == to) return value.Type.Equals(target) ? value : Coerce(value, target);
        return new ConversionValue(from < to ? ConvKind.ZeroExtend : ConvKind.Truncate, value, target, to);
    }

}

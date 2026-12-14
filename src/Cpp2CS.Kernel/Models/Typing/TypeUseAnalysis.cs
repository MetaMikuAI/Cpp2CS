using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

internal sealed record TypeUsePlan(
    TypeSolveState State,
    IReadOnlySet<ReadSym> Materialized,
    IReadOnlyDictionary<Sym, TypeRef> SnapshotTypes,
    IReadOnlyCollection<ConstructedTableUse> ClassTableUses);

/// <summary>从 ABI、位置与值的用途收集约束和读取落点；不生成托管节点，也不调用下降器或构造模板。</summary>
internal sealed class TypeUseAnalysis(MethodAnalysis analysis, TypeOracle oracle, Func<ReadSym, bool>? isNonNullAt = null)
{
    private readonly ValueModel values = analysis.Values;
    private ManagedTypes Types => oracle.Types;
    private readonly record struct UseSite(Sym Value, TypeRef? Type, Stmt? User)
    {
        public bool Equals(UseSite other) => ReferenceEquals(Value, other.Value) && ReferenceEquals(User, other.User)
            && TypeRefs.Representations.Equals(Type, other.Type);
        public override int GetHashCode() => HashCode.Combine(Value, Type, User?.Address);
    }

    private readonly Queue<UseSite> pending = [];
    private readonly HashSet<UseSite> visited = [];
    private readonly HashSet<ReadSym> materialized = [];

    public TypeUsePlan Run(Func<MethodRef, MethodRecoveryResult?>? summary = null)
    {
        var requiredReads = analysis.Function.Blocks.SelectMany(b => b.Statements)
            .SelectMany(values.ReadsAt).Where(read => oracle.UnverifiedRgctxRead(read) is not null || oracle.StackSlotSizeRead(read) is not null).ToArray();
        IReadOnlyCollection<ConstructedTableUse> proven = summary is not null && requiredReads.Any(r => oracle.UnverifiedRgctxRead(r)?.Slot is not null)
            ? ConstructedClassTable.HiddenInputs(analysis, oracle, summary) : [];
        if (proven.Count > 0) requiredReads = requiredReads.Except(proven.Select(use => use.Read)).ToArray();
        while (true)
        {
            visited.Clear();
            materialized.Clear();
            materialized.UnionWith(requiredReads);
            foreach (var statement in analysis.Function.Blocks.SelectMany(b => b.Statements)) Roots(statement);
            while (pending.TryDequeue(out var use)) Visit(use.Value, use.Type, use.User);
            var state = oracle.Solve();
            if (state == TypeSolveState.Changed) continue;
            return new(state, materialized, SnapshotTypes(), proven);
        }
    }

    // 快照类型只描述缺口标记或已证明的装箱结果，不参与原生位置、非空或调用身份推断。
    private Dictionary<Sym, TypeRef> SnapshotTypes()
    {
        var result = new Dictionary<Sym, TypeRef>();
        var pointerBits = Types.StorageBits(Types.Object);
        foreach (var group in visited.Where(u => u.Value is ReadSym or ResultSym { Site.Op.Kind: OpKind.Box }).GroupBy(u => u.Value))
        {
            // 同一原生读取在定义处只求值一次。只有全部用途都要求同一封闭结构体且恰好消费整次读取，
            // 才能让缺口及其局部使用该类型；位宽本身不能指名结构体。
            if (group.Key is ReadSym { Width: > 0 } read && group.First().Type is DefinitionRef structure
                && Types.Kind(structure) == TypeKind.Struct && structure.HasInstantiation() && !structure.ContainsGenericParameter()
                && Types.StorageBits(structure) == read.Width
                && group.All(u => u.Type is { } use && TypeRefs.SameInstantiation(use, structure)))
            {
                result.Add(read, structure);
                continue;
            }
            if (group.Key.Width != pointerBits) continue;
            if (group.Any(u => u.Type is null || u.Type.ContainsGenericParameter() || !ManagedTypes.IsReferenceType(u.Type))) continue;
            if (TypeSolution.Reference(Types, [], group.Select(u => u.Type!)) is not { } type) continue;
            if (group.Key is ResultSym boxed && !(oracle.ClassOperand(boxed.Site) is { } payload && Types.IsBoxAssignable(payload, type))) continue;
            result.Add(group.Key, type);
        }
        return result;
    }

    private void Use(Sym value, TypeRef? type, Stmt? user)
    {
        value = SymTable.Resolve(value);
        var site = new UseSite(value, type, user);
        if (visited.Add(site)) pending.Enqueue(site);
    }

    private bool NonNullAt(ReadSym header) => isNonNullAt?.Invoke(header) == true;

    private void Roots(Stmt statement)
    {
        var operands = values.Operands(statement);
        switch (statement)
        {
            case OrderedAccess access:
                if (oracle.Locate(operands[0], access.Width) is { } ordered)
                {
                    Location(ordered, access);
                    if (access.Stored is not null) Use(operands[1], ordered.Type, access);
                }
                break;
            case Store store:
                if (oracle.StoreGroupOf(store) is { } group)
                {
                    if (ReferenceEquals(group.Members[0], store)) Store(group.Target, group.Value, store);
                    break;
                }
                // 缓冲区约定了元素类型的单个写入：与同一位置的读取按同一元素定位。
                if (Untyped(operands[0], store.Value.Width) && oracle.BufferElement(operands[0]) is { } element)
                {
                    if (Types.StorageBits(element) == store.Value.Width && oracle.ExactStride(operands[0], element)) oracle.PointerElement(operands[0], element);
                    else oracle.PointerElementField(operands[0], element, store.Value.Width);
                }
                if (oracle.Locate(operands[0], store.Value.Width) is { } location) Store(location, operands[1], store);
                else if (oracle.Split(operands[0], store.Value.Width) is { } parts)
                    foreach (var part in parts) Store(part.Leaf, values.Syms.Slice(operands[1], part.Bit, part.Width), store);
                break;
            case Branch:
                Use(operands[0], Types.Boolean, statement);
                break;
            case Return ret when !ManagedTypes.IsVoid(oracle.ReturnType) && ret.Pieces.Length > 0:
                Use(values.ReturnContent(ret, operands, analysis.Signature.Return is { } r
                    ? MethodEnvironment.ValueWidth(r) : Types.ValueWidth(oracle.ReturnType)), oracle.ReturnType, ret);
                break;
            case IndirectJump { Targets.Length: > 0 } when oracle.TableIndex(operands[0]) is { } index:
                Use(index, Types.Int32, statement);
                break;
            case Call call:
                Call(call);
                break;
        }
    }

    private void Store(Location location, Sym value, Stmt user)
    {
        Location(location, user);
        var type = oracle.TypeOf(value) is { } source && oracle.Inside(location.Type, source) is not null ? source : location.Type;
        Use(value, type, user);
    }

    private void Call(Call call)
    {
        var arguments = values.Arguments(call);
        var shape = analysis.Environment.Shape(call);
        if (call.Op is { } op && shape.IsRuntime)
        {
            foreach (var input in RuntimeOps.Of(op.Kind)?.Inputs?.Invoke(call, arguments.Take(call.OriginalArgumentCount).ToArray(), oracle) ?? [])
            {
                if (input.Kind == RuntimeInputKind.Address && oracle.DynamicElementAddress(input.Value) is { } element
                    && NonNullAt(element.Header))
                    Location(element.Element, call);
                else if (input.Kind is RuntimeInputKind.Value or RuntimeInputKind.Address) Use(input.Value, input.Type, call);
                else if (input.Kind == RuntimeInputKind.Pointee && values.CellContent(call, input.Pointee, arguments, false) is { } content)
                    Use(input.Width > 0 ? values.Syms.Slice(content, input.Low, input.Width) : content, input.Type, call);
                else if (input.Type is { } type && oracle.Locate(input.Value, Types.StorageBits(type)) is { } location) Location(location, call);
            }
            return;
        }
        if (shape.Signature is not { } signature || oracle.Callee(call) is not { } callee) return;
        var contents = signature.Arguments.Select(p => values.ArgumentContent(call, p, arguments)).ToArray();
        var construction = TypeOracle.AllocatedReceiver(callee, signature, contents) is not null;
        var delegateTarget = construction ? oracle.ConstructedDelegate(callee, signature, contents) : null;
        foreach (var (parameter, content) in signature.Arguments.Zip(contents))
        {
            var type = TypeOracle.ArgumentType(call, callee, parameter.Index);
            if (construction && parameter.Index < 0) continue;
            if (parameter.Index == 1 && delegateTarget is { } target)
            {
                Delegate(target);
                continue;
            }
            if (parameter.Index < 0 && values.DelegateReceiver(call) is { } captured)
            {
                Use(captured, type, call);
                continue;
            }
            // 接收者（包括调用者 this）只有按实际输入下降时才收集用途；默认值与缺口不读取该槽。
            var supply = oracle.Supply(shape, parameter, type, content);
            if (supply != ArgumentSupply.Content)
            {
                if (supply == ArgumentSupply.UnprovenReceiver && oracle.ReceiverEdge(call, type, content) is { } edge)
                {
                    Use(edge.When, Types.Boolean, call);
                    Use(edge.Argument, type, call);
                }
                continue;
            }
            if (parameter.Transfer == Transfer.Value) Use(content, type, call);
            else
            {
                var element = type is ByRefRef byRef ? byRef.Element : type;
                if (values.CellContent(call, parameter, arguments, false) is { } before) Use(before, element, call);
                var location = parameter.Transfer == Transfer.Reference ? oracle.ReferenceArgument(content, element)
                    : oracle.Locate(content, parameter.Size < 0 ? -1 : Math.Max(8, parameter.Size * 8));
                if (location is not null) Location(location, call);
                else if (parameter.Transfer == Transfer.Reference) Use(content, null, call);
                else Use(content, type is ByRefRef ? type : new ByRefRef(type), call);
            }
        }

        void Delegate(DelegateTarget target)
        {
            if (target is not SelectedDelegateTarget selected) return;
            Use(selected.Condition, Types.Boolean, call);
            Delegate(selected.True);
            Delegate(selected.False);
        }
    }

    private void Location(Location location, Stmt? user)
    {
        if (location.Base is { } root && location.Kind != LocationKind.Local)
        {
            var type = oracle.TypeOf(root);
            type ??= location.Kind switch
            {
                LocationKind.StringLength or LocationKind.StringChar => Types.String,
                LocationKind.Instance when location.Path.Count > 0 => location.Path[0].DeclaringType,
                LocationKind.Reference => new ByRefRef(location.Path.Count > 0 ? location.Path[0].DeclaringType : location.Type),
                _ => null,
            };
            Use(root, type, user);
        }
        if (location.Index is { } index)
        {
            index = TypeOracle.ArrayIndex(index);
            Use(index, index.Width == 32 ? Types.Int32 : Types.Int64, user);
        }
        foreach (var at in location.Indices ?? []) Use(at, Types.Int32, user);
        if (location.ByteOffset is { } offset) Use(offset, Types.Int64, user);
    }

    /// <summary>访问没有位置，或只按无类型指针的字节定位。</summary>
    private bool Untyped(Sym address, int width) => oracle.Locate(address, width) is not { } located || ManagedTypes.IsVoid(located.Type);

    private void Read(ReadSym read, Stmt? user)
    {
        if (!ReferenceEquals(read.Site, user)) materialized.Add(read);
        if (oracle.ReadChoices(read) is { } choices)
        {
            foreach (var arm in choices)
            {
                if (arm.When is { } test) Use(test, Types.Boolean, read.Site);
                Location(arm.Place, read.Site);
            }
        }
        else if (oracle.Locate(read.Address, read.Width) is { } location) Location(location, user);
    }

    private void Visit(Sym value, TypeRef? expected, Stmt? user)
    {
        if (oracle.AddressArm(value, expected) is { } addressed) { Location(addressed, user); return; }
        if (value is ConcatSym parts && oracle.CompositeSource(parts, expected) is { } joined) { Use(joined, expected, user); return; }
        if (expected is DefinitionRef structure && Types.Kind(expected) == TypeKind.Struct
            && (value is ConcatSym || oracle.BitRepresentation(value)) && oracle.Aggregate(value, structure) is { } aggregate)
        {
            if (!ReferenceEquals(aggregate.Whole, value))
            {
                // 结构体 φ 的每条入边都能整体取得时，不单独使用叶子。
                if (oracle.WholeStructPhi(aggregate, structure) is { } leaves)
                    for (var j = 0; j < leaves[0].Phi.Sources.Length; j++) Use(oracle.StructPhiWhole(leaves, structure, j)!, structure, null);
                else
                    foreach (var input in aggregate.Inputs(structure)) Use(input.Value, input.Type, user);
                return;
            }
        }
        switch (value)
        {
            case ReadSym read:
                // 无类型指针上的步进读取：元素按缓冲区的约定，没有约定时按使用的类型（与下降、模板的同一读取一致）；步长须恰为元素大小。
                if (Untyped(read.Address, read.Width)
                    && (oracle.BufferElement(read.Address) ?? (expected is not null && Types.Kind(expected) != TypeKind.Struct ? expected : null)) is { } element
                    && Types.StorageBits(element) == read.Width && oracle.ExactStride(read.Address, element)) oracle.PointerElement(read.Address, element);
                // 约定元素是结构体、只读它的一个字段（元素的整体读取被拆成各字段的读取）。
                else if (Untyped(read.Address, read.Width) && oracle.BufferElement(read.Address) is { } buffered) oracle.PointerElementField(read.Address, buffered, read.Width);
                Read(read, user);
                break;
            case PhiSym phi:
                if (oracle.ProjectedField(phi) is var (whole, type, _, _)) { Use(whole, type, user); break; }
                if (oracle.ProjectedScalar(phi) is var (scalar, scalarType, _)) { Use(scalar, scalarType, user); break; }
                if (expected is not null) oracle.Use(phi, expected);
                var phiType = oracle.TypeOf(phi) ?? expected ?? oracle.Unconstrained(phi.Width);
                foreach (var source in phi.Sources.OfType<Sym>()) Use(source, phiType, null);
                break;
            case OpSym op when oracle.PinnedArray(op) is var (array, arrayType):
                // fixed 不读取长度也不判空，长度的读取保持在原处，空数组引用在那里抛出。
                Use(array, arrayType, user);
                Use(op.Args[0], Types.Boolean, user);
                break;
            case OpSym op when oracle.IsInstSelect(op) is var (subject, _):
                Use(subject, Types.Object, user);
                break;
            case OpSym op:
                if (op.Op.Kind == OperatorKind.Compare && op.Op.Cond is Cond.Eq or Cond.Ne
                    && oracle.ClassIdentity(op.Args[0], op.Args[1]) is var (owner, _)) { Use(owner, Types.Object, user); break; }
                var typing = oracle.OperationTypes(op, expected);
                for (var i = 0; i < op.Args.Length; i++) Use(op.Args[i], typing.Inputs[i], user);
                break;
            case SliceSym slice:
                if (oracle.PhiPiece(slice) is { } widePiece) { Use(widePiece, expected, user); break; }
                if (oracle.EnclosingScalar(slice) is { } enclosing) { Use(enclosing.Value, enclosing.Type, user); break; }
                if (slice.Base is ReadSym merged && oracle.Part(merged, slice.Low, slice.Width) is { } part)
                {
                    if (!ReferenceEquals(merged.Site, user)) materialized.Add(merged);
                    Location(part, user);
                    break;
                }
                if (oracle.FieldPieces(slice) is { } pieces)
                {
                    foreach (var (_, piece) in pieces) Use(piece, oracle.TypeOf(piece) ?? oracle.Unconstrained(piece.Width), user);
                    break;
                }
                Use(slice.Base, oracle.TypeOf(slice.Base) ?? oracle.Unconstrained(slice.Base.Width), user);
                break;
            case ConcatSym concat:
                foreach (var piece in concat.Parts)
                    Use(piece, oracle.TypeOf(piece) ?? oracle.Unconstrained(piece.Width) ?? expected, user);
                break;
        }
    }
}

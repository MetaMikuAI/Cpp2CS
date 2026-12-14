using System.Numerics;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

public enum LocationKind : byte { Instance, Reference, Static, ThreadStatic, Element, Length, StringLength, StringChar, Local, Argument, MultiElement, Dimension, LowerBound }

/// <summary>
/// 一次读写指向的 IL 位置。Base：实例字段的对象、经引用访问的指针、数组或字符串，可寻址局部为单元起点的局部地址；
/// Index：元素下标（为 null 时下标为常量 ConstantIndex）；多维数组的元素由 Indices 给出各维下标，维长与下界的维号为 ConstantIndex；
/// Owner：静态字段所属类型；Path：从根位置进入值类型的字段链；Type：被访问值的类型。
/// </summary>
/// <summary>访问的一段：字段 Leaf 的 [FieldBit, FieldBit+Width) 位位于访问的第 Bit 位起。</summary>
public sealed record AccessPart(Location Leaf, int Bit, int FieldBit, int Width);

public sealed record Location(LocationKind Kind, Sym? Base, Sym? Index, long ConstantIndex, TypeRef? Owner, IReadOnlyList<FieldRef> Path, TypeRef Type)
{
    public Sym? ByteOffset { get; init; }
    /// <summary>无类型指针上的元素：字节偏移是 Index 乘以 sizeof(Type)（Kind 为 Reference）；访问元素的字段时按 sizeof(Element)，Path 从元素进入字段。</summary>
    public bool Strided { get; init; }
    /// <summary>Strided 访问元素中的字段时元素的类型（Type 是字段的类型）。</summary>
    public TypeRef? Element { get; init; }
    /// <summary>实例位置的根按这个类型看待（类型判断成立之后的对象，写出为 castclass）。</summary>
    public TypeRef? View { get; init; }
    /// <summary>多维数组元素各维的 int32 下标（Kind 为 MultiElement）。</summary>
    public IReadOnlyList<Sym>? Indices { get; init; }
    /// <summary>根是只包住一个数组引用的结构体值：按这个数组类型看待根（经表示链进入字段）。</summary>
    public TypeRef? Through { get; init; }
}

/// <summary>
/// 原子的类型与地址的位置。类型自下而上由定义给出：参数按签名，调用结果按被调用者，读取按位置，φ 取来源的汇合；
/// 常量和拼接没有自然类型，由使用处的期望类型决定。地址分解为根、常量偏移与比例下标，再按运行时布局解释为字段、元素或长度。
/// </summary>
public sealed partial class TypeOracle : Runtime.IRuntimeTyping
{
    private readonly ManagedTypes types;
    private readonly ProgramFacts facts;
    private readonly MethodRef method;
    private readonly Func<Call, CallShape> shapes;
    private readonly Dictionary<Sym, TypeRef?> memo = [];
    private readonly HashSet<Sym> active = [];
    private readonly Dictionary<Call, CallBinding> callees = new(ReferenceEqualityComparer.Instance);
    private readonly ValueModel values;
    private readonly MemoryLayout memory;
    private Dictionary<Cell, TypeRef?>? cellTypes;
    private HashSet<Call>? returnedReceivers;

    internal ValueModel Values => values;

    public TypeOracle(ManagedTypes types, ProgramFacts facts, MethodRef method, Func<Call, CallShape> shapes, ValueModel values, MemoryLayout? memory = null)
    {
        this.types = types;
        this.facts = facts;
        this.method = method;
        this.shapes = shapes;
        this.values = values;
        this.memory = memory ?? new([]);
    }

    internal RuntimeStructLayout RuntimeLayout => facts.ImageContract.RuntimeLayout;

    private TypeRef? DeclaredCellType(Cell cell)
    {
        // 不透明局部的类型由分配点给出；不透明返回值存放在调用者的缓冲区。
        if (cell.Space.Element is { } element) return element;
        if (cell.Space == LocalSpace.Result && SharedTypes.IsVariableSized(ReturnType)) return ReturnType;
        // 实参副本就是形参的值：单元覆盖整个对象时，类型由签名给出，不靠用法推断。
        if (cell.Space.Kind == LocalKind.Argument && cell.Start == 0 && Parameter(cell.Space.Argument) is { } parameter
            && types.Kind(parameter) == TypeKind.Struct && types.Size(parameter) == cell.Size) return parameter;
        return null;
    }

    /// <summary>可寻址的 IL 局部的类型。无声明的单元按装箱及调用签名的用途推断，各处一致且覆盖单元时成立。</summary>
    public TypeRef? CellType(Cell cell)
    {
        if (DeclaredCellType(cell) is { } declared) return declared;
        if (cellTypes is null)
        {
            cellTypes = [];
            var evidence = new Dictionary<Cell, HashSet<TypeRef>>();
            var pointerCells = new HashSet<Cell>();
            void Note(Sym pointer, TypeRef? type)
            {
                if (type is null) return;
                foreach (var value in SymTable.ChoiceLeaves(pointer, throughSelect: true))
                    if (value is LocalSym local && memory.Find(local.Space, local.Offset, 1) is { Promoted: false } target && target.Start == local.Offset)
                    {
                        if (!evidence.TryGetValue(target, out var set)) evidence[target] = set = new(TypeRefs.Representations);
                        set.Add(type);
                    }
            }
            foreach (var call in values.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
            {
                var inputs = values.Arguments(call);
                if (call.Op is { Kind: OpKind.Box, Operand: TypeRef boxed } && inputs.Count > 1) Note(inputs[1], boxed);
                var shape = shapes(call);
                if (shape.Signature is not { } signature || Callee(call) is not { } callee) continue;
                // 栈传指针的字节来自实际调用的提升单元；只有完整 ABI 指针才作为局部地址证据。
                Sym? Pointer(MachineValue value) => value.PointerStorage(Layout) is { } storage && !shape.Unused.Contains(storage)
                    ? values.ArgumentContent(call, value, inputs) : null;
                foreach (var value in signature.Indirections)
                {
                    if (Pointer(value) is not { } address) continue;
                    var type = value.Index == MachineSignature.ReturnIndex ? callee.Concrete(callee.Method.ReturnType)
                        : value.Index < 0 ? callee.DeclaringType : callee.Concrete(callee.Method.Parameters[value.Index].Type);
                    Note(address, type is ByRefRef byRef ? byRef.Element : type);
                }
                foreach (var value in signature.Arguments.Where(a => a.Type is PointerRef))
                {
                    if (Pointer(value) is { } pointer && SymTable.Resolve(pointer) is LocalSym local
                        && memory.Find(local.Space, local.Offset, 1) is { Promoted: false } target && target.Start == local.Offset)
                        pointerCells.Add(target);
                }
            }
            // 调用指名的是整个被指对象。较大的类型不能让一个只覆盖前缀的单元占用相邻栈槽。
            foreach (var (noted, set) in evidence)
                cellTypes[noted] = set.Count == 1 && set.First() is var t && types.Size(t) == noted.Size ? t : null;
            bool ScalarBits(Sym value) => value is ConstSym || TypeOf(value) is { } type
                && types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double
                || value is SliceSym slice && ScalarBits(slice.Base)
                || value is ConcatSym concat && concat.Parts.All(ScalarBits);
            var dominators = Cpp2CS.Machine.Ssa.Dominators.Compute(values.Function);
            // 原生指针传递的标量栈槽保留共同存储；完整初始化后的部分访问按位处理。
            foreach (var target in pointerCells.Where(c => !evidence.ContainsKey(c) && c.Size is 1 or 2 or 4 or 8))
            {
                bool InCell(Sym address) => Decompose(address) is (LocalSym l, var offset, null, _)
                    && l.Space == target.Space && l.Offset + offset >= target.Start && l.Offset + offset < target.End;
                bool FullCell(Sym address, int width) => Decompose(address) is (LocalSym l, var offset, null, _)
                    && l.Space == target.Space && l.Offset + offset == target.Start && width == target.Size * 8;
                bool WithinCell(Sym address, int width) => Decompose(address) is (LocalSym l, var offset, null, _)
                    && l.Space == target.Space && width > 0 && width % 8 == 0
                    && l.Offset + offset >= target.Start && l.Offset + offset + width / 8 <= target.End;
                var stores = values.Function.Blocks.SelectMany(b => b.Statements).OfType<Store>()
                    .Where(s => InCell(values.Operands(s)[0])).ToArray();
                if (stores.Length == 0 || stores.Any(s => !WithinCell(values.Operands(s)[0], s.Value.Width) || !ScalarBits(values.Operands(s)[1]))) continue;
                var complete = stores.Where(s => FullCell(values.Operands(s)[0], s.Value.Width)).ToArray();
                bool Initialized(Stmt at) => complete.Any(s => values.BlockOf(s) is var block && values.BlockOf(at) is var use
                    && (block == use ? block.Statements.IndexOf(s) < block.Statements.IndexOf(at) : dominators.Dominates(block.Index, use.Index)));
                if (stores.Any(s => !complete.Contains(s) && !Initialized(s))) continue;
                if (values.Function.Blocks.SelectMany(b => b.Statements).SelectMany(values.ReadsAt).Any(r => InCell(r.Address)
                    && (!WithinCell(r.Address, r.Width) || !FullCell(r.Address, r.Width) && !Initialized(r.Site)))) continue;
                cellTypes[target] = types.Integer(target.Size * 8, false);
            }
            // 收集证据时单元类型还不可用，这期间依赖单元类型得到的结果（按接收者选出的调用目标、经单元读取的类型）不能留用。
            memo.Clear();
            callees.Clear();
            parts.Clear();
            storeGroups.Clear();
        }
        return cellTypes.GetValueOrDefault(cell);
    }

    public ManagedTypes Types => types;
    public CallingConvention Convention => facts.Abi.Convention;
    private TargetDataLayout Layout => types.Layouts.DataLayout;

    internal Sym? DispatchReceiver(Call call)
    {
        var shape = shapes(call);
        if (shape.TargetProblem is not null || DispatchLookup.ReceiverPiece(call,
            shape.Candidates.Count == 0 ? values.Function.UnboundReceiver : null, shape.Signature) is not { } piece
            || piece.Width != Layout.PointerBits) return null;
        var index = piece.CapturedPointerIndex(call);
        var arguments = values.Arguments(call);
        var value = piece.Register.Bank == Bank.Stack ? values.BoundInput(call, piece, -1)?.Value
            : index >= 0 && index < arguments.Count ? arguments[index] : null;
        return value is not (null or UnknownSym or UndefSym) && value.Width == piece.Width ? value : null;
    }

    /// <summary>从接收者运行时类的虚表读取的方法；绑定仍需虚分派，不能当作静态类型上的直接方法。</summary>
    public MethodRef? VirtualMethod(Sym pointer, Sym receiver) => VirtualMethod(pointer, receiver, null);

    internal MethodRef? VirtualMethod(Sym pointer, Sym receiver, VtableField? expected)
    {
        if (SymTable.Resolve(pointer) is not ReadSym { Order: MemoryOrder.None } read || read.Width != Layout.PointerBits || Decompose(read.Address) is not (var root, var offset, null, _)) return null;
        if (root is ResultSym { Index: 0, Site.Op.Kind: OpKind.InterfaceInvokeData } lookup)
        {
            return DispatchLookupSource.ResultField(lookup, offset, RuntimeLayout) is { } member && (expected is null || expected == member)
                && InterfaceSlot(lookup.Site, receiver) is { } entry
                ? DispatchResolution.Slot(entry.Contract, entry.Slot, interfaceOnly: true) : null;
        }
        if (root is not ReadSym { Order: MemoryOrder.None } klass || klass.Width != Layout.PointerBits || RuntimeLayout.VtableEntryAt(offset) is not (var slot, var field) || expected is not null && field != expected
            || Decompose(klass.Address) is not (var instance, 0, null, _)
            || !ReferenceEquals(SymTable.Resolve(instance), SymTable.Resolve(receiver))
            || TypeOf(receiver) is not { } owner || !ManagedTypes.IsReferenceType(owner)) return null;
        return DispatchResolution.VirtualSlot(owner, slot, types, Substitute);
    }

    internal (DefinitionRef Contract, int Slot)? InterfaceSlot(Call lookup, Sym receiver)
    {
        if (lookup.Op is not { Kind: OpKind.InterfaceInvokeData, Operand: ValueTuple<object?, int> { Item1: DefinitionRef { Definition.IsInterface: true } contract } entry }
            || values.Operands(lookup) is not [_, var target, EntitySym { Symbol: { Kind: SymbolKind.Class, Value: TypeRef owner } }, ConstSym slot, ..]
            || !TypeRefs.Representations.Equals(contract, owner) || slot.Signed != entry.Item2) return null;
        receiver = SymTable.Resolve(receiver);
        return receiver is not (UnknownSym or UndefSym) && ReferenceEquals(receiver, SymTable.Resolve(target)) ? (contract, entry.Item2) : null;
    }

    internal bool InterfaceMethodInfo(Call call, MethodRef method, ResultSym row) =>
        shapes(call with { Resolved = method }).Signature?.MethodInfo is { } info
        && ReferenceEquals(DispatchLookupSource.FromField(values.BoundInput(call, info, MachineSignature.MethodInfoIndex)?.Value,
            VtableField.MethodInfo, this), row);

    public TypeRef? LocationType(Call call, int argument, int width) => argument < call.OriginalArgumentCount
        ? Locate(values.Operands(call)[argument + 1], width)?.Type : null;

    public FieldRef? AddressedField(Call call) => AddressedField(call, out _);

    internal FieldRef? AddressedField(Call call, out bool published)
    {
        published = false;
        if (call.Op?.Kind != OpKind.FieldAddress || call.OriginalArgumentCount != 2) return null;
        var operands = values.Operands(call);
        var field = FromFieldTable(operands[2], out published);
        if (field is not { Field.IsStatic: false, DeclaringType: DefinitionRef owner } || field.Field.Owner != owner.Definition) return null;
        var receiver = TypeOf(operands[1]);
        if (owner.Definition.IsValueType)
            return receiver is ByRefRef byRef && TypeRefs.Representations.Equals(byRef.Element, owner) ? field : null;
        return TypeRefs.Representations.Equals(receiver.DeclaringInstance(owner.Definition), owner) ? field : null;
    }

    private FieldRef? FromFieldTable(Sym info, out bool published)
    {
        published = false;
        if (AddressTerms(info) is not (var root, var displacement, null, _)) return null;
        if (root is EntitySym { Symbol: { Kind: SymbolKind.Field, Value: FieldRef { DeclaringType: DefinitionRef named } known } })
        {
            // 普通类的字段表在填完固定实例偏移之后发布。泛型类还需完成膨胀后的实例布局。
            published = named.Definition.GenericParameters.Count == 0;
            return RuntimeLayout.FieldInfoAt(named, displacement, named.Definition.Fields.ToList().IndexOf(known.Field));
        }

        // 仅解释类自身表中的同一原生实例。字段声明可供成功续体使用，布局就绪仍由取址点承担。
        if (root is not ReadSym { Width: 64 } fields
            || AddressTerms(fields.Address) is not (ReadSym { Width: 64 } klass, var classFieldsOffset, null, _) || classFieldsOffset != RuntimeLayout.ClassFields
            || LoadedEntry(klass) is not { Table.Owner: { Kind: SymbolKind.Class, Value: DefinitionRef owner }, Entity: { Kind: SymbolKind.Class, Value: DefinitionRef loaded } }
            || !TypeRefs.Representations.Equals(owner, loaded)) return null;
        return RuntimeLayout.FieldInfoAt(owner, displacement);
    }

    // 解释本次成功取值的实体。原址的表项读取由 TypeUseAnalysis 强制保留，不据此推断指针已安装或非空。
    private (RgctxTable Table, Symbol Entity)? LoadedEntry(ReadSym read) =>
        read.Order == MemoryOrder.None && UnverifiedRgctxRead(read)?.Slot is { } slot
        && slot.Definition.Kind is RgctxKind.Class or RgctxKind.Method && GenericContext.Entry(slot) is { } entity ? (slot.Table, entity) : null;

    // 指名调用目标的证据必须在每条来源上都存在且一致。
    private static T? WholeFact<T>(Sym value, bool throughSelect, Func<Sym, T?> fact, Func<T, T, bool> same) where T : class
    {
        T? result = null;
        foreach (var source in SymTable.ChoiceLeaves(value, throughSelect, requireWhole: true))
        {
            if (source is null || fact(source) is not { } next || result is not null && !same(result, next)) return null;
            result = next;
        }
        return result;
    }

    // 调用绑定会替代元数据操作数；不在此消除选择条件自身的观察。
    internal Symbol? MetadataOperand(Sym value) => WholeFact<Symbol>(value, false,
        source => source switch { EntitySym e => e.Symbol, ReadSym read => LoadedEntry(read)?.Entity, _ => null }, static (a, b) => a.Equals(b));

    internal TypeRef? StackSlotSizeRead(ReadSym read, TypeRef? requiredTableOwner = null) => ClassLayoutRead(read, (ulong)RuntimeLayout.ClassStackSlotSize, requiredTableOwner);

    internal TypeRef? ValueTypeFlagsRead(ReadSym read, TypeRef? requiredTableOwner = null) => ClassLayoutRead(read, (ulong)(RuntimeLayout.ClassByvalArg + 8), requiredTableOwner);

    private TypeRef? ClassLayoutRead(ReadSym read, ulong offset, TypeRef? requiredTableOwner)
    {
        if (read.Width != 32 || SymTable.Resolve(read.Address) is not OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add },
            Args: [var klass, ConstSym field] } || field.Value != offset) return null;
        return SymTable.Resolve(klass) switch
        {
            EntitySym { Symbol: { Kind: SymbolKind.Class, Value: TypeRef type } } when requiredTableOwner is null => type,
            ReadSym entry when LoadedEntry(entry) is { Table.Owner: var source, Entity: { Kind: SymbolKind.Class, Value: TypeRef type } }
                && (requiredTableOwner is null || source is { Kind: SymbolKind.Class, Value: TypeRef owner } && TypeRefs.Representations.Equals(owner, requiredTableOwner)) => type,
            _ => null,
        };
    }

    public TypeRef Substitute(TypeRef type) => type.Substitute(method.TypeArguments, method.MethodArguments);

    public TypeRef? Parameter(int index) => method.Argument(index).Type;

    public TypeRef ReturnType => Substitute(method.Method.ReturnType);

    // ---- 调用目标 ----

    /// <summary>
    /// 调用的托管目标。共享代码的地址对应多个实例：调用传入的 MethodInfo 实参指名确切的实例时取它；
    /// 实例方法的接收者类型确定声明类型的类型实参时按接收者代入；相同代码折叠的候选按接收者与实参类型选择，
    /// 仍有多个托管身份时保留缺口。
    /// </summary>
    public MethodRef? Callee(Call call) => Binding(call).Method;

    internal int TypeRevision => solution.Revision;

    internal CallBinding Binding(Call call)
    {
        if (callees.TryGetValue(call, out var known)) return known;
        callees[call] = new(null, "调用目标依赖正在求解的类型");
        return callees[call] = ResolveCall(call);
    }

    private Sym? RegisterInput(CallShape shape, Storage? storage, int width, IReadOnlyList<Sym> inputs, bool includeUnused = false) =>
        storage is { } register && (includeUnused || !shape.Unused.Contains(register))
            ? values.CapturedInput(shape.Call, register, width, inputs) : null;

    // 整个方法对栈槽的用途可以决定 IL 局部的表示，不能证明本次调用前的内容。
    private TypeRef? ReceiverElement(Sym address)
    {
        if (address is LocalSym local)
            return memory.Find(local.Space, local.Offset, 1) is { Promoted: false } cell && cell.Start == local.Offset ? DeclaredCellType(cell) : null;
        return (TypeOf(address) as ByRefRef)?.Element;
    }

    private CallBinding ResolveCall(Call call)
    {
        var shape = shapes(call);
        if (shape.HasMixedAbi)
            return ResolveFoldedCall(call, shape, values.Arguments(call));
        if (shape.TargetProblem is { } problem) return new(null, problem);
        var candidates = shape.Candidates;
        if (candidates.Count == 0) return new(null, "未取得托管调用目标");
        if (candidates.Count > 1)
            return ResolveFoldedCall(call, shape, values.Arguments(call));
        var inputs = values.Arguments(call);
        var hidden = shape.Signature?.MethodInfo;
        var argument = hidden is null ? null : values.BoundInput(call, hidden, MachineSignature.MethodInfoIndex);
        var acceptsInfo = shape.MethodInfoInput is not null;
        var metadata = acceptsInfo && argument is { } dispatched
            ? MetadataOperand(dispatched.Value) : null;
        if (metadata?.Kind == SymbolKind.MethodPointer)
            return new(null, "隐藏 MethodInfo 实参装入了可执行方法指针");
        if (metadata is { Kind: SymbolKind.Method, Value: MethodRef exact })
        {
            var target = GenericContext.Instantiate(exact, method);
            var evidence = argument?.Store is { } store ? $"隐藏 MethodInfo 指名入口候选，SP+0x{hidden!.Register.Index:x} 的唯一写入 0x{store:x}" : "隐藏 MethodInfo 指名入口候选";
            return shape.ProvesInstance(target) ? ManagedTarget(target, evidence)
                : new(null, "隐藏 MethodInfo 与目标入口或机器签名不一致");
        }
        if (metadata is { Kind: SymbolKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> constrained }
            && GenericContext.Instantiate(constrained.Item1, method) is DefinitionRef owner)
        {
            var target = ConstrainedTarget(owner, GenericContext.Instantiate(constrained.Item2, method));
            return target is not null && shape.ProvesInstance(target) ? ManagedTarget(target, "约束 RGCTX 的声明槽和目标入口一致")
                : new(null, "约束 RGCTX 的方法槽与目标入口未能核对");
        }
        var self = shape.Signature?.This;
        var receiver = self?.PointerStorage(Layout) is { Bank: Bank.Gpr } at ? RegisterInput(shape, at, Layout.PointerBits, inputs) : null;
        var receiverType = receiver is null || call.Op?.Kind == OpKind.CallDelegate ? null
            : self!.Transfer == Transfer.Reference ? WholeFact<TypeRef>(receiver, true, ReceiverElement, TypeRefs.Representations.Equals)
            : TypeOf(receiver);
        if (receiverType is ByRefRef byRef) receiverType = byRef.Element;
        // 即使寄存器里的 MethodInfo 未被读取，也可与独立的托管存储来源交叉核对；经过同一候选和 ABI 匹配。
        var corroborated = receiverType is null && self is not null && !acceptsInfo
            && shape is { DirectInstance: not null, InferredDefinition: false, EntryCandidates: [var registered, ..] }
            && registered.Method is { IsStatic: false, GenericParameters.Count: 0, Owner.GenericParameters.Count: > 0 }
            && argument?.Value is { } info && MetadataOperand(info) is { Kind: SymbolKind.Method, Value: MethodRef named }
            && named.Method == registered.Method && shape.EntryCandidates.All(m => m.Method == named.Method)
            ? StoredReceiver(shape, self, receiver, inputs, GenericContext.Instantiate(named, method)) : null;
        receiverType ??= corroborated;
        var arguments = shape.Signature?.Arguments.Select(a => a.Transfer == Transfer.Value && a.Pieces is [var piece] && piece.Register.Bank != Bank.Stack
            ? RegisterInput(shape, piece.Register, piece.Width, inputs) : null).ToArray() ?? [];
        CallBinding? Match(MethodRef entry)
        {
            var owner = !entry.Method.IsStatic && entry.Method.Owner.GenericParameters.Count > 0
                ? receiverType.DeclaringInstance(entry.Method.Owner) : null;
            var target = owner is null ? entry : entry with { TypeArguments = owner.Arguments };
            if (owner is not null && !shape.ProvesInstance(target)) return null;

            if (shape.DirectInstance is not null)
            {
                var shared = types.AmbiguousParameters(entry, method);
                if (shared.Method || shape.InferredDefinition && entry.Method.GenericParameters.Count > 0)
                    return new(null, "入口无法确定方法泛型实参，缺少本次调用的 MethodInfo");
                if (owner is null && (shared.Owner || shape.InferredDefinition && entry.Method.Owner.GenericParameters.Count > 0))
                    return new(null, "入口无法确定声明类型实参，缺少本次调用的接收者或 MethodInfo");
            }
            if (candidates.Count > 1 && !Compatible(target, receiverType, arguments)) return null;
            return ManagedTarget(target, corroborated is not null ? "接收者存储、现场 MethodInfo 与登记入口一致"
                : owner is not null ? "接收者与入口共同确定声明类型" : "调用现场与入口候选一致");
        }

        CallBinding? chosen = null;
        foreach (var entry in candidates)
        {
            if (Match(entry) is not { } match) continue;
            if (match.Method is null) return match;
            if (chosen?.Method is { } previous && !NativeBindings.MethodInstances.Equals(previous, match.Method))
                return new(null, "多个托管方法共用入口，调用现场未能区分");
            chosen = match;
        }
        return chosen ?? new(null, "没有与接收者及实参类型相容的入口候选");
    }

    private CallBinding ManagedTarget(MethodRef candidate, string evidence)
    {
        if (candidate.TypeArguments.Any(SharedTypes.IsFullyShared) || candidate.MethodArguments.Any(SharedTypes.IsFullyShared))
            return new(null, "托管方法实例仍含运行时共享占位实参");
        bool InScope(GenericParameterRef g) => method.TypeArguments.Any(t => Contains(t, g)) || method.MethodArguments.Any(t => Contains(t, g));
        bool Contains(TypeRef type, GenericParameterRef g) => type.Contains(t => t is GenericParameterRef p && ReferenceEquals(p.Parameter, g.Parameter));
        if (!candidate.HasInstantiation(InScope))
            return new(null, "托管方法实例含调用方作用域外或缺失的泛型实参");
        return new(candidate, evidence);
    }

    private TypeRef? StoredReceiver(CallShape shape, MachineValue self, Sym? observed, IReadOnlyList<Sym> inputs, MethodRef named)
    {
        var call = shape.Call;
        // 引用类型的基类/同类构造可不读取 this。调用方的 this 与构造继承关系必须独立指向同一实例。
        if (observed is null && self.PointerStorage(Layout) is { Bank: Bank.Gpr } pointer && ConstructorInitialization.IsTarget(method, named)
            && RegisterInput(shape, pointer, Layout.PointerBits, inputs, includeUnused: true) is ArgSym { Index: -1 }) return named.DeclaringType;
        if (observed is not LocalSym || self.Transfer != Transfer.Reference || !named.Method.Owner.IsValueType || self.Size <= 0
            || types.Size(named.DeclaringType) != self.Size) return null;
        var bits = self.Size * 8;
        if (values.CellContent(call, self, inputs, false) is { } before && before.Width == bits
            && WholeFact<TypeRef>(before, true, source => source.Width == bits ? TypeOf(source) : null, TypeRefs.Representations.Equals) is { } stored
            && TypeRefs.Representations.Equals(stored, named.DeclaringType)) return stored;

        // 原位构造还可由存储的去向佐证：同一次 this 写出的整个值直接送到有声明的返回位置。
        if (named.Method.Name != ".ctor" || !TypeRefs.Representations.Equals(ReturnType, named.DeclaringType)
            || !call.Memory.Any(m => m.Write && m.Value == self.Index)) return null;
        returnedReceivers ??= values.Function.Blocks.SelectMany(b => b.Statements).OfType<Return>().Where(r => r.Pieces.Length > 0)
            .Select(r => SymTable.Resolve(values.ReturnContent(r, values.Operands(r), bits))).OfType<OutSym>()
            .Where(output => output.Argument == -1 && output.Width == bits).Select(output => output.Site).ToHashSet<Call>(ReferenceEqualityComparer.Instance);
        return returnedReceivers.Contains(call) ? ReturnType : null;
    }

    internal MethodRef? ConstrainedTarget(DefinitionRef receiver, MethodRef declaration)
    {
        if (TypeRefs.SameInstantiation(receiver, declaration.DeclaringType)) return declaration;
        var slot = declaration.Method.Slot;
        if (!declaration.Method.IsVirtual || slot is < 0 or ushort.MaxValue) return null;
        if (declaration.Method.Owner.IsInterface)
        {
            var offsets = receiver.Definition.InterfaceOffsets.Where(p =>
                TypeRefs.SameInstantiation(p.Interface.Substitute(receiver.Arguments, []), declaration.DeclaringType))
                .Select(p => p.Offset).Distinct().ToArray();
            if (offsets is not [var offset] || offset < 0 || offset > int.MaxValue - slot) return null;
            slot += offset;
        }
        else if (!types.IsAssignable(receiver, declaration.DeclaringType)) return null;
        if ((uint)slot >= (uint)receiver.Definition.VTable.Count || receiver.Definition.VTable[slot] is not { } method
            || method.Method.GenericParameters.Count != declaration.MethodArguments.Count) return null;
        return method with { TypeArguments = receiver.DeclaringInstance(method.Method.Owner)?.Arguments ?? method.TypeArguments,
            MethodArguments = declaration.MethodArguments };
    }

    private bool Compatible(MethodRef candidate, TypeRef? receiver, IReadOnlyList<Sym?> arguments)
    {
        var offset = candidate.Method.IsStatic ? 0 : 1;
        if (!candidate.Method.IsStatic && receiver is not null && ManagedTypes.IsReferenceType(receiver)
            && !types.IsAssignable(receiver, candidate.DeclaringType)) return false;
        for (var i = 0; i < candidate.Method.Parameters.Count && i + offset < arguments.Count; i++)
            if (arguments[i + offset] is { } argument && TypeOf(argument) is { } actual && ManagedTypes.IsReferenceType(actual)
                && candidate.Method.Parameters[i].Type.Substitute(candidate.TypeArguments, candidate.MethodArguments) is var expected
                && ManagedTypes.IsReferenceType(expected) && !types.IsAssignable(actual, expected)) return false;
        return true;
    }


    // ---- 原子的类型 ----

    public TypeRef? TypeOf(Sym sym)
    {
        sym = SymTable.Resolve(sym);
        if (memo.TryGetValue(sym, out var known)) return known;
        if (!active.Add(sym)) return null;
        var type = Natural(sym);
        active.Remove(sym);
        if (sym is not PhiSym || type is not null) memo[sym] = type;
        return type;
    }

    private TypeRef? Natural(Sym sym)
    {
        switch (sym)
        {
            case ArgSym arg:
                return Parameter(arg.Index);
            case LocalSym local when memory.Find(local.Space, local.Offset, 1) is { Promoted: false } cell
                && cell.Start == local.Offset && CellType(cell) is { } cellType:
                return new ByRefRef(cellType);
            case EntitySym { Symbol: { Kind: SymbolKind.String } }:
                return types.String;
            case EntitySym { Symbol: { Kind: SymbolKind.Type } }:
                return types.RuntimeTypeHandle;
            case EntitySym { Symbol: { Kind: SymbolKind.Field } }:
                return types.RuntimeFieldHandle;
            case ResultSym result when result.Index == 0:
                return ResultType(result.Site);
            case OutSym output when !shapes(output.Site).IsRuntime && Callee(output.Site) is { } callee:
                return output.Argument == MachineSignature.ReturnIndex ? callee.Concrete(callee.Method.ReturnType)
                    : output.Argument == -1 && callee.Method.Owner.IsValueType ? callee.DeclaringType
                    : (output.Argument < 0 ? null : callee.Concrete(callee.Method.Parameters[output.Argument].Type)) is ByRefRef byRef ? byRef.Element : null;
            case ReadSym read when Decompose(read.Address) is (ResultSym { Site.Op.Kind: OpKind.BeginCatch }, 0, null, _):
                return types.Corlib("System.Exception");
            case ReadSym read:
                return ReadChoices(read)?[0].Place.Type ?? Locate(read.Address, read.Width)?.Type;
            case ConcatSym concat when CompositeRead(concat) is { } whole:
                return TypeOf(whole);
            case PhiSym phi:
                return solution.Types.TryGetValue(phi, out var solved) ? solved : Lower(phi);
            case OpSym op:
                return OperatorType(op) ?? (op.Width is 8 or 16 or 32 or 64 && op.Op.Kind is OperatorKind.Select or OperatorKind.Binary or OperatorKind.Unary
                    ? types.Integer(op.Width, true) : null);
            case SliceSym { Base: ReadSym read } slice when Part(read, slice.Low, slice.Width) is { } part:
                return part.Type;
            case SliceSym slice when TypeOf(slice.Base) is { } baseType:
                return baseType is DefinitionRef structure && types.Project(structure, slice.Low, slice.Width) is { } projection ? projection.Type
                    : slice.Width == 1 ? types.Boolean : slice.Width is 8 or 16 or 32 or 64 ? types.Integer(slice.Width, false) : null;
        }
        return null;
    }

    // ---- φ 的类型约束 ----

    private Dictionary<PhiSym, HashSet<TypeRef>> uses = [];
    private readonly TypeSolution solution = new();

    /// <summary>φ 在使用处被要求的类型，由独立用途分析记录。</summary>
    public void Use(PhiSym phi, TypeRef type)
    {
        if (!uses.TryGetValue(phi, out var set)) uses[phi] = set = new(TypeRefs.Representations);
        set.Add(type);
    }

    /// <summary>
    /// 以记录的使用求解 φ 的类型：下界是来源定义类型的汇合；下界满足全部使用时取下界；
    /// 否则取能容纳全部定义、又满足全部使用的最具体的使用类型；没有定义时取满足全部使用的最具体者；
    /// 都不成立时保留下界，由使用处转换或报洞。求解后清除依赖类型的缓存，使用记录重新开始。
    /// </summary>
    internal TypeSolveState Solve()
    {
        ClearCaches();
        var next = new Dictionary<PhiSym, TypeRef?>();
        foreach (var phi in uses.Keys.Concat(solution.Types.Keys).Distinct().ToArray())
        {
            var lower = Lower(phi);
            next[phi] = TypeSolution.ForUses(lower, lower is null ? [] : [lower], uses.GetValueOrDefault(phi) ?? [], Fits) ?? lower;
        }
        var state = solution.Accept(next);
        uses = [];
        ClearCaches();
        return state;
    }

    private void ClearCaches()
    {
        memo.Clear();
        callees.Clear();
        parts.Clear();
        storeGroups.Clear();
        cursors.Clear();
        offsetCursors.Clear();
        cellTypes = null;
        observedVars = null;
        varUsers = null;
    }

    /// <summary>φ 的下界：来源定义类型的汇合；没有引用、托管指针或指针类型时，来源可能都是位置的地址。</summary>
    private TypeRef? Lower(PhiSym phi)
    {
        var joined = Joined(phi);
        return joined is null || types.Kind(joined) == TypeKind.Int ? AddressMerge(phi) ?? joined : joined;
    }

    /// <summary>来源（除自身、常量与未定义外）定义类型的汇合；来源之间没有公共类型时为 null。</summary>
    private TypeRef? Joined(PhiSym phi)
    {
        TypeRef? joined = null;
        var steps = new List<Sym>();
        foreach (var source in phi.Sources)
        {
            if (source is null || SymTable.Resolve(source) is var s && (ReferenceEquals(s, phi) || s is ConstSym or UndefSym)) continue;
            if (s is PhiSym && active.Contains(s)) continue;
            if (s is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } } step && ReferenceEquals(SymTable.Resolve(step.Args[0]), phi) && SymTable.Resolve(step.Args[1]) is ConstSym)
            {
                steps.Add(source);
                continue;
            }
            var t = TypeOf(source);
            if (t is null) continue;
            joined = joined is null ? t : Join(joined, t);
            if (joined is null) return null;
        }
        // 循环里的 p = p + k：指针递增之后还是指针。这时求它的类型会因 φ 还在求解而按整数算，所以不看；整数计数器照常由它给出类型。
        if (joined is PointerRef) return joined;
        foreach (var source in steps)
        {
            var t = TypeOf(source);
            if (t is null) continue;
            joined = joined is null ? t : Join(joined, t);
            if (joined is null) return null;
        }
        return joined;
    }

    /// <summary>a 的值可直接用作 b：相同、可赋值，或同宽的整数类（IL 栈上 bool、整数、枚举与 char 同为整数）。</summary>
    private bool Fits(TypeRef a, TypeRef b) => types.CanAssignRepresentation(a, b)
        || !a.Equals(b) && types.Kind(a) is TypeKind.Int or TypeKind.Bool && types.Kind(b) is TypeKind.Int or TypeKind.Bool && types.Bits(a) == types.Bits(b);

    /// <summary>定义与使用都不约束的值按 IL 栈语义解释为同宽整数，1 位为 bool。只在取值的类型时作缺省，不参与汇合。</summary>
    public TypeRef? Unconstrained(int width) => width == 1 ? types.Boolean : width is 8 or 16 or 32 or 64 ? types.Integer(width, true) : null;

    /// <summary>非标准位宽的模整数运算用能容纳该位片的 IL 整数承载，结果须按原位宽掩码。</summary>
    public TypeRef? ModularArithmetic(OpSym value) => value.Width is > 1 and < 64 and not (8 or 16 or 32)
        && (value.Op.Kind == OperatorKind.Binary && value.Op.Binary is BinOp.Add or BinOp.Sub or BinOp.Mul or BinOp.And or BinOp.Or or BinOp.Xor
            || value.Op.Kind == OperatorKind.Unary && value.Op.Unary is UnOp.Not or UnOp.Neg)
        ? value.Width <= 32 ? types.Int32 : types.Int64 : null;

    private TypeRef? ResultType(Call call)
    {
        if (call.Op is { } op && shapes(call).IsRuntime)
            return Runtime.RuntimeOps.Of(op.Kind)?.ResultType?.Invoke(call, this);
        return Callee(call) is { } callee && callee.Concrete(callee.Method.ReturnType) is var ret && !ManagedTypes.IsVoid(ret) ? ret : null;
    }

    /// <summary>运行时操作的类操作数：L2 写入的 Operand，否则为实参符号值中的类实体。</summary>
    public TypeRef? ClassOperand(Call call) => call.Op?.Operand as TypeRef
        ?? RuntimeOpSymbols.ClassArgument(call.Op?.Kind, values.Operands(call).Skip(1).Take(call.OriginalArgumentCount).Select(MetadataOperand));

    public DefinitionRef? ExceptionType(string fullName) =>
        (types.CorlibDefinition(fullName) ?? facts.Model.Types.FirstOrDefault(t => t.FullName == fullName && t.GenericParameters.Count == 0)) is { } definition
            ? new DefinitionRef(definition, []) : null;

    private TypeRef? OperatorType(OpSym op)
    {
        switch (op.Op.Kind)
        {
            case OperatorKind.Compare or OperatorKind.And or OperatorKind.Or or OperatorKind.Not:
                return types.Boolean;
            case OperatorKind.Select when PinnedArray(op) is var (_, pinned):
                return new PointerRef(pinned.Element);
            case OperatorKind.Select when IsInstSelect(op) is var (_, target):
                return ManagedTypes.IsReferenceType(target) ? target : types.Object;
            case OperatorKind.Select:
                return Defined(op.Args[1]) is { } a ? (Defined(op.Args[2]) is { } b ? Join(a, b) : a) : Defined(op.Args[2]);
            case OperatorKind.Binary when op.Op.Binary is BinOp.FAdd or BinOp.FSub or BinOp.FMul or BinOp.FDiv or BinOp.FMin or BinOp.FMax or BinOp.FMinNumber or BinOp.FMaxNumber:
                return op.Width == 32 ? types.Single : types.Double;
            case OperatorKind.Unary when op.Op.Unary >= UnOp.FNeg:
                return op.Width == 32 ? types.Single : types.Double;
            case OperatorKind.Binary or OperatorKind.Unary:
                {
                    if (op.Width == 1 && op.Op.Kind == OperatorKind.Binary && op.Op.Binary is BinOp.And or BinOp.Or or BinOp.Xor) return types.Boolean;
                    // 补码的加减乘与按位运算不决定有无符号：操作数有同宽整数类型时沿用，否则不给定义类型，由使用处决定。
                    // 只有带符号或无符号语义的运算给出类型。
                    var operand = TypeOf(op.Args[0]);
                    if (operand is not null && types.Kind(operand) is TypeKind.Int && types.Bits(operand) == op.Width) return operand;
                    // 指针加减常量还是指针。
                    if (operand is PointerRef && op.Op is { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } && SymTable.Resolve(op.Args[1]) is ConstSym) return operand;
                    if (op.Width is not (8 or 16 or 32 or 64) || op.Op.Kind != OperatorKind.Binary) return null;
                    return op.Op.Binary switch
                    {
                        BinOp.SDiv or BinOp.SRem or BinOp.AShr => types.Integer(op.Width, true),
                        BinOp.UDiv or BinOp.URem or BinOp.LShr => types.Integer(op.Width, false),
                        _ => null,
                    };
                }
            case OperatorKind.Convert:
                return op.Op.Conversion switch
                {
                    ConvKind.SIntToFloat or ConvKind.UIntToFloat or ConvKind.FloatToFloat => op.Width == 32 ? types.Single : types.Double,
                    ConvKind.FloatToSInt or ConvKind.SignExtend when op.Width is 8 or 16 or 32 or 64 => types.Integer(op.Width, true),
                    ConvKind.FloatToUInt when op.Width is 8 or 16 or 32 or 64 => types.Integer(op.Width, false),
                    _ => null,
                };
        }
        return null;
    }

    /// <summary>
    /// 选择的一路给出的定义类型：常量与未定义值不约束（同 φ 的下界）；运算只取由语义给出的类型，不取同宽整数的缺省。
    /// </summary>
    public TypeRef? Defined(Sym arm) => SymTable.Resolve(arm) switch
    {
        ConstSym or UndefSym => null,
        OpSym op => OperatorType(op),
        var other => TypeOf(other),
    };

    /// <summary>两个定义类型的汇合：相同取自身；引用类型沿基类链取最近公共超类；同宽整数取前者。</summary>
    public TypeRef? Join(TypeRef a, TypeRef b)
    {
        if (a.Equals(b))
        {
            if (TypeRefs.Representations.Equals(a, b)) return a;
            // 同名形参不能择一方的布局作为共同类型；两个引用仍可用 object 承接。
            return ManagedTypes.IsReferenceType(a) && ManagedTypes.IsReferenceType(b) ? types.Object : null;
        }
        // 表示链上的两层是同一段位，合流处保留外层类型。
        if (Inside(a, b) is not null) return a;
        if (Inside(b, a) is not null) return b;
        if (types.CommonReference(a, b) is { } reference) return reference;
        if (types.Kind(a) is TypeKind.Int or TypeKind.Bool && types.Kind(b) is TypeKind.Int or TypeKind.Bool && types.Bits(a) == types.Bits(b)) return a;
        return null;
    }

    // ---- 表示 ----

    private readonly Dictionary<TypeRef, IReadOnlyList<(IReadOnlyList<FieldRef> Path, TypeRef Type)>> representations = new(TypeRefs.Representations);

    /// <summary>
    /// 类型的表示链：值类型恰由一个与自身同宽的实例字段组成（无填充、无其他字段）时，它与该字段的机器位型相同，
    /// 同一段位可在任一层读写。链从类型自身开始，逐层进入唯一字段，Path 为相对类型自身的字段链；引用类型字段按指针宽度计。
    /// </summary>
    public IReadOnlyList<(IReadOnlyList<FieldRef> Path, TypeRef Type)> Representation(TypeRef type)
    {
        if (representations.TryGetValue(type, out var known)) return known;
        var chain = new List<(IReadOnlyList<FieldRef> Path, TypeRef Type)> { ([], type) };
        var current = type;
        while (chain.Count < 16 && current is DefinitionRef definition && types.Kind(definition) == TypeKind.Struct
            && types.Layouts.Of(definition) is { Fields: [var slot] } layout && slot.Offset == layout.DataLayout.ObjectHeaderSize
            && types.Size(definition) == types.Size(slot.Type))
        {
            chain.Add(([.. chain[^1].Path, new FieldRef(slot.Field, definition)], slot.Type));
            current = slot.Type;
        }
        return representations[type] = chain;
    }

    /// <summary>inner 是 outer 表示链上更内的一层时，从 outer 到它的字段链。</summary>
    public (IReadOnlyList<FieldRef> Path, TypeRef Type)? Inside(TypeRef outer, TypeRef inner)
    {
        var chain = Representation(outer);
        for (var i = 1; i < chain.Count; i++)
            if (TypeRefs.Representations.Equals(chain[i].Type, inner)) return chain[i];
        // 显式重叠布局可以同时提供整值字段和字节字段；整值字段仍覆盖同一段位。
        if (outer is DefinitionRef definition
            && (definition.Definition.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.ExplicitLayout
            && types.Layouts.Of(definition) is { } layout)
            foreach (var field in layout.Fields)
                if (field.Offset == layout.DataLayout.ObjectHeaderSize && TypeRefs.Representations.Equals(field.Type, inner)
                    && StorageBits(inner) == types.Size(outer) * 8)
                    return ([new FieldRef(field.Field, definition)], inner);
        return null;
    }

    /// <summary>无填充、逐字段同宽的两个值类型可通过对应字段复制，不把不同类型直接当作同一个 IL 值。</summary>
    public IReadOnlyList<(IReadOnlyList<FieldRef> Source, TypeRef SourceType, IReadOnlyList<FieldRef> Target, TypeRef TargetType)>?
        FieldCopy(DefinitionRef source, DefinitionRef target)
    {
        if (types.Kind(source) != TypeKind.Struct || types.Kind(target) != TypeKind.Struct || types.Size(source) != types.Size(target)
            || types.CompleteProjections(source) is not { } from) return null;
        var to = types.Projections(target).OrderBy(f => f.Bit).ToArray();
        if (from.Count != to.Length) return null;
        var copied = new List<(IReadOnlyList<FieldRef>, TypeRef, IReadOnlyList<FieldRef>, TypeRef)>(from.Count);
        foreach (var (a, b) in from.Zip(to))
        {
            // 来源完整且两边总大小相同；目的叶子只需逐一核对位范围及托管类型。
            if (a.Bit != b.Bit || a.Width != b.Width) return null;
            if (!TypeRefs.Representations.Equals(a.Type, b.Type) && !(types.Kind(a.Type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double
                && types.Kind(b.Type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double)) return null;
            copied.Add((a.Path, a.Type, b.Path, b.Type));
        }
        return copied;
    }

    /// <summary>按数组访问的值的数组类型：数组本身，或只包住一个数组引用的结构体值（它的位就是这个引用）。</summary>
    private ArrayRef? ArrayView(Sym value) => TypeOf(value) switch
    {
        ArrayRef array => array,
        DefinitionRef wrapper when types.Kind(wrapper) == TypeKind.Struct && Representation(wrapper) is [_, _, ..] && Innermost(wrapper).Type is ArrayRef inner => inner,
        _ => null,
    };

    /// <summary>表示链的最内层：值类型最终包住的标量或非单字段类型。</summary>
    public (IReadOnlyList<FieldRef> Path, TypeRef Type) Innermost(TypeRef type) => Representation(type)[^1];

    // ---- 位置 ----

    /// <summary>地址的根、常量偏移与比例下标。</summary>
    public (Sym Root, long Offset, Sym? Index, int Scale) Decompose(Sym address)
    {
        var terms = AddressTerms(address);
        if (terms.Root is null) return (SymTable.Resolve(address), 0, null, 0);
        if (terms.Root is PhiSym phi && terms.Index is null && Cursor(phi) is { } cursor)
            return (cursor.Array!, terms.Offset + cursor.Offset, cursor.Index, cursor.Size);
        if (terms.Index is PhiSym bytes && terms.Scale == 1 && ArrayView(terms.Root) is { } array && OffsetCursor(bytes, types.Size(array.Element), Layout.ArrayDataOffset) is { } walked)
            return (terms.Root, terms.Offset + walked.Offset, walked.Index, walked.Size);
        return (terms.Root, terms.Offset, terms.Index, terms.Scale);
    }

    // 无基址的和是纯字节偏移。无法完整分解时保留整个表达式为基址。
    private (Sym? Root, long Offset, Sym? Index, int Scale) AddressTerms(Sym address)
    {
        address = SymTable.Resolve(address);
        if (address is LocalSym local) return (local, 0, null, 0);
        var terms = new List<Sym>();
        Flatten(address, terms);
        // 低位是非零常量的拼接（比例下标与元素内偏移按位或成）：拆成常量偏移和低位为零的比例下标，两者不重叠，和与或相同。
        for (var i = terms.Count - 1; i >= 0; i--)
            if (terms[i] is ConcatSym { Parts: [ConstSym { Value: not 0 } inside, _, ..] } packed && inside.Width < 8)
            {
                terms[i] = values.Syms.Concat(values.Syms.Const(0, inside.Width), values.Syms.Slice(packed, inside.Width, packed.Width - inside.Width));
                terms.Add(values.Syms.Const(inside.Value, 64));
            }
        var offset = terms.OfType<ConstSym>().Aggregate(0L, (sum, c) => unchecked(sum + c.Signed));
        var variables = terms.Where(t => t is not ConstSym).ToList();
        if (variables.Count == 0) return (null, offset, null, 0);

        Sym? root = null;
        if (variables.Count > 1)
        {
            var bases = variables.Where(IsAddressRoot).Take(2).ToArray();
            if (bases.Length > 1) return (address, 0, null, 0);
            root = bases.FirstOrDefault();
        }
        root ??= variables.LastOrDefault(t => Scaled(t) is null);
        if (root is not null) variables.Remove(root);
        if (variables.Count == 0) return (root, offset, null, 0);

        // 保留每个独立的动态加数。只能证明字节和时，步长为一；元素步长须由完整的和推出。
        var bytes = variables.Aggregate((sum, term) => values.Syms.Binary(BinOp.Add, sum, term, address.Width));
        var (index, scale) = Multiple(bytes) ?? Scaled(bytes) ?? (bytes, 1);
        return (root, offset, index, scale);
    }

    private static void Flatten(Sym sym, List<Sym> terms)
    {
        sym = SymTable.Resolve(sym);
        if (sym is OpSym { Op.Kind: OperatorKind.Binary } add && add.Op.Binary == BinOp.Add)
        {
            Flatten(add.Args[0], terms);
            Flatten(add.Args[1], terms);
        }
        else terms.Add(sym);
    }

    /// <summary>
    /// 左移或乘常量的下标：低位补零的拼接、或乘以常量。被移位的部分本身是同一下标几个倍数之和时（x + (x &lt;&lt; 1)，
    /// 编译器把乘 3、5、9 写成移位加），或本身又乘了常量时（(x * 8) &lt;&lt; 2），系数相乘，元素大小不是 2 的幂的数组也能按下标访问。
    /// </summary>
    private (Sym Index, int Factor)? Scaled(Sym term)
    {
        (Sym Index, int Factor)? simple = SymTable.Resolve(term) switch
        {
            ConcatSym { Parts: [ConstSym { Value: 0 } zero, ..] } concat when zero.Width < 8
                => (values.Syms.Slice(concat, zero.Width, concat.Width - zero.Width), 1 << zero.Width),
            OpSym { Op.Kind: OperatorKind.Binary, Args: [var x, ConstSym { Value: > 1 and <= 4096 } factor] } mul when mul.Op.Binary == BinOp.Mul => (x, (int)factor.Value),
            OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [var x] } extend when SymTable.Resolve(x) is PhiSym phi => ShiftedPhi(phi, extend.Width),
            _ => null,
        };
        if (simple is var (inner, outer) && (Multiple(inner) ?? Scaled(inner)) is var (index, times) && outer * times <= 4096) return (index, outer * times);
        return simple;
    }

    /// <summary>
    /// 符号扩展的 φ 低位恒为零（强度削减的游标每次加 k &lt;&lt; 32，用时算术右移）：扩展值等于去掉低位零后的标准宽度整数
    /// 先扩展再左移，即按这个整数下标乘 2 的幂。
    /// </summary>
    private (Sym Index, int Factor)? ShiftedPhi(PhiSym phi, int width)
    {
        var zeros = LowZeros(phi);
        foreach (var rest in new[] { 32, 16, 8 })
            if (phi.Width - rest is var shift and >= 1 and <= 12 && shift <= zeros)
                return (values.Syms.Convert(ConvKind.SignExtend, values.Syms.Slice(phi, shift, rest), width), 1 << shift);
        return null;
    }

    /// <summary>
    /// φ 在每条入边上低位恒为零的位数：初值与环上的增量都只由低位为零的常量、拼接和加减组成。
    /// 各值按最小值合并，环上再次到达的 φ 按归纳假设不限制，结果是整个环共同的下界。
    /// </summary>
    private static int LowZeros(PhiSym start)
    {
        var active = new HashSet<PhiSym>();
        int Zeros(Sym? sym)
        {
            if (sym is null) return 0;
            switch (SymTable.Resolve(sym))
            {
                case ConstSym { Value: 0 } zero: return zero.Width;
                case ConstSym c: return Math.Min(c.Width, BitOperations.TrailingZeroCount(c.Value));
                case ConcatSym { Parts: [ConstSym { Value: 0 } low, ..] }: return low.Width;
                case OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } sum when sum.Op.Binary is BinOp.Add or BinOp.Sub:
                    return Math.Min(Zeros(left), Zeros(right));
                case PhiSym phi:
                    if (!active.Add(phi)) return int.MaxValue;
                    return active.Count > 32 ? 0 : phi.Sources.Select(Zeros).DefaultIfEmpty(0).Min();
                default: return 0;
            }
        }
        return Math.Min(start.Width, Zeros(start));
    }

    /// <summary>同一下标几个倍数之和：x + x*k 或 x*j + x*k（含移位写法），返回下标和系数之和。</summary>
    private (Sym Index, int Factor)? Multiple(Sym sum)
    {
        if (SymTable.Resolve(sum) is not OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } add || add.Op.Binary != BinOp.Add) return null;
        var (leftIndex, leftFactor) = Scaled(left) ?? (left, 1);
        var (rightIndex, rightFactor) = Scaled(right) ?? (right, 1);
        if (leftFactor + rightFactor is var total and > 1 and <= 4096
            && CommonScaledIndex(leftIndex, leftFactor, rightIndex, rightFactor, add.Width) is { } common) return (common, total);
        if (leftFactor <= 1 || leftFactor != rightFactor || !BitOperations.IsPow2(leftFactor)) return null;
        // 两个不同下标按同一步长寻址。补齐移位前保留的低位后相加，再乘回步长，结果按机器宽度相等。
        var combined = values.Syms.Binary(BinOp.Add, values.Syms.ZeroExtend(leftIndex, add.Width),
            values.Syms.ZeroExtend(rightIndex, add.Width), add.Width);
        return (combined, leftFactor);
    }

    // 只在被截去的位乘以各自系数后全部溢出结果宽度时，两个低位片才可合用原下标。
    private static Sym? CommonScaledIndex(Sym left, int leftFactor, Sym right, int rightFactor, int width)
    {
        left = SymTable.Resolve(left);
        right = SymTable.Resolve(right);
        if (ReferenceEquals(left, right)) return left;
        Sym Source(Sym value, int factor)
        {
            while (value is SliceSym { Low: 0 } slice && value.Width + BitOperations.TrailingZeroCount((uint)factor) >= width)
                value = SymTable.Resolve(slice.Base);
            return value;
        }
        var source = Source(left, leftFactor);
        return ReferenceEquals(source, Source(right, rightFactor)) ? source : null;
    }

    private bool IsAddressRoot(Sym term) => term is EntitySym or LocalSym || TypeOf(term) is { } t && (ManagedTypes.IsReferenceType(t) || t is ByRefRef or PointerRef);

    public Location? Locate(Sym address, int width)
    {
        if (SymTable.Resolve(address) is ResultSym { Index: 0, Site.Op.Kind: OpKind.FieldAddress } result)
        {
            if (AddressedField(result.Site) is not { DeclaringType: DefinitionRef fieldOwner } field) return null;
            var type = field.Field.Type.Substitute(fieldOwner.Arguments, []);
            if (width == types.StorageBits(type) && (width > 0 || width < 0 && SharedTypes.IsVariableSized(type)))
                return new(LocationKind.Instance, values.Operands(result.Site)[1], null, 0, null, [field], type);
            return null;
        }

        if (pointerElements.TryGetValue((SymTable.Resolve(address), width), out var viewed)) return viewed;
        var (root, offset, index, scale) = Decompose(address);
        // 不透明值没有固定位宽，只按位置访问。
        if (width < 0 && root is LocalSym opaque && opaque.Offset == 0 && offset == 0 && index is null)
        {
            if (opaque.Space.Kind == LocalKind.Argument && Parameter(opaque.Space.Argument) is { } parameter && SharedTypes.IsVariableSized(parameter))
                return new(LocationKind.Argument, values.Syms.Arg(opaque.Space.Argument, 64), null, 0, null, [], parameter);
            if (memory.Find(opaque.Space, 0, 1) is { Promoted: false } home && CellType(home) is { } homeType)
                return new(LocationKind.Local, values.Syms.Local(home.Space, home.Start), null, 0, null, [], homeType);
        }
        if (root is LocalSym local && index is null && memory.Find(local.Space, local.Offset + offset, width / 8) is { Promoted: false } cell && CellType(cell) is { } cellType)
        {
            var at = (int)(local.Offset + offset - cell.Start);
            var cellRoot = values.Syms.Local(cell.Space, cell.Start);
            if (at == 0 && types.StorageBits(cellType) == width) return new(LocationKind.Local, cellRoot, null, 0, null, [], cellType);
            return types.Kind(cellType) == TypeKind.Struct && types.FieldAt(cellType, at, width, FieldStorage.Unboxed) is var (cellPath, fieldType)
                ? new(LocationKind.Local, cellRoot, null, 0, null, cellPath, fieldType) : null;
        }
        if (root is EntitySym { Symbol: { Kind: SymbolKind.StaticFields or SymbolKind.ThreadStaticFields, Value: TypeRef owner } entity } && index is null)
        {
            var thread = entity.Kind == SymbolKind.ThreadStaticFields;
            return types.FieldAt(owner, offset, width, thread ? FieldStorage.ThreadStatic : FieldStorage.Static) is var (path, type)
                ? new Location(thread ? LocationKind.ThreadStatic : LocationKind.Static, null, null, 0, owner, path, type) : null;
        }
        if (index is null && BoundsOf(root) is var (multiArray, rank) && offset >= 0 && offset / Layout.ArrayBoundSize < rank)
        {
            var dimension = offset / Layout.ArrayBoundSize;
            return (offset % Layout.ArrayBoundSize, width) switch
            {
                (0, _) when Layout.IsArrayCountWidth(width) => new(LocationKind.Dimension, multiArray, null, dimension, null, [], types.Int32),
                (var at, 32) when at == Layout.PointerSize => new(LocationKind.LowerBound, multiArray, null, dimension, null, [], types.Int32),
                _ => null,
            };
        }
        var rootType = TypeOf(root);
        // 只包住一个数组引用的结构体值：它的位就是这个引用，内联的取值化简后直接按数组访问。
        TypeRef? through = null;
        if (rootType is not ArrayRef && ArrayView(root) is { } wrappedArray) rootType = through = wrappedArray;
        Location? Through(Location? located) => located is null || through is null ? located : located with { Through = through };
        switch (rootType)
        {
            case ArrayRef array:
                {
                    if (index is null && Layout.IsArrayLength(offset, width)) return Through(new(LocationKind.Length, root, null, 0, null, [], types.Int32));
                    if (!array.IsVector) return Through(MultiElement(root, array, offset, index, scale, width));
                    // 可变大小的元素：codegen 按数组类的 element_size 计算下标，只按位置访问。
                    if (width < 0 && SharedTypes.IsVariableSized(array.Element) && offset == Layout.ArrayDataOffset && scale == 1
                        && RuntimeScale(root, index) is { } scaled && Index32(scaled.Index) is { } elementIndex)
                        return Through(new(LocationKind.Element, root, elementIndex, 0, null, [], array.Element));
                    if (index is null && offset < Layout.ArrayDataOffset || types.ArrayAccessAt(array.Element, offset, width) is not { } access) return null;
                    if (index is not null)
                    {
                        (index, scale) = Rescaled(index, scale, access.Size);
                        if (scale != access.Size) return null;
                    }
                    var constant = access.Index;
                    if (index is not null && constant != 0)
                    {
                        // 比例下标可能已包含数组头或若干元素的常量偏移。
                        while (index is SliceSym { Low: 0, Width: >= 32 } slice) index = SymTable.Resolve(slice.Base);
                        if (index is PhiSym { Projection: { Low: 0 } projection, Width: >= 32 }) index = projection.Whole;
                        index = values.Syms.Convert(ConvKind.SignExtend, index, 64);
                        index = values.Syms.Binary(BinOp.Add, index, values.Syms.Const(unchecked((ulong)constant), 64), 64);
                        constant = 0;
                    }
                    return Through(new(LocationKind.Element, root, index, constant, null, access.Path, access.Type));
                }
            case DefinitionRef text when text.Definition == types.String.Definition:
                if (index is null && Layout.IsStringLength(offset, width)) return new(LocationKind.StringLength, root, null, 0, null, [], types.Int32);
                if (width == sizeof(char) * 8 && offset >= Layout.StringCharsOffset
                    && (offset - Layout.StringCharsOffset) % sizeof(char) == 0 && (index is null || scale == sizeof(char) && offset == Layout.StringCharsOffset))
                    return new(LocationKind.StringChar, root, index, (offset - Layout.StringCharsOffset) / sizeof(char), null, [], types.Char);
                return null;
            case DefinitionRef reference when ManagedTypes.IsReferenceType(reference) && index is null:
                return types.FieldAt(reference, offset, width) is var (fields, fieldType2) ? new(LocationKind.Instance, root, null, 0, null, fields, fieldType2) : null;
            // 只有一个引用字段的结构体值：它的位就是这个引用，内联的取值方法化简后直接从它解引用。
            case DefinitionRef wrapper when index is null && types.Kind(wrapper) == TypeKind.Struct && types.Size(wrapper) == 8
                && types.FieldAt(wrapper, 0, 64, FieldStorage.Unboxed) is var (only, onlyType) && ManagedTypes.IsReferenceType(onlyType)
                && onlyType is DefinitionRef { Definition.FullName: not "System.String" } wrapped
                && types.FieldAt(wrapped, offset, width) is var (wrappedPath, wrappedType):
                return new(LocationKind.Instance, root, null, 0, null, [.. only, .. wrappedPath], wrappedType);
            // 约束到基类的类型参数：实例字段按基类的布局。
            case GenericParameterRef { ReferenceBase: { } constraint } when index is null:
                return types.FieldAt(Substitute(constraint), offset, width) is var (bounded, boundedType) ? new(LocationKind.Instance, root, null, 0, null, bounded, boundedType) : null;
            case PointerRef pointer when index is not null || offset != 0:
                {
                    var size = types.Size(pointer.Element);
                    if (size > 0 && offset % size == 0 && width == StorageBits(pointer.Element)
                        && (index is null || scale >= size && scale % size == 0))
                    {
                        // 比例下标可能只保留低位；先零扩展再乘原比例，保留模 2^64 的字节地址。
                        // 截掉的高位乘比例后都会溢出时，直接用未截断的值。
                        var displacement = values.Syms.Const(unchecked((ulong)offset), 64);
                        if (index is not null)
                        {
                            var bits = SymTable.Resolve(index) is SliceSym { Low: 0, Base.Width: 64 } kept
                                && BitOperations.TrailingZeroCount((uint)scale) >= 64 - kept.Width ? kept.Base : index;
                            displacement = values.Syms.Binary(BinOp.Add,
                                values.Syms.Binary(BinOp.Mul, values.Syms.ZeroExtend(bits, 64), values.Syms.Const((ulong)scale, 64), 64), displacement, 64);
                        }
                        return new Location(LocationKind.Reference, root, null, 0, null, [], pointer.Element) { ByteOffset = displacement };
                    }
                    return index is null && types.Kind(pointer.Element) == TypeKind.Struct
                        && types.FieldAt(pointer.Element, offset, width, FieldStorage.Unboxed) is var (pointerFields, pointerFieldType)
                        ? new(LocationKind.Reference, root, null, 0, null, pointerFields, pointerFieldType) : null;
                }
            case ByRefRef or PointerRef when index is null:
                {
                    var element = rootType is ByRefRef r ? r.Element : ((PointerRef)rootType).Element;
                    // 只有一个引用字段的结构体：机器读取得到的引用就是这个字段，它随后被当作对象指针使用。
                    if (offset == 0 && width == Layout.PointerBits && types.Kind(element) == TypeKind.Struct && types.Size(element) == Layout.PointerSize
                        && types.FieldAt(element, 0, width, FieldStorage.Unboxed) is var (only, onlyType) && ManagedTypes.IsReferenceType(onlyType))
                        return new(LocationKind.Reference, root, null, 0, null, only, onlyType);
                    if (offset == 0 && types.WholeElement(element, width)) return new(LocationKind.Reference, root, null, 0, null, [], element);
                    return types.Kind(element) == TypeKind.Struct && types.FieldAt(element, offset, width, FieldStorage.Unboxed) is var (inner, innerType)
                        ? new(LocationKind.Reference, root, null, 0, null, inner, innerType) : null;
                }
        }
        return null;
    }

    private readonly Dictionary<(Sym Address, int Width), Location> pointerElements = [];

    /// <summary>
    /// 无类型指针上按值类型 T 的大小步进、整段读写 T 的访问：*(T*)((byte*)p + i * sizeof(T))，即 UnsafeUtility.ReadArrayElement/WriteArrayElement
    /// 内联后的形态。指针本身不带元素类型，由读写的值按 T 使用确定：步长和访问宽度都等于 T 的大小。成立后同一地址与宽度的访问都按这个元素定位。
    /// T 是结构体或标量；单字节的访问已按 void 的字节定位，不经这里。
    /// </summary>
    public Location? PointerElement(Sym address, TypeRef element)
    {
        var size = types.Size(element);
        if (size <= 0 || ManagedTypes.IsReferenceType(element) || ManagedTypes.IsVoid(element)
            || types.Kind(element) is not (TypeKind.Struct or TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double)) return null;
        var (root, offset, index, scale) = Decompose(address);
        // 缓冲区上单独递推的字节偏移（ptr + φ，φ 从 0 起按元素大小步进）按元素下标解释。
        if (index is PhiSym bytes && scale == 1 && OffsetCursor(bytes, size, 0) is { } walked)
            (offset, index, scale) = (offset + walked.Offset, walked.Index, walked.Size);
        if (TypeOf(root) is not PointerRef { Element: var pointee } || !ManagedTypes.IsVoid(pointee) || index is null || offset != 0) return null;
        (index, scale) = Rescaled(index, scale, size);
        if (scale != size) return null;
        var location = new Location(LocationKind.Reference, root, index, 0, null, [], element) { Strided = true };
        pointerElements[(SymTable.Resolve(address), size * 8)] = location;
        return location;
    }

    /// <summary>
    /// 按约定元素类型（<see cref="BufferElement"/>）为结构体 T 的缓冲区上，按 T 的大小步进、只读写 T 的一个字段的访问：
    /// clang 把元素的整体读写拆成各字段的读写，位置是第 i 个元素的这个字段。成立后同一地址与宽度的访问都按它定位。
    /// </summary>
    public Location? PointerElementField(Sym address, TypeRef element, int width)
    {
        var size = types.Size(element);
        if (size <= 0 || types.Kind(element) != TypeKind.Struct || width >= size * 8) return null;
        var (root, offset, index, scale) = Decompose(address);
        if (TypeOf(root) is not PointerRef { Element: var pointee } || !ManagedTypes.IsVoid(pointee) || index is null || offset < 0 || offset >= size) return null;
        (index, scale) = Rescaled(index, scale, size);
        if (scale != size || types.FieldAt(element, offset, width, FieldStorage.Unboxed) is not var (path, type)) return null;
        var location = new Location(LocationKind.Reference, root, index, 0, null, path, type) { Strided = true, Element = element };
        pointerElements[(SymTable.Resolve(address), width)] = location;
        return location;
    }

    /// <summary>
    /// 无类型指针按库的约定确定的元素类型：Unity.Collections.NativeArray&lt;T&gt; 的 m_Buffer 只经 UnsafeUtility.ReadArrayElement/WriteArrayElement&lt;T&gt;
    /// 按 T 步进访问。指针是这个字段的读取或结构体值里这个字段的片时为 T。
    /// </summary>
    public TypeRef? BufferElement(Sym address)
    {
        var (field, holder) = SymTable.Resolve(Decompose(address).Root) switch
        {
            ReadSym read when Locate(read.Address, read.Width) is { Path: [.., var last] } => (last, last.DeclaringType),
            SliceSym { Low: var low, Width: var width } slice when TypeOf(slice.Base) is DefinitionRef owner && types.Kind(owner) == TypeKind.Struct
                && types.Project(owner, low, width) is { Path: [var only] } => (only, owner),
            _ => ((FieldRef?)null, (TypeRef?)null),
        };
        return field is { Field.Name: "m_Buffer" } && holder is DefinitionRef { Definition.FullName: "Unity.Collections.NativeArray", Arguments: [var element] }
            && element is not GenericParameterRef ? element : null;
    }

    /// <summary>步进访问的比例恰等于元素大小（不经比例换算）。</summary>
    public bool ExactStride(Sym address, TypeRef element) => Decompose(address) is (_, 0, not null, var scale) && scale == types.Size(element);

    /// <summary>多维数组 bounds 字段的完整指针读取。</summary>
    internal ArrayRef? BoundArray(Sym root, long offset, Sym? index, int width) =>
        offset == Layout.ArrayBoundsOffset && width == Layout.PointerBits && index is null && TypeOf(root) is ArrayRef { IsVector: false } array ? array : null;

    private (Sym Array, int Rank)? BoundsOf(Sym root)
    {
        if (SymTable.Resolve(root) is not ReadSym read || read.Width != Layout.PointerBits) return null;
        var (array, offset, index, _) = Decompose(read.Address);
        return BoundArray(array, offset, index, read.Width) is { } type ? (SymTable.Resolve(array), type.Rank) : null;
    }

    /// <summary>
    /// 多维数组的元素：元素按行优先存放，codegen 的 GetAt/SetAt 不减下界，线性下标为 ((i0·n1 + i1)·n2 + i2)…，
    /// 每层的乘数是同一数组下一维长度的读取。逐层拆出各维下标，都要是 int32（或其扩展）。
    /// </summary>
    private Location? MultiElement(Sym root, ArrayRef array, long offset, Sym? index, int scale, int width)
    {
        if (index is null) return null;
        Sym linear;
        IReadOnlyList<FieldRef> path = [];
        var type = array.Element;
        if (width < 0 && SharedTypes.IsVariableSized(array.Element) && offset == Layout.ArrayDataOffset && scale == 1
            && RuntimeScale(root, index) is { } scaled)
            linear = scaled.Index;
        else
        {
            if (offset < Layout.ArrayDataOffset || types.ArrayAccessAt(array.Element, offset, width) is not { } access) return null;
            (index, scale) = Rescaled(index, scale, access.Size);
            if (scale != access.Size) return null;
            linear = access.Index == 0 ? index : values.Syms.Binary(BinOp.Add, index, values.Syms.Const((ulong)access.Index, index.Width), index.Width);
            (path, type) = (access.Path, access.Type);
        }
        var indices = new Sym[array.Rank];
        for (var dimension = array.Rank - 1; dimension >= 0; dimension--)
        {
            Sym at;
            if (dimension == 0) at = linear;
            else if (OuterIndex(root, linear, dimension) is var (inner, outer)) (at, linear) = (inner, outer);
            else return null;
            if (Index32(at) is not { } narrow) return null;
            indices[dimension] = narrow;
        }
        return new Location(LocationKind.MultiElement, root, null, 0, null, path, type) { Indices = indices };
    }

    /// <summary>linear = i + n·rest，n 是数组第 dimension 维长度的读取：给出 (i, rest)；没有其他加数时 i 为 0。</summary>
    private (Sym Inner, Sym Outer)? OuterIndex(Sym array, Sym linear, int dimension)
    {
        var terms = new List<Sym>();
        Flatten(linear, terms);
        for (var t = 0; t < terms.Count; t++)
        {
            if (terms[t] is not OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } product || product.Op.Binary != BinOp.Mul) continue;
            foreach (var (length, rest) in new[] { (left, right), (right, left) })
            {
                if (DimensionRead(length) is not { } read || Locate(read.Address, read.Width) is not { Kind: LocationKind.Dimension } bound
                    || !ReferenceEquals(SymTable.Resolve(bound.Base!), SymTable.Resolve(array)) || bound.ConstantIndex != dimension) continue;
                var others = terms.Where((_, k) => k != t).ToArray();
                var inner = others.Length == 0 ? values.Syms.Const(0, 32)
                    : others.Aggregate((sum, term) => values.Syms.Binary(BinOp.Add, sum, term, sum.Width));
                return (inner, rest);
            }
        }
        return null;
    }

    /// <summary>维长的读取：整个读取、32 位读取的零扩展，或比例下标里只保留低位的读取。</summary>
    private static ReadSym? DimensionRead(Sym length) => SymTable.Resolve(length) switch
    {
        ReadSym read => read,
        ConcatSym { Parts: [ReadSym low, ConstSym { Value: 0 }] } => low,
        SliceSym { Low: 0, Base: ReadSym kept } => kept,
        _ => null,
    };

    /// <summary>
    /// int32 的下标：32 位的值，它的符号扩展或零扩展（只保留低位时看被截取的值），或可表示为 int32 的常量。
    /// 零扩展与符号扩展只在负下标上不同，负下标两种寻址都越界。
    /// </summary>
    private Sym? Index32(Sym index)
    {
        var value = SymTable.Resolve(index);
        if (value is SliceSym { Low: 0, Width: > 32 } kept) value = SymTable.Resolve(kept.Base);
        // φ 的低位投影（值模型为切片建的 φ）：看整个 φ。
        if (value is PhiSym { Projection: (var projected, 0), Width: > 32 }) value = SymTable.Resolve(projected);
        return value switch
        {
            { Width: 32 } narrow => narrow,
            OpSym { Op: { Kind: OperatorKind.Convert } op, Args: [{ Width: 32 } narrow] } when op.Conversion == ConvKind.SignExtend => narrow,
            ConcatSym { Parts: [{ Width: 32 } low, ConstSym { Value: 0 }] } => low,
            ConstSym c when c.Signed is >= int.MinValue and <= int.MaxValue => values.Syms.Const(unchecked((ulong)(uint)(int)c.Signed), 32),
            PhiSym { Width: 64 } counter when WidenedCounter(counter) => values.Syms.Slice(counter, 0, 32),
            _ => null,
        };
    }

    /// <summary>
    /// clang 把 int 循环变量加宽成 64 位（indvars）：φ 的初值是非负的 int 常量，回边上是 φ + 1，且回边只在 φ + 1 小于某个 int 的符号扩展时走。
    /// 这样的 φ 恒在 [0, int.MaxValue] 内，低 32 位就是原来的 int。
    /// </summary>
    private bool WidenedCounter(PhiSym phi)
    {
        var stepped = false;
        for (var edge = 0; edge < phi.Sources.Length; edge++)
        {
            if (phi.Sources[edge] is not { } source) return false;
            var value = SymTable.Resolve(source);
            if (value is ConstSym { Signed: >= 0 and <= int.MaxValue }) continue;
            if (value is not OpSym { Op.Kind: OperatorKind.Binary, Args: [var self, ConstSym { Value: 1 }] } next || next.Op.Binary != BinOp.Add
                || !ReferenceEquals(SymTable.Resolve(self), phi)) return false;
            var latch = phi.Block.Predecessors[edge];
            if (latch.Statements.LastOrDefault() is not Branch branch || branch.Target != phi.Block.Start || branch.Fallthrough == phi.Block.Start
                || SymTable.Resolve(values.Operands(branch)[0]) is not OpSym { Op.Kind: OperatorKind.Compare, Args: [var left, var right] } test
                || test.Op.Cond != Cond.Slt || !ReferenceEquals(SymTable.Resolve(left), value)
                || SymTable.Resolve(right) is not OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [{ Width: 32 }] }) return false;
            stepped = true;
        }
        return stepped;
    }

    private (Sym Index, int Scale) Rescaled(Sym index, int scale, int size) =>
        scale > size && scale % size == 0
            ? (values.Syms.Binary(BinOp.Mul, index, values.Syms.Const((ulong)(scale / size), index.Width), index.Width), size)
            : (index, scale);

    /// <summary>同一数组的 element_size 与下标相乘。返回实际发生数组头读取的位置。</summary>
    private (Sym Index, ReadSym Header)? RuntimeScale(Sym array, Sym? scaled)
    {
        if (scaled is null || SymTable.Resolve(scaled) is not OpSym { Width: 64, Op: { Kind: OperatorKind.Binary, Binary: BinOp.Mul }, Args: [var left, var right] }) return null;
        ReadSym? Header(Sym factor)
        {
            return SymTable.Resolve(factor) is ConcatSym { Parts: [var low, ConstSym { Value: 0, Width: 32 }] }
                && SymTable.Resolve(low) is ReadSym { Width: 32 } read && Decompose(read.Address) is (var klass, var elementSizeOffset, null, _)
                && elementSizeOffset == RuntimeLayout.ClassElementSize
                && SymTable.Resolve(klass) is ReadSym { Width: 64 } header && ReferenceEquals(SymTable.Resolve(header.Address), SymTable.Resolve(array)) ? header : null;
        }
        return Header(left) is { } first ? (right, first) : Header(right) is { } second ? (left, second) : null;
    }

    /// <summary>仅取地址的运行时操作仍须保留数组头读取可能发生的空引用异常。</summary>
    internal (Location Element, ReadSym Header)? DynamicElementAddress(Sym address)
    {
        if (Decompose(address) is not (var array, var offset, { } index, 1) || offset != Layout.ArrayDataOffset
            || RuntimeScale(array, index) is not { } scaled || Locate(address, -1) is not { Kind: LocationKind.Element or LocationKind.MultiElement } element) return null;
        return (element, scaled.Header);
    }

    private readonly Dictionary<ReadSym, (IReadOnlyList<AccessPart>? Whole, AccessPart? Partial)> parts = [];

    private (IReadOnlyList<AccessPart>? Whole, AccessPart? Partial) ReadParts(ReadSym read)
    {
        if (read.Order != MemoryOrder.None) return default;
        if (parts.TryGetValue(read, out var known)) return known;
        var split = Locate(read.Address, read.Width) is null ? Split(read.Address, read.Width) : null;
        return parts[read] = split switch
        {
            [var part] when part.Width < StorageBits(part.Leaf.Type) => (null, part),
            not null when split.All(p => p.FieldBit == 0 && p.Width == StorageBits(p.Leaf.Type)) => (split, null),
            _ => default,
        };
    }

    /// <summary>只拆成整字段。字段内部的窄读不能由整字段读取再截断代替。</summary>
    public IReadOnlyList<AccessPart>? Parts(ReadSym read) => ReadParts(read).Whole;

    internal AccessPart? PartialRead(ReadSym read) => ReadParts(read).Partial;

    /// <summary>读取中恰为一个字段的一段。</summary>
    public Location? Part(ReadSym read, int bit, int width) => Parts(read)?.FirstOrDefault(p => p.Bit == bit && p.Width == width)?.Leaf;

    /// <summary>
    /// 跨越多个标量字段的访问按布局拆成的段：每段是一个标量字段 Leaf 的 [FieldBit, FieldBit+Width) 位，位于访问的第 Bit 位起。
    /// 段覆盖整个字段时 FieldBit 为 0 且 Width 为字段宽度；访问只覆盖字段一部分时为部分段。
    /// 原生读写的每一位都要有去向。缺少字段不能证明这些位可忽略。
    /// </summary>
    public IReadOnlyList<AccessPart>? Split(Sym address, int width)
    {
        if (width <= 0 || width % 8 != 0) return null;
        var bytes = width / 8;
        var parts = new List<AccessPart>();
        Sym At(long offset) => offset == 0 ? address : values.Syms.Binary(BinOp.Add, address, values.Syms.Const(unchecked((ulong)offset), 64), 64);
        for (var at = 0; at < bytes;)
        {
            var piece = At(at);
            AccessPart? part = null;
            // 从此处开始的字段：整个落在访问内为整段，超出访问末尾为部分段。
            foreach (var w in new[] { 64, 32, 16, 8 })
                if (Locate(piece, w) is { } location && types.Kind(location.Type) != TypeKind.Struct && StorageBits(location.Type) == w)
                {
                    part = new(location, at * 8, 0, Math.Min(w, (bytes - at) * 8));
                    break;
                }
            // 此处落在字段中间：从字段内的位置起的部分段。
            for (var k = 1; part is null && k < 8; k++)
                foreach (var w in new[] { 64, 32, 16 })
                    if (k < w / 8 && Locate(At(at - k), w) is { } containing && types.Kind(containing.Type) != TypeKind.Struct && StorageBits(containing.Type) == w)
                    {
                        part = new(containing, at * 8, k * 8, Math.Min(w - k * 8, (bytes - at) * 8));
                        break;
                    }
            if (part is null) return null;
            // 相邻字段可按布局拆分；数组和指针上的单次访问不能改成多次标量元素读写。
            if (part.Leaf is { Path.Count: 0, Kind: LocationKind.Element or LocationKind.MultiElement or LocationKind.Reference }
                && !types.WholeElement(part.Leaf.Type, width)) return null;
            parts.Add(part);
            at += part.Width / 8;
        }
        return parts;
    }
}

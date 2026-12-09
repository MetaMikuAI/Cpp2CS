using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Spine;

using VocabConstantValue = Cpp2CS.Kernel.Vocabulary.ConstantValue;

/// <summary>
/// <see cref="IVocabulary"/> 在单轮分析快照上的只读实现（设计图纸 6.5）。
/// 约束：只暴露不透明句柄与托管/运行时语义概念；P4 才需要的查询（Guard、Region、Effects、ReachingCellWrites）
/// 按约定返回 null 或空列表，不抛异常、不猜。
/// </summary>
internal sealed class VocabularyView : IVocabulary
{
    private readonly AnalysisSnapshot snapshot;
    private readonly AnalysisIndex index;
    private readonly CallSiteId[] callIds;
    private readonly BranchSiteId[] branchIds;
    private readonly AccessSiteId[] accessIds;
    private readonly BlockId[] joinBlockIds;

    public VocabularyView(AnalysisSnapshot snapshot)
    {
        this.snapshot = snapshot;
        index = snapshot.Index;
        callIds = index.Calls.Select(c => c.Id).ToArray();
        branchIds = index.Branches.Select(b => b.Id).ToArray();
        accessIds = index.Accesses.Select(a => a.Id).ToArray();
        joinBlockIds = Enumerable.Range(0, index.CopyBlocks.Count)
            .Where(i => index.CopyBlocks[i].Predecessors.Count >= 2)
            .Select(i => new BlockId(i))
            .ToArray();
    }

    internal AnalysisSnapshot Snapshot => snapshot;

    // ---- 上下文与站点枚举 ----

    public int PointerSize => snapshot.Facts.ImageContract.PointerSize;
    public IReadOnlyList<CallSiteId> Calls => callIds;
    public IReadOnlyList<BranchSiteId> Branches => branchIds;
    public IReadOnlyList<AccessSiteId> Accesses => accessIds;
    public IReadOnlyList<BlockId> JoinBlocks => joinBlockIds;

    // ---- 十二项核心词汇查询 ----

    public HelperCallInfo? Helper(CallSiteId call)
    {
        if (!index.IsValid(call)) return null;
        var rec = index.Call(call);
        if (rec.CopyCall is not { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }) return null;
        if (snapshot.Facts.Helpers.At(target.Value) is not { Kind: not HelperKind.Unknown } helper) return null;
        return new HelperCallInfo(helper.Kind, helper.Detail, helper.ReturnsInitializedMetadata, RuntimeHelperAbi.Find(helper));
    }

    public ValueId? Argument(CallSiteId call, int argIndex)
    {
        if (argIndex < 0 || !index.IsValid(call)) return null;
        var rec = index.Call(call);
        var copyCall = rec.CopyCall;
        var args = snapshot.Values.Arguments(copyCall);

        // 已带运行时操作且无存储后缀时，Arguments 按逻辑操作数顺序排列
        if (copyCall.Op is not null && copyCall.Sources.Length == 0)
            return argIndex < args.Count ? index.InternValue(args[argIndex]) : null;

        // 按 C 原型（helper 原型或已知外部导入原型）经 W4 调用约定映射到物理捕获位置
        if (copyCall is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
            && snapshot.Facts.Helpers.At(target.Value) is { Kind: not HelperKind.Unknown } helper)
        {
            var convention = snapshot.Abi.Convention;
            var signature = RuntimeHelperAbi.Signature(helper, convention)
                ?? (helper.Kind == HelperKind.Import ? ImportSignature(helper.Detail, convention) : null);
            if (signature is not null)
            {
                if (argIndex >= signature.Reads.Length) return null;
                var register = signature.Reads[argIndex];
                var captured = copyCall.ArgumentIndex(register);
                return captured >= 0 && captured < args.Count ? index.InternValue(args[captured]) : null;
            }
        }

        // 未匹配 C 原型时退回整数实参槽顺序
        var integerArgs = snapshot.Abi.Convention.IntegerArguments;
        if (argIndex >= integerArgs.Length) return null;
        var idx = copyCall.ArgumentIndex(integerArgs[argIndex]);
        return idx >= 0 && idx < args.Count ? index.InternValue(args[idx]) : null;
    }

    public ValueId? Target(CallSiteId call)
    {
        if (!index.IsValid(call)) return null;
        var rec = index.Call(call);
        if (rec.CopyCall.Kind is not (CallKind.Indirect or CallKind.TailIndirect)) return null;
        var ops = snapshot.Values.Operands(rec.CopyCall);
        return ops.Count > 0 ? index.InternValue(ops[0]) : null;
    }

    public ValueKind Kind(ValueId value)
    {
        if (!index.IsValid(value)) return ValueKind.Unknown;
        var sym = SymTable.Resolve(index.Value(value));
        if (TryEntity(sym) is not null) return ValueKind.MetadataEntity;
        return sym switch
        {
            ConstSym => ValueKind.Constant,
            ArgSym => ValueKind.Parameter,
            EntitySym => ValueKind.MetadataEntity,
            ResultSym or OutSym => ValueKind.CallResult,
            ReadSym => ValueKind.Load,
            OpSym or SliceSym or ConcatSym => ValueKind.Operation,
            PhiSym => ValueKind.Phi,
            LocalSym => ValueKind.Address,
            _ => ValueKind.Unknown,
        };
    }

    public MetadataEntity? Entity(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        return TryEntity(SymTable.Resolve(index.Value(value)));
    }

    public MemoryLocation Location(AccessSiteId access)
    {
        if (!index.IsValid(access)) return new UnknownLocation("无效访问句柄");
        var rec = index.Access(access);
        return LocateAddress(rec.AddressSym, rec.ByteWidth * 8, rec.CopyStatement);
    }

    public TypeRef? TypeOf(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        return snapshot.Types.TypeOf(index.Value(value));
    }

    public ValueId? EdgeValue(ValueId phiValue, EdgeId incomingEdge)
    {
        if (!index.IsValid(phiValue) || !index.IsValid(incomingEdge)) return null;
        if (SymTable.Resolve(index.Value(phiValue)) is not PhiSym phi) return null;
        var edge = index.Edge(incomingEdge);
        if (!ReferenceEquals(phi.Block, edge.ToCopy)) return null;
        var predIndex = MachineFunction.PredecessorIndex(edge.FromCopy, edge.SuccessorSlot);
        if ((uint)predIndex >= (uint)phi.Sources.Length || phi.Sources[predIndex] is not { } source) return null;
        return index.InternValue(source);
    }

    // P4.3 实现：按图纸 6.5，未实现查询返回 null，不抛异常、不猜。
    public GuardInfo? Guard(BranchSiteId branch) => null;

    // P4.1 实现：按图纸 6.5，未实现查询返回 null，不抛异常、不猜。
    public RegionInfo? Region(BranchSiteId branch) => null;

    // P4.1 实现：按图纸 6.5，未实现查询返回空列表，不抛异常、不猜。
    public IReadOnlyList<RegionEffect> Effects(RegionId region) => [];

    public bool SameValue(ValueId left, ValueId right)
    {
        if (!index.IsValid(left) || !index.IsValid(right)) return false;
        if (left == right) return true;
        return Equals(SymTable.Resolve(index.Value(left)), SymTable.Resolve(index.Value(right)));
    }

    // ---- 值细部查询 ----

    public VocabConstantValue? Constant(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        var sym = SymTable.Resolve(index.Value(value));
        if (sym is not ConstSym c) return null;
        var type = snapshot.Types.TypeOf(sym);
        var mt = snapshot.Types.Types;
        var kind = type is not null && type.Equals(mt.Single) && c.Width == 32 ? ConstantKind.Float32
            : type is not null && type.Equals(mt.Double) && c.Width == 64 ? ConstantKind.Float64
            : type is not null && type.Equals(mt.Boolean) ? ConstantKind.Boolean
            : c.Value == 0 && type is not null && ManagedTypes.IsReferenceType(type) ? ConstantKind.Null
            : ConstantKind.Integer;
        return new VocabConstantValue(kind, c.Value, c.Width);
    }

    public ParameterInfo? Parameter(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        if (SymTable.Resolve(index.Value(value)) is not ArgSym arg) return null;
        var isHidden = arg.Index == MachineSignature.MethodInfoIndex;
        return new ParameterInfo(arg.Index, isHidden, isHidden ? null : snapshot.Types.Parameter(arg.Index));
    }

    public CallResultInfo? CallResult(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        return SymTable.Resolve(index.Value(value)) switch
        {
            ResultSym res when index.FindCall(res.Site) is { } rec => new CallResultInfo(rec.Id, res.Index, IsWriteBack: false),
            OutSym outRes when index.FindCall(outRes.Site) is { } rec => new CallResultInfo(rec.Id, outRes.Argument, IsWriteBack: true),
            _ => null,
        };
    }

    public AccessSiteId? LoadAccess(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        return SymTable.Resolve(index.Value(value)) is ReadSym read && index.FindReadAccess(read) is { } rec ? rec.Id : null;
    }

    public ValueOperation? Operation(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        return SymTable.Resolve(index.Value(value)) switch
        {
            OpSym op => ToValueOperation(op),
            SliceSym slice => new ValueOperation(ValueOpKind.Truncate, [index.InternValue(slice.Base)], slice.Width),
            ConcatSym concat => new ValueOperation(ValueOpKind.Other, concat.Parts.Select(index.InternValue).ToArray(), concat.Width),
            _ => null,
        };
    }

    public BlockId? PhiBlock(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        return SymTable.Resolve(index.Value(value)) is PhiSym phi && index.TryGetBlockId(phi.Block, out var id) ? id : null;
    }

    public MemoryLocation? AddressOf(ValueId value)
    {
        if (!index.IsValid(value)) return null;
        var loc = LocateAddress(SymTable.Resolve(index.Value(value)), 0, statement: null);
        return loc is UnknownLocation ? null : loc;
    }

    // ---- 站点与控制流查询 ----

    public CallInfo Call(CallSiteId call)
    {
        var rec = index.Call(call);
        var copyCall = rec.CopyCall;
        var form = copyCall.Kind switch
        {
            CallKind.Direct => CallForm.Direct,
            CallKind.Indirect => CallForm.Indirect,
            CallKind.Tail => CallForm.TailDirect,
            CallKind.TailIndirect => CallForm.TailIndirect,
            _ => CallForm.Indirect,
        };

        MethodRef[] directCandidates = [];
        var isInvokerEntry = false;
        if (copyCall is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
        {
            directCandidates = snapshot.Facts.Registrations.BodyMethodsAt(target.Value);
            isInvokerEntry = snapshot.Facts.EntriesAt(target.Value).Any(e => e.Kind == EntryKind.Invoker);
        }

        ValueId? hiddenMethodInfo = null;
        var shape = snapshot.Environment.Shape(copyCall);
        if (shape.Signature?.MethodInfo is { } hiddenPiece
            && snapshot.Values.BoundInput(copyCall, hiddenPiece, MachineSignature.MethodInfoIndex) is { } bound)
        {
            hiddenMethodInfo = index.InternValue(bound.Value);
        }

        var results = new List<ValueId>(copyCall.Defines.Length);
        foreach (var def in copyCall.Defines)
        {
            if (def is not null) results.Add(index.InternValue(snapshot.Values.Of(def)));
        }

        return new CallInfo(
            call,
            rec.BlockId,
            form,
            directCandidates,
            isInvokerEntry,
            hiddenMethodInfo,
            results,
            copyCall.DoesNotReturn,
            copyCall.Op,
            copyCall.Resolved);
    }

    public BranchInfo Branch(BranchSiteId branch)
    {
        var rec = index.Branch(branch);
        var ops = snapshot.Values.Operands(rec.CopyBranch);
        var condSym = ops.Count > 0 ? SymTable.Resolve(ops[0]) : snapshot.Values.Syms.Unknown("branch", 1);
        var condId = index.InternValue(condSym);
        return new BranchInfo(branch, rec.BlockId, rec.TrueEdge, rec.FalseEdge, condId, BuildPredicate(condSym, condId));
    }

    public AccessInfo Access(AccessSiteId access)
    {
        var rec = index.Access(access);
        var loc = LocateAddress(rec.AddressSym, rec.ByteWidth * 8, rec.CopyStatement);
        ValueId? valId = rec.ValueSym is { } v ? index.InternValue(v) : null;
        return new AccessInfo(access, rec.BlockId, rec.Kind, loc, rec.ByteWidth, valId, rec.IsOrdered);
    }

    public BranchSiteId? BranchIn(BlockId block) =>
        index.IsValid(block) && index.BranchIn(block) is { } rec ? rec.Id : null;

    public IReadOnlyList<EdgeId> IncomingEdges(BlockId block) =>
        index.IsValid(block) ? index.IncomingEdges(block) : [];

    public IReadOnlyList<EdgeId> OutgoingEdges(BlockId block) =>
        index.IsValid(block) ? index.OutgoingEdges(block) : [];

    public IReadOnlyList<ValueId> BlockPhis(BlockId block)
    {
        if (!index.IsValid(block)) return [];
        var cb = index.CopyBlock(block);
        var list = new List<ValueId>();
        foreach (var stmt in cb.Statements)
        {
            if (stmt is not Phi phi) break;
            list.Add(index.InternValue(snapshot.Values.Of(phi.Target)));
        }
        return list;
    }

    public BlockId SourceBlock(EdgeId edge) => index.Edge(edge).FromId;
    public BlockId TargetBlock(EdgeId edge) => index.Edge(edge).ToId;
    public bool IsExceptionalEdge(EdgeId edge) => index.Edge(edge).IsExceptional;

    public bool AvailableBefore(ValueId value, SiteRef site)
    {
        if (!index.IsValid(value)) return false;
        if (!TrySiteLocation(site, out var targetBlock, out var targetStmtIndex)) return false;
        return SymAvailableBefore(SymTable.Resolve(index.Value(value)), targetBlock, targetStmtIndex, new HashSet<Sym>());
    }

    // P4.8 / P4.11 实现：按图纸 6.5，未实现查询返回空列表，不抛异常、不猜。
    public IReadOnlyList<CellSliceWrite> ReachingCellWrites(FrameCellId cell, SiteRef atSite) => [];

    // ---- 托管元数据与类型系统查询 ----

    public MethodRef? ResolveVirtualSlot(TypeRef receiverType, int slot) =>
        DispatchResolution.VirtualSlot(receiverType, slot, snapshot.Types.Types, snapshot.Types.Substitute);

    public MethodRef? ResolveInterfaceSlot(TypeRef interfaceType, int slot) =>
        interfaceType is DefinitionRef { Definition.IsInterface: true } itf
            ? DispatchResolution.Slot(itf, slot, interfaceOnly: true)
            : null;

    public MethodRef? ResolveDelegateInvoke(TypeRef delegateType) =>
        delegateType is DefinitionRef def ? DelegateFacts.Invoke(def) : null;

    public bool IsTypeAssignableTo(TypeRef from, TypeRef to) =>
        snapshot.Types.Types.IsAssignable(from, to);

    public int? TypeHierarchyDepth(TypeRef type)
    {
        if (type is not DefinitionRef def || def.Definition.IsInterface) return null;
        var depth = 0;
        for (TypeRef? cur = def; cur is DefinitionRef d; cur = d.Definition.BaseType?.Substitute(d.Arguments, []))
        {
            depth++;
            if (depth > 256) return null;
        }
        return depth;
    }

    // ---- 供内核内建识别器使用的受控辅助查询（仅限 Cpp2CS.Kernel 内部）----

    /// <summary>查询类型模型对直接调用的唯一解析结果（含泛型消歧与代码折叠筛选），供内建 DirectCallRecognizer 使用。</summary>
    internal CallBinding DirectCallBinding(CallSiteId call) =>
        snapshot.Types.Binding(index.Call(call).CopyCall);

    // ---- 内部位置与实体归一化 ----

    internal MemoryLocation LocateAddress(Sym address, int bitWidth, Stmt? statement)
    {
        address = SymTable.Resolve(address);
        var pointerBits = snapshot.Facts.ImageContract.PointerBits;
        var pointerSize = snapshot.Facts.ImageContract.PointerSize;

        // 1. 常量全局地址：元数据槽或方法初始化守卫标志
        if (address is ConstSym constant)
        {
            if (snapshot.Facts.Usages.At(constant.Value) is { } slot && slot.CanRepresentValue(snapshot.Facts.Model))
            {
                var slotId = index.InternMetadataSlot(constant.Value);
                if (SymbolToMetadataEntity(Symbol.FromUsage(slot.Usage), slotId, isSlotAddress: false) is { } entity)
                    return new MetadataSlotLocation(slotId, entity);
            }
            if ((bitWidth == 0 || bitWidth == 8) && snapshot.Facts.ImageContract.IsZeroInitializedGuardByte(constant.Value))
            {
                var flagId = index.InternGuardFlag(constant.Value);
                var hasExclusive = snapshot.Facts.ImageContract.HasMethodGuardSymbol(constant.Value, snapshot.Entry);
                return new GuardFlagLocation(flagId, IsZeroInitializedWritableByte: true, HasExclusiveMethodOwner: hasExclusive);
            }
        }

        // 2. 托管位置（字段、数组元素、数组长度、静态字段、局部帧单元）
        if (bitWidth > 0)
        {
            var located = statement is not null
                ? snapshot.Types.Locate(address, bitWidth) ?? snapshot.Types.ViewLocate(address, bitWidth, statement)
                : snapshot.Types.Locate(address, bitWidth);
            if (located is not null && ConvertManagedLocation(located, bitWidth) is { } managed)
                return managed;
        }

        // 3. 帧单元地址（未提升或取址）
        if (address is LocalSym local)
        {
            var size = Math.Max(1, bitWidth / 8);
            if (snapshot.Layout.Find(local.Space, local.Offset, size) is { } cell && index.FindCellId(cell) is { } cid)
                return new FrameCellLocation(cid, (int)(local.Offset - cell.Start), bitWidth / 8);
        }

        // 4. 运行时结构字段（基址的运行时种类 + 偏移 → 查 Cpp2CS.Runtime 布局表）
        if (TryRuntimeField(address, pointerSize) is { } runtimeField)
            return runtimeField;

        return new UnknownLocation();
    }

    private MemoryLocation? ConvertManagedLocation(Location loc, int bitWidth)
    {
        switch (loc.Kind)
        {
            case LocationKind.Instance when loc.Base is not null && loc.Path.Count > 0:
                return new ManagedFieldLocation(index.InternValue(loc.Base), loc.Path, loc.Type);
            case LocationKind.Static when loc.Owner is not null && loc.Path is [var sf]:
                return new StaticFieldLocation(loc.Owner, sf, IsThreadStatic: false);
            case LocationKind.ThreadStatic when loc.Owner is not null && loc.Path is [var tsf]:
                return new StaticFieldLocation(loc.Owner, tsf, IsThreadStatic: true);
            case LocationKind.Element when loc.Base is not null:
                var idxSym = loc.Index ?? snapshot.Values.Syms.Const(unchecked((ulong)loc.ConstantIndex), 32);
                return new ArrayElementLocation(index.InternValue(loc.Base), loc.Type, [index.InternValue(idxSym)]);
            case LocationKind.MultiElement when loc.Base is not null && loc.Indices is not null:
                return new ArrayElementLocation(index.InternValue(loc.Base), loc.Type, loc.Indices.Select(index.InternValue).ToArray());
            case LocationKind.Length when loc.Base is not null:
                return new ArrayLengthLocation(index.InternValue(loc.Base));
            case LocationKind.Dimension when loc.Base is not null:
                return new ArrayLengthLocation(index.InternValue(loc.Base), (int)loc.ConstantIndex);
            case LocationKind.StringLength when loc.Base is not null:
                return new RuntimeFieldLocation(index.InternValue(loc.Base), RuntimeStructKind.String, RuntimeFieldKind.StringLength);
            case LocationKind.Local when loc.Base is LocalSym local:
                var size = Math.Max(1, bitWidth / 8);
                if (snapshot.Layout.Find(local.Space, local.Offset, size) is { } cell && index.FindCellId(cell) is { } cid)
                    return new FrameCellLocation(cid, (int)(local.Offset - cell.Start), bitWidth / 8);
                return null;
            default:
                return null;
        }
    }

    private RuntimeFieldLocation? TryRuntimeField(Sym address, int pointerSize)
    {
        var (root, offset, dynamicIndex, scale) = snapshot.Types.Decompose(address);
        root = SymTable.Resolve(root);
        var structKind = InferRuntimeStructKind(root);
        if (structKind is null) return null;

        var layout = snapshot.Facts.ImageContract.RuntimeLayout;
        if (dynamicIndex is null)
        {
            if (RuntimeFieldLookup.TryFieldAt(layout, structKind.Value, offset, pointerSize) is var (field, constIdx))
                return new RuntimeFieldLocation(index.InternValue(root), structKind.Value, field, constIdx);
            return null;
        }

        // 动态下标的运行时表项（如 typeHierarchy[i]、rgctx_data[i]、vtable[slot]）
        if (structKind == RuntimeStructKind.TypeHierarchy && offset == 0 && scale == pointerSize)
            return new RuntimeFieldLocation(index.InternValue(root), RuntimeStructKind.TypeHierarchy, RuntimeFieldKind.TypeHierarchyEntry,
                DynamicIndex: index.InternValue(dynamicIndex));
        if (structKind == RuntimeStructKind.RgctxTable && offset == 0 && scale == pointerSize)
            return new RuntimeFieldLocation(index.InternValue(root), RuntimeStructKind.RgctxTable, RuntimeFieldKind.RgctxEntry,
                DynamicIndex: index.InternValue(dynamicIndex));
        if (structKind == RuntimeStructKind.Class && scale == layout.VirtualInvokeDataSize)
        {
            var delta = offset - layout.ClassVtable;
            if (delta == 0)
                return new RuntimeFieldLocation(index.InternValue(root), RuntimeStructKind.Class, RuntimeFieldKind.ClassVtableMethodPointer,
                    DynamicIndex: index.InternValue(dynamicIndex));
            if (delta == layout.VirtualInvokeDataMethod)
                return new RuntimeFieldLocation(index.InternValue(root), RuntimeStructKind.Class, RuntimeFieldKind.ClassVtableMethodInfo,
                    DynamicIndex: index.InternValue(dynamicIndex));
        }
        return null;
    }

    private RuntimeStructKind? InferRuntimeStructKind(Sym root)
    {
        // 1. 已知元数据实体
        if (root is EntitySym entity)
        {
            return entity.Symbol.Kind switch
            {
                SymbolKind.Class => RuntimeStructKind.Class,
                SymbolKind.Method => RuntimeStructKind.MethodInfo,
                SymbolKind.Field => RuntimeStructKind.FieldInfo,
                SymbolKind.String => RuntimeStructKind.String,
                _ => null,
            };
        }

        // 2. 来自已知运行时操作或字段读取的值
        if (root is ResultSym { Site.Op.Kind: var opKind })
        {
            return opKind switch
            {
                OpKind.InitClass => RuntimeStructKind.Class,
                OpKind.InterfaceInvokeData => RuntimeStructKind.VirtualInvokeData,
                OpKind.ResolveGenericVirtual => RuntimeStructKind.MethodInfo,
                OpKind.NewObject or OpKind.Box => RuntimeStructKind.Object,
                OpKind.NewArray => RuntimeStructKind.Array,
                _ => null,
            };
        }

        if (root is ReadSym read)
        {
            var parentLoc = TryRuntimeField(SymTable.Resolve(read.Address), snapshot.Facts.ImageContract.PointerSize);
            if (parentLoc is not null)
            {
                return parentLoc.Field switch
                {
                    RuntimeFieldKind.ObjectKlass or RuntimeFieldKind.ClassParent or RuntimeFieldKind.ClassElementClass
                        or RuntimeFieldKind.ClassCastClass or RuntimeFieldKind.ClassDeclaringType or RuntimeFieldKind.MethodKlass
                        or RuntimeFieldKind.FieldParent or RuntimeFieldKind.TypeHierarchyEntry or RuntimeFieldKind.InterfaceOffsetPairInterfaceType
                        => RuntimeStructKind.Class,
                    RuntimeFieldKind.ClassTypeHierarchy => RuntimeStructKind.TypeHierarchy,
                    RuntimeFieldKind.ClassInterfaceOffsets => RuntimeStructKind.InterfaceOffsetPair,
                    RuntimeFieldKind.ClassRgctxData or RuntimeFieldKind.MethodRgctxData => RuntimeStructKind.RgctxTable,
                    RuntimeFieldKind.ClassVtableMethodInfo or RuntimeFieldKind.VirtualInvokeDataMethodInfo => RuntimeStructKind.MethodInfo,
                    RuntimeFieldKind.ClassFields => RuntimeStructKind.FieldInfo,
                    RuntimeFieldKind.ClassImage => RuntimeStructKind.Image,
                    RuntimeFieldKind.ArrayBounds => RuntimeStructKind.ArrayBounds,
                    _ => null,
                };
            }
        }

        // 3. 已知托管类型
        var managedType = snapshot.Types.TypeOf(root);
        if (managedType is ArrayRef) return RuntimeStructKind.Array;
        if (managedType is not null && managedType.Equals(snapshot.Types.Types.String)) return RuntimeStructKind.String;
        if (managedType is DefinitionRef d && DelegateFacts.IsDelegate(d)) return RuntimeStructKind.Delegate;
        if (managedType is not null && ManagedTypes.IsReferenceType(managedType)) return RuntimeStructKind.Object;
        return null;
    }

    private MetadataEntity? TryEntity(Sym sym)
    {
        if (sym is EntitySym entity)
            return SymbolToMetadataEntity(entity.Symbol, slotId: null, isSlotAddress: false);

        if (sym is ConstSym constant && snapshot.Facts.Usages.At(constant.Value) is { } slot && slot.CanRepresentValue(snapshot.Facts.Model))
        {
            var slotId = index.InternMetadataSlot(constant.Value);
            return SymbolToMetadataEntity(Symbol.FromUsage(slot.Usage), slotId, isSlotAddress: true);
        }

        if (sym is ReadSym read && snapshot.Types.MetadataOperand(read) is { } resolved)
        {
            MetadataSlotId? slotId = SymTable.Resolve(read.Address) is ConstSym addr
                && snapshot.Facts.Usages.At(addr.Value) is not null
                ? index.InternMetadataSlot(addr.Value)
                : null;
            return SymbolToMetadataEntity(resolved, slotId, isSlotAddress: false);
        }

        return null;
    }

    private MetadataEntity? SymbolToMetadataEntity(Symbol symbol, MetadataSlotId? slotId, bool isSlotAddress)
    {
        var value = GenericContext.Instantiate(symbol.Value, snapshot.Method);
        return symbol.Kind switch
        {
            SymbolKind.Class when value is TypeRef t => MetadataEntity.Class(t, slotId, isSlotAddress),
            SymbolKind.Type when value is TypeRef t => MetadataEntity.RuntimeType(t, slotId, isSlotAddress),
            SymbolKind.Method when value is MethodRef m => MetadataEntity.MethodInfo(m, slotId, isSlotAddress),
            SymbolKind.Field when value is FieldRef f => MetadataEntity.FieldInfo(f, slotId, isSlotAddress),
            SymbolKind.String when value is string s => MetadataEntity.String(s, slotId, isSlotAddress),
            SymbolKind.StaticFields when value is TypeRef t => MetadataEntity.StaticFields(t),
            SymbolKind.ThreadStaticFields when value is TypeRef t => MetadataEntity.ThreadStaticFields(t),
            SymbolKind.Constrained when value is ValueTuple<TypeRef, MethodRef> c => MetadataEntity.Constrained(c.Item1, c.Item2),
            SymbolKind.MethodPointer when value is MethodRef m => MetadataEntity.MethodPointer(m),
            _ => null,
        };
    }

    private ValueOperation ToValueOperation(OpSym op)
    {
        var args = op.Args.Select(index.InternValue).ToArray();
        var kind = op.Op.Kind switch
        {
            OperatorKind.Binary => op.Op.Binary switch
            {
                BinOp.Add or BinOp.FAdd => ValueOpKind.Add,
                BinOp.Sub or BinOp.FSub => ValueOpKind.Subtract,
                BinOp.Mul or BinOp.FMul => ValueOpKind.Multiply,
                BinOp.SDiv or BinOp.FDiv => ValueOpKind.DivideSigned,
                BinOp.UDiv => ValueOpKind.DivideUnsigned,
                BinOp.SRem => ValueOpKind.RemainderSigned,
                BinOp.URem => ValueOpKind.RemainderUnsigned,
                BinOp.And => ValueOpKind.BitAnd,
                BinOp.Or => ValueOpKind.BitOr,
                BinOp.Xor => ValueOpKind.BitXor,
                BinOp.Shl => ValueOpKind.ShiftLeft,
                BinOp.LShr => ValueOpKind.ShiftRightLogical,
                BinOp.AShr => ValueOpKind.ShiftRightArithmetic,
                _ => ValueOpKind.Other,
            },
            OperatorKind.Unary => op.Op.Unary switch
            {
                UnOp.Neg or UnOp.FNeg => ValueOpKind.Negate,
                UnOp.Not => ValueOpKind.BitNot,
                _ => ValueOpKind.Other,
            },
            OperatorKind.Compare => op.Op.Cond switch
            {
                Cond.Eq => ValueOpKind.Equal,
                Cond.Ne => ValueOpKind.NotEqual,
                Cond.Slt => ValueOpKind.SignedLess,
                Cond.Sle => ValueOpKind.SignedLessOrEqual,
                Cond.Sgt => ValueOpKind.SignedGreater,
                Cond.Sge => ValueOpKind.SignedGreaterOrEqual,
                Cond.Ult => ValueOpKind.UnsignedLess,
                Cond.Ule => ValueOpKind.UnsignedLessOrEqual,
                Cond.Ugt => ValueOpKind.UnsignedGreater,
                Cond.Uge => ValueOpKind.UnsignedGreaterOrEqual,
                Cond.FEq => ValueOpKind.FloatEqual,
                Cond.FNe => ValueOpKind.FloatNotEqual,
                Cond.FLt => ValueOpKind.FloatLess,
                Cond.FLe => ValueOpKind.FloatLessOrEqual,
                Cond.FGt => ValueOpKind.FloatGreater,
                Cond.FGe => ValueOpKind.FloatGreaterOrEqual,
                Cond.FUnordered => ValueOpKind.FloatUnordered,
                Cond.FOrdered => ValueOpKind.FloatOrdered,
                _ => ValueOpKind.Other,
            },
            OperatorKind.Convert => op.Op.Conversion switch
            {
                ConvKind.ZeroExtend => ValueOpKind.ZeroExtend,
                ConvKind.SignExtend => ValueOpKind.SignExtend,
                ConvKind.Truncate => ValueOpKind.Truncate,
                ConvKind.SIntToFloat or ConvKind.UIntToFloat => ValueOpKind.IntToFloat,
                ConvKind.FloatToSInt => ValueOpKind.FloatToIntSigned,
                ConvKind.FloatToUInt => ValueOpKind.FloatToIntUnsigned,
                ConvKind.FloatToFloat => ValueOpKind.FloatToFloat,
                ConvKind.Bitcast => ValueOpKind.BitCast,
                _ => ValueOpKind.Other,
            },
            OperatorKind.Not => ValueOpKind.LogicalNot,
            OperatorKind.And => ValueOpKind.LogicalAnd,
            OperatorKind.Or => ValueOpKind.LogicalOr,
            OperatorKind.Select => ValueOpKind.Select,
            _ => ValueOpKind.Other,
        };
        return new ValueOperation(kind, args, op.Width);
    }

    private ConditionPredicate BuildPredicate(Sym condSym, ValueId condId)
    {
        if (condSym is OpSym { Op.Kind: OperatorKind.Compare, Args: [var left, var right] } cmp)
        {
            left = SymTable.Resolve(left);
            right = SymTable.Resolve(right);
            if (cmp.Op.Cond is Cond.Eq or Cond.Ne && right is ConstSym { Value: 0 })
            {
                // 识别 (x & (1 << k)) ==/!= 0 与 (x >> k) & 1 ==/!= 0 的位测试形式
                if (TryBitTest(left) is var (subject, bitIndex))
                    return new ConditionPredicate(
                        cmp.Op.Cond == Cond.Eq ? ConditionKind.BitZero : ConditionKind.BitNonZero,
                        index.InternValue(subject),
                        BitIndex: bitIndex);
                return new ConditionPredicate(
                    cmp.Op.Cond == Cond.Eq ? ConditionKind.EqualZero : ConditionKind.NotEqualZero,
                    index.InternValue(left));
            }

            var kind = cmp.Op.Cond switch
            {
                Cond.Eq => ConditionKind.Equal,
                Cond.Ne => ConditionKind.NotEqual,
                Cond.Slt => ConditionKind.SignedLess,
                Cond.Sle => ConditionKind.SignedLessOrEqual,
                Cond.Sgt => ConditionKind.SignedGreater,
                Cond.Sge => ConditionKind.SignedGreaterOrEqual,
                Cond.Ult => ConditionKind.UnsignedLess,
                Cond.Ule => ConditionKind.UnsignedLessOrEqual,
                Cond.Ugt => ConditionKind.UnsignedGreater,
                Cond.Uge => ConditionKind.UnsignedGreaterOrEqual,
                Cond.FEq => ConditionKind.FloatEqual,
                Cond.FNe => ConditionKind.FloatNotEqual,
                Cond.FLt => ConditionKind.FloatLess,
                Cond.FLe => ConditionKind.FloatLessOrEqual,
                Cond.FGt => ConditionKind.FloatGreater,
                Cond.FGe => ConditionKind.FloatGreaterOrEqual,
                Cond.FUnordered => ConditionKind.FloatUnordered,
                Cond.FOrdered => ConditionKind.FloatOrdered,
                _ => ConditionKind.Opaque,
            };
            return new ConditionPredicate(kind, index.InternValue(left), index.InternValue(right));
        }

        if (condSym is OpSym { Op.Kind: OperatorKind.Not, Args: [var inner] })
            return BuildPredicate(SymTable.Resolve(inner), index.InternValue(inner)).TryInvert()
                ?? new ConditionPredicate(ConditionKind.EqualZero, index.InternValue(inner));

        return new ConditionPredicate(ConditionKind.NotEqualZero, condId);
    }

    private static (Sym Subject, int BitIndex)? TryBitTest(Sym expr)
    {
        if (expr is OpSym { Op.Kind: OperatorKind.Binary, Op.Binary: BinOp.And, Args: [var lhs, ConstSym mask] }
            && mask.Value != 0 && (mask.Value & (mask.Value - 1)) == 0)
        {
            var bit = System.Numerics.BitOperations.TrailingZeroCount(mask.Value);
            lhs = SymTable.Resolve(lhs);
            if (bit == 0 && lhs is OpSym { Op.Kind: OperatorKind.Binary, Op.Binary: BinOp.LShr or BinOp.AShr, Args: [var shifted, ConstSym shift] }
                && shift.Value < 64)
                return (SymTable.Resolve(shifted), (int)shift.Value);
            return (lhs, bit);
        }
        return null;
    }

    private bool TrySiteLocation(SiteRef site, out Block block, out int stmtIndex)
    {
        switch (site.Kind)
        {
            case SiteKind.Call when site.AsCall is { } cid && index.IsValid(cid):
                var c = index.Call(cid);
                block = c.CopyBlock;
                stmtIndex = c.CopyStatementIndex;
                return true;
            case SiteKind.Branch when site.AsBranch is { } bid && index.IsValid(bid):
                var b = index.Branch(bid);
                block = b.CopyBlock;
                stmtIndex = b.CopyBlock.Statements.Count - 1;
                return true;
            case SiteKind.Access when site.AsAccess is { } aid && index.IsValid(aid):
                var a = index.Access(aid);
                block = a.CopyBlock;
                stmtIndex = a.CopyBlock.Statements.IndexOf(a.CopyStatement);
                return stmtIndex >= 0;
            case SiteKind.Block when site.AsBlock is { } blkid && index.IsValid(blkid):
                block = index.CopyBlock(blkid);
                stmtIndex = 0;
                return true;
            default:
                block = null!;
                stmtIndex = -1;
                return false;
        }
    }

    private bool SymAvailableBefore(Sym sym, Block targetBlock, int targetStmtIndex, HashSet<Sym> seen)
    {
        sym = SymTable.Resolve(sym);
        if (!seen.Add(sym)) return true;
        switch (sym)
        {
            case ConstSym or ArgSym or EntitySym or LocalSym:
                return true;
            case PhiSym phi:
                return snapshot.DominatorsCopy.Dominates(phi.Block.Index, targetBlock.Index)
                    && (!ReferenceEquals(phi.Block, targetBlock) || targetStmtIndex > 0);
            case ResultSym res:
                return StatementBefore(res.Site, targetBlock, targetStmtIndex);
            case OutSym outRes:
                return StatementBefore(outRes.Site, targetBlock, targetStmtIndex);
            case ReadSym read:
                return StatementBefore(read.Site, targetBlock, targetStmtIndex);
            case SliceSym slice:
                return SymAvailableBefore(slice.Base, targetBlock, targetStmtIndex, seen);
            case ConcatSym concat:
                return concat.Parts.All(p => SymAvailableBefore(p, targetBlock, targetStmtIndex, seen));
            case OpSym op:
                return op.Args.All(a => SymAvailableBefore(a, targetBlock, targetStmtIndex, seen));
            default:
                return false;
        }
    }

    private bool StatementBefore(Stmt defStmt, Block targetBlock, int targetStmtIndex)
    {
        var defBlock = snapshot.Values.BlockOf(defStmt);
        if (!snapshot.DominatorsCopy.Dominates(defBlock.Index, targetBlock.Index)) return false;
        if (!ReferenceEquals(defBlock, targetBlock)) return true;
        var defIndex = defBlock.Statements.IndexOf(defStmt);
        return defIndex >= 0 && defIndex < targetStmtIndex;
    }

    private static CallSignature? ImportSignature(string? symbol, CallingConvention convention) => symbol switch
    {
        "memcpy" or "memmove" or "memset" => convention.CCallSignature([CArgKind.Integer, CArgKind.Integer, CArgKind.Integer], CArgKind.Integer, "libc"),
        "modf" => convention.CCallSignature([CArgKind.Float, CArgKind.Integer], CArgKind.Float, "libm"),
        "sincosf" => convention.CCallSignature([CArgKind.Float, CArgKind.Integer, CArgKind.Integer], CArgKind.Void, "libm"),
        { } name when MathImportSignature.Find(name) is { } math => convention.MathCallSignature(math),
        _ => null,
    };
}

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
    private readonly Dictionary<BranchSiteId, RegionInfo?> branchRegionCache = [];
    private readonly Dictionary<BranchSiteId, RegionInfo?> pairedRegionCache = [];
    private readonly Dictionary<BranchSiteId, GuardInfo?> branchGuardCache = [];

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
        var exType = helper.Kind switch
        {
            HelperKind.NullCheck => snapshot.Types.ExceptionType("System.NullReferenceException"),
            HelperKind.Throw or HelperKind.GetException when !string.IsNullOrEmpty(helper.Detail) =>
                snapshot.Types.ExceptionType(helper.Detail),
            _ => null,
        };
        WriteBarrierInfo? barrierInfo = helper.Barrier is { } b
            ? new WriteBarrierInfo(b.Destination, b.StoredValue, b.ArgumentPositions)
            : null;
        return new HelperCallInfo(helper.Kind, helper.ReturnsInitializedMetadata, RuntimeHelperAbi.Find(helper, snapshot.Facts.Base.PlatformImports), exType, barrierInfo);
    }

    internal IPlatformImports PlatformImports => snapshot.Facts.Base.PlatformImports;

    internal RuntimeHelper? RawHelper(CallSiteId call)
    {
        if (!index.IsValid(call)) return null;
        var rec = index.Call(call);
        return rec.CopyCall is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
            && snapshot.Facts.Helpers.At(target.Value) is { Kind: not HelperKind.Unknown } helper
            ? helper
            : null;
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
            var platformImports = snapshot.Facts.Base.PlatformImports;
            var signature = RuntimeHelperAbi.Signature(helper, convention, platformImports)
                ?? (helper.Kind == HelperKind.Import && helper.Detail is { } imp ? platformImports.ImportSignature(imp, convention) : null);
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
        var edge = index.Edge(incomingEdge);
        var resolved = SymTable.Resolve(index.Value(phiValue));
        var predIndex = MachineFunction.PredecessorIndex(edge.FromCopy, edge.SuccessorSlot);
        if (resolved is PhiSym phi && ReferenceEquals(phi.Block, edge.ToCopy))
        {
            if ((uint)predIndex >= (uint)phi.Sources.Length || phi.Sources[predIndex] is not { } source) return null;
            return index.InternValue(source);
        }
        // SymTable 可能已将两侧等价的 φ（如冷侧重载同一元数据槽）折叠为非 PhiSym 的常/既有值；
        // 此时按目标块上对应 Phi 语句取该入边来源值，保证出口 φ 查询与 RegionInfo.ExitPhis 一致。
        foreach (var stmt in edge.ToCopy.Statements)
        {
            if (stmt is not Phi p) break;
            if (!Equals(SymTable.Resolve(snapshot.Values.Of(p.Target)), resolved)) continue;
            if ((uint)predIndex >= (uint)p.Sources.Length || p.Sources[predIndex] is not { } srcVar) return null;
            return index.InternValue(snapshot.Values.Of(srcVar));
        }
        return null;
    }

    public GuardInfo? Guard(BranchSiteId branch)
    {
        if (!index.IsValid(branch)) return null;
        if (branchGuardCache.TryGetValue(branch, out var cached)) return cached;
        var computed = ComputeGuard(branch);
        branchGuardCache[branch] = computed;
        return computed;
    }

    private GuardInfo? ComputeGuard(BranchSiteId branch)
    {
        var region = Region(branch);
        if (region is null || region.Arms.Count != 2 || region.Exits.Count != 1 || region.ExceptionExits.Count > 1)
            return null;

        var arm0 = region.Arms[0];
        var arm1 = region.Arms[1];
        RegionArm? throwArm = null;
        RegionArm? survivingArm = null;
        if (arm0.OnlyThrows && !arm1.OnlyThrows && arm1.GoesDirectlyToExit)
        {
            throwArm = arm0;
            survivingArm = arm1;
        }
        else if (arm1.OnlyThrows && !arm0.OnlyThrows && arm0.GoesDirectlyToExit)
        {
            throwArm = arm1;
            survivingArm = arm0;
        }
        if (throwArm is null || survivingArm is null) return null;

        var effects = Effects(throwArm.ArmRegion);
        if (effects.Count == 0 || effects.Any(e => e.Kind != EffectKind.Call || e.Call is null))
            return null;

        GuardThrowKind kind;
        TypeRef? exceptionType;
        CallSiteId throwCall;
        ValueId? thrownValue = null;

        if (effects.Count == 1)
        {
            var c0 = effects[0].Call!.Value;
            if (!TryClassifyDirectThrowCall(c0, out kind, out exceptionType, out thrownValue))
                return null;
            throwCall = c0;
        }
        else if (effects.Count == 2)
        {
            var c0 = effects[0].Call!.Value;
            var c1 = effects[1].Call!.Value;
            if (!TryClassifyExceptionFactoryCall(c0, out kind, out exceptionType, out var factoryResult))
                return null;
            if (!IsRaiseCall(c1))
                return null;
            if (Argument(c1, 0) is not { } raisedArg || !SameValue(raisedArg, factoryResult))
                return null;
            throwCall = c1;
            thrownValue = factoryResult;
        }
        else
        {
            return null;
        }

        BlockId? exceptionExit = region.ExceptionExits.Count == 1 ? region.ExceptionExits[0] : null;
        return new GuardInfo(
            branch,
            throwArm.EntryEdge,
            survivingArm.EntryEdge,
            kind,
            exceptionType,
            throwCall,
            thrownValue,
            throwArm.ArmRegion,
            region.SharedTerminalBlocks.Count > 0,
            exceptionExit);
    }

    private bool TryClassifyDirectThrowCall(
        CallSiteId callId,
        out GuardThrowKind kind,
        out TypeRef? exceptionType,
        out ValueId? thrownValue)
    {
        kind = default;
        exceptionType = null;
        thrownValue = null;

        var helper = Helper(callId);
        var info = Call(callId);

        if (helper is { Kind: HelperKind.NullCheck } || info.ResolvedOp is { Kind: OpKind.NullCheck })
        {
            kind = GuardThrowKind.NullReference;
            exceptionType = snapshot.Types.ExceptionType("System.NullReferenceException");
            return exceptionType is not null;
        }

        if (helper is { Kind: HelperKind.Throw } && RawHelper(callId) is { Detail: { Length: > 0 } hDetail })
        {
            exceptionType = helper.ExceptionType ?? snapshot.Types.ExceptionType(hDetail);
            if (exceptionType is null) return false;
            kind = ClassifyExceptionKind(hDetail);
            return true;
        }

        if (info.ResolvedOp is { Kind: OpKind.ThrowNew } throwOp)
        {
            var exName = Models.Runtime.RuntimeOps.ExceptionName(throwOp.Operand);
            exceptionType = throwOp.Operand as TypeRef ?? (exName is not null ? snapshot.Types.ExceptionType(exName) : null);
            if (exceptionType is null) return false;
            kind = ClassifyExceptionKind(exName);
            return true;
        }

        if (IsRaiseCall(callId) || helper is { Kind: HelperKind.Rethrow } || info.ResolvedOp is { Kind: OpKind.Rethrow })
        {
            thrownValue = Argument(callId, 0);
            exceptionType = thrownValue is { } v ? TypeOf(v) : null;
            kind = GuardThrowKind.ManagedThrow;
            return true;
        }

        return false;
    }

    private bool TryClassifyExceptionFactoryCall(
        CallSiteId callId,
        out GuardThrowKind kind,
        out TypeRef? exceptionType,
        out ValueId resultValue)
    {
        kind = default;
        exceptionType = null;
        resultValue = default;

        var helper = Helper(callId);
        var info = Call(callId);
        if (info.Results.Count == 0) return false;

        string? exName = null;
        if (helper is { Kind: HelperKind.GetException } && RawHelper(callId) is { Detail: { Length: > 0 } hDetail })
        {
            exName = hDetail;
            exceptionType = helper.ExceptionType ?? snapshot.Types.ExceptionType(hDetail);
        }
        else if (info.ResolvedOp is { Kind: OpKind.NewException } newOp)
        {
            exName = Models.Runtime.RuntimeOps.ExceptionName(newOp.Operand);
            exceptionType = newOp.Operand as TypeRef ?? (exName is not null ? snapshot.Types.ExceptionType(exName) : null);
        }

        if (exceptionType is null) return false;
        kind = ClassifyExceptionKind(exName);
        resultValue = info.Results[0];
        return true;
    }

    private bool IsRaiseCall(CallSiteId callId) =>
        Helper(callId) is { Kind: HelperKind.Raise }
        || Call(callId).ResolvedOp is { Kind: OpKind.Throw or OpKind.ThrowManaged };

    private static GuardThrowKind ClassifyExceptionKind(string? fullName) => fullName switch
    {
        "System.NullReferenceException" => GuardThrowKind.NullReference,
        "System.IndexOutOfRangeException" => GuardThrowKind.IndexOutOfRange,
        "System.InvalidCastException" => GuardThrowKind.InvalidCast,
        "System.ArrayTypeMismatchException" => GuardThrowKind.ArrayTypeMismatch,
        "System.OverflowException" => GuardThrowKind.Overflow,
        "System.DivideByZeroException" => GuardThrowKind.DivideByZero,
        _ => GuardThrowKind.Other,
    };

    public RegionInfo? Region(BranchSiteId branch)
    {
        if (!index.IsValid(branch)) return null;
        if (branchRegionCache.TryGetValue(branch, out var cached)) return cached;
        var computed = RegionAnalyzer.ComputeBranchRegion(branch, snapshot);
        branchRegionCache[branch] = computed;
        return computed;
    }

    public RegionInfo? PairedBranchRegion(BranchSiteId branch)
    {
        if (!index.IsValid(branch)) return null;
        if (pairedRegionCache.TryGetValue(branch, out var cached)) return cached;
        return pairedRegionCache[branch] = RegionAnalyzer.ComputeBranchRegion(branch, snapshot, paired: true);
    }

    public IReadOnlyList<RegionEffect> Effects(RegionId region) =>
        RegionAnalyzer.GetOrComputeEffects(region, snapshot);

    public IReadOnlyList<ExitValueMapping>? PreRegionExitMappings(RegionId region)
    {
        if (!index.IsValid(region)) return null;
        var info = index.Region(region).Info;
        if (info.Exits.Count != 1) return null;

        var exitBlock = info.Exits[0];
        var mappings = new List<ExitValueMapping>();
        var seenPhis = new HashSet<ValueId>();
        foreach (var phiVal in info.ExitPhis)
        {
            if (!seenPhis.Add(phiVal))
                continue;

            var edgeValues = new List<ValueId>();
            var hasUnknownEdge = false;
            var allEdgesValid = true;
            foreach (var exitEdge in info.ExitEdges)
            {
                var edgeVal = EdgeValue(phiVal, exitEdge);
                if (edgeVal is null)
                {
                    allEdgesValid = false;
                    break;
                }
                if (Kind(edgeVal.Value) == ValueKind.Unknown)
                {
                    hasUnknownEdge = true;
                    continue;
                }
                edgeValues.Add(edgeVal.Value);
            }

            if (!allEdgesValid)
                return null;
            if (edgeValues.Count == 0)
                continue;

            ValueId? preRegionVal = null;
            foreach (var candidate in edgeValues)
            {
                if (AvailableBefore(candidate, info.Entry))
                {
                    preRegionVal = candidate;
                    break;
                }
            }
            if (preRegionVal is null)
                return null;

            var preSym = SymTable.Resolve(index.Value(preRegionVal.Value));
            var allSamePreRegion = true;
            foreach (var ev in edgeValues)
            {
                if (SameValue(ev, preRegionVal.Value)) continue;
                if (Models.Typing.VectorLength.SameImmutableLength(snapshot.Types, index.Value(ev), preSym)) continue;
                allSamePreRegion = false;
                break;
            }

            if (!allSamePreRegion)
                return null;

            if (hasUnknownEdge)
                continue;

            mappings.Add(new ExitValueMapping(phiVal, exitBlock, new PreRegionValueSource(preRegionVal.Value)));
        }

        return mappings;
    }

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
        var resolved = SymTable.Resolve(index.Value(value));
        switch (resolved)
        {
            case ResultSym res when index.FindCall(res.Site) is { } rec:
            {
                var slot = 0;
                for (var i = 0; i < rec.CopyCall.Defines.Length; i++)
                {
                    if (rec.CopyCall.Defines[i] is not { } def) continue;
                    if (Equals(SymTable.Resolve(snapshot.Values.Of(def)), resolved))
                        return new CallResultInfo(rec.Id, slot, IsWriteBack: false);
                    slot++;
                }
                return new CallResultInfo(rec.Id, res.Index == 0 ? 0 : res.Index - 1, IsWriteBack: false);
            }
            case OutSym outRes when index.FindCall(outRes.Site) is { } rec:
                return new CallResultInfo(rec.Id, outRes.Argument, IsWriteBack: true);
            default:
                return null;
        }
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
            ConcatSym concat when concat.Parts.Length >= 2 && concat.Parts.Skip(1).All(static p => p is ConstSym { Value: 0 }) =>
                new ValueOperation(ValueOpKind.ZeroExtend, [index.InternValue(concat.Parts[0])], concat.Width),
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

    public ManagedCallOperands? ManagedOperands(CallSiteId call, MethodRef method)
    {
        if (!index.IsValid(call)) return null;
        if (snapshot.Abi.Machine(method, out _) is not { } signature) return null;
        var copyCall = index.Call(call).CopyCall;
        var args = snapshot.Values.Arguments(copyCall);

        ValueId? receiver = null;
        if (signature.This is { } self)
        {
            var content = snapshot.Values.ArgumentContent(copyCall, self, args);
            if (content is not (UnknownSym or UndefSym))
                receiver = index.InternValue(content);
        }

        ValueId? hidden = null;
        if (signature.MethodInfo is { } info
            && FactApplier.ReadCallPieceInput(snapshot, copyCall, info, MachineSignature.MethodInfoIndex) is { } boundSym
            && boundSym is not (UnknownSym or UndefSym))
        {
            hidden = index.InternValue(boundSym);
        }

        return new ManagedCallOperands(receiver, hidden);
    }

    public BranchInfo Branch(BranchSiteId branch)
    {
        var rec = index.Branch(branch);
        var ops = snapshot.Values.Operands(rec.CopyBranch);
        var condSym = ops.Count > 0 ? SymTable.Resolve(ops[0]) : snapshot.Values.Syms.Unknown("branch", 1);
        var condId = index.InternValue(condSym);
        var falseCondId = index.InternValue(SymTable.Resolve(snapshot.Values.Syms.Not(condSym)));
        return new BranchInfo(branch, rec.BlockId, rec.TrueEdge, rec.FalseEdge, condId, BuildPredicate(condSym, condId), falseCondId);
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
    public bool IsDuplicatedBlock(BlockId block) =>
        index.IsValid(block) && index.GraphBlock(block).Start >= FactApplier.SyntheticBlockBase;

    public bool AvailableBefore(ValueId value, SiteRef site)
    {
        if (!index.IsValid(value)) return false;
        if (!GraphMaterializer.TrySiteLocationG(site, index, out var targetBlockG, out var targetStmtIndexG))
            return false;
        return GraphMaterializer.TryMaterialize(value, targetBlockG, targetStmtIndexG, snapshot, out _, out _);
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
        if (type is not DefinitionRef def || def.Definition.IsInterface
            || (def.Definition.IsValueType && !ManagedTypes.AlwaysBoxesToObject(def))) return null;
        var depth = 0;
        for (TypeRef? cur = def; cur is DefinitionRef d; cur = d.Definition.BaseType?.Substitute(d.Arguments, []))
        {
            depth++;
            if (depth > 256) return null;
        }
        return depth;
    }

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
            {
                // Il2CppDelegate 在核心库中声明了与运行时派发头同偏移的私有字段；
                // 词汇层对委托对象的运行时派发字段统一呈现为 RuntimeFieldLocation(Delegate, ...)。
                if (managed is ManagedFieldLocation
                    && TryRuntimeField(address, pointerSize) is { Struct: RuntimeStructKind.Delegate } delegateField)
                    return delegateField;
                return managed;
            }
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

        // 动态下标的运行时表项（如 typeHierarchy[i]、typeHierarchy[depth - 1]、rgctx_data[i]、vtable[slot]）
        if (structKind == RuntimeStructKind.TypeHierarchy && scale == pointerSize && offset % pointerSize == 0)
        {
            var elemOffset = offset / pointerSize;
            return new RuntimeFieldLocation(index.InternValue(root), RuntimeStructKind.TypeHierarchy, RuntimeFieldKind.TypeHierarchyEntry,
                ConstantIndex: elemOffset != 0 ? (int)elemOffset : null,
                DynamicIndex: index.InternValue(UnwrapZeroExtend(dynamicIndex)));
        }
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

        // 2. 来自已知运行时操作或字段读取的值（托管分派操作回落到第 3 步按返回值的托管类型推断）
        if (root is ResultSym { Site.Op.Kind: var opKind })
        {
            var opStruct = opKind switch
            {
                OpKind.InitClass => (RuntimeStructKind?)RuntimeStructKind.Class,
                OpKind.InterfaceInvokeData => RuntimeStructKind.VirtualInvokeData,
                OpKind.ResolveGenericVirtual => RuntimeStructKind.MethodInfo,
                OpKind.NewObject or OpKind.Box => RuntimeStructKind.Object,
                OpKind.NewArray => RuntimeStructKind.Array,
                _ => null,
            };
            if (opStruct is not null) return opStruct;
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
            if (cmp.Op.Cond is Cond.Eq or Cond.Ne)
            {
                Sym? nonZeroSide = null;
                if (right is ConstSym { Value: 0 }) nonZeroSide = left;
                else if (left is ConstSym { Value: 0 }) nonZeroSide = right;
                if (nonZeroSide is not null)
                {
                    // 识别 (x & (1 << k)) ==/!= 0、(x >> k) & 1 ==/!= 0 与位切片单比特测试形式
                    if (TryBitTest(nonZeroSide) is var (subject, bitIndex))
                        return new ConditionPredicate(
                            cmp.Op.Cond == Cond.Eq ? ConditionKind.BitZero : ConditionKind.BitNonZero,
                            index.InternValue(UnwrapZeroExtend(subject)),
                            BitIndex: bitIndex);
                    return new ConditionPredicate(
                        cmp.Op.Cond == Cond.Eq ? ConditionKind.EqualZero : ConditionKind.NotEqualZero,
                        index.InternValue(UnwrapZeroExtend(nonZeroSide)));
                }
            }
            // 无符号零比较的代数恒等式：0 >=_u x 与 x <=_u 0 等价于 x == 0；0 <_u x 与 x >_u 0 等价于 x != 0
            if (cmp.Op.Cond == Cond.Uge && left is ConstSym { Value: 0 })
                return new ConditionPredicate(ConditionKind.EqualZero, index.InternValue(UnwrapZeroExtend(right)));
            if (cmp.Op.Cond == Cond.Ule && right is ConstSym { Value: 0 })
                return new ConditionPredicate(ConditionKind.EqualZero, index.InternValue(UnwrapZeroExtend(left)));
            if (cmp.Op.Cond == Cond.Ult && left is ConstSym { Value: 0 })
                return new ConditionPredicate(ConditionKind.NotEqualZero, index.InternValue(UnwrapZeroExtend(right)));
            if (cmp.Op.Cond == Cond.Ugt && right is ConstSym { Value: 0 })
                return new ConditionPredicate(ConditionKind.NotEqualZero, index.InternValue(UnwrapZeroExtend(left)));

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
            // 无符号大小比较与相等比较在无损前提下剥离外层零扩展，统一窄字段比较形态
            if (cmp.Op.Cond is Cond.Ult or Cond.Ule or Cond.Ugt or Cond.Uge or Cond.Eq or Cond.Ne)
            {
                var uLeft = UnwrapZeroExtend(left);
                var uRight = UnwrapZeroExtend(right);
                var canUnwrapLeft = right is not ConstSym rc || uLeft.Width >= 64 || rc.Value < (1UL << uLeft.Width);
                var canUnwrapRight = left is not ConstSym lc || uRight.Width >= 64 || lc.Value < (1UL << uRight.Width);
                if (canUnwrapLeft) left = uLeft;
                if (canUnwrapRight) right = uRight;
            }
            return new ConditionPredicate(kind, index.InternValue(left), index.InternValue(right));
        }

        if (condSym is OpSym { Op.Kind: OperatorKind.Not, Args: [var inner] })
            return BuildPredicate(SymTable.Resolve(inner), index.InternValue(inner)).TryInvert()
                ?? new ConditionPredicate(ConditionKind.EqualZero, index.InternValue(inner));

        // 单比特表达式（如 SymTable 将 ((x & 1) != 0) 规范为 x[0:1]）直接归为位测试谓词
        if (TryBitTest(condSym) is var (directSubject, directBit))
            return new ConditionPredicate(
                ConditionKind.BitNonZero,
                index.InternValue(UnwrapZeroExtend(directSubject)),
                BitIndex: directBit);

        return new ConditionPredicate(ConditionKind.NotEqualZero, index.InternValue(UnwrapZeroExtend(condSym)));
    }

    private static Sym UnwrapZeroExtend(Sym sym)
    {
        while (true)
        {
            sym = SymTable.Resolve(sym);
            if (sym is ConcatSym { Parts: [var low, ..] } concat
                && concat.Parts.Skip(1).All(static p => p is ConstSym { Value: 0 }))
            {
                sym = low;
                continue;
            }
            if (sym is OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.ZeroExtend }, Args: [var z] })
            {
                sym = z;
                continue;
            }
            if (sym is SliceSym { Low: 0, Width: var w, Base: var b }
                && UnwrapZeroExtend(b) is { } inner && inner.Width <= w)
            {
                sym = inner;
                continue;
            }
            return sym;
        }
    }

    private static (Sym Subject, int BitIndex)? TryBitTest(Sym expr)
    {
        var unwrapped = UnwrapZeroExtend(expr);
        if (unwrapped is SliceSym { Width: 1, Base: var sliceBase, Low: var sliceBit })
            return (SymTable.Resolve(sliceBase), sliceBit);

        if (unwrapped is OpSym { Op.Kind: OperatorKind.Binary, Op.Binary: BinOp.And, Args: [var lhs, ConstSym mask] }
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
}

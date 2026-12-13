using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Kernel.Spine;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>设计图纸 6.8 规定的五类洞归类，用于 holes.txt 汇总与门 A 分组。</summary>
public enum HoleCategory : byte
{
    /// <summary>缺前端（Opaque 指令、未解码指令、提升或控制流错误）。</summary>
    MissingFrontend,
    /// <summary>缺调用身份（未登记入口、共享/折叠入口无法消歧、未解析间接调用）。</summary>
    MissingCallIdentity,
    /// <summary>缺位置（无法归类到统一位置的内存读写或地址）。</summary>
    MissingLocation,
    /// <summary>缺模板（未识别的运行时 helper 调用或运行时检查/分派惯用法）。</summary>
    MissingTemplate,
    /// <summary>证明失败（冲突、超过求精轮数上限、SSA/效果/下降核对未通过）。</summary>
    ProofFailure,
}

public static class HoleCategories
{
    public static string DisplayName(HoleCategory category) => category switch
    {
        HoleCategory.MissingFrontend => "缺前端",
        HoleCategory.MissingCallIdentity => "缺调用身份",
        HoleCategory.MissingLocation => "缺位置",
        HoleCategory.MissingTemplate => "缺模板",
        HoleCategory.ProofFailure => "证明失败",
        _ => "证明失败",
    };
}

/// <summary>内核记录的一条洞信息。</summary>
public sealed record HoleRecord(
    HoleCategory Category,
    ulong Address,
    string Reason,
    string? Rule = null,
    string? Detail = null);

/// <summary>应用器对单条事实的裁决状态（写入 rules.jsonl）。</summary>
public enum RuleDecisionStatus : byte
{
    Applied,
    Rejected,
    Conflict,
    Deferred,
    Deduplicated,
    NoOp,
}

/// <summary>求精循环中每条事实的审计记录，供 rules.jsonl 输出与门禁排查。</summary>
public sealed record RuleDecision(
    int Round,
    string CatalogId,
    string Family,
    string FactKind,
    ulong Address,
    string Site,
    RuleDecisionStatus Status,
    string? Reason,
    IReadOnlyList<string> InvolvedSites,
    IReadOnlyList<string> CheckedConditions);

/// <summary>
/// 跨轮次稳定的站点标识，用于在机器图 G 上定位目标及记住已拒绝的事实。
/// 句柄每轮重新分配，不能跨轮比较；此处以 G 上的 CallSite / Block 对象身份与语句定位为锚。
/// </summary>
public readonly record struct StableSiteKey
{
    public SiteKind Kind { get; }
    public CallSite? CallSite { get; }
    public Block? Block { get; }
    public ulong Address { get; }
    public int Ordinal { get; }
    public AccessKind AccessKind { get; }

    private StableSiteKey(SiteKind kind, CallSite? callSite, Block? block, ulong address, int ordinal, AccessKind accessKind)
    {
        Kind = kind;
        CallSite = callSite;
        Block = block;
        Address = address;
        Ordinal = ordinal;
        AccessKind = accessKind;
    }

    public static StableSiteKey ForCall(CallSite site, ulong address) =>
        new(SiteKind.Call, site, null, address, 0, default);

    public static StableSiteKey ForBranch(Block blockG, ulong branchAddress) =>
        new(SiteKind.Branch, null, blockG, branchAddress, 0, default);

    public static StableSiteKey ForAccess(Block blockG, ulong address, int ordinal, AccessKind accessKind) =>
        new(SiteKind.Access, null, blockG, address, ordinal, accessKind);

    public static StableSiteKey ForBlock(Block blockG) =>
        new(SiteKind.Block, null, blockG, blockG.Start, 0, default);

    public static StableSiteKey ForEffect(SiteKind innerKind, CallSite? callSite, Block? blockG, ulong address, int ordinal, AccessKind accessKind) =>
        new(innerKind, callSite, blockG, address, ordinal, accessKind);

    public bool Equals(StableSiteKey other) =>
        Kind == other.Kind
        && ReferenceEquals(CallSite, other.CallSite)
        && ReferenceEquals(Block, other.Block)
        && Address == other.Address
        && Ordinal == other.Ordinal
        && AccessKind == other.AccessKind;

    public override int GetHashCode() => HashCode.Combine(
        Kind,
        CallSite is null ? 0 : System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(CallSite),
        Block is null ? 0 : System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(Block),
        Address,
        Ordinal,
        AccessKind);

    public override string ToString() => Kind switch
    {
        SiteKind.Call => $"call@0x{Address:x}",
        SiteKind.Branch => $"br@{Block}:0x{Address:x}",
        SiteKind.Access => $"{(AccessKind == AccessKind.Read ? "rd" : "wr")}@{Block}:0x{Address:x}#{Ordinal}",
        SiteKind.Block => $"bb@{Block}",
        _ => $"site@0x{Address:x}",
    };
}

/// <summary>被应用器拒绝的事实指纹（跨轮记住，同一站点同一语义事实不再视作新事实）。</summary>
internal readonly record struct FactRejectionKey(StableSiteKey Site, string SemanticFingerprint);

/// <summary>单轮分析快照中的边记录，同时关联副本图与主图 G。</summary>
internal sealed record EdgeRecord(
    EdgeId Id,
    BlockId FromId,
    BlockId ToId,
    int SuccessorSlot,
    bool IsExceptional,
    Block FromCopy,
    Block ToCopy,
    Block FromG,
    Block ToG);

/// <summary>单轮分析快照中的调用记录，同时关联副本图与主图 G。</summary>
internal sealed record CallRecord(
    CallSiteId Id,
    BlockId BlockId,
    Call CopyCall,
    Block CopyBlock,
    int CopyStatementIndex,
    Call GraphCall,
    Block GraphBlock,
    int GraphStatementIndex,
    StableSiteKey StableKey);

/// <summary>单轮分析快照中的分支记录，同时关联副本图与主图 G。</summary>
internal sealed record BranchRecord(
    BranchSiteId Id,
    BlockId BlockId,
    Branch CopyBranch,
    Block CopyBlock,
    Branch GraphBranch,
    Block GraphBlock,
    EdgeId TrueEdge,
    EdgeId FalseEdge,
    StableSiteKey StableKey);

/// <summary>单轮分析快照中的内存访问记录（Store、OrderedAccess、ReadSym）。</summary>
internal sealed record AccessRecord(
    AccessSiteId Id,
    BlockId BlockId,
    AccessKind Kind,
    Block CopyBlock,
    Stmt CopyStatement,
    Block GraphBlock,
    ulong Address,
    int Ordinal,
    Sym AddressSym,
    int ByteWidth,
    Sym? ValueSym,
    bool IsOrdered,
    OrderedAccessKind OrderedKind,
    ReadSym? ReadSym,
    StableSiteKey StableKey);

/// <summary>单轮分析快照中的区域记录，同时锚定副本句柄与主图 G 的块集合。</summary>
internal sealed record RegionRecord(
    RegionId Id,
    RegionId ParentBranchRegion,
    RegionInfo Info,
    Block EntryBlockG,
    int EntryStmtIndexG,
    HashSet<Block> InteriorBlocksG,
    HashSet<Block> SharedTerminalBlocksG,
    bool IsWholeBranchRegion);

/// <summary>单轮分析快照中的区域效果记录，用于在应用器中核对 DeclaredEffect.Effect 句柄。</summary>
internal sealed record EffectRecord(
    EffectId Id,
    RegionId Region,
    RegionId ParentBranchRegion,
    RegionEffect Info,
    StableSiteKey StableKey);

/// <summary>
/// 按恢复器实例缓存的原生被调方未读输入证明（基于 <see cref="NativeInputs.Observe"/>）。
/// 不依赖旧 L2 内部状态；递归调用自身时保守返回未知（false）。
/// 纯无跨节点环的结果进入 <c>pureCache</c> 跨调用复用；涉及跨节点环的顶层结果仅进入 <c>rootCache</c> 供顶层命中，
/// 递归展开期间只使用本次根调用私有的临时 <c>local</c> 表并在结束或异常时清空，保证每个缓存项均等价于以自身为根从空缓存求值。
/// </summary>
internal sealed class CalleeInputOracle(ProgramFacts facts, IManagedAbi abi, FunctionLifter inputLifter)
{
    private readonly Dictionary<ulong, (NativeInputs.Observation Reads, HashSet<Storage>? GenericIdentities)> pureCache = [];
    private readonly Dictionary<ulong, (NativeInputs.Observation Reads, HashSet<Storage>? GenericIdentities)> rootCache = [];
    private readonly Dictionary<ulong, (NativeInputs.Observation Reads, HashSet<Storage>? GenericIdentities)> local = [];
    private readonly List<ulong> stack = [];
    private int assumedAt = int.MaxValue;
    private bool multiNodeCycle;
    private bool usedLocal;

    /// <summary>仅明确的直接托管调用可丢弃原生未读的捕获。泛型身份即使没有机器读取，托管调用仍需它选择实例。</summary>
    public bool UnusedArgument(Call call, Storage register) =>
        call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
        && Observe(target.Value) is var (reads, identities)
        && reads.MayRead(register) == false
        && identities?.Contains(register) != true;

    public bool UnusedInput(ulong entry, Storage register) =>
        Observe(entry).Reads.MayRead(register) == false;

    private (NativeInputs.Observation Reads, HashSet<Storage>? GenericIdentities) Observe(ulong entry)
    {
        if (pureCache.TryGetValue(entry, out var cached)) return cached;
        if (stack.Count == 0 && rootCache.TryGetValue(entry, out cached)) return cached;
        if (stack.Count > 0 && local.TryGetValue(entry, out cached))
        {
            usedLocal = true;
            return cached;
        }
        var position = stack.IndexOf(entry);
        if (position >= 0)
        {
            assumedAt = Math.Min(assumedAt, position);
            if (position < stack.Count - 1) multiNodeCycle = true;
            return default;
        }

        var depth = stack.Count;
        var savedAssumed = assumedAt;
        var savedMulti = multiNodeCycle;
        var savedLocal = usedLocal;
        assumedAt = int.MaxValue;
        multiNodeCycle = false;
        usedLocal = false;
        stack.Add(entry);
        var completed = false;
        (NativeInputs.Observation Reads, HashSet<Storage>? GenericIdentities) result = default;
        try
        {
            result = Compute(entry);
            completed = true;
        }
        finally
        {
            stack.RemoveAt(depth);
            var frameAssumed = assumedAt;
            var frameMulti = multiNodeCycle;
            var frameLocal = usedLocal;
            if (depth == 0) local.Clear();

            if (completed)
            {
                if (!frameLocal && !frameMulti && frameAssumed >= depth)
                    pureCache[entry] = result;
                else if (depth == 0)
                    rootCache[entry] = result;
                else
                    local[entry] = result;

                assumedAt = Math.Min(savedAssumed, frameAssumed < depth ? frameAssumed : int.MaxValue);
                multiNodeCycle = savedMulti || frameMulti;
                usedLocal = savedLocal || frameLocal;
            }
            else
            {
                assumedAt = savedAssumed;
                multiNodeCycle = savedMulti;
                usedLocal = savedLocal;
            }
        }
        return result;
    }

    private (NativeInputs.Observation Reads, HashSet<Storage>? GenericIdentities) Compute(ulong entry)
    {
        var methods = facts.Registrations.BodyMethodsAt(entry);
        if (methods.Length == 0 || inputLifter.Signature(entry) is null
            || methods.Any(m => m.TypeArguments.Concat(m.MethodArguments).Any(FieldLayouts.IsFullyShared)))
            return default;

        var signatures = methods.Select(m => abi.Classify(m, out _)).ToArray();
        if (signatures.Any(s => s is null))
            return default;

        var identities = methods.Zip(signatures)
            .Where(p => p.First.Method.GenericParameters.Count > 0 || p.First.Method.Owner.GenericParameters.Count > 0)
            .Select(p => p.Second!.MethodInfo?.Register).OfType<Storage>().ToHashSet();
        var genericIdentities = identities.Count > 0 ? identities : null;

        // 同地址的多个所有者取返回寄存器并集，不能把另一签名的返回输入误判为未用。
        var returned = signatures.SelectMany(s => s!.Return?.Pieces ?? []).Distinct()
            .Select(p => (Expr)new Read(p.Register, p.Width)).ToArray();
        var lifted = inputLifter.Lift(entry, returned.Length == 0 ? null : new Intrinsic("return", returned, 64), simplify: false);
        var reads = NativeInputs.Observe(lifted, facts.ImageContract.RuntimeLayout, UnusedArgument);
        if (methods.Length == 1 && identities.Count == 0 && signatures[0]!.MethodInfo is { } hidden
            && reads.MayRead(hidden.Register) == null && NativeInputs.UnreadBeforeIndirectExit(lifted, hidden.Register))
        {
            reads = reads with { Unobserved = (reads.Unobserved ?? new HashSet<Storage>()).Append(hidden.Register).ToHashSet() };
        }
        return (reads, genericIdentities);
    }
}

/// <summary>
/// 单轮分析快照的句柄双向索引：在不透明句柄（Kernel.Vocabulary）、副本分析图（copy）与主图（G）之间建立精确对应。
/// </summary>
internal sealed class AnalysisIndex
{
    private readonly List<Block> copyBlocks = [];
    private readonly List<Block> graphBlocks = [];
    private readonly Dictionary<Block, BlockId> copyBlockIds = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Block, BlockId> graphBlockIds = new(ReferenceEqualityComparer.Instance);

    private readonly List<EdgeRecord> edges = [];
    private readonly Dictionary<BlockId, List<EdgeId>> incomingEdges = [];
    private readonly Dictionary<BlockId, List<EdgeId>> outgoingEdges = [];

    private readonly List<CallRecord> calls = [];
    private readonly Dictionary<CallSite, CallRecord> callsBySite = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Call, CallRecord> callsByCopy = new(ReferenceEqualityComparer.Instance);

    private readonly List<BranchRecord> branches = [];
    private readonly Dictionary<BlockId, BranchRecord> branchByBlock = [];

    private readonly List<AccessRecord> accesses = [];
    private readonly Dictionary<ReadSym, AccessRecord> readSymAccesses = [];
    private readonly Dictionary<StableSiteKey, AccessRecord> accessesByKey = [];

    private readonly List<Sym> values = [];
    private readonly Dictionary<Sym, ValueId> valueIds = [];
    private readonly Dictionary<ValueId, List<Variable>> graphVariablesByValue = [];
    private readonly Dictionary<Variable, (Block BlockG, int StmtIndexG)> graphVarDefSites = [];

    private readonly List<RegionRecord> regions = [];
    private readonly List<EffectRecord> effects = [];
    private readonly Dictionary<RegionId, IReadOnlyList<RegionEffect>> effectsByRegion = [];

    private readonly List<Cell> cells = [];
    private readonly Dictionary<Cell, FrameCellId> cellIds = new(ReferenceEqualityComparer.Instance);

    private readonly List<ulong> metadataSlots = [];
    private readonly Dictionary<ulong, MetadataSlotId> metadataSlotIds = [];

    private readonly List<ulong> guardFlags = [];
    private readonly Dictionary<ulong, GuardFlagId> guardFlagIds = [];

    public IReadOnlyList<Block> CopyBlocks => copyBlocks;
    public IReadOnlyList<Block> GraphBlocks => graphBlocks;
    public IReadOnlyList<EdgeRecord> Edges => edges;
    public IReadOnlyList<CallRecord> Calls => calls;
    public IReadOnlyList<BranchRecord> Branches => branches;
    public IReadOnlyList<AccessRecord> Accesses => accesses;
    public IReadOnlyList<Cell> Cells => cells;

    public static AnalysisIndex Build(MachineFunction graphG, MachineFunction copy, MemoryLayout layout, ValueModel valueModel)
    {
        if (graphG.Blocks.Count != copy.Blocks.Count)
            throw new InvalidOperationException($"副本图与主图基本块数量不一致（copy={copy.Blocks.Count}, G={graphG.Blocks.Count}）");

        var index = new AnalysisIndex();

        // 1. 基本块 1-to-1 建表
        for (var i = 0; i < copy.Blocks.Count; i++)
        {
            var id = new BlockId(i);
            var cb = copy.Blocks[i];
            var gb = graphG.Blocks[i];
            index.copyBlocks.Add(cb);
            index.graphBlocks.Add(gb);
            index.copyBlockIds[cb] = id;
            index.graphBlockIds[gb] = id;
            index.incomingEdges[id] = [];
            index.outgoingEdges[id] = [];
        }

        // 2. 边表（保留正常边与异常边顺序）
        for (var i = 0; i < copy.Blocks.Count; i++)
        {
            var fromCopy = copy.Blocks[i];
            var fromG = graphG.Blocks[i];
            var fromId = new BlockId(i);
            for (var s = 0; s < fromCopy.Successors.Count; s++)
            {
                var toCopy = fromCopy.Successors[s];
                var toId = index.copyBlockIds[toCopy];
                var toG = index.graphBlocks[toId.Index];
                var isExceptional = fromCopy.Handler is not null && s == fromCopy.Successors.Count - 1;
                var edgeId = new EdgeId(index.edges.Count);
                var rec = new EdgeRecord(edgeId, fromId, toId, s, isExceptional, fromCopy, toCopy, fromG, toG);
                index.edges.Add(rec);
                index.outgoingEdges[fromId].Add(edgeId);
                index.incomingEdges[toId].Add(edgeId);
            }
        }

        // 3. 帧单元表
        foreach (var cell in layout.Cells)
        {
            var cid = new FrameCellId(index.cells.Count);
            index.cells.Add(cell);
            index.cellIds[cell] = cid;
        }

        // 4. 索引 G 上的 CallSite，供 O(1) 匹配
        var graphCalls = new Dictionary<CallSite, (Block Block, int Index, Call Call)>(ReferenceEqualityComparer.Instance);
        foreach (var gb in graphG.Blocks)
        {
            for (var s = 0; s < gb.Statements.Count; s++)
            {
                if (gb.Statements[s] is Call gc) graphCalls[gc.Site] = (gb, s, gc);
            }
        }

        // 5. 索引 G 中每个寄存器 SSA 变量的定义点与代表符号值（供 GraphMaterializer 在 G 上物化可用 Expr）
        foreach (var gb in graphG.Blocks)
        {
            for (var si = 0; si < gb.Statements.Count; si++)
            {
                var stmt = gb.Statements[si];
                foreach (var def in stmt.Definitions())
                {
                    index.graphVarDefSites.TryAdd(def, (gb, si));
                    if (def.Storage.Bank == Bank.Local) continue;
                    RegisterGraphVariable(index, valueModel.Of(def), def);
                }
                foreach (var input in stmt.Inputs())
                {
                    if (input.Version != 0 || input.Storage.Bank == Bank.Local) continue;
                    RegisterGraphVariable(index, valueModel.Of(input), input);
                }
            }
        }

        // 6. 调用、分支与内存访问站点
        for (var bi = 0; bi < copy.Blocks.Count; bi++)
        {
            var cb = copy.Blocks[bi];
            var gb = graphG.Blocks[bi];
            var blockId = new BlockId(bi);
            var writeOrdinals = new Dictionary<ulong, int>();
            var readOrdinals = new Dictionary<ulong, int>();

            for (var si = 0; si < cb.Statements.Count; si++)
            {
                var stmt = cb.Statements[si];
                if (stmt is Call cc && graphCalls.TryGetValue(cc.Site, out var gcall))
                {
                    var cid = new CallSiteId(index.calls.Count);
                    var rec = new CallRecord(cid, blockId, cc, cb, si, gcall.Call, gcall.Block, gcall.Index,
                        StableSiteKey.ForCall(cc.Site, gcall.Call.Address));
                    index.calls.Add(rec);
                    index.callsBySite[cc.Site] = rec;
                    index.callsByCopy[cc] = rec;
                }

                // 语句上的内存读取（ReadSym）
                foreach (var read in valueModel.ReadsAt(stmt))
                {
                    if (index.readSymAccesses.ContainsKey(read)) continue;
                    var ord = readOrdinals.GetValueOrDefault(stmt.Address);
                    readOrdinals[stmt.Address] = ord + 1;
                    var aid = new AccessSiteId(index.accesses.Count);
                    var arec = new AccessRecord(
                        aid,
                        blockId,
                        AccessKind.Read,
                        cb,
                        stmt,
                        gb,
                        stmt.Address,
                        ord,
                        SymTable.Resolve(read.Address),
                        read.Width / 8,
                        read,
                        read.Order != MemoryOrder.None,
                        read.Order != MemoryOrder.None ? OrderedAccessKind.Load : OrderedAccessKind.None,
                        read,
                        StableSiteKey.ForAccess(gb, stmt.Address, ord, AccessKind.Read));
                    index.accesses.Add(arec);
                    index.readSymAccesses[read] = arec;
                    index.accessesByKey.TryAdd(arec.StableKey, arec);
                    index.InternValue(read);
                }

                // 显式内存写入（未提升的 Store 或 OrderedAccess 写入）
                if (stmt is Store store)
                {
                    var ops = valueModel.Operands(store);
                    if (ops.Count >= 2)
                    {
                        var ord = writeOrdinals.GetValueOrDefault(store.Address);
                        writeOrdinals[store.Address] = ord + 1;
                        var aid = new AccessSiteId(index.accesses.Count);
                        var arec = new AccessRecord(
                            aid,
                            blockId,
                            AccessKind.Write,
                            cb,
                            store,
                            gb,
                            store.Address,
                            ord,
                            SymTable.Resolve(ops[0]),
                            store.Value.Width / 8,
                            SymTable.Resolve(ops[1]),
                            IsOrdered: false,
                            OrderedAccessKind.None,
                            ReadSym: null,
                            StableSiteKey.ForAccess(gb, store.Address, ord, AccessKind.Write));
                        index.accesses.Add(arec);
                        index.accessesByKey.TryAdd(arec.StableKey, arec);
                    }
                }
                else if (stmt is OrderedAccess ordered)
                {
                    var ops = valueModel.Operands(ordered);
                    if (ops.Count >= 1)
                    {
                        var isWrite = ordered.Stored is not null;
                        var dict = isWrite ? writeOrdinals : readOrdinals;
                        var ord = dict.GetValueOrDefault(ordered.Address);
                        dict[ordered.Address] = ord + 1;
                        var aid = new AccessSiteId(index.accesses.Count);
                        Sym? valSym = isWrite && ops.Count >= 2 ? SymTable.Resolve(ops[1])
                            : ordered.Defined is { } def ? valueModel.Of(def) : null;
                        var arec = new AccessRecord(
                            aid,
                            blockId,
                            isWrite ? AccessKind.Write : AccessKind.Read,
                            cb,
                            ordered,
                            gb,
                            ordered.Address,
                            ord,
                            SymTable.Resolve(ops[0]),
                            ordered.Width / 8,
                            valSym,
                            IsOrdered: true,
                            isWrite ? OrderedAccessKind.Store : OrderedAccessKind.Load,
                            ReadSym: null,
                            StableSiteKey.ForAccess(gb, ordered.Address, ord, isWrite ? AccessKind.Write : AccessKind.Read));
                        index.accesses.Add(arec);
                        index.accessesByKey.TryAdd(arec.StableKey, arec);
                    }
                }
            }

            if (cb.Statements.LastOrDefault() is Branch cbr && gb.Statements.LastOrDefault() is Branch gbr
                && cb.NormalSuccessorCount >= 2)
            {
                var outEdges = index.outgoingEdges[blockId];
                var trueEdge = outEdges[0];
                var falseEdge = outEdges[1];
                var brid = new BranchSiteId(index.branches.Count);
                var brec = new BranchRecord(brid, blockId, cbr, cb, gbr, gb, trueEdge, falseEdge,
                    StableSiteKey.ForBranch(gb, gbr.Address));
                index.branches.Add(brec);
                index.branchByBlock[blockId] = brec;
            }
        }

        return index;
    }

    public ValueId InternValue(Sym sym)
    {
        var resolved = SymTable.Resolve(sym);
        if (valueIds.TryGetValue(resolved, out var id)) return id;
        id = new ValueId(values.Count);
        values.Add(resolved);
        valueIds[resolved] = id;
        return id;
    }

    public MetadataSlotId InternMetadataSlot(ulong address)
    {
        if (metadataSlotIds.TryGetValue(address, out var id)) return id;
        id = new MetadataSlotId(metadataSlots.Count);
        metadataSlots.Add(address);
        metadataSlotIds[address] = id;
        return id;
    }

    public GuardFlagId InternGuardFlag(ulong address)
    {
        if (guardFlagIds.TryGetValue(address, out var id)) return id;
        id = new GuardFlagId(guardFlags.Count);
        guardFlags.Add(address);
        guardFlagIds[address] = id;
        return id;
    }

    private static void RegisterGraphVariable(AnalysisIndex index, Sym sym, Variable variable)
    {
        var cur = SymTable.Resolve(sym);
        for (var depth = 0; depth < 4; depth++)
        {
            var vid = index.InternValue(cur);
            index.AddGraphVariable(vid, variable);
            if (cur is ConcatSym { Parts: [var low, ..] } && low.Width > 0 && low.Width < variable.Width)
            {
                cur = SymTable.Resolve(low);
                continue;
            }
            if (cur is OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.ZeroExtend or ConvKind.SignExtend }, Args: [var inner] }
                && inner.Width > 0 && inner.Width < variable.Width)
            {
                cur = SymTable.Resolve(inner);
                continue;
            }
            break;
        }
    }

    private void AddGraphVariable(ValueId vid, Variable variable)
    {
        if (!graphVariablesByValue.TryGetValue(vid, out var list))
            graphVariablesByValue[vid] = list = [];
        if (!list.Contains(variable))
            list.Add(variable);
    }

    public RegionId AllocateRegionId()
    {
        var id = new RegionId(regions.Count);
        regions.Add(null!);
        return id;
    }

    public void RegisterRegion(RegionRecord record) => regions[record.Id.Index] = record;

    public EffectId AddEffect(RegionId region, RegionId parentBranchRegion, RegionEffect effect, StableSiteKey stableKey)
    {
        var id = new EffectId(effects.Count);
        var withId = effect with { Id = id };
        effects.Add(new EffectRecord(id, region, parentBranchRegion, withId, stableKey));
        return id;
    }

    public void SetRegionEffects(RegionId region, IReadOnlyList<RegionEffect> list) => effectsByRegion[region] = list;
    public bool TryGetRegionEffects(RegionId region, out IReadOnlyList<RegionEffect> list) => effectsByRegion.TryGetValue(region, out list!);

    public bool TryGetBlockId(Block copyBlock, out BlockId id) => copyBlockIds.TryGetValue(copyBlock, out id);
    public bool TryGetGraphBlockId(Block graphBlock, out BlockId id) => graphBlockIds.TryGetValue(graphBlock, out id);
    public bool IsValid(BlockId id) => id.IsValid && id.Index < copyBlocks.Count;
    public bool IsValid(EdgeId id) => id.IsValid && id.Index < edges.Count;
    public bool IsValid(ValueId id) => id.IsValid && id.Index < values.Count;
    public bool IsValid(CallSiteId id) => id.IsValid && id.Index < calls.Count;
    public bool IsValid(BranchSiteId id) => id.IsValid && id.Index < branches.Count;
    public bool IsValid(AccessSiteId id) => id.IsValid && id.Index < accesses.Count;
    public bool IsValid(FrameCellId id) => id.IsValid && id.Index < cells.Count;
    public bool IsValid(RegionId id) => id.IsValid && id.Index < regions.Count && regions[id.Index] is not null;
    public bool IsValid(EffectId id) => id.IsValid && id.Index < effects.Count;

    public Block CopyBlock(BlockId id) => copyBlocks[id.Index];
    public Block GraphBlock(BlockId id) => graphBlocks[id.Index];
    public EdgeRecord Edge(EdgeId id) => edges[id.Index];
    public Sym Value(ValueId id) => values[id.Index];
    public CallRecord Call(CallSiteId id) => calls[id.Index];
    public BranchRecord Branch(BranchSiteId id) => branches[id.Index];
    public AccessRecord Access(AccessSiteId id) => accesses[id.Index];
    public Cell Cell(FrameCellId id) => cells[id.Index];
    public RegionRecord Region(RegionId id) => regions[id.Index];
    public EffectRecord Effect(EffectId id) => effects[id.Index];

    public FrameCellId? FindCellId(Cell cell) => cellIds.TryGetValue(cell, out var id) ? id : null;
    public BranchRecord? BranchIn(BlockId block) => branchByBlock.TryGetValue(block, out var rec) ? rec : null;
    public IReadOnlyList<EdgeId> IncomingEdges(BlockId block) => incomingEdges[block];
    public IReadOnlyList<EdgeId> OutgoingEdges(BlockId block) => outgoingEdges[block];
    public CallRecord? FindCall(Call copyCall) => callsByCopy.TryGetValue(copyCall, out var rec) ? rec : null;
    public CallRecord? FindCallBySite(CallSite site) => callsBySite.TryGetValue(site, out var rec) ? rec : null;
    public AccessRecord? FindReadAccess(ReadSym read) => readSymAccesses.TryGetValue(read, out var rec) ? rec : null;
    public AccessRecord? FindAccessByKey(StableSiteKey key) => accessesByKey.TryGetValue(key, out var rec) ? rec : null;
    public Variable? TryGraphVariable(ValueId id) => graphVariablesByValue.TryGetValue(id, out var list) && list.Count > 0 ? list[0] : null;
    public IReadOnlyList<Variable> GraphVariablesFor(Sym sym) =>
        valueIds.TryGetValue(SymTable.Resolve(sym), out var vid) && graphVariablesByValue.TryGetValue(vid, out var list)
            ? list : [];
    public bool TryGraphVarDefinition(Variable variable, out Block blockG, out int stmtIndexG)
    {
        if (graphVarDefSites.TryGetValue(variable, out var site))
        {
            blockG = site.BlockG;
            stmtIndexG = site.StmtIndexG;
            return true;
        }
        blockG = null!;
        stmtIndexG = -1;
        return false;
    }

    public bool TryStableKey(SiteRef site, out StableSiteKey key, out ulong address)
    {
        switch (site.Kind)
        {
            case SiteKind.Call when site.AsCall is { } cid && IsValid(cid):
                var c = Call(cid);
                key = c.StableKey;
                address = c.GraphCall.Address;
                return true;
            case SiteKind.Branch when site.AsBranch is { } bid && IsValid(bid):
                var b = Branch(bid);
                key = b.StableKey;
                address = b.GraphBranch.Address;
                return true;
            case SiteKind.Access when site.AsAccess is { } aid && IsValid(aid):
                var a = Access(aid);
                key = a.StableKey;
                address = a.Address;
                return true;
            case SiteKind.Block when site.AsBlock is { } blkid && IsValid(blkid):
                var gb = GraphBlock(blkid);
                key = StableSiteKey.ForBlock(gb);
                address = gb.Start;
                return true;
            default:
                key = default;
                address = 0;
                return false;
        }
    }
}

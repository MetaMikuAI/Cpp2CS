using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Effects;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Kernel.Spine;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// 单轮只读分析的完整产物（设计图纸 6.1 的分析 A）。
/// 全部模型均在 G 的独立副本 Copy 上运行，主图 G 绝不被分析改动。
/// </summary>
internal sealed class AnalysisSnapshot
{
    public required MachineFunction GraphG { get; init; }
    public required MachineFunction Copy { get; init; }
    public required MethodRef Method { get; init; }
    public required ulong Entry { get; init; }
    public required MachineSignature Signature { get; init; }
    public required MethodEnvironment Environment { get; init; }
    public required MemoryLayout Layout { get; init; }
    public required ValueModel Values { get; init; }
    public required TypeOracle Types { get; init; }
    public required TypeUsePlan TypeUses { get; init; }
    public required Dominators DominatorsG { get; init; }
    public required Dominators DominatorsCopy { get; init; }
    public required AnalysisIndex Index { get; init; }
    internal RepeatedBranchProof RepeatedBranches { get; } = new();
    public required ProgramFacts Facts { get; init; }
    public required IManagedAbi Abi { get; init; }
    public required CallShapes Shapes { get; init; }
    public required IReadOnlyDictionary<(Block BlockG, int StmtIndexG), Cell?> UnescapedFrameStores { get; init; }

    public MethodAnalysis ToMethodAnalysis() => new(Method, Entry, Signature, Copy, Layout, Values) { Environment = Environment };
}

/// <summary>
/// 在主图 G 的副本上依次运行内存提升 → 符号值 → 类型分析（设计图纸 6.2）。
/// 保证主图 G 在分析阶段完全只读。
/// </summary>
internal static class AnalysisRunner
{
    public static RecoveryResult<AnalysisSnapshot> Run(
        MachineFunction graphG,
        MethodRef method,
        MachineSignature signature,
        CallShapes shapes,
        ManagedTypes types,
        ProgramFacts facts,
        IManagedAbi abi,
        ICallModel calls,
        Storage stackPointer,
        Func<ReadSym, bool>? isNonNullAt = null)
    {
        var copy = graphG.Copy();
        var environment = new MethodEnvironment(method, signature, shapes);
        if (!MemoryPromotion.Run(copy, signature, environment.Shape, abi, calls, stackPointer)
            .TryGet(out var layout, out var memoryFailure))
            return memoryFailure;

        environment.Layout = layout;
        var values = ValueModel.Build(copy, environment);
        var oracle = new TypeOracle(types, facts, method, environment.Shape, values, layout);
        var analysis = new MethodAnalysis(method, graphG.Entry, signature, copy, layout, values) { Environment = environment };
        var nonNullFacts = isNonNullAt is null ? new NonNullFacts(values, oracle) : null;
        Func<ReadSym, bool> nonNullCheck = isNonNullAt ?? (read =>
        {
            var block = values.BlockOf(read.Site);
            var idx = block.Statements.IndexOf(read.Site);
            return idx >= 0 && nonNullFacts!.At(block, idx).Contains(SymTable.Resolve(read.Address));
        });
        var typeUsePlan = new TypeUseAnalysis(analysis, oracle, nonNullCheck).Run();

        var dominatorsG = Dominators.Compute(graphG);
        var dominatorsCopy = Dominators.Compute(copy);
        var index = AnalysisIndex.Build(graphG, copy, layout, values);
        var unescapedStores = ComputeUnescapedFrameStores(graphG, copy, layout, environment.Shape, abi);

        return new AnalysisSnapshot
        {
            GraphG = graphG,
            Copy = copy,
            Method = method,
            Entry = graphG.Entry,
            Signature = signature,
            Environment = environment,
            Layout = layout,
            Values = values,
            Types = oracle,
            TypeUses = typeUsePlan,
            DominatorsG = dominatorsG,
            DominatorsCopy = dominatorsCopy,
            Index = index,
            Facts = facts,
            Abi = abi,
            Shapes = shapes,
            UnescapedFrameStores = unescapedStores,
        };
    }

    /// <summary>
    /// 确定主图 G 中哪些 Store 在副本上被内存提升或帧转发证明为“不逃逸帧单元写入”。
    /// 供应用器按设计图纸 6.3 区分不逃逸帧写入（不算区域效果）与逃逸帧/堆/全局写入（计入效果）。
    /// </summary>
    private static Dictionary<(Block BlockG, int StmtIndexG), Cell?> ComputeUnescapedFrameStores(
        MachineFunction graphG,
        MachineFunction copy,
        MemoryLayout layout,
        Func<Call, CallShape> shapes,
        IManagedAbi abi)
    {
        var result = new Dictionary<(Block, int), Cell?>();
        FrameModel? frameG = null;

        for (var bi = 0; bi < graphG.Blocks.Count; bi++)
        {
            var gb = graphG.Blocks[bi];
            var cb = copy.Blocks[bi];

            var remainingCounts = new Dictionary<ulong, int>();
            foreach (var s in cb.Statements)
                if (s is Store st) remainingCounts[st.Address] = remainingCounts.GetValueOrDefault(st.Address) + 1;

            var graphCounts = new Dictionary<ulong, int>();
            foreach (var s in gb.Statements)
                if (s is Store st) graphCounts[st.Address] = graphCounts.GetValueOrDefault(st.Address) + 1;

            for (var si = 0; si < gb.Statements.Count; si++)
            {
                if (gb.Statements[si] is not Store store) continue;
                var rem = remainingCounts.GetValueOrDefault(store.Address);
                var total = graphCounts[store.Address];
                if (rem == total) continue;

                // 同一条机器指令可能产生多条 Store（如双字存储）；若全被提升/消除则整组为不逃逸帧写，
                // 若部分保留则用 FrameModel 逐条查该 Store 对应的槽位是否属于已提升帧单元或死私有帧槽。
                frameG ??= new FrameModel(graphG, new CallMemoryEffects(shapes, abi, settled: true));
                var slot = frameG.Slot(store.Target);
                var size = Math.Max(1, store.Value.Width / 8);
                Cell? cell = slot is { } offset ? layout.Find(LocalSpace.Frame, offset, size) : null;
                if (rem == 0)
                {
                    result[(gb, si)] = cell is { Promoted: true } ? cell : null;
                }
                else if (cell is { Promoted: true })
                {
                    result[(gb, si)] = cell;
                }
                else if (slot is not null && frameG.ContainsAllocatedLocal(slot.Value, size) && frameG.Unobserved(slot.Value, size))
                {
                    result[(gb, si)] = null;
                }
            }
        }
        return result;
    }
}

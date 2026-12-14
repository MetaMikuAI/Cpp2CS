using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Machine.Lifting;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>一个函数的机器层提升结果：寄存器 SSA 形式的控制流图，以及构建过程中的问题。</summary>
public sealed record LiftedFunction(MachineFunction Function, IReadOnlyList<string> Errors)
{
    public bool Succeeded => Errors.Count == 0;
}

/// <summary>
/// 单个函数的机器层提升：CFG → 寄存器 SSA → 传播 ⇄ 常量内存折叠。
/// 常量内存：只经重定位写入、加载后为只读的指针槽读出的是重定位目标；
/// 不可写、不可执行、无重定位的只读数据节读出的是文件中的字节。
/// 实例不是线程安全的（CFG 构建器缓存不返回判定），并行时每个线程各用一个。
/// </summary>
public sealed class FunctionLifter
{
    private readonly ILiftingFacts facts;
    private readonly CfgBuilder cfg;
    private readonly ICallModel calls;

    public FunctionLifter(IInstructionLifter machine, ILiftingFacts facts, ICallModel? calls = null)
    {
        Machine = machine;
        this.facts = facts;
        cfg = new CfgBuilder(machine, facts.Code);
        this.calls = calls ?? facts.CallModel;
    }

    /// <summary>恢复方法体（帧内存交给恢复层时）把没有登记入口的直接调用目标展开回调用方；事实层的分析只看函数本身，不展开。</summary>
    public bool InlinesClosures { get; init; }

    /// <summary>在寄存器 SSA 传播完成后执行机器层异常归一（W7），将原生异常机制译为平台无关入口值与四种显式出口。</summary>
    public bool NormalizesExceptions { get; init; }

    private readonly Dictionary<ulong, bool> inlineable = [];
    // 可行性门槛：防大型函数造成代码膨胀或控制流块数爆炸。
    private const ulong MaxInlineBytes = 768;
    private const int MaxInlineBlocks = 48;

    public CallSignature? Signature(ulong target) => facts.Signature(target);

    /// <summary>
    /// 按代码对象身份判定可否展开：目标是代码目录中某个托管/运行时区函数的精确起点，
    /// 既不是登记的托管方法、也不是已知辅助函数、导入或栈探测桩，也不是共享字段写模板。
    /// 形态条件仅作可行性门槛：自有异常表、超限体积/块数、CFG 问题、不透明语句、内存屏障与部分保留寄存器写入均不展开。
    /// </summary>
    private bool CanInlineTarget(ulong target)
    {
        if (inlineable.TryGetValue(target, out var known)) return known;
        inlineable[target] = false;
        return inlineable[target] = CheckInlineTarget(target);
    }

    private bool CheckInlineTarget(ulong target)
    {
        if (facts.Code.At(target) is not { } range || range.Start != target) return false;
        if (range.Region is not (CodeRegion.Managed or CodeRegion.Runtime) || range.Import is not null) return false;
        if (facts.HasKnownCallIdentity(target) || Machine.StackGuard.IsStackProbe(target) || facts.IsSharedFieldWriteTemplate(target)) return false;
        if (range.HasExceptionRegions || range.ExceptionHandler is not null) return false;
        if (range.Size > MaxInlineBytes) return false;
        var callee = cfg.Build(target);
        EliminateConstantStackProbes(callee, Machine.StackGuard, Machine.Convention.StackPointer);
        if (callee.Problems.Count > 0 || callee.Blocks.Count > MaxInlineBlocks) return false;
        foreach (var block in callee.Blocks)
            foreach (var stmt in block.Statements)
            {
                if (stmt is Opaque or Fence) return false;
                if (stmt.RegisterWrite is { } write && Machine.Convention.LowHalfPreserved.Contains(write)) return false;
            }
        return true;
    }

    /// <summary>是否做帧槽提升（默认是）；环境变量 CPP2CS_FRAME_SLOTS=off 时关闭，用于对比与排查。</summary>
    public bool PromoteFrameSlots => facts.PromoteFrameSlots;

    public IInstructionLifter Machine { get; }
    public ICallModel Calls => calls;
    public NoReturnOracle NoReturn => cfg.NoReturn;

    /// <summary>returnValue 为函数自身返回值所在的寄存器读取（按签名）；为 null 时返回语句不读取任何值，返回值的计算会作为死定义删去。</summary>
    public LiftedFunction Lift(ulong entry, Expr? returnValue = null, bool simplify = true) => Lift(entry, returnValue, null, simplify, PromoteFrameSlots);

    /// <summary>returnPieces 为聚合返回值各片所在的寄存器读取；promoteFrameSlots 为 false 时帧内存原样保留给恢复层的内存模型。</summary>
    public LiftedFunction Lift(ulong entry, Expr? returnValue, ReturnPiece[]? returnPieces, bool simplify, bool promoteFrameSlots) =>
        Lift(ControlFlow(entry), returnValue, returnPieces, simplify, promoteFrameSlots);

    public MachineFunction ControlFlow(ulong entry) => cfg.Build(entry);

    public LiftedFunction Lift(MachineFunction function, Expr? returnValue, ReturnPiece[]? returnPieces, bool simplify, bool promoteFrameSlots)
    {
        EliminateConstantStackProbes(function, Machine.StackGuard, Machine.Convention.StackPointer);
        if (InlinesClosures && !promoteFrameSlots)
            new ClosureInlining(cfg, CanInlineTarget, Machine.Convention, Machine.ImageContract.DataLayout, Machine.StackGuard).Run(function);
        var errors = Lowering.BuildRegisters(function, Machine.Convention, calls, out var dominators, returnValue, returnPieces);
        if (errors.Count > 0) return new(function, errors.Select(e => "构建: " + e).ToList());
        // 参数使用证明需要原始 SSA，不能先删除未使用的读取或简化分支。
        if (!simplify) return new(function, errors);
        do Propagate.Run(function, dominators);
        while (FoldConstantMemory(function));
        // 帧槽提升：不逃逸的标量栈槽成为存储单元，只对栈槽再构建一次 SSA（FrameSlotPromotion 的条件）。
        if (promoteFrameSlots && FrameSlotPromotion.Run(function) > 0)
        {
            SsaBuilder.Build(function, dominators, s => s.Bank == Bank.Stack, calls, Machine.Convention.StackPointer);
            do Propagate.Run(function, dominators);
            while (FoldConstantMemory(function));
        }
        var verify = SsaCheck.Verify(function, dominators);
        if (verify.Count == 0 && NormalizesExceptions && !promoteFrameSlots)
            ExceptionNormalization.Run(function, Machine, facts);
        return new(function, verify);
    }

    /// <summary>常量地址上的读取若来自常量内存则替换为常量。返回是否有替换。</summary>
    private bool FoldConstantMemory(MachineFunction function)
    {
        var changed = false;
        Expr? Fold1(Expr e)
        {
            if (e is not Load { Address: Const address } load || ConstantAt(address.Value, load.Width) is not { } value) return null;
            changed = true;
            return Expr.C(value, load.Width);
        }
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var stmt = block.Statements[i];
                if (!ExprMap.Operands(stmt).SelectMany(ExprMap.Walk).Any(e => e is Load { Address: Const })) continue;
                block.Statements[i] = ExprMap.MapOperands(stmt, e => Ir.Fold.Simplify(ExprMap.Map(e, Fold1)));
            }
        return changed;
    }

    /// <summary>
    /// 按 W9 栈帧探测契约消去常量大小的大栈帧探测调用：
    /// 仅当调用前承载帧大小的寄存器在同一基本块中确定为正整数常量，且紧随其后即为 sp = sp - sizeReg 的帧分配时，
    /// 将探测调用替换为 Nop（不产生调用事件）；动态栈分配保持原调用留洞。
    /// </summary>
    internal static void EliminateConstantStackProbes(MachineFunction function, IStackGuardContract stackGuard, Storage stackPointer)
    {
        if (stackGuard.StackProbeSizeRegister is not { } sizeReg)
            return;
        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Kind: CallKind.Direct, Op: null, Target: Const target } call)
                    continue;
                if (!HasConstantSizeBefore(block, i, sizeReg))
                    continue;
                if (!IsFollowedByStackSubtract(block, i, stackPointer, sizeReg))
                    continue;
                if (!stackGuard.IsStackProbe(target.Value))
                    continue;
                block.Statements[i] = new Nop(call.Address, "stack probe");
            }
        }
    }

    private static bool HasConstantSizeBefore(Block block, int callIndex, Storage sizeReg)
    {
        for (var j = callIndex - 1; j >= 0; j--)
        {
            switch (block.Statements[j])
            {
                case Call:
                    return false;
                case Assign assign when assign.Target == sizeReg:
                    var simplified = Ir.Fold.Simplify(assign.Value);
                    return simplified is Const { Value: > 0 and <= 0x1000_0000 };
            }
        }
        return false;
    }

    private static bool IsFollowedByStackSubtract(Block block, int callIndex, Storage stackPointer, Storage sizeReg)
    {
        var searchBlock = block;
        var startIndex = callIndex + 1;
        if (startIndex >= block.Statements.Count)
        {
            if (block.NormalSuccessorCount != 1) return false;
            var succ = block.Successors[0];
            if (succ.Predecessors.Count != 1) return false;
            searchBlock = succ;
            startIndex = 0;
        }

        ulong? subAddr = null;
        var temps = new Dictionary<Storage, Expr>();
        for (var j = startIndex; j < searchBlock.Statements.Count; j++)
        {
            var stmt = searchBlock.Statements[j];
            if (stmt is Nop) continue;
            if (subAddr is not null && stmt.Address != subAddr.Value)
                return false;
            subAddr ??= stmt.Address;
            if (stmt is not Assign assign)
                return false;
            if (assign.Target.Bank == Bank.Temp)
            {
                temps[assign.Target] = SubstituteTemps(assign.Value, temps);
                continue;
            }
            if (assign.Target == stackPointer)
            {
                var rhs = SubstituteTemps(assign.Value, temps);
                return rhs is Binary { Op: BinOp.Sub, Left: Read { Storage: var lhs }, Right: Read { Storage: var rhsReg } }
                    && lhs == stackPointer && rhsReg == sizeReg;
            }
            if (assign.Target.Bank != Bank.Flags)
                return false;
        }
        return false;
    }

    private static Expr SubstituteTemps(Expr expr, Dictionary<Storage, Expr> temps) =>
        temps.Count == 0 ? expr : ExprMap.Map(expr, e => e is Read r && temps.TryGetValue(r.Storage, out var val) ? val : null);

    /// <summary>常量内存 address 处 width 位的值；不是常量内存返回 null。</summary>
    public ulong? ConstantAt(ulong address, int width) => Machine.ImageContract.ConstantAt(address, width);
}

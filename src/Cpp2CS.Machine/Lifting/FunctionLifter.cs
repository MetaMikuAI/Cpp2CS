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

    /// <summary>恢复方法体（帧内存交给恢复层时）把外提的闭包函数展开回调用方；事实层的分析只看函数本身，不展开。</summary>
    public bool InlinesClosures { get; init; }

    private readonly Dictionary<ulong, bool> closures = [];
    private readonly Dictionary<ulong, bool> outlined = [];
    private const int OutlinedHelperBytes = 96;

    private bool IsClosure(ulong target)
    {
        if (closures.TryGetValue(target, out var known)) return known;
        closures[target] = false;
        return closures[target] = ClosureShape(target);
    }

    private bool IsOutlinedHelper(ulong target)
    {
        if (outlined.TryGetValue(target, out var known)) return known;
        return outlined[target] = OutlinedHelperShape(target);
    }

    public CallSignature? Signature(ulong target) => facts.Signature(target);

    private bool OutlinedHelperShape(ulong target)
    {
        if (facts.Code.RegionOf(target) is not (CodeRegion.Managed or CodeRegion.Runtime) || facts.HasKnownCallIdentity(target)
            || facts.Code.At(target) is not { ExceptionRegions.Length: 0, Size: <= OutlinedHelperBytes } range || range.Start != target
            || facts.IsSharedFieldWriteTemplate(target)) return false;
        if (Machine.HasGlobalDataReference(range.Start, range.End)) return false;
        var inner = cfg.Build(target);
        if (!CanInline(inner)) return false;
        var called = inner.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        return called.Length > 0 && called.All(c => c.Target is Const callee && facts.Helpers.At(callee.Value)?.Kind
            is HelperKind.WriteBarrier or HelperKind.IsInst or HelperKind.Throw or HelperKind.GetException or HelperKind.Raise);
    }

    private bool ClosureShape(ulong target)
    {
        if (facts.Code.RegionOf(target) is not (CodeRegion.Managed or CodeRegion.Runtime) || facts.HasKnownCallIdentity(target)
            || facts.Code.At(target) is not { } range || range.Start != target) return false;
        if (!CanInline(cfg.Build(target))) return false;
        var lifted = Lift(target);
        if (!lifted.Succeeded) return false;
        var convention = Machine.Convention;
        var first = convention.IntegerArguments[0];
        var others = convention.IntegerArguments.Skip(1).Concat(convention.FloatArguments).ToHashSet();
        static Storage? Input(Expr value) => value switch
        {
            Entry entry => entry.Storage,
            Use { Variable: { Version: 0 } variable } => variable.Storage,
            _ => null,
        };
        bool IsBase(Expr value) => Input(value) == first || value is Binary { Op: BinOp.Add, Right: Const } offset && Input(offset.Left) == first;
        var bases = 0;
        var inputs = 0;
        foreach (var block in lifted.Function.Blocks)
            foreach (var statement in block.Statements)
            {
                if (statement is Store store && IsBase(store.Target)) bases++;
                foreach (var node in ExprMap.Operands(statement).SelectMany(ExprMap.Walk))
                {
                    if (node is Load load && IsBase(load.Address)) bases++;
                    if (Input(node) is not { } input) continue;
                    if (others.Contains(input)) return false;
                    if (input == first) inputs++;
                }
            }
        return inputs > 0 && inputs == bases;
    }

    public bool PromoteFrameSlots => facts.PromoteFrameSlots;

    private bool CanInline(MachineFunction callee) => callee.Problems.Count == 0 && !callee.Blocks
        .SelectMany(b => b.Statements).OfType<Assign>().Any(a => Machine.Convention.LowHalfPreserved.Contains(a.Target));

    public IInstructionLifter Machine { get; }
    public ICallModel Calls => calls;
    public NoReturnOracle NoReturn => cfg.NoReturn;

    public LiftedFunction Lift(ulong entry, Expr? returnValue = null, bool simplify = true) => Lift(entry, returnValue, null, simplify, PromoteFrameSlots);

    public LiftedFunction Lift(ulong entry, Expr? returnValue, ReturnPiece[]? returnPieces, bool simplify, bool promoteFrameSlots) =>
        Lift(ControlFlow(entry), returnValue, returnPieces, simplify, promoteFrameSlots);

    public MachineFunction ControlFlow(ulong entry) => cfg.Build(entry);

    public LiftedFunction Lift(MachineFunction function, Expr? returnValue, ReturnPiece[]? returnPieces, bool simplify, bool promoteFrameSlots)
    {
        if (InlinesClosures && !promoteFrameSlots) new ClosureInlining(cfg, IsClosure, IsOutlinedHelper, Machine.Convention).Run(function);
        var errors = Lowering.BuildRegisters(function, Machine.Convention, calls, out var dominators, returnValue, returnPieces);
        if (errors.Count > 0) return new(function, errors.Select(e => "构建: " + e).ToList());
        if (!simplify) return new(function, errors);
        do Propagate.Run(function, dominators);
        while (FoldConstantMemory(function));
        if (promoteFrameSlots && FrameSlotPromotion.Run(function) > 0)
        {
            SsaBuilder.Build(function, dominators, s => s.Bank == Bank.Stack, calls, Machine.Convention.StackPointer);
            do Propagate.Run(function, dominators);
            while (FoldConstantMemory(function));
        }
        return new(function, SsaCheck.Verify(function, dominators));
    }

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

    public ulong? ConstantAt(ulong address, int width) => Machine.ImageContract.ConstantAt(address, width);
}

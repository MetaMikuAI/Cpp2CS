using System.Buffers.Binary;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Image;
using Cpp2CS.Ir;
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
/// 常量内存：.got 项（只经重定位写入，加载后由 RELRO 设为只读）读出的是重定位目标；
/// 不可写、不可执行、无重定位的节（.rodata 等）读出的是文件中的字节。
/// 实例不是线程安全的（CFG 构建器缓存不返回判定），并行时每个线程各用一个。
/// </summary>
public sealed class FunctionLifter
{
    private readonly IFunctionFacts facts;
    private readonly CfgBuilder cfg;
    private readonly ICallModel calls;
    private readonly FactsCallModel knownCalls;
    private readonly ImageSection? got;
    private readonly ImageSection[] constant;
    private readonly HashSet<Storage> calleeSaved;
    private readonly HashSet<Storage> preservedVectors;

    public FunctionLifter(IFunctionFacts facts, ICallModel? calls = null)
    {
        this.facts = facts;
        Machine = facts.Machine;
        calleeSaved = Machine.Convention.PreservedIntegers.ToHashSet();
        preservedVectors = Machine.Convention.PreservedVectors.ToHashSet();
        cfg = new CfgBuilder(Machine, facts.Code);
        knownCalls = new FactsCallModel(facts, Machine.Convention);
        this.calls = calls ?? knownCalls;
        var image = facts.Image;
        got = image.Section(".got");
        constant = image.Sections.Where(s => (s.Flags & 1) == 0 && !s.Executable && s.Type == 1 /* SHT_PROGBITS */ && s.Name != ".got").ToArray();
    }

    /// <summary>恢复方法体（帧内存交给恢复层时）把外提的闭包函数展开回调用方；事实层的分析只看函数本身，不展开。</summary>
    public bool InlinesClosures { get; init; }

    private readonly Dictionary<ulong, bool> closures = [];
    private readonly Dictionary<ulong, bool> cyclicClosures = [];
    private readonly List<ulong> closureStack = [];
    private bool closureCycle;
    private readonly Dictionary<ulong, bool> outlined = [];
    private readonly HashSet<ulong> outlinedActive = [];
    private readonly Dictionary<ulong, bool> smallHelpers = [];
    private readonly Dictionary<ulong, bool> empty = [];
    private readonly Dictionary<ulong, HashSet<Storage>?> nativeReads = [];
    private const int SmallHelperBytes = 96;
    private const int SmallHelperMaxDepth = 3;
    private const int OutlinedHelperBytes = 256;

    /// <summary>
    /// 闭包函数：没有任何元数据或运行时依据的函数，入口只读第一个实参，而且只把它当作基址访问内存。
    /// 带额外实参的（如共享泛型的 MethodInfo）是普通方法，不算。
    /// 判定途中遇到正在判定的目标时按非闭包返回且不写入普通缓存，避免环路结果取决于判定入口。
    /// </summary>
    private bool IsClosure(ulong target)
    {
        if (closures.TryGetValue(target, out var known)) return known;
        if (closureStack.Count == 0 && cyclicClosures.TryGetValue(target, out known)) return known;
        if (closureStack.IndexOf(target) >= 0)
        {
            closureCycle = true;
            return false;
        }
        var depth = closureStack.Count;
        closureStack.Add(target);
        var result = ClosureShape(target);
        closureStack.RemoveAt(depth);
        if (!closureCycle) closures[target] = result;
        else if (depth == 0) cyclicClosures[target] = result;
        if (depth == 0) closureCycle = false;
        return result;
    }

    /// <summary>
    /// codegen 内联成员函数的外提副本：没有任何元数据或运行时依据，不引用元数据或全局数据，很小，
    /// 其中的调用只有这类函数会用到的几种（<see cref="Member"/>）。真正的托管方法即使未注册也要读元数据槽或调用其他方法，不符合这个形态。
    /// 架构前端已经认出的写字段模板由 L2 按字段地址展开，不在这里处理。
    /// </summary>
    private bool IsOutlinedHelper(ulong target)
    {
        if (outlined.TryGetValue(target, out var known)) return known;
        if (OutlinedHelperShape(target)) return outlined[target] = true;
        var active = new HashSet<ulong>();
        var sawCycle = false;
        var small = IsExpandableSmallHelper(target, 0, active, ref sawCycle);
        if (!sawCycle) outlined[target] = small;
        return small;
    }

    /// <summary>
    /// 未内联的小型运行时辅助函数展开判定：
    /// 不在托管登记表/已知 helper/内部调用实现中，无异常区与全局数据引用，
    /// 大小不超过 <see cref="SmallHelperBytes"/>、无循环/间接跳转/间接调用/未知指令/原子访问/向量被调者保存寄存器写入，
    /// 且内部直接或尾调用均为已知 helper、已登记目标或深度不超过 <see cref="SmallHelperMaxDepth"/> 的无环同类小函数。
    /// </summary>
    private bool IsExpandableSmallHelper(ulong target, int depth, HashSet<ulong> active, ref bool sawCycle)
    {
        if (depth > SmallHelperMaxDepth) return false;
        if (!active.Add(target))
        {
            sawCycle = true;
            return false;
        }
        try
        {
            if (depth == 0 && smallHelpers.TryGetValue(target, out var cached)) return cached;
            var result = CheckSmallHelper(target, depth, active, ref sawCycle);
            if (depth == 0 && !sawCycle) smallHelpers[target] = result;
            return result;
        }
        finally { active.Remove(target); }
    }

    private bool CheckSmallHelper(ulong target, int depth, HashSet<ulong> active, ref bool sawCycle)
    {
        // 公开导出里也有这样的小函数（如取一个标志位的 il2cpp_class_is_valuetype），生成代码在别处把它写在体内；它自己不调用别的函数时才算。
        var exported = facts.HelperKindAt(target) is HelperKind.Export;
        if (facts.Code.RegionOf(target) is not CodeRegion.Runtime
            || facts.IsInternalCallImplementation(target)
            || facts.HelperKindAt(target) is not (HelperKind.Unknown or HelperKind.Export)
            || knownCalls.Signature(target) is not null
            || facts.Code.At(target) is not { Size: <= SmallHelperBytes } range || range.Start != target
            || facts.Exceptions.HasExceptions(range)
            || facts.SharedFieldTemplateWidth(target) != 0) return false;
        if (Machine.HasGlobalDataReference(range.Start, range.End)) return false;

        var inner = cfg.Build(target);
        if (inner.Problems.Count > 0 || inner.UnresolvedIndirectJumps > 0) return false;
        const ulong syntheticMask = 1UL << 61;
        long totalBytes = 0;
        foreach (var block in inner.Blocks)
        {
            if (block.Start < syntheticMask)
            {
                if (!range.Contains(block.Start)) return false;
                if (block.End > block.Start) totalBytes += (long)(block.End - block.Start);
            }
            if (block.NormalSuccessors.Any(s => s.Index <= block.Index)) return false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is Opaque or Trap or IndirectJump or OrderedAccess) return false;
                if (stmt is Assign assign && preservedVectors.Contains(assign.Target)) return false;
                if (stmt is Call call)
                {
                    if (exported || call.Kind is not (CallKind.Direct or CallKind.Tail) || call.Target is not Const callee)
                        return false;
                    if (block.Start >= syntheticMask && !facts.Code.IsEntry(callee.Value))
                        return false;
                    var knownCallee = facts.HelperKindAt(callee.Value) is not HelperKind.Unknown
                        || knownCalls.Signature(callee.Value) is not null;
                    if (!knownCallee && !IsExpandableSmallHelper(callee.Value, depth + 1, active, ref sawCycle))
                        return false;
                }
            }
        }
        return totalBytes <= SmallHelperBytes;
    }

    private bool OutlinedHelperShape(ulong target)
    {
        if (!outlinedActive.Add(target)) return false;
        try
        {
            if (facts.Code.RegionOf(target) is not (CodeRegion.Managed or CodeRegion.Runtime) || facts.IsInternalCallImplementation(target)
                || facts.HelperKindAt(target) is not HelperKind.Unknown || knownCalls.Signature(target) is not null
                || facts.Code.At(target) is not { Size: <= OutlinedHelperBytes } range || range.Start != target
                || facts.Exceptions.HasExceptions(range)
                || facts.SharedFieldTemplateWidth(target) != 0) return false;
            if (Machine.HasGlobalDataReference(range.Start, range.End)) return false;
            var inner = cfg.Build(target);
            if (inner.Problems.Count > 0) return false;
            var called = inner.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
            if (called.Length == 0) return false;
            if (called.All(c => c is { Kind: CallKind.Direct or CallKind.Tail, Target: Const callee } && Member(callee.Value)))
                return true;
            return IsDispatchInvoker(target, inner, called);
        }
        finally { outlinedActive.Remove(target); }
    }

    /// <summary>
    /// codegen 头文件里的内联成员函数会调用的：写屏障、实例检查、抛出、经 FieldInfo 求字段地址（写字段的模板）、内存复制，
    /// 空函数，或另一个这样的函数（包着写屏障的一层）。
    /// </summary>
    private bool Member(ulong callee) => facts.HelperReachedAt(callee) is HelperKind.WriteBarrier or HelperKind.IsInst or HelperKind.Throw or HelperKind.GetException or HelperKind.Raise or HelperKind.FieldAddress
        || facts.Code.At(callee)?.Import is "memcpy" or "memmove" || IsEmpty(callee) || OutlinedHelperShape(callee);

    /// <summary>
    /// 语义识别未注册的虚方法/接口/泛型虚调用器桩（不依赖符号名）：
    /// 无递归、无异常区、无全局数据引用，仅读虚表/接口偏移表或调用 InterfaceLookup/GenericVirtualResolver 后经间接调用/尾跳派发，
    /// 或把实参收进数组之后经实参里的 MethodInfo 的 invoker_method 调用（InvokerFuncInvoker 一族）。
    /// </summary>
    private bool IsDispatchInvoker(ulong target, MachineFunction inner, Call[] called)
    {
        if (inner.Blocks.SelectMany(b => b.Statements).Any(s => s is Opaque or Trap)) return false;
        if (called.Any(c => c.Target is Const callee && callee.Value == target)) return false;
        var indirect = called.Where(c => c.Kind is CallKind.Indirect or CallKind.TailIndirect).ToArray();
        if (indirect.Length == 0) return false;
        var direct = called.Where(c => c.Kind is CallKind.Direct or CallKind.Tail).ToArray();
        if (!direct.All(c => c.Target is Const callee && facts.HelperKindAt(callee.Value)
            is HelperKind.InterfaceLookup or HelperKind.GenericVirtualResolver))
            return false;
        var lifted = Lift(target);
        if (!lifted.Succeeded) return false;
        var definitions = lifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        var layout = facts.RuntimeLayout;
        if (direct.Length > 0)
            return HasClassTableAccess(lifted.Function, definitions, layout);
        var liftedIndirect = lifted.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>()
            .Where(c => c.Kind is CallKind.Indirect or CallKind.TailIndirect).ToArray();
        return liftedIndirect.Length > 0 && liftedIndirect.All(c => IsVtableDispatchTarget(c.Target, definitions, layout) || IsInvokerTarget(c.Target, definitions, layout));
    }

    /// <summary>目标是入口实参所指结构里 invoker_method 处的指针。</summary>
    private bool IsInvokerTarget(Expr target, IReadOnlyDictionary<Variable, Expr> definitions, Runtime.RuntimeStructLayout layout) =>
        ExpandDefinitions(target, definitions) is Load { Width: 64, Address: Binary { Op: BinOp.Add, Left: var method, Right: Const offset } } && offset.Value == (ulong)layout.MethodInvoker
            && (method switch { Use { Variable: { Version: 0, Storage: var entry } } => entry, Entry { Storage: var entry } => entry, _ => (Storage?)null }) is { } passed
            && Machine.Convention.IntegerArguments.Contains(passed);

    private static Expr ExpandDefinitions(Expr expr, IReadOnlyDictionary<Variable, Expr> definitions, int depth = 0) =>
        depth >= 8 ? expr : ExprMap.Map(expr, node => node is Use use && definitions.TryGetValue(use.Variable, out var value)
            ? Fold.Convert(ConvKind.Truncate, ExpandDefinitions(value, definitions, depth + 1), use.Width) : null);

    private static bool IsVtableDispatchTarget(Expr target, IReadOnlyDictionary<Variable, Expr> definitions, Runtime.RuntimeStructLayout layout)
    {
        if (ExpandDefinitions(target, definitions) is not Load { Width: 64 } load) return false;
        var hasClassLoad = false;
        var hasVtableOffset = false;
        void WalkAdd(Expr expr)
        {
            if (expr is Binary { Op: BinOp.Add } add)
            {
                WalkAdd(add.Left);
                WalkAdd(add.Right);
                return;
            }
            if (expr is Load { Width: 64 }) hasClassLoad = true;
            else if (expr is Const c && c.Value >= (ulong)layout.ClassVtable
                && (c.Value - (ulong)layout.ClassVtable) % (ulong)layout.VirtualInvokeDataSize == 0
                && c.Value <= (ulong)layout.ClassVtable + 4096UL * (ulong)layout.VirtualInvokeDataSize)
                hasVtableOffset = true;
        }
        WalkAdd(load.Address);
        return hasClassLoad && hasVtableOffset;
    }

    private static bool HasClassTableAccess(MachineFunction function, IReadOnlyDictionary<Variable, Expr> definitions, Runtime.RuntimeStructLayout layout)
    {
        foreach (var expr in function.Blocks.SelectMany(b => b.Statements).SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk))
        {
            if (expr is Load load && ExpandDefinitions(load.Address, definitions) is Binary { Op: BinOp.Add, Right: Const offset })
            {
                if (offset.Value == (ulong)layout.ClassInterfaceOffsets || offset.Value == (ulong)layout.ClassVtable)
                    return true;
            }
        }
        return false;
    }

    private bool ClosureShape(ulong target)
    {
        // lambda 这类模板实例由 clang 放在 .text，与 libil2cpp 同段，不能按代码区区分；已知的 helper 和导入都不算。
        if (facts.Code.RegionOf(target) is not (CodeRegion.Managed or CodeRegion.Runtime) || facts.IsInternalCallImplementation(target)
            || facts.HelperKindAt(target) is not HelperKind.Unknown || knownCalls.Signature(target) is not null
            || facts.Code.At(target) is not { } range || range.Start != target) return false;
        // 副本只重命名通用寄存器；改写 d8-d15 的函数不展开。
        if (cfg.Build(target).Blocks.SelectMany(b => b.Statements).OfType<Assign>().Any(a => a.Target.Bank == Bank.Vec && a.Target.Index is >= 8 and <= 15)) return false;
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
                // 保守约定的调用列出全部实参寄存器，不说明它真的读了；隐藏 MethodInfo 的寄存器 codegen 常不设置，里面是残留的旧值。
                var known = statement is Call { Target: Const callee } ? knownCalls.Signature(callee.Value) : null;
                var operands = statement is not Call call ? ExprMap.Operands(statement).ToArray()
                    : known is null ? [call.Target]
                    : [.. call.Arguments.Where((a, i) => i >= call.Sources.Length || call.Sources[i] != known.MethodInfo && !(Input(a) is { } passed && others.Contains(passed) && Unread(((Const)call.Target).Value, call.Sources[i]))), call.Target];
                if (statement is Store store && IsBase(store.Target)) bases++;
                foreach (var node in operands.SelectMany(ExprMap.Walk))
                {
                    if (node is Load load && IsBase(load.Address)) bases++;
                    if (Input(node) is not { } input) continue;
                    if (others.Contains(input)) return false;
                    if (input == first) inputs++;
                }
            }
        return inputs > 0 && inputs == bases;
    }

    /// <summary>
    /// 被调函数的机器码不读这个寄存器。机器码相同的方法共用一个地址时签名是各方法的并集，列着的寄存器实际不一定读：空方法一个也不读。
    /// </summary>
    private bool Unread(ulong target, Storage register)
    {
        if (nativeReads.TryGetValue(target, out var reads)) return reads is not null && !reads.Contains(register);
        reads = NativeInputs.Reads(Lift(target, simplify: false), facts.RuntimeLayout);
        // 判断闭包时又绕回了自己：这次的结果与从哪里开始问有关，不留着。
        if (!closureCycle) nativeReads[target] = reads;
        return reads is not null && !reads.Contains(register);
    }

    /// <summary>是否做帧槽提升（默认是）；环境变量 CPP2CS_FRAME_SLOTS=off 时关闭，用于对比与排查。</summary>
    public bool PromoteFrameSlots => facts.PromoteFrameSlots;

    public IMachine Machine { get; }
    public ICallModel Calls => calls;
    public NoReturnOracle NoReturn => cfg.NoReturn;

    /// <summary>returnValue 为函数自身返回值所在的寄存器读取（按签名）；为 null 时返回语句不读取任何值，返回值的计算会作为死定义删去。</summary>
    public LiftedFunction Lift(ulong entry, Expr? returnValue = null, bool simplify = true) => Lift(entry, returnValue, null, simplify, PromoteFrameSlots);

    /// <summary>
    /// returnPieces 为聚合返回值各片所在的寄存器读取；promoteFrameSlots 为 false 时帧内存原样保留给恢复层的内存模型。
    /// expanded 选中的直接调用先换成被调函数的一份副本，机器语义不变；比较一个留作调用、一个展开在体内的两个函数时使用。
    /// </summary>
    public LiftedFunction Lift(ulong entry, Expr? returnValue, ReturnPiece[]? returnPieces, bool simplify, bool promoteFrameSlots,
        IReadOnlyDictionary<ulong, int>? tableCounts = null, Func<ulong, bool>? expanded = null)
    {
        var function = cfg.Build(entry, tableCounts);
        if (InlinesClosures && !promoteFrameSlots)
        {
            if (Machine.Exceptions is IExceptionCfgExpander expander)
            {
                var problemsBefore = function.Problems.Count;
                expander.ExpandExceptions(function, cfg, facts, calls);
                if (function.Problems.Count > problemsBefore)
                    return new(function, function.Problems.Skip(problemsBefore).Select(e => "构建: " + e).ToList());
            }
            Inlining(IsClosure, IsOutlinedHelper).Run(function);
        }
        if (expanded is not null) Inlining(_ => false, expanded).Run(function);
        function.CheckForm = facts.CheckForm;
        function.EntryStackRemainder = Machine.Convention.ReturnAddressOnStack ? Machine.Convention.StackPointer.Width / 8 : 0;
        var dominators = Dominators.Compute(function);
        SsaBuilder.PrepareCalls(function, calls, returnValue, Machine.Convention.StackPointer, returnPieces);
        SsaBuilder.Build(function, dominators, s => s.Bank is Bank.Gpr or Bank.Vec or Bank.Flags or Bank.Temp, calls, Machine.Convention.StackPointer);
        var errors = SsaCheck.Verify(function, dominators);
        if (errors.Count > 0) return new(function, errors.Select(e => "构建: " + e).ToList());
        // 参数使用证明需要原始 SSA，不能先删除未使用的读取或简化分支。
        if (!simplify) return new(function, errors);
        ResidualInputs.Mark(function);
        do Propagate.Run(function, dominators, Machine.Convention.StackPointer);
        while (FoldConstantMemory(function));
        while (ControlFlow.Simplify(function))
        {
            function.Renumber();
            dominators = Dominators.Compute(function);
            do Propagate.Run(function, dominators, Machine.Convention.StackPointer);
            while (FoldConstantMemory(function));
        }
        if (FlagJoins.Run(function))
            do Propagate.Run(function, dominators, Machine.Convention.StackPointer);
            while (FoldConstantMemory(function));
        CanonicalForm.DropUndefinedSpills(function, Machine.Convention);
        // 帧槽提升：不逃逸的标量栈槽成为存储单元，只对栈槽再构建一次 SSA（FrameSlotPromotion 的条件）。
        if (promoteFrameSlots && FrameSlotPromotion.Run(function, privateHome: Machine.Convention.PrivateHomeRange(Machine.Convention.StackPointer.Width / 8)) > 0)
        {
            SsaBuilder.Build(function, dominators, s => s.Bank == Bank.Stack, calls, Machine.Convention.StackPointer);
            do Propagate.Run(function, dominators, Machine.Convention.StackPointer);
            while (FoldConstantMemory(function));
        }
        return new(function, Lowering.Verify(function, dominators));
    }

    private ClosureInlining Inlining(Func<ulong, bool> isClosure, Func<ulong, bool> isOutlined) => new(cfg, isClosure, isOutlined,
        Machine.Convention.IntegerArguments[0], Machine.Convention.StackPointer, Machine.Convention.FramePointer ?? Machine.Convention.StackPointer,
        calleeSaved, facts.Exceptions, Machine.Convention.ReturnAddressOnStack ? Machine.Convention.StackPointer.Width / 8 : 0);

    /// <summary>函数只有一条返回。</summary>
    private bool IsEmpty(ulong target)
    {
        if (empty.TryGetValue(target, out var known)) return known;
        return empty[target] = facts.Code.At(target) is { Size: <= 16 } range && range.Start == target && cfg.Build(target) is { Problems.Count: 0, Blocks: [var only] } && only.Statements.All(s => s is Return or Nop) && only.Statements.Count > 0;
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

    /// <summary>常量内存 address 处 width 位的值；不是常量内存返回 null。</summary>
    public ulong? ConstantAt(ulong address, int width)
    {
        var image = facts.Image;
        if (got is not null && got.Contains(address))
            return width == 64 && (address & 7) == 0 ? image.RelocatedPointer(address) : null;
        if (width is not (8 or 16 or 32 or 64)) return null;
        foreach (var section in constant)
        {
            if (!section.Contains(address) || address + (ulong)(width / 8) > section.Address + section.Size) continue;
            for (var a = address & ~7UL; a < address + (ulong)(width / 8); a += 8)
                if (image.RelocatedPointer(a) is not null) return null;
            var bytes = image.ReadUpTo(address, width / 8);
            if (bytes.Length != width / 8) return null;
            return width switch
            {
                8 => bytes[0],
                16 => BinaryPrimitives.ReadUInt16LittleEndian(bytes),
                32 => BinaryPrimitives.ReadUInt32LittleEndian(bytes),
                _ => BinaryPrimitives.ReadUInt64LittleEndian(bytes),
            };
        }
        return null;
    }
}

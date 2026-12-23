using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Machine.Ssa;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using OpKind = Cpp2CS.Ir.OpKind;
using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// Windows x64 PE64（UNWIND_INFO + MSVC FH4）异常控制流展开器：
/// 在闭包内联与 SSA 构建之前，按所有者根函数将匹配的 catch 处理体与 cleanup 清理动作克隆到父 CFG，
/// 使用经 UNWIND_INFO 证明的建立者帧、独立负向临时栈与临时保存寄存器，
/// 并向内核交付与 Itanium ELF64 完全同形的平台无关图（BeginCatch / ResumeUnwind / Handler 边）。
/// </summary>
internal sealed class PeExceptionContract : IExceptionContract, IExceptionCfgExpander
{
    private readonly WindowsExceptionTable table;
    private readonly ImageDocument image;
    private readonly CallingConvention convention;

    public PeExceptionContract(WindowsExceptionTable table, ImageDocument image, CallingConvention convention)
    {
        this.table = table;
        this.image = image;
        this.convention = convention;
        EntryAbi = new ExceptionEntryAbi(X64Registers.GprRax, X64Registers.GprRdx);
    }

    public ExceptionEntryAbi EntryAbi { get; }

    public bool HasExceptions(CodeFunction function) =>
        table.RootsByStart.TryGetValue(function.Start, out var root)
            ? root.HandlerKind is not (WindowsHandlerKind.None or WindowsHandlerKind.GsCheckOnly)
            : function.ExceptionHandler is not null || function.HasExceptionRegions;

    public long SelectorFilterAt(CodeFunction function, ulong landingPad) => 0;

    public string? UnsupportedReason(CodeFunction function)
    {
        if (!table.RootsByStart.TryGetValue(function.Start, out var root))
            return function.ExceptionHandler is not null || function.HasExceptionRegions ? "Win64 异常尚未接入" : null;

        switch (root.HandlerKind)
        {
            case WindowsHandlerKind.None or WindowsHandlerKind.GsCheckOnly:
                return null;
            case WindowsHandlerKind.Fh4:
                break;
            default:
                return root.HandlerDetail ?? "Win64 异常尚未接入";
        }

        if (root.Fh4 is not { } fh4)
            return "Win64 FH4 异常表缺失";
        if (fh4.IsCatchFunclet)
            return "Win64 嵌套 catch 处理体暂不支持";
        if (!root.Root.Unwind.TryComputePrologAlloc(out _, out var allocErr))
            return allocErr;
        if (root.Fragments.Any(f => f.Unwind.HasUnknownOp))
            return "Win64 链式片段含未支持的 UNWIND_OP";

        foreach (var tb in fh4.Tries)
        {
            foreach (var h in tb.Handlers)
            {
                const uint supportedAdj = 0x01u | 0x08u | 0x40u;
                if ((h.Adjectives & ~supportedAdj) != 0)
                    return $"Win64 未支持的 FH4 catch adjectives 0x{h.Adjectives:x}";
                if (h.IsCatchAll)
                    return "Win64 FH4 catch(...) 尚未证明等价托管异常";
                if (h.TypeName != WindowsExceptionTable.WrapperTypeName)
                    return $"Win64 异常包含非托管异常类型 {h.TypeName ?? "未知"}";
            }
        }
        foreach (var action in fh4.Actions)
        {
            if (action.Kind > 3)
                return $"Win64 未支持的 FH4 清理动作种类 {action.Kind}";
        }
        return null;
    }

    public ExceptionCallRole ClassifyCall(RuntimeHelper? helper) => X64Machine.ClassifyWin64ExceptionCall(helper);
    public ExceptionCallRole ClassifyImport(string? importName) => X64Machine.ClassifyWin64Import(importName);
    public bool IsWrapperTypeInfo(ImageDocument doc, ulong address) => X64ExceptionFacts.IsWrapperTypeInfoPe64(doc, address);

    public void ExpandExceptions(MachineFunction function, CfgBuilder cfg, IFunctionFacts facts, ICallModel calls) =>
        X64Fh4Expander.Expand(table, image, convention, function, cfg, facts, calls);

    public IReadOnlyList<(ulong Handler, ulong[] Continuations)>? Catches(CodeFunction function) =>
        !HasExceptions(function) ? []
        : table.RootsByStart.TryGetValue(function.Start, out var root) && root.Fh4 is { } fh4
            ? [.. fh4.Tries.SelectMany(t => t.Handlers).Select(h => (h.EntryVa, h.Continuations))] : null;
}

internal sealed class X64Fh4Expander
{
    private const ulong SyntheticBase = 1UL << 59;
    private const int FirstTemporary = 65536;

    private readonly WindowsExceptionTable table;
    private readonly ImageDocument image;
    private readonly CallingConvention convention;
    private readonly MachineFunction function;
    private readonly CfgBuilder cfg;
    private readonly IFunctionFacts facts;
    private readonly ICallModel calls;
    private readonly WindowsRootFunction root;
    private readonly WindowsFh4FuncInfo fh4;
    private readonly long establisherOffset;
    private readonly HashSet<Storage> calleeSaved;
    private readonly Storage stackPointer;
    private readonly Storage firstArg;
    private readonly Storage secondArg;
    private readonly Storage returnReg;
    private readonly Dictionary<(string CleanupKey, int TryIndex, int HandlerIndex), Block?> pads = [];
    private readonly Queue<(Block Block, int? FixedState)> work = new();

    private ulong nextSynthetic = 1UL;
    private int nextTemp = FirstTemporary;
    private long nextPrivateStackOffset;

    private X64Fh4Expander(
        WindowsExceptionTable table,
        ImageDocument image,
        CallingConvention convention,
        MachineFunction function,
        CfgBuilder cfg,
        IFunctionFacts facts,
        ICallModel calls,
        WindowsRootFunction root,
        WindowsFh4FuncInfo fh4,
        long prologAlloc)
    {
        this.table = table;
        this.image = image;
        this.convention = convention;
        this.function = function;
        this.cfg = cfg;
        this.facts = facts;
        this.calls = calls;
        this.root = root;
        this.fh4 = fh4;
        establisherOffset = -prologAlloc;
        calleeSaved = convention.PreservedIntegers.ToHashSet();
        stackPointer = convention.StackPointer;
        firstArg = convention.IntegerArguments[0];
        secondArg = convention.IntegerArguments[1];
        returnReg = convention.IntegerResults[0];
        // 落地函数也是调用进来的，它的入口 SP 与本函数的入口 SP 除以 16 余数相同，相距 16 的倍数。
        nextPrivateStackOffset = -((prologAlloc + 0x10000fL) & ~15L);
    }

    public static void Expand(
        WindowsExceptionTable table,
        ImageDocument image,
        CallingConvention convention,
        MachineFunction function,
        CfgBuilder cfg,
        IFunctionFacts facts,
        ICallModel calls)
    {
        if (!table.RootsByStart.TryGetValue(function.Entry, out var root)) return;
        if (root.HandlerKind is WindowsHandlerKind.None or WindowsHandlerKind.GsCheckOnly) return;
        if (root.HandlerKind != WindowsHandlerKind.Fh4 || root.Fh4 is not { } fh4 || fh4.IsCatchFunclet)
        {
            function.Problems.Add(root.HandlerDetail ?? "Win64 异常表不可用于恢复");
            return;
        }
        if (!root.Root.Unwind.TryComputePrologAlloc(out var prologAlloc, out var allocErr))
        {
            function.Problems.Add(allocErr ?? "Win64 无法证明建立者帧");
            return;
        }
        function.ProtectionByState = (site, end) =>
            table.RuntimeFunctionAt(site) is { } segment && segment.RootStart == root.Root.Start && end <= segment.End
                ? IsProtected(fh4, segment.Start, end) : null;
        new X64Fh4Expander(table, image, convention, function, cfg, facts, calls, root, fh4, prologAlloc).Run();
    }

    private void Run()
    {
        foreach (var block in function.Blocks.ToArray())
            work.Enqueue((block, null));

        while (work.Count > 0)
        {
            if (function.Problems.Count > 0) break;
            var (block, fixedState) = work.Dequeue();
            if (!function.Blocks.Contains(block) || block.Handler is not null) continue;
            ProcessBlock(block, fixedState);
        }

        function.Renumber();
    }

    private void ProcessBlock(Block block, int? fixedState)
    {
        if (fixedState is null && block.Statements.Count > 1)
        {
            var baseState = StateAt(block.Statements[0].Address);
            for (var j = 1; j < block.Statements.Count; j++)
            {
                var addr = block.Statements[j].Address;
                if (addr == block.Statements[j - 1].Address) continue;
                if (StateAt(addr) != baseState)
                {
                    SplitAndEnqueue(block, j, null);
                    break;
                }
            }
            if (baseState < 0) return;
        }

        for (var i = 0; i < block.Statements.Count; i++)
        {
            if (block.Statements[i] is not Call { Kind: CallKind.Direct or CallKind.Indirect } call)
                continue;

            var callState = fixedState ?? StateAt(call.Address);

            if (callState < 0) continue;
            if (callState >= fh4.Actions.Length)
            {
                function.Problems.Add($"FH4 状态 {callState} 越界（展开表长度 {fh4.Actions.Length}）");
                return;
            }

            var pad = GetOrCreateLandingPad(callState, call.Address);
            if (function.Problems.Count > 0) return;
            if (pad is null) continue;

            if (i < block.Statements.Count - 1)
                SplitAndEnqueue(block, i + 1, fixedState);

            MachineFunction.AttachHandler(block, pad);
            return;
        }
    }

    private void SplitAndEnqueue(Block block, int index, int? fixedState)
    {
        var tailAddr = block.Statements[index].Address;
        var canUseNativeAddr = block.Start < SyntheticBase
            && tailAddr > block.Start && tailAddr < block.End
            && function.Blocks.All(b => b.Start != tailAddr);
        var following = function.SplitBlock(
            block,
            index,
            canUseNativeAddr ? tailAddr : (SyntheticBase | nextSynthetic++),
            trimOriginalEnd: canUseNativeAddr,
            moveHandler: false);
        work.Enqueue((following, fixedState));
    }

    // 与异常展开使用同一查表位置。只有明确的初始状态允许移出。
    internal static bool? IsProtected(WindowsFh4FuncInfo info, ulong segment, ulong end)
    {
        if (info.IsSeparated && !info.Segments.Contains(segment)) return null;
        return info.StateFromIp(end - 1, segment) != -1;
    }

    private int StateAt(ulong address)
    {
        var rf = table.RuntimeFunctionAt(address);
        if (rf is null || rf.RootStart != root.Root.Start) return -1;
        var end = InstructionEnd(address, rf.End);
        var lookupIp = end > address ? end - 1UL : address;
        return fh4.StateFromIp(lookupIp, rf.Start);
    }

    private Block? GetOrCreateLandingPad(int state, ulong siteAddress)
    {
        if (state < 0) return null;

        // 1. 查找最内层匹配的 try/handler
        var matchedTryIdx = -1;
        var matchedHandlerIdx = -1;
        WindowsFh4TryBlock? matchedTry = null;
        WindowsFh4Handler? matchedHandler = null;
        for (var ti = 0; ti < fh4.Tries.Length; ti++)
        {
            var tb = fh4.Tries[ti];
            if (state < tb.Low || state > tb.High || tb.Handlers.Length == 0) continue;
            var h = tb.Handlers[0];
            if (h.IsCatchAll || h.TypeName != WindowsExceptionTable.WrapperTypeName)
            {
                function.Problems.Add($"FH4 处理体类型不支持（{h.TypeName ?? "catch(...)"}）");
                return null;
            }
            matchedTryIdx = ti;
            matchedHandlerIdx = 0;
            matchedTry = tb;
            matchedHandler = h;
            break;
        }

        var stopState = matchedTry?.Low ?? -1;
        var cleanups = new List<WindowsFh4UnwindAction>();
        var cur = state;
        while (cur > stopState)
        {
            if (cur < 0 || cur >= fh4.Actions.Length)
            {
                function.Problems.Add($"FH4 展开状态 {cur} 越界");
                return null;
            }
            var action = fh4.Actions[cur];
            if (action.Kind > 3)
            {
                function.Problems.Add($"未支持的 FH4 清理动作种类 {action.Kind}");
                return null;
            }
            if (action.Kind != 0 && action.ActionVa is not null)
                cleanups.Add(action);
            if (action.NextState >= cur)
            {
                function.Problems.Add($"FH4 展开表前驱未递减 {cur} -> {action.NextState}");
                return null;
            }
            cur = action.NextState;
        }

        if (matchedHandler is null && cleanups.Count == 0)
            return null;

        var cleanupKey = string.Join(";", cleanups.Select(a => $"{a.Kind}:0x{a.ActionVa:x}:{a.ObjectOffset}"));
        var key = (cleanupKey, matchedTryIdx, matchedHandlerIdx);
        if (pads.TryGetValue(key, out var cached))
            return cached;

        Block? prevTail = null;
        Block? firstPad = null;

        // 2. 先克隆前置清理动作（若有）
        for (var ci = 0; ci < cleanups.Count; ci++)
        {
            var action = cleanups[ci];
            var isFirst = ci == 0;
            var actionNext = Fresh(action.ActionVa!.Value);

            var actionEntry = CloneCleanupAction(action, actionNext, siteAddress, isLandingPad: isFirst);
            if (actionEntry is null)
            {
                pads[key] = null;
                return null;
            }
            if (isFirst) firstPad = actionEntry;
            if (prevTail is not null)
            {
                prevTail.Statements.Add(new Jump(prevTail.Start, actionEntry.Start));
                Link(prevTail, actionEntry);
            }
            prevTail = actionNext;
        }

        // 3. 若无匹配 catch（纯 fault），末尾发射 ResumeUnwind
        if (matchedHandler is null || matchedTry is null)
        {
            prevTail!.Statements.Add(new Call(prevTail.Start, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new RuntimeOp(OpKind.ResumeUnwind, null),
                Arguments = [new Intrinsic("eh_exception", [], 64)],
                Results = [],
            });
            pads[key] = firstPad;
            return firstPad;
        }

        // 4. 构造 catch 入口（BeginCatch + 写入异常对象槽位 + 克隆 catch funclet）
        Block entryBlock;
        if (prevTail is not null)
        {
            entryBlock = prevTail;
        }
        else
        {
            entryBlock = Fresh(matchedHandler.EntryVa, isLandingPad: true);
            firstPad = entryBlock;
        }

        var catchTemp = Storage.Temp(nextTemp++);
        entryBlock.Statements.Add(new Call(siteAddress, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new RuntimeOp(OpKind.BeginCatch, null),
            Arguments = [new Intrinsic("eh_exception", [], 64)],
            Results = [catchTemp],
        });

        if (matchedHandler.ObjectOffset is { } objOff)
        {
            Expr slotAddr = new Binary(BinOp.Add, new FrameAddress(establisherOffset), Expr.C(objOff, 64), 64);
            Expr stored = matchedHandler.IsReference
                ? new Read(catchTemp, 64)
                : new Load(new Read(catchTemp, 64), 64);
            entryBlock.Statements.Add(new Store(matchedHandler.EntryVa, slotAddr, stored));
        }

        if (!CloneCatchFunclet(matchedTry, matchedHandler, entryBlock))
        {
            pads[key] = null;
            return null;
        }

        pads[key] = firstPad;
        return firstPad;
    }

    private Block? CloneCleanupAction(WindowsFh4UnwindAction action, Block continuationBlock, ulong siteAddress, bool isLandingPad)
    {
        var actionVa = action.ActionVa!.Value;
        var raw = cfg.Build(actionVa);
        if (raw.Problems.Count > 0)
        {
            function.Problems.Add($"FH4 清理动作 @0x{actionVa:x} CFG 失败：{raw.Problems[0]}");
            return null;
        }

        var entry = Fresh(actionVa, isLandingPad);

        Expr establisher = new FrameAddress(establisherOffset);
        Expr rcxValue;
        switch (action.Kind)
        {
            case 1:
                if (action.ObjectOffset is not { } off1)
                {
                    function.Problems.Add($"FH4 清理动作 kind=1 缺少对象偏移 @0x{actionVa:x}");
                    return null;
                }
                rcxValue = new Binary(BinOp.Add, establisher, Expr.C(off1, 64), 64);
                break;
            case 2:
                if (action.ObjectOffset is not { } off2)
                {
                    function.Problems.Add($"FH4 清理动作 kind=2 缺少对象偏移 @0x{actionVa:x}");
                    return null;
                }
                rcxValue = new Load(new Binary(BinOp.Add, establisher, Expr.C(off2, 64), 64), 64);
                break;
            case 3:
                rcxValue = Expr.C(actionVa, 64);
                break;
            default:
                function.Problems.Add($"未支持的 FH4 清理动作种类 {action.Kind} @0x{actionVa:x}");
                return null;
        }

        entry.Statements.Add(new Assign(siteAddress, firstArg, rcxValue));
        entry.Statements.Add(new Assign(siteAddress, secondArg, establisher));

        var privateStack = AllocatePrivateStack();
        var renamed = RenameFrameAndPreserved(raw);
        EmitRenamedInit(entry, actionVa, renamed, privateStack);

        var clones = CloneBlocks(raw, renamed);
        foreach (var original in raw.Blocks)
        {
            var clone = clones[original];
            var last = original.Statements.LastOrDefault();
            if (last is Return)
            {
                clone.Statements[^1] = new Jump(last.Address, continuationBlock.Start);
                Link(clone, continuationBlock);
            }
            else if (last is Call { Kind: CallKind.Tail or CallKind.TailIndirect } tail)
            {
                var copiedTail = ((Call)RenameStmt(tail, renamed)) with
                {
                    Kind = tail.Kind == CallKind.Tail ? CallKind.Direct : CallKind.Indirect,
                };
                if (renamed.TryGetValue(stackPointer, out var spTemp))
                    copiedTail = copiedTail with { StackPointer = new Read(spTemp, spTemp.Width) };
                clone.Statements[^1] = copiedTail;
                Link(clone, continuationBlock);
            }
            else
            {
                foreach (var succ in original.NormalSuccessors)
                    Link(clone, clones[succ]);
            }
            if (original.Handler is { } ownHandler)
                MachineFunction.AttachHandler(clone, clones[ownHandler]);
        }

        Link(entry, clones[raw.EntryBlock]);
        return entry;
    }

    private bool CloneCatchFunclet(WindowsFh4TryBlock tryBlock, WindowsFh4Handler handler, Block entryBlock)
    {
        if (!VerifyCatchPrologue(handler))
            return false;

        var raw = cfg.Build(handler.EntryVa);
        if (raw.Problems.Count > 0)
        {
            function.Problems.Add($"FH4 catch 处理体 @0x{handler.EntryVa:x} CFG 失败：{raw.Problems[0]}");
            return false;
        }

        if (!ResolveFuncletReturns(raw, handler, out var directReturns, out var edgeReturns))
            return false;

        entryBlock.Statements.Add(new Assign(handler.EntryVa, secondArg, new FrameAddress(establisherOffset)));
        var privateStack = AllocatePrivateStack();
        var renamed = RenameFrameAndPreserved(raw);
        EmitRenamedInit(entryBlock, handler.EntryVa, renamed, privateStack);

        var skippedEpilogs = edgeReturns.Keys.Select(k => k.Target).ToHashSet();
        var clones = CloneBlocks(raw, renamed, skippedEpilogs);
        var contBlocks = new Dictionary<ulong, Block>();
        Block GetCont(ulong va)
        {
            if (contBlocks.TryGetValue(va, out var b)) return b;
            b = EnsureContinuationBlock(va);
            contBlocks[va] = b;
            return b;
        }

        foreach (var original in raw.Blocks)
        {
            if (skippedEpilogs.Contains(original)) continue;
            var clone = clones[original];
            work.Enqueue((clone, tryBlock.CatchHigh));

            if (directReturns.TryGetValue(original, out var contVa))
            {
                var target = GetCont(contVa);
                var retAddr = original.Statements[^1].Address;
                clone.Statements[^1] = new Jump(retAddr, target.Start);
                Link(clone, target);
                continue;
            }

            foreach (var succ in original.NormalSuccessors)
            {
                if (edgeReturns.TryGetValue((original, succ), out var edgeContVa))
                {
                    var target = GetCont(edgeContVa);
                    RewriteEdgeTarget(clone, succ.Start, target.Start);
                    Link(clone, target);
                }
                else
                {
                    Link(clone, clones[succ]);
                }
            }
            if (original.Handler is { } ownHandler)
                MachineFunction.AttachHandler(clone, clones[ownHandler]);
        }

        if (!clones.TryGetValue(raw.EntryBlock, out var rawEntry))
        {
            function.Problems.Add($"FH4 catch 处理体入口不可达 @0x{handler.EntryVa:x}");
            return false;
        }
        Link(entryBlock, rawEntry);
        return true;
    }

    private bool ResolveFuncletReturns(
        MachineFunction raw,
        WindowsFh4Handler handler,
        out Dictionary<Block, ulong> directReturns,
        out Dictionary<(Block Pred, Block Target), ulong> edgeReturns)
    {
        directReturns = [];
        edgeReturns = [];
        if (!raw.Blocks.Any(b => b.Statements.LastOrDefault() is Return))
            return true;

        var ssa = raw.Copy();
        var dom = Dominators.Compute(ssa);
        SsaBuilder.PrepareCalls(ssa, calls, new Read(returnReg, 64), stackPointer);
        SsaBuilder.Build(ssa, dom, s => s.Bank is Bank.Gpr or Bank.Vec or Bank.Flags or Bank.Temp, calls, stackPointer);
        if (SsaCheck.Verify(ssa, dom).Count > 0)
        {
            function.Problems.Add($"FH4 catch 处理体 SSA 校验失败 @0x{handler.EntryVa:x}");
            return false;
        }
        Propagate.Run(ssa, dom, stackPointer);

        var defs = ssa.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        for (var idx = 0; idx < raw.Blocks.Count; idx++)
        {
            var rawBlock = raw.Blocks[idx];
            if (rawBlock.Statements.LastOrDefault() is not Return) continue;
            var ssaBlock = ssa.Blocks[idx];
            var ret = ssaBlock.Statements.OfType<Return>().Single();
            if (ret.Value is Const c)
            {
                if (!TryResolveContinuation(handler, c.Value, out var contVa)) return false;
                directReturns[rawBlock] = contVa;
                continue;
            }
            if (ret.Value is Use { Variable: var v }
                && ssaBlock.Statements.OfType<Phi>().FirstOrDefault(p => p.Target == v) is { } phi
                && !rawBlock.Statements.Any(s => s is Call or Store))
            {
                for (var k = 0; k < rawBlock.Predecessors.Count; k++)
                {
                    var predRaw = rawBlock.Predecessors[k];
                    if (!TryResolveConstVar(phi.Sources[k], defs, out var code)
                        || !TryResolveContinuation(handler, code, out var contVa))
                    {
                        function.Problems.Add($"FH4 catch 处理体 @0x{handler.EntryVa:x} 返回接续值无法静态证明");
                        return false;
                    }
                    edgeReturns[(predRaw, rawBlock)] = contVa;
                }
                continue;
            }

            function.Problems.Add($"FH4 catch 处理体 @0x{handler.EntryVa:x} 返回接续目标无法唯一证明");
            return false;
        }
        return true;
    }

    private static bool TryResolveConstVar(Variable v, IReadOnlyDictionary<Variable, Expr> defs, out ulong value)
    {
        value = 0;
        var seen = new HashSet<Variable>();
        var cur = v;
        while (seen.Add(cur) && defs.TryGetValue(cur, out var expr))
        {
            if (expr is Const c) { value = c.Value; return true; }
            if (expr is Use next) { cur = next.Variable; continue; }
            break;
        }
        return false;
    }

    private bool TryResolveContinuation(WindowsFh4Handler handler, ulong retVal, out ulong targetVa)
    {
        targetVa = 0;
        if (unchecked((long)retVal) >= 2L)
        {
            if (!root.Contains(retVal))
            {
                function.Problems.Add($"FH4 catch 返回直接接续地址 0x{retVal:x} 不在所属函数范围内");
                return false;
            }
            targetVa = retVal;
            return true;
        }
        if (retVal < (ulong)handler.Continuations.Length)
        {
            targetVa = handler.Continuations[(int)retVal];
            return true;
        }
        function.Problems.Add($"FH4 catch 返回接续下标 {retVal} 越界（表长 {handler.Continuations.Length}） @0x{handler.EntryVa:x}");
        return false;
    }

    private Block EnsureContinuationBlock(ulong contVa)
    {
        // 1. 已存在起始块
        if (function.Blocks.FirstOrDefault(b => b.Start == contVa) is { } exact)
            return exact;

        // 2. 落在已有原生块中间：按指令边界切分
        if (FindContainingNativeBlock(contVa) is { } container)
            return SplitNativeBlockAt(container, contVa);

        // 3. 尚未在父 CFG 中探索的续接路径：从 contVa 沿父函数边界构图并合并
        var sub = cfg.Build(contVa, function.Range);
        if (sub.Problems.Count > 0)
        {
            function.Problems.Add($"FH4 接续路径 @0x{contVa:x} 构图失败：{sub.Problems[0]}");
            var fallback = Fresh(contVa);
            function.Blocks.Add(fallback);
            return fallback;
        }

        // 若 contVa 自身位于循环头，CfgBuilder 会在 [0] 插入 EntryStubBase 块，跳过它。
        if (sub.Blocks[0].Start != contVa && sub.Blocks[0].NormalSuccessors.FirstOrDefault() is { Start: var s } && s == contVa)
        {
            var stub = sub.Blocks[0];
            sub.Blocks.RemoveAt(0);
            foreach (var succ in stub.Successors) succ.Predecessors.Remove(stub);
        }

        // 接续路径往下可能走进父图已有的代码：在父图的块首切开，切点之后改连父图原块，同一段代码不恢复成两份。
        foreach (var sb in sub.Blocks.ToArray())
            if (sb.Start < SyntheticBase && FirstKnownHead(sb) is { } head)
                sub.SplitBlock(sb, sb.Statements.FindIndex(s => s.Address >= head), head, trimOriginalEnd: true, moveHandler: false);

        // 只有新增的块才继续往下合并；父图原块的后继已经在父图中。
        var map = new Dictionary<Block, Block>();
        var added = new List<(Block Source, Block Copy)>();
        Block Merge(Block sb)
        {
            if (map.TryGetValue(sb, out var known)) return known;
            if (sb.Start < SyntheticBase && function.Blocks.FirstOrDefault(b => b.Start == sb.Start) is { } existing) return map[sb] = existing;
            if (sb.Start < SyntheticBase && FindContainingNativeBlock(sb.Start) is { } outer) return map[sb] = SplitNativeBlockAt(outer, sb.Start);
            var fresh = function.CreateBlock(sb.Start >= SyntheticBase ? (SyntheticBase | nextSynthetic++) : sb.Start, sb.End, sb.IsLandingPad);
            fresh.Statements = [.. sb.Statements];
            added.Add((sb, fresh));
            return map[sb] = fresh;
        }

        var entry = Merge(sub.Blocks[0]);
        for (var i = 0; i < added.Count; i++)
        {
            var (sb, dst) = added[i];
            foreach (var succ in sb.NormalSuccessors)
            {
                var target = Merge(succ);
                if (dst.Start != target.Start && target.Start != succ.Start)
                    RewriteEdgeTarget(dst, succ.Start, target.Start);
                Link(dst, target);
            }
            if (sb.Handler is { } h)
                MachineFunction.AttachHandler(dst, Merge(h));
        }

        foreach (var (_, copy) in added)
            work.Enqueue((copy, null));

        return entry;
    }

    /// <summary>父图中落在子图块中间、且正好是子图指令边界的第一个块首。两边都是同一地址上的原生代码，异常状态按地址取，归属相同。</summary>
    private ulong? FirstKnownHead(Block sb)
    {
        var heads = function.Blocks.Where(b => b.Start < SyntheticBase && b.Start > sb.Start && b.Start < sb.End).Select(b => b.Start).ToHashSet();
        if (heads.Count == 0) return null;
        for (var at = sb.Start; at < sb.End;)
        {
            var next = InstructionEnd(at, sb.End);
            if (next <= at) return null;
            if (heads.Contains(next)) return next;
            at = next;
        }
        return null;
    }

    private Block? FindContainingNativeBlock(ulong addr) =>
        function.Blocks.FirstOrDefault(b => b.Start < SyntheticBase && b.Start < addr && addr < b.End);

    private Block SplitNativeBlockAt(Block container, ulong splitAddr)
    {
        var splitIdx = container.Statements.FindIndex(s => s.Address >= splitAddr);
        if (splitIdx <= 0) return container;

        var tail = function.SplitBlock(container, splitIdx, splitAddr, trimOriginalEnd: true, moveHandler: true);
        work.Enqueue((tail, null));
        return tail;
    }

    private bool VerifyCatchPrologue(WindowsFh4Handler handler)
    {
        var frameReg = root.Root.Unwind.FrameRegister;
        if (frameReg is not (0 or 5))
        {
            function.Problems.Add($"不支持的所有者帧寄存器 {frameReg} @0x{root.Root.Start:x}");
            return false;
        }
        var expectedBias = frameReg == 5 ? root.Root.Unwind.FrameOffsetBytes : 0UL;
        var rf = table.RuntimeFunctionAt(handler.EntryVa);
        var scanEnd = rf is not null ? Math.Min(rf.End, handler.EntryVa + 64UL) : handler.EntryVa + 64UL;
        var len = checked((int)(scanEnd - handler.EntryVa));
        var bytes = image.ReadUpTo(handler.EntryVa, len);
        if (bytes.Length == 0)
        {
            function.Problems.Add($"无法读取 catch 处理体字节 @0x{handler.EntryVa:x}");
            return false;
        }

        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes.ToArray()), handler.EntryVa);
        ulong? observedBias = null;
        while (decoder.IP < scanEnd)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) break;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op1Kind == Iced.Intel.OpKind.Register
                && ins.Op0Register == Register.RBP && ins.Op1Register == Register.RDX)
            {
                observedBias = 0UL;
                break;
            }
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op0Register == Register.RBP
                && ins.Op1Kind == Iced.Intel.OpKind.Memory && ins.MemoryBase == Register.RDX && ins.MemoryIndex == Register.None)
            {
                observedBias = ins.MemoryDisplacement64;
                break;
            }
            if (ins.FlowControl != FlowControl.Next) break;
        }

        if (observedBias != expectedBias)
        {
            function.Problems.Add($"读不懂的 catch 处理体序言 @0x{handler.EntryVa:x}（期望 RBP=RDX+0x{expectedBias:x}）");
            return false;
        }
        return true;
    }

    private ulong InstructionEnd(ulong address, ulong limit)
    {
        var max = (int)Math.Min(15UL, limit > address ? limit - address : 15UL);
        var bytes = image.ReadUpTo(address, max);
        if (bytes.IsEmpty) return address;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes.ToArray()), address);
        decoder.Decode(out var ins);
        return ins.IsInvalid || ins.Length == 0 ? address : ins.NextIP;
    }

    private long AllocatePrivateStack()
    {
        var offset = nextPrivateStackOffset;
        nextPrivateStackOffset -= 0x10000L;
        return offset;
    }

    private Dictionary<Storage, Storage> RenameFrameAndPreserved(MachineFunction body)
    {
        var readsStack = body.Blocks.SelectMany(b => b.Statements)
            .SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Read>().Any(r => r.Storage == stackPointer);
        return body.Blocks.SelectMany(b => b.Statements).OfType<Assign>().Select(a => a.Target)
            .Where(t => t == stackPointer || calleeSaved.Contains(t))
            .Concat(readsStack ? [stackPointer] : Array.Empty<Storage>())
            .Distinct()
            .ToDictionary(t => t, _ => Storage.Temp(nextTemp++));
    }

    private void EmitRenamedInit(Block entry, ulong address, Dictionary<Storage, Storage> renamed, long privateStackOffset)
    {
        foreach (var (reg, temp) in renamed)
        {
            Expr initial = reg == stackPointer ? new FrameAddress(privateStackOffset) : new Read(reg, reg.Width);
            entry.Statements.Add(new Assign(address, temp, initial));
        }
    }

    private Dictionary<Block, Block> CloneBlocks(MachineFunction body, Dictionary<Storage, Storage> renamed, HashSet<Block>? skip = null)
    {
        var clones = new Dictionary<Block, Block>();
        foreach (var b in body.Blocks)
        {
            if (skip is not null && skip.Contains(b)) continue;
            clones[b] = Fresh(b.End, b.IsLandingPad);
        }
        var starts = clones.ToDictionary(p => p.Key.Start, p => p.Value.Start);

        foreach (var original in body.Blocks)
        {
            if (!clones.TryGetValue(original, out var clone)) continue;
            foreach (var stmt in original.Statements)
            {
                var mapped = RenameStmt(stmt, renamed);
                clone.Statements.Add(mapped switch
                {
                    Jump j when starts.TryGetValue(j.Target, out var jt) => j with { Target = jt },
                    Branch b => b with
                    {
                        Target = starts.TryGetValue(b.Target, out var bt) ? bt : b.Target,
                        Fallthrough = starts.TryGetValue(b.Fallthrough, out var bf) ? bf : b.Fallthrough,
                    },
                    IndirectJump ij => ij with { Targets = ij.Targets.Select(t => starts.TryGetValue(t, out var it) ? it : t).ToArray() },
                    Call c when renamed.TryGetValue(stackPointer, out var spTemp) => c with { StackPointer = new Read(spTemp, spTemp.Width) },
                    _ => mapped,
                });
            }
        }
        return clones;
    }

    private static Stmt RenameStmt(Stmt statement, Dictionary<Storage, Storage> renamed)
    {
        if (renamed.Count == 0) return statement with { };
        var mapped = ExprMap.MapOperands(statement, e => ExprMap.Map(e,
            v => v is Read r && renamed.TryGetValue(r.Storage, out var temp) ? new Read(temp, r.Width) : null));
        return mapped is Assign assign && renamed.TryGetValue(assign.Target, out var target)
            ? assign with { Target = target }
            : mapped with { };
    }

    private static void RewriteEdgeTarget(Block block, ulong oldTarget, ulong newTarget)
    {
        if (block.Statements.Count == 0) return;
        block.Statements[^1] = block.Statements[^1] switch
        {
            Jump j when j.Target == oldTarget => j with { Target = newTarget },
            Branch b => b with
            {
                Target = b.Target == oldTarget ? newTarget : b.Target,
                Fallthrough = b.Fallthrough == oldTarget ? newTarget : b.Fallthrough,
            },
            IndirectJump ij => ij with { Targets = ij.Targets.Select(t => t == oldTarget ? newTarget : t).ToArray() },
            var other => other,
        };
    }

    private Block Fresh(ulong end, bool isLandingPad = false) =>
        function.CreateBlock(SyntheticBase | nextSynthetic++, end, isLandingPad);

    private static void Link(Block from, Block to) => MachineFunction.AddEdge(from, to);
}

using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Machine.Flow;

/// <summary>
/// 异常机制到 W7 平台无关形状的机器层归一（设计图纸 5.5；改写自旧版 Recovery/Control/ExceptionNormalization.cs）。
/// 两个基于异常表的 ELF 前端共用本实现；内核只消费产出的 <see cref="NormalizedExceptions"/> 与显式入口/出口语句，
/// 不看 selector、落地块、包装对象或寄存器。
/// <list type="bullet">
/// <item>仅在全映像事实 E1、E2 成立时，按 K3 消去只为非托管异常存在的三类代码（非包装 selector 分支、非托管清理落地块、catch-all terminate 落地块）。</item>
/// <item>严格核对 selector=1 捕获入口必须进入 BeginCatch，拒绝任何使托管异常落入非托管清理/展开路径的畸形或对抗图。</item>
/// <item>收缩纯值传递的落地链，再按 W6/W7 辅助函数身份把捕获入口译为 <see cref="CatchEntry"/>（交付托管异常对象），把处理体出口译为正常流、<see cref="Rethrow"/>、<see cref="ContinueUnwind"/> 或普通抛出。</item>
/// </list>
/// </summary>
public static class ExceptionNormalization
{
    /// <summary>对函数执行异常归一并写入 <see cref="MachineFunction.NormalizedExceptions"/>；无异常表时返回 false。</summary>
    public static bool Run(MachineFunction function, IInstructionLifter machine, ILiftingFacts facts)
    {
        var contract = machine.Exceptions;
        if (contract.UnsupportedReason(function.Range) is { } unsupported)
        {
            function.NormalizedExceptions = new(ExceptionNormalizationStatus.Failed, ExceptionFailureKind.UnsupportedFormat, unsupported, [], ExceptionNormalizationStats.Empty);
            return false;
        }
        if (!function.Range.HasExceptionRegions && function.Range.ExceptionHandler is null
            && !function.Blocks.Any(b => b.Handler is not null || b.IsLandingPad))
        {
            function.NormalizedExceptions = null;
            return false;
        }
        if (function.Range.ExceptionRegions.Any(r => r.Actions.Any(a => a.Filter < 0)))
        {
            function.NormalizedExceptions = new(ExceptionNormalizationStatus.Failed, ExceptionFailureKind.NegativeAction,
                "异常表含负 action（exception specification）", [], ExceptionNormalizationStats.Empty);
            return false;
        }
        if (!facts.ExceptionWrapperWithoutDestructor)
        {
            // 事实 E1、E2 未成立时禁止消去任何非托管异常簿记代码。
            function.NormalizedExceptions = new(ExceptionNormalizationStatus.Failed, ExceptionFailureKind.FactsNotProven,
                "全映像异常事实 E1/E2 未成立，禁止消去非托管异常代码", [], ExceptionNormalizationStats.Empty);
            return false;
        }

        // 在副本上先完成 selector 定值、极性核验与归一；任一关键核验失败时原图保持不被局部污染。
        var work = function.Copy();
        var outcome = NormalizeInPlace(work, machine, facts);
        if (outcome.Succeeded)
        {
            ApplyGraph(function, work);
            function.NormalizedExceptions = outcome;
            return true;
        }

        function.NormalizedExceptions = outcome;
        return false;
    }

    private static void ApplyGraph(MachineFunction target, MachineFunction normalized)
    {
        target.Blocks = normalized.Blocks;
        target.Dead.Clear();
        target.Dead.AddRange(normalized.Dead);
        target.Problems.Clear();
        target.Problems.AddRange(normalized.Problems);
    }

    private static NormalizedExceptions Fail(ExceptionFailureKind kind, string reason, ExceptionNormalizationStats? stats = null) =>
        new(ExceptionNormalizationStatus.Failed, kind, reason, [], stats ?? ExceptionNormalizationStats.Empty);

    private static NormalizedExceptions NormalizeInPlace(MachineFunction function, IInstructionLifter machine, ILiftingFacts facts)
    {
        var contract = machine.Exceptions;
        var convention = machine.Convention;
        var ptrBits = machine.ImageContract.PointerBits;
        var ptrBytes = (ulong)(ptrBits / 8);

        ExceptionCallRole RoleOf(Call call) =>
            call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
                ? contract.ClassifyCall(facts.Helpers.At(target.Value))
                : ExceptionCallRole.None;

        var pads = function.Blocks.Where(b => b.IsLandingPad).ToArray();
        if (pads.Length == 0)
        {
            // 有异常区间但全部 call-site 的 landingPad==0（直向外传播），无活动落地块。
            var emptyCheck = VerifyInvariant(function);
            return emptyCheck is null
                ? new(ExceptionNormalizationStatus.Succeeded, ExceptionFailureKind.None, null, [], ExceptionNormalizationStats.Empty)
                : Fail(ExceptionFailureKind.InvariantViolated, emptyCheck);
        }

        // 1. 记录每个落地块的托管过滤序号（按 LSDA 动作链首条命中），供后续极性核验与安全消去使用。
        var padSelectors = new Dictionary<Block, long>();
        foreach (var pad in pads)
        {
            var addr = OriginalLandingAddress(pad);
            if (function.Range.ExceptionSelectorAt(addr) is not { } selector)
                return Fail(ExceptionFailureKind.UnrecognizedHelper, $"落地块 0x{addr:x} 的托管异常过滤序号不唯一或未解析");
            padSelectors[pad] = selector;
        }

        // 统计归一前是否同时存在 wrapper catch 与非平凡清理副本（用于报“清理两份副本仍可达”）。
        var hadCatchPad = padSelectors.Values.Any(s => s == 1);
        var hadNonTrivialCleanupPad = pads.Any(p => padSelectors[p] == 0 && !ResumesOnly(p, RoleOf))
            || function.Blocks.Any(b => b.Statements.OfType<Branch>().Any(br => UsesSelectorIntrinsic(function, br.Condition)));

        var selectorBranchesBefore = CollectSelectorBranches(function);
        var cleanupPadsBefore = pads.Where(p => padSelectors[p] == 0).ToHashSet();
        var terminatePadsBefore = pads.Where(p => IsTerminatePad(p, RoleOf) && padSelectors[p] == 2).ToHashSet();

        // 2. 将落地块入口的 eh_selector 折叠为已知托管过滤序号，并仅做常量折叠清理。
        foreach (var pad in pads)
        {
            var filter = padSelectors[pad];
            for (var i = 0; i < pad.Statements.Count; i++)
                if (pad.Statements[i] is Define { Value: Intrinsic { Name: "eh_selector" } } selector)
                    pad.Statements[i] = selector with { Value = Expr.C(unchecked((ulong)filter), selector.Value.Width) };
        }

        var afterSelector = Lowering.Cleanup(function);
        if (afterSelector.Count > 0)
            return Fail(ExceptionFailureKind.Other, $"selector 折叠后 SSA 不成立：{afterSelector[0]}");

        var survivingBranches = function.Blocks.SelectMany(b => b.Statements).OfType<Branch>().Select(b => b.Address).ToHashSet();
        var eliminatedNonWrapperBranches = selectorBranchesBefore.Count(addr => !survivingBranches.Contains(addr));

        // 3. 在 E1/E2 已证的前提下，先删去只含 EndCatch 块的不可达异常边与 EndCatch 调用本身：
        //    wrapper 析构器为空，EndCatch 不会再抛出托管异常，其异常边上的落地块对托管异常不可达。
        var eliminatedEndCatches = 0;
        var eliminatedTerminateEdges = new HashSet<Block>();
        var eliminatedCleanupEdges = new HashSet<Block>();

        foreach (var block in function.Blocks.ToArray())
        {
            if (block.Handler is not { } pad) continue;
            if (!EndsCatchOnly(block, RoleOf)) continue;
            var sel = padSelectors.GetValueOrDefault(pad, -1);
            MachineFunction.RemoveEdgeAt(block, block.Successors.Count - 1);
            if (sel == 2 && IsTerminatePad(pad, RoleOf)) eliminatedTerminateEdges.Add(pad);
            else if (sel == 0) eliminatedCleanupEdges.Add(pad);
        }

        foreach (var block in function.Blocks)
        {
            for (var i = block.Statements.Count - 1; i >= 0; i--)
                if (block.Statements[i] is Call call && RoleOf(call) == ExceptionCallRole.EndCatch && call.Defines.Length == 0)
                {
                    block.Statements.RemoveAt(i);
                    eliminatedEndCatches++;
                }
        }

        var afterEndCatch = Lowering.Cleanup(function);
        if (afterEndCatch.Count > 0)
            return Fail(ExceptionFailureKind.Other, $"消去 EndCatch 后 SSA 不成立：{afterEndCatch[0]}");

        // 4. 严格核对仍可达的 selector=1（包装类捕获）落地块：折叠后的可达路径必须进入 BeginCatch，
        //    不得落入未捕获的 ResumeUnwind / Terminate（拦截 selector 分派两侧对调等对抗或畸形图）。
        foreach (var pad in function.Blocks.Where(b => b.IsLandingPad && b.Predecessors.Any(p => p.Handler == b)))
        {
            if (!padSelectors.TryGetValue(pad, out var selector)) continue;
            if (selector == 1)
            {
                if (!VerifyWrapperCatchPolarity(pad, RoleOf, out var polarityError))
                    return Fail(ExceptionFailureKind.UnrecognizedHelper, polarityError!);
            }
            else if (selector == 0)
            {
                if (ReachesBeginCatchBeforeTermination(pad, RoleOf))
                    return Fail(ExceptionFailureKind.UnrecognizedHelper, $"清理落地块 0x{pad.Start:x}（selector=0）非法到达 BeginCatch");
            }
        }

        // 5. 在 E1/E2 已证且极性通过的前提下，消去其余 K3 非托管异常簿记：
        //    - selector==2 且只调 Terminate 的落地块异常边删去；
        //    - selector==0 且只传 eh_exception 给 ResumeUnwind 的空清理异常边删去。
        foreach (var block in function.Blocks.ToArray())
        {
            if (block.Handler is not { } pad) continue;
            var sel = padSelectors.GetValueOrDefault(pad, -1);
            if (sel == 2 && IsTerminatePad(pad, RoleOf))
            {
                MachineFunction.RemoveEdgeAt(block, block.Successors.Count - 1);
                eliminatedTerminateEdges.Add(pad);
            }
            else if (sel == 0 && ResumesOnly(pad, RoleOf))
            {
                MachineFunction.RemoveEdgeAt(block, block.Successors.Count - 1);
                eliminatedCleanupEdges.Add(pad);
            }
        }

        var beforeContract = Lowering.Cleanup(function);
        if (beforeContract.Count > 0)
            return Fail(ExceptionFailureKind.Other, $"异常入口收缩前 SSA 不成立：{beforeContract[0]}");

        // 6. 收缩落地链（改写自旧版 ContractLandingChains），保持同 selector 落地块合并。
        ContractLandingChains(function, padSelectors);

        // 收缩后成为落地块的目标可能只是 Terminate（selector=2）或纯 ResumeUnwind（selector=0）。
        foreach (var block in function.Blocks.ToArray())
        {
            if (block.Handler is not { } pad) continue;
            var sel = padSelectors.GetValueOrDefault(pad, -1);
            if (sel == 0 && ResumesOnly(pad, RoleOf))
            {
                MachineFunction.RemoveEdgeAt(block, block.Successors.Count - 1);
                eliminatedCleanupEdges.Add(pad);
            }
            else if (sel == 2 && IsTerminatePad(pad, RoleOf))
            {
                MachineFunction.RemoveEdgeAt(block, block.Successors.Count - 1);
                eliminatedTerminateEdges.Add(pad);
            }
        }

        var afterContract = Lowering.Cleanup(function);
        if (afterContract.Count > 0)
            return Fail(ExceptionFailureKind.Other, $"异常入口收缩后 SSA 不成立：{afterContract[0]}");

        // 统计消去的清理与 terminate 落地块（按不再可达计）。
        var reachableNow = function.Blocks.ToHashSet();
        var eliminatedUnmanagedCleanups = cleanupPadsBefore.Count(p => !reachableNow.Contains(p))
            + eliminatedCleanupEdges.Count(p => !cleanupPadsBefore.Contains(p) && !reachableNow.Contains(p));
        var eliminatedTerminatePads = terminatePadsBefore.Count(p => !reachableNow.Contains(p))
            + eliminatedTerminateEdges.Count(p => !terminatePadsBefore.Contains(p) && !reachableNow.Contains(p));

        // 6. 将 BeginCatch + [wrapper+0] 译为 CatchEntry（直接交付托管异常对象）。
        //    若编译器在 selector 分派前把 eh_exception 暂存到不逃逸栈槽、在 BeginCatch/ResumeUnwind 前重载，先转发该暂存。
        if (ForwardEhExceptionSpills(function, ptrBits, (int)ptrBytes))
        {
            var afterForward = Lowering.Cleanup(function);
            if (afterForward.Count > 0)
                return Fail(ExceptionFailureKind.Other, $"转发异常入口暂存槽后 SSA 不成立：{afterForward[0]}");
        }

        var dom = Dominators.Compute(function);
        var activePads = function.Blocks.Where(b => b.IsLandingPad && b.Predecessors.Any(p => p.Handler == b)).ToArray();
        var catchEntries = new Dictionary<Block, CatchEntry>();
        var ehExceptionVars = CollectEhExceptionVariables(function);

        foreach (var block in function.Blocks.ToArray())
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call call || RoleOf(call) != ExceptionCallRole.BeginCatch)
                    continue;
                var arg0 = CallArg(call, convention, 0);
                if (arg0 is null || !TracesToEhException(function, arg0, ehExceptionVars))
                    return Fail(ExceptionFailureKind.UnrecognizedHelper, $"BeginCatch @0x{call.Address:x} 的实参未追溯到异常入口值");

                var pad = FindInnermostDominatingPad(block, activePads, dom);
                if (pad is null || padSelectors.GetValueOrDefault(pad, -1) != 1)
                    return Fail(ExceptionFailureKind.UnrecognizedHelper, $"BeginCatch @0x{call.Address:x} 不属于 selector=1 的托管包装捕获入口");
                if (catchEntries.ContainsKey(pad))
                    return Fail(ExceptionFailureKind.UnrecognizedHelper, $"处理入口 0x{pad.Start:x} 存在多个 BeginCatch");

                var wrapperVar = CallResult(call, convention, 0);
                if (wrapperVar is not null)
                {
                    if (!ValidateWrapperUses(function, wrapperVar, ptrBits, out var wrapperError))
                        return Fail(ExceptionFailureKind.UnrecognizedHelper, $"BeginCatch @0x{call.Address:x}：{wrapperError}");
                }

                var caughtVar = function.FreshTemporary(ptrBits);
                var entryStmt = new CatchEntry(call.Address, caughtVar);
                if (ReferenceEquals(block, pad))
                {
                    block.Statements[i] = entryStmt;
                }
                else
                {
                    // 将 CatchEntry 放置在支配它的处理入口块首（φ 之后），使入口即交付托管异常对象。
                    block.Statements[i] = new Nop(call.Address, "catch-entry-moved");
                    var insertAt = pad.Statements.TakeWhile(s => s is Phi).Count();
                    pad.Statements.Insert(insertAt, entryStmt);
                }

                if (wrapperVar is not null)
                    ReplaceWrapperLoads(function, wrapperVar, caughtVar, ptrBits);

                catchEntries[pad] = entryStmt;
            }
        }

        var afterBeginCatch = Lowering.Cleanup(function);
        if (afterBeginCatch.Count > 0)
            return Fail(ExceptionFailureKind.Other, $"捕获入口归一后 SSA 不成立：{afterBeginCatch[0]}");

        // 7. 重算支配树与每个活动处理入口的支配处理区，再翻译四种处理体出口：
        //    - 证明的 AllocateWrapper + Store + ThrowWrapper -> 同捕获对象在捕获区内译为 Rethrow，否则译为 OpKind.ThrowManaged；
        //    - RethrowActive (__cxa_rethrow) -> Rethrow；
        //    - RethrowManaged 在捕获区内且实参为本捕获对象 -> Rethrow；
        //    - ResumeUnwind (_Unwind_Resume) 在清理区内 -> ContinueUnwind。
        dom = Dominators.Compute(function);
        activePads = function.Blocks.Where(b => b.IsLandingPad && b.Predecessors.Any(p => p.Handler == b)).ToArray();
        var handlerRegions = activePads.ToDictionary(
            p => p,
            p => function.Blocks.Where(b => dom.Dominates(p.Index, b.Index)).ToHashSet());
        var activeCatchEntries = new Dictionary<Block, CatchEntry>();
        foreach (var pad in activePads)
            if (pad.Statements.OfType<CatchEntry>().FirstOrDefault() is { } ce)
                activeCatchEntries[pad] = ce;

        Block? InnermostHandler(Block block) => activePads
            .Where(p => handlerRegions[p].Contains(block))
            .OrderBy(p => handlerRegions[p].Count)
            .FirstOrDefault();

        (Block Pad, CatchEntry Entry)? EnclosingCatch(Block block) =>
            InnermostHandler(block) is { } pad && activeCatchEntries.TryGetValue(pad, out var ce)
                ? (pad, ce) : null;

        var translatedRethrows = 0;
        var translatedContinueUnwinds = 0;
        var translatedThrowManaged = 0;

        // 7a. 翻译 AllocateWrapper + Store + ThrowWrapper
        var defMap = BuildDefineMap(function);
        var allStmtsSnapshot = function.Blocks.SelectMany(b => b.Statements).ToArray();
        var wrapperThrows = new List<(Block ThrowBlock, Call ThrowCall, Block AllocBlock, Call AllocCall, Block WriteBlock, Store WriteStmt, Expr ExceptionExpr)>();

        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call throwCall || RoleOf(throwCall) != ExceptionCallRole.ThrowWrapper)
                    continue;
                if (!TryMatchWrapperThrow(function, block, i, throwCall, defMap, allStmtsSnapshot, contract, convention, facts.ImageContract.Image, ptrBits, ptrBytes, RoleOf,
                        out var allocBlock, out var allocCall, out var writeBlock, out var writeStmt, out var exceptionExpr, out var matchError))
                    return Fail(ExceptionFailureKind.UnrecognizedHelper, $"包装抛出 @0x{throwCall.Address:x}：{matchError}");
                wrapperThrows.Add((block, throwCall, allocBlock!, allocCall!, writeBlock!, writeStmt!, exceptionExpr!));
            }
        }

        foreach (var (throwBlock, throwCall, allocBlock, allocCall, writeBlock, writeStmt, exceptionExpr) in wrapperThrows)
        {
            var resolvedEx = RootExpr(exceptionExpr, defMap);
            var throwIdx = throwBlock.Statements.IndexOf(throwCall);
            if (throwIdx < 0) continue;

            if (EnclosingCatch(throwBlock) is { Entry: var ce } && resolvedEx is Use use && use.Variable == ce.Target)
            {
                throwBlock.Statements[throwIdx] = new Rethrow(throwCall.Address, new Use(ce.Target, ptrBits));
                translatedRethrows++;
            }
            else
            {
                throwBlock.Statements[throwIdx] = throwCall with
                {
                    Op = new(OpKind.ThrowManaged, null),
                    Arguments = [exceptionExpr],
                    Sources = [],
                    Results = [],
                    Defines = [],
                    DoesNotReturn = true,
                };
                translatedThrowManaged++;
            }

            var writeIdx = writeBlock.Statements.IndexOf(writeStmt);
            if (writeIdx >= 0) writeBlock.Statements[writeIdx] = new Nop(writeStmt.Address, "wrapped-exception-store");
            var allocIdx = allocBlock.Statements.IndexOf(allocCall);
            if (allocIdx >= 0) allocBlock.Statements[allocIdx] = new Nop(allocCall.Address, "wrapped-exception-alloc");
            if (allocBlock.Handler is not null && !allocBlock.Statements.Any(s => s is Call or Rethrow))
                MachineFunction.RemoveEdgeAt(allocBlock, allocBlock.Successors.Count - 1);
        }

        // 7b. 翻译 RethrowActive / RethrowManaged（捕获区内原样再抛）/ ResumeUnwind
        ehExceptionVars = CollectEhExceptionVariables(function);
        defMap = BuildDefineMap(function);
        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call call) continue;
                var role = RoleOf(call);
                switch (role)
                {
                    case ExceptionCallRole.RethrowActive:
                        if (EnclosingCatch(block) is not { Entry: var activeCe })
                            return Fail(ExceptionFailureKind.UnrecognizedHelper, $"无参再抛 @0x{call.Address:x} 不在捕获处理体内");
                        block.Statements[i] = new Rethrow(call.Address, new Use(activeCe.Target, ptrBits));
                        translatedRethrows++;
                        break;

                    case ExceptionCallRole.RethrowManaged:
                        var rethrowArg = CallArg(call, convention, 0);
                        if (rethrowArg is not null
                            && EnclosingCatch(block) is { Entry: var managedCe }
                            && RootExpr(rethrowArg, defMap) is Use ru && ru.Variable == managedCe.Target)
                        {
                            block.Statements[i] = new Rethrow(call.Address, new Use(managedCe.Target, ptrBits));
                            translatedRethrows++;
                        }
                        break;

                    case ExceptionCallRole.ResumeUnwind:
                        var unwindArg = CallArg(call, convention, 0);
                        var enclosing = InnermostHandler(block);
                        if (enclosing is null || activeCatchEntries.ContainsKey(enclosing))
                            return Fail(ExceptionFailureKind.UnrecognizedHelper, $"继续展开 @0x{call.Address:x} 不在清理处理体内");
                        if (unwindArg is null || !TracesToEhException(function, unwindArg, ehExceptionVars))
                            return Fail(ExceptionFailureKind.UnrecognizedHelper, $"继续展开 @0x{call.Address:x} 的实参未追溯到异常入口值");
                        block.Statements[i] = new ContinueUnwind(call.Address);
                        translatedContinueUnwinds++;
                        break;
                }
            }
        }

        // 8. 清理已无任何后续读取的不逃逸 eh_exception 栈暂存写入，再执行最终 SSA 清理。
        RemoveDeadEhExceptionSpills(function, ptrBits, (int)ptrBytes);
        var finalErrors = Lowering.Cleanup(function);
        if (finalErrors.Count > 0)
            return Fail(ExceptionFailureKind.Other, $"异常归一后 SSA 不成立：{finalErrors[0]}");

        // 9. 核对无残留的原生异常入口值、selector 或底层异常处理辅助函数调用。
        foreach (var block in function.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var expr in ExprMap.Operands(stmt).SelectMany(ExprMap.Walk))
                    if (expr is Intrinsic { Name: "eh_exception" or "eh_selector" } intr)
                        return Fail(ExceptionFailureKind.UnrecognizedHelper, $"残留未归一的异常内建 {intr.Name} @0x{stmt.Address:x}");
                if (stmt is Call { Op: null } residual)
                {
                    var role = RoleOf(residual);
                    if (role is ExceptionCallRole.BeginCatch or ExceptionCallRole.EndCatch
                        or ExceptionCallRole.ResumeUnwind or ExceptionCallRole.Terminate
                        or ExceptionCallRole.RethrowActive or ExceptionCallRole.AllocateWrapper
                        or ExceptionCallRole.ThrowWrapper)
                        return Fail(ExceptionFailureKind.UnrecognizedHelper, $"残留未归一的异常辅助函数 {role} @0x{residual.Address:x}");
                }
            }
        }

        // 10. 核对控制流不变式：带异常表的函数里，异常边只从调用（或再抛）语句出发，且该语句结束所在块；处理入口无普通入边。
        if (VerifyInvariant(function) is { } invError)
            return Fail(ExceptionFailureKind.InvariantViolated, invError);

        // 11. 汇总 W7 归一异常形状（每个活动处理入口、受保护块/调用点、入口交付值、四种显式出口）。
        dom = Dominators.Compute(function);
        var finalPads = function.Blocks.Where(b => b.IsLandingPad && b.Predecessors.Any(p => p.Handler == b)).ToArray();
        var handlers = new List<NormalizedHandler>(finalPads.Length);
        foreach (var pad in finalPads)
        {
            var body = function.Blocks.Where(b => dom.Dominates(pad.Index, b.Index)).ToHashSet();
            var entryCatch = pad.Statements.OfType<CatchEntry>().FirstOrDefault();
            var anyNestedCatch = body.Where(b => !ReferenceEquals(b, pad)).SelectMany(b => b.Statements).OfType<CatchEntry>()
                .Any(ce => !finalPads.Any(other => !ReferenceEquals(other, pad) && dom.Dominates(other.Index, function.Blocks.First(x => x.Statements.Contains(ce)).Index)));
            if (anyNestedCatch)
                return Fail(ExceptionFailureKind.UnrecognizedHelper, $"处理体 0x{pad.Start:x} 内存在不在处理入口处的 CatchEntry");

            var kind = entryCatch is not null ? HandlerEntryKind.Catch : HandlerEntryKind.Cleanup;
            var protectedBlocks = function.Blocks.Where(b => b.Handler == pad).ToArray();
            var protectedSites = protectedBlocks
                .Select(b => b.Statements.LastOrDefault(s => s is Call or Rethrow)?.Address ?? b.End)
                .ToArray();

            var exits = CollectHandlerExits(pad, body, finalPads, dom, RoleOf, facts);
            handlers.Add(new NormalizedHandler(
                pad.Start,
                kind,
                entryCatch?.Target,
                protectedBlocks.Select(b => b.Start).ToArray(),
                protectedSites,
                exits));
        }

        var hasReachableCleanupCopy = hadCatchPad && hadNonTrivialCleanupPad
            && handlers.Any(h => h.Kind == HandlerEntryKind.Cleanup);

        var stats = new ExceptionNormalizationStats(
            eliminatedNonWrapperBranches,
            eliminatedUnmanagedCleanups,
            eliminatedTerminatePads,
            eliminatedEndCatches,
            translatedRethrows,
            translatedContinueUnwinds,
            translatedThrowManaged,
            hasReachableCleanupCopy);

        return new NormalizedExceptions(ExceptionNormalizationStatus.Succeeded, ExceptionFailureKind.None, null, handlers.ToArray(), stats);
    }

    private static ulong OriginalLandingAddress(Block pad)
    {
        foreach (var stmt in pad.Statements)
            if (stmt is Define { Value: Intrinsic { Name: "eh_selector" or "eh_exception" } })
                return stmt.Address;
        return pad.Start >= MachineFunction.SyntheticBlockBase ? pad.End : pad.Start;
    }

    private static HashSet<ulong> CollectSelectorBranches(MachineFunction function)
    {
        var selectorVars = CollectIntrinsicVariables(function, "eh_selector");
        var result = new HashSet<ulong>();
        if (selectorVars.Count == 0) return result;
        foreach (var block in function.Blocks)
            foreach (var br in block.Statements.OfType<Branch>())
                if (ExprMap.Walk(br.Condition).OfType<Use>().Any(u => selectorVars.Contains(u.Variable)))
                    result.Add(br.Address);
        return result;
    }

    private static bool UsesSelectorIntrinsic(MachineFunction function, Expr expr)
    {
        var selectorVars = CollectIntrinsicVariables(function, "eh_selector");
        return ExprMap.Walk(expr).OfType<Use>().Any(u => selectorVars.Contains(u.Variable));
    }

    private static HashSet<Variable> CollectIntrinsicVariables(MachineFunction function, string intrinsicName)
    {
        var vars = new HashSet<Variable>();
        foreach (var block in function.Blocks)
            foreach (var d in block.Statements.OfType<Define>())
                if (d.Value is Intrinsic { Name: var name } && name == intrinsicName)
                    vars.Add(d.Target);
        if (vars.Count == 0) return vars;
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in function.Blocks)
                foreach (var stmt in block.Statements)
                {
                    if (stmt is Phi phi && phi.Sources.Any(s => s is not null && vars.Contains(s)) && vars.Add(phi.Target))
                        changed = true;
                    else if (stmt is Define def && ExprMap.Walk(def.Value).OfType<Use>().Any(u => vars.Contains(u.Variable)) && vars.Add(def.Target))
                        changed = true;
                }
        }
        return vars;
    }

    private static HashSet<Variable> CollectEhExceptionVariables(MachineFunction function)
    {
        var vars = new HashSet<Variable>();
        foreach (var block in function.Blocks)
            foreach (var d in block.Statements.OfType<Define>())
                if (d.Value is Intrinsic { Name: "eh_exception" })
                    vars.Add(d.Target);
        if (vars.Count == 0) return vars;
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in function.Blocks)
                foreach (var stmt in block.Statements)
                {
                    if (stmt is Phi phi && phi.Sources.All(s => s is not null && vars.Contains(s)) && vars.Add(phi.Target))
                        changed = true;
                    else if (stmt is Define def && def.Value is Use u && vars.Contains(u.Variable) && vars.Add(def.Target))
                        changed = true;
                }
        }
        return vars;
    }

    private static bool TracesToEhException(MachineFunction function, Expr expr, HashSet<Variable> ehVars)
    {
        var defs = BuildDefineMap(function);
        var root = RootExpr(expr, defs);
        return root is Intrinsic { Name: "eh_exception" } || root is Use u && ehVars.Contains(u.Variable);
    }

    /// <summary>
    /// 转发不逃逸栈槽中的 eh_exception 暂存：当编译器在 selector 分派前把 eh_exception 写入本帧不逃逸槽、
    /// 随后沿单一路径重载用于 BeginCatch / ResumeUnwind 时，用暂存的 SSA 值替换该重载。
    /// 不触碰任何托管局部或逃逸槽。
    /// </summary>
    private static bool ForwardEhExceptionSpills(MachineFunction function, int ptrBits, int ptrBytes)
    {
        var ehVars = CollectEhExceptionVariables(function);
        if (ehVars.Count == 0) return false;
        var (offsets, unescapedSlots) = CollectUnescapedPointerSlots(function, ptrBits, ptrBytes);
        if (unescapedSlots.Count == 0) return false;

        var changed = false;
        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Define { Value: Load { Width: var w, Address: var addr } } def || w != ptrBits)
                    continue;
                if (offsets.At(addr) is not { } slotOffset || !unescapedSlots.Contains(slotOffset))
                    continue;
                var point = new StatementPoint(block, i);
                Expr? reached = null;
                foreach (var prev in NativePaths.BeforeOnSinglePath(point, requireExclusiveExit: false))
                {
                    if (prev is Store s && offsets.At(s.Target) == slotOffset)
                    {
                        if (s.Value.Width == ptrBits && TracesToEhException(function, s.Value, ehVars))
                            reached = s.Value;
                        break;
                    }
                }
                if (reached is not null)
                {
                    block.Statements[i] = def with { Value = reached };
                    changed = true;
                }
            }
        }
        return changed;
    }

    /// <summary>删除已无任何可达读取的不逃逸 eh_exception 栈暂存写入。</summary>
    private static void RemoveDeadEhExceptionSpills(MachineFunction function, int ptrBits, int ptrBytes)
    {
        var ehVars = CollectEhExceptionVariables(function);
        if (ehVars.Count == 0) return;
        var (offsets, unescapedSlots) = CollectUnescapedPointerSlots(function, ptrBits, ptrBytes);
        if (unescapedSlots.Count == 0) return;

        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Store store || store.Value.Width != ptrBits) continue;
                if (offsets.At(store.Target) is not { } slotOffset || !unescapedSlots.Contains(slotOffset)) continue;
                if (!TracesToEhException(function, store.Value, ehVars)) continue;
                if (!HasReachableLoad(block, i + 1, slotOffset, offsets))
                    block.Statements[i] = new Nop(store.Address, "eh-exception-spill");
            }
        }
    }

    private static bool HasReachableLoad(Block startBlock, int startIndex, long slotOffset, FrameOffsets offsets)
    {
        var visitedBlocks = new HashSet<Block>();
        var work = new Stack<(Block Block, int Index)>();
        work.Push((startBlock, startIndex));
        while (work.TryPop(out var item))
        {
            var (block, index) = item;
            var killed = false;
            for (var j = index; j < block.Statements.Count; j++)
            {
                var stmt = block.Statements[j];
                if (ExprMap.Operands(stmt).SelectMany(ExprMap.Walk).OfType<Load>().Any(l => offsets.At(l.Address) == slotOffset))
                    return true;
                if (stmt is Store s && offsets.At(s.Target) == slotOffset)
                {
                    killed = true;
                    break;
                }
            }
            if (killed) continue;
            foreach (var succ in block.Successors)
                if (visitedBlocks.Add(succ))
                    work.Push((succ, 0));
        }
        return false;
    }

    private static (FrameOffsets Offsets, HashSet<long> UnescapedSlots) CollectUnescapedPointerSlots(MachineFunction function, int ptrBits, int ptrBytes)
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        var offsets = new FrameOffsets(mergeAlternatives: false);
        var definitions = statements.OfType<Define>().ToArray();
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var define in definitions) changed |= offsets.Learn(define);
        }

        var accesses = new List<(long Offset, int Width)>();
        var escapes = new List<long>();
        void Visit(Expr e)
        {
            if (e is Load load && offsets.At(load.Address) is { } loaded)
            {
                accesses.Add((loaded, load.Width));
                return;
            }
            if (offsets.At(e) is { } escaped) { escapes.Add(escaped); return; }
            foreach (var child in ExprMap.Children(e)) Visit(child);
        }

        foreach (var statement in statements)
        {
            switch (statement)
            {
                case Define define when offsets.At(define.Target) is not null: break;
                case Store store when offsets.At(store.Target) is { } stored:
                    accesses.Add((stored, store.Value.Width));
                    Visit(store.Value);
                    break;
                case Phi phi:
                    foreach (var source in phi.Sources)
                        if (offsets.At(source) is { } merged) escapes.Add(merged);
                    break;
                default:
                    foreach (var operand in ExprMap.Operands(statement)) Visit(operand);
                    break;
            }
        }

        var candidates = new HashSet<long>();
        var groups = new List<List<(long Offset, int Width)>>();
        foreach (var access in accesses.OrderBy(a => a.Offset))
        {
            if (groups.Count == 0 || access.Offset >= groups[^1].Max(a => a.Offset + Math.Max(1, a.Width / 8)))
                groups.Add([]);
            groups[^1].Add(access);
        }
        foreach (var group in groups)
        {
            if (group.Select(a => a.Offset).Distinct().Count() != 1 || group.Select(a => a.Width).Distinct().Count() != 1)
                continue;
            var offset = group[0].Offset;
            var width = group[0].Width;
            if (offset >= 0 || width != ptrBits || offset + ptrBytes > 0) continue;
            if (escapes.Any(e => FrameOffsets.Overlaps(e, null, offset, ptrBytes))) continue;
            candidates.Add(offset);
        }
        return (offsets, candidates);
    }

    /// <summary>
    /// 核对 selector=1（包装类捕获）落地块在 selector 折叠后的极性：
    /// 沿落地块出发的每条正常路径，在到达 ResumeUnwind / Terminate / Return / 出口之前必须先进入 BeginCatch。
    /// 若 selector 分派的两侧被对调，托管异常会直接进入清理或 ResumeUnwind 而跳过 BeginCatch，此处必然拒绝。
    /// </summary>
    private static bool VerifyWrapperCatchPolarity(Block pad, Func<Call, ExceptionCallRole> roleOf, out string? error)
    {
        error = null;
        var visited = new HashSet<Block>();
        var work = new Stack<Block>();
        work.Push(pad);
        var sawBeginCatch = false;

        while (work.TryPop(out var block))
        {
            if (!visited.Add(block)) continue;
            var hitBeginCatch = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is Call call)
                {
                    var role = roleOf(call);
                    if (role == ExceptionCallRole.BeginCatch)
                    {
                        sawBeginCatch = true;
                        hitBeginCatch = true;
                        break;
                    }
                    if (role is ExceptionCallRole.ResumeUnwind or ExceptionCallRole.Terminate)
                    {
                        error = $"selector=1 捕获入口 0x{pad.Start:x} 未经 BeginCatch 即到达 {role} @0x{call.Address:x}";
                        return false;
                    }
                }
                else if (stmt is Return or Trap)
                {
                    error = $"selector=1 捕获入口 0x{pad.Start:x} 未经 BeginCatch 即结束于 0x{stmt.Address:x}";
                    return false;
                }
            }
            if (hitBeginCatch) continue;
            if (block.NormalSuccessorCount == 0)
            {
                error = $"selector=1 捕获入口 0x{pad.Start:x} 存在未进入 BeginCatch 的终止路径（块 0x{block.Start:x}）";
                return false;
            }
            foreach (var succ in block.NormalSuccessors)
                work.Push(succ);
        }

        if (!sawBeginCatch)
        {
            error = $"selector=1 捕获入口 0x{pad.Start:x} 未到达任何 BeginCatch";
            return false;
        }
        return true;
    }

    private static bool ReachesBeginCatchBeforeTermination(Block pad, Func<Call, ExceptionCallRole> roleOf)
    {
        var visited = new HashSet<Block>();
        var work = new Stack<Block>();
        work.Push(pad);
        while (work.TryPop(out var block))
        {
            if (!visited.Add(block)) continue;
            var stopped = false;
            foreach (var stmt in block.Statements)
            {
                if (stmt is Call call)
                {
                    var role = roleOf(call);
                    if (role == ExceptionCallRole.BeginCatch) return true;
                    if (role is ExceptionCallRole.ResumeUnwind or ExceptionCallRole.Terminate) { stopped = true; break; }
                }
            }
            if (!stopped)
                foreach (var succ in block.NormalSuccessors) work.Push(succ);
        }
        return false;
    }

    /// <summary>块中的调用全部是 EndCatch。</summary>
    private static bool EndsCatchOnly(Block block, Func<Call, ExceptionCallRole> roleOf) =>
        block.Statements.Any(s => s is Call c && roleOf(c) == ExceptionCallRole.EndCatch)
        && block.Statements.All(s => s is not Call call || roleOf(call) == ExceptionCallRole.EndCatch);

    /// <summary>catch(...) 之后只调 Terminate 的落地块（noexcept 析构中再次抛出）。</summary>
    private static bool IsTerminatePad(Block pad, Func<Call, ExceptionCallRole> roleOf) =>
        pad.Statements.OfType<Call>().Any(c => roleOf(c) == ExceptionCallRole.Terminate)
        && pad.Statements.All(s => s is Nop or Define { Value: Const or Intrinsic { Name: "eh_exception" or "eh_selector" } }
            || s is Call c && roleOf(c) is ExceptionCallRole.Terminate or ExceptionCallRole.BeginCatch);

    /// <summary>从清理落地块沿唯一后继走到 ResumeUnwind，途中只传递异常值。</summary>
    private static bool ResumesOnly(Block pad, Func<Call, ExceptionCallRole> roleOf)
    {
        var visited = new HashSet<Block>();
        for (var block = pad; visited.Add(block); block = block.Successors[0])
        {
            if (block.Statements.OfType<Call>().Any(c => roleOf(c) == ExceptionCallRole.ResumeUnwind))
                return block.Statements.All(s => s is Nop or Phi or Define { Value: Intrinsic { Name: "eh_exception" } or Use }
                    || s is Call c && roleOf(c) == ExceptionCallRole.ResumeUnwind);
            if (block.Handler is not null || block.Successors.Count != 1
                || !block.Statements.All(s => s is Nop or Phi or Jump or Define { Value: Intrinsic { Name: "eh_exception" } or Use }))
                return false;
        }
        return false;
    }

    private static Expr? CallArg(Call call, CallingConvention convention, int position)
    {
        if (position < 0 || position >= convention.IntegerArguments.Length) return null;
        var idx = call.ArgumentIndex(convention.IntegerArguments[position]);
        return idx >= 0 && idx < call.Arguments.Length ? call.Arguments[idx] : null;
    }

    private static Variable? CallResult(Call call, CallingConvention convention, int position)
    {
        if (position < 0 || position >= convention.IntegerResults.Length) return null;
        var reg = convention.IntegerResults[position];
        var idx = Array.IndexOf(call.Results, reg);
        return idx >= 0 && idx < call.Defines.Length ? call.Defines[idx] : null;
    }

    private static Block? FindInnermostDominatingPad(Block block, Block[] pads, Dominators dom) =>
        pads.Where(p => dom.Dominates(p.Index, block.Index))
            .OrderByDescending(p => p.Index)
            .FirstOrDefault();

    private static bool ValidateWrapperUses(MachineFunction function, Variable wrapperVar, int ptrBits, out string? error)
    {
        error = null;
        var aliases = CollectCopyAliases(function, wrapperVar);
        foreach (var block in function.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is Phi phi)
                {
                    if (phi.Sources.Any(s => s is not null && aliases.Contains(s)))
                    {
                        error = $"包装指针 {wrapperVar} 流入 φ @0x{phi.Address:x}";
                        return false;
                    }
                    continue;
                }
                if (stmt is Define def && def.Value is Use u && aliases.Contains(u.Variable) && u.Width == ptrBits)
                    continue;

                foreach (var operand in ExprMap.Operands(stmt))
                {
                    if (!CheckWrapperExprUses(operand, aliases, ptrBits, out error))
                        return false;
                }
            }
        }
        return true;
    }

    private static bool CheckWrapperExprUses(Expr expr, HashSet<Variable> aliases, int ptrBits, out string? error)
    {
        error = null;
        if (expr is Load load && IsWrapperOffsetZero(load.Address, aliases, ptrBits))
        {
            if (load.Width != ptrBits)
            {
                error = $"包装指针首字段读取宽度为 {load.Width}（期望 {ptrBits}）";
                return false;
            }
            return true;
        }
        if (expr is Use u && aliases.Contains(u.Variable))
        {
            error = $"包装指针 {u.Variable} 被非首字段读取形式使用";
            return false;
        }
        foreach (var child in ExprMap.Children(expr))
            if (!CheckWrapperExprUses(child, aliases, ptrBits, out error))
                return false;
        return true;
    }

    private static bool IsWrapperOffsetZero(Expr address, HashSet<Variable> aliases, int ptrBits) => address switch
    {
        Use u => u.Width == ptrBits && aliases.Contains(u.Variable),
        Binary { Op: BinOp.Add, Left: var left, Right: Const { Value: 0 } } => IsWrapperOffsetZero(left, aliases, ptrBits),
        _ => false,
    };

    private static void ReplaceWrapperLoads(MachineFunction function, Variable wrapperVar, Variable caughtVar, int ptrBits)
    {
        var aliases = CollectCopyAliases(function, wrapperVar);
        Expr Rewrite(Expr expr) => ExprMap.Map(expr, e =>
            e is Load load && load.Width == ptrBits && IsWrapperOffsetZero(load.Address, aliases, ptrBits)
                ? new Use(caughtVar, ptrBits)
                : null);

        foreach (var block in function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var stmt = block.Statements[i];
                if (stmt is Define def && def.Value is Use u && aliases.Contains(u.Variable))
                    continue;
                block.Statements[i] = ExprMap.MapOperands(stmt, Rewrite);
            }
        }
    }

    private static HashSet<Variable> CollectCopyAliases(MachineFunction function, Variable root)
    {
        var aliases = new HashSet<Variable> { root };
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in function.Blocks)
                foreach (var def in block.Statements.OfType<Define>())
                    if (def.Value is Use u && aliases.Contains(u.Variable) && u.Width == def.Target.Width && aliases.Add(def.Target))
                        changed = true;
        }
        return aliases;
    }

    private static Dictionary<Variable, Expr> BuildDefineMap(MachineFunction function)
    {
        var values = new Dictionary<Variable, Expr>();
        foreach (var block in function.Blocks)
            foreach (var d in block.Statements.OfType<Define>())
                values[d.Target] = d.Value;
        foreach (var (_, d) in function.Dead)
            values.TryAdd(d.Target, d.Value);
        return values;
    }

    private static Expr RootExpr(Expr e, Dictionary<Variable, Expr> values, int depth = 32) => depth == 0 ? e : e switch
    {
        Use u when values.TryGetValue(u.Variable, out var v) && u.Width == v.Width => RootExpr(v, values, depth - 1),
        Ir.Convert c when Fold.IsBitIdentity(c.Kind, c.Operand.Width, c.Width) => RootExpr(c.Operand, values, depth - 1),
        Binary { Op: BinOp.Add, Right: Const { Value: 0 } } b when b.Left.Width == b.Width => RootExpr(b.Left, values, depth - 1),
        _ => e,
    };

    private static bool TryMatchWrapperThrow(
        MachineFunction function,
        Block throwBlock,
        int throwIndex,
        Call throwCall,
        Dictionary<Variable, Expr> defMap,
        Stmt[] allStmts,
        IExceptionContract contract,
        CallingConvention convention,
        ImageDocument image,
        int ptrBits,
        ulong ptrBytes,
        Func<Call, ExceptionCallRole> roleOf,
        out Block? allocBlock,
        out Call? allocCall,
        out Block? writeBlock,
        out Store? writeStmt,
        out Expr? exceptionExpr,
        out string? error)
    {
        allocBlock = null;
        allocCall = null;
        writeBlock = null;
        writeStmt = null;
        exceptionExpr = null;
        error = null;

        var arg0 = CallArg(throwCall, convention, 0);
        var arg1 = CallArg(throwCall, convention, 1);
        var arg2 = CallArg(throwCall, convention, 2);
        if (arg0 is null || arg1 is null || arg2 is null)
        {
            error = "ThrowWrapper 缺少实参";
            return false;
        }
        if (RootExpr(arg1, defMap) is not Const typeInfo || !contract.IsWrapperTypeInfo(image, typeInfo.Value)
            || RootExpr(arg2, defMap) is not Const { Value: 0 })
        {
            error = "ThrowWrapper 的 RTTI 不是托管包装类或析构器非空";
            return false;
        }
        var wrapper = RootExpr(arg0, defMap);
        if (wrapper is not Use wrapperUse || wrapperUse.Width != ptrBits)
        {
            error = "ThrowWrapper 的包装地址不是有效 SSA 根";
            return false;
        }

        // 定位对应的 AllocateWrapper 调用
        Block? foundAllocBlock = null;
        Call? foundAlloc = null;
        foreach (var b in function.Blocks)
            foreach (var c in b.Statements.OfType<Call>())
                if (c.Defines.Contains(wrapperUse.Variable))
                {
                    if (foundAlloc is not null) { error = "包装变量存在多个定义"; return false; }
                    foundAllocBlock = b;
                    foundAlloc = c;
                }

        if (foundAlloc is null || foundAllocBlock is null || roleOf(foundAlloc) != ExceptionCallRole.AllocateWrapper
            || CallResult(foundAlloc, convention, 0) != wrapperUse.Variable
            || CallArg(foundAlloc, convention, 0) is not { } sizeArg
            || RootExpr(sizeArg, defMap) is not Const sizeConst || sizeConst.Value != ptrBytes)
        {
            error = "ThrowWrapper 未配对到指针宽度的 AllocateWrapper";
            return false;
        }

        // 检查 AllocateWrapper 除结果寄存器外的保守破坏定义未被 ThrowWrapper 之外的语句使用。
        var extraDefines = foundAlloc.Defines.Where(d => d is not null && d != wrapperUse.Variable).ToHashSet();
        if (extraDefines.Count > 0 && allStmts.Any(s => !ReferenceEquals(s, foundAlloc) && !ReferenceEquals(s, throwCall) && s.Inputs().Any(extraDefines.Contains)))
        {
            error = "AllocateWrapper 的其余保守输出寄存器被后续使用";
            return false;
        }

        // 沿唯一路径回溯至 AllocateWrapper，只允许恰好一次写 wrapper+0 的 Store 及纯定义/跳转。
        Block? foundWriteBlock = null;
        Store? foundWrite = null;
        var paired = false;
        var site = new StatementPoint(throwBlock, throwIndex);
        var currentBlock = throwBlock;
        var stmtOwner = new Dictionary<Stmt, Block>(ReferenceEqualityComparer.Instance);
        foreach (var b in function.Blocks)
            foreach (var s in b.Statements)
                stmtOwner[s] = b;

        foreach (var statement in NativePaths.BeforeOnSinglePath(site, requireExclusiveExit: true))
        {
            if (ReferenceEquals(statement, foundAlloc)) { paired = foundWrite is not null; break; }
            if (statement is Store s)
            {
                if (foundWrite is not null || s.Value.Width != ptrBits || RootExpr(s.Target, defMap) != wrapper) break;
                foundWrite = s;
                foundWriteBlock = stmtOwner[s];
            }
            else if (statement is not (Define or Phi or Jump or Nop)) break;
        }
        _ = currentBlock;

        if (!paired || foundWrite is null || foundWriteBlock is null)
        {
            error = "AllocateWrapper / Store / ThrowWrapper 不在唯一路径上或缺少首字段写入";
            return false;
        }

        // 核对包装缓冲区不逃逸，且写入的异常值不引用包装缓冲区本身。
        var escaped = allStmts.Any(s => !ReferenceEquals(s, throwCall) && !ReferenceEquals(s, foundWrite) &&
            (s is Phi p ? p.Sources.Any(v => v is not null && RootExpr(new Use(v, v.Width), defMap) == wrapper)
            : !(s is Define d && RootExpr(d.Value, defMap) == wrapper)
                && ExprMap.Operands(s).SelectMany(ExprMap.Walk).OfType<Use>().Any(u => RootExpr(new Use(u.Variable, u.Variable.Width), defMap) == wrapper)));
        if (escaped || ExprMap.Walk(foundWrite.Value).OfType<Use>().Any(u => RootExpr(new Use(u.Variable, u.Variable.Width), defMap) == wrapper))
        {
            error = "AllocateWrapper 返回的包装缓冲区逃逸";
            return false;
        }

        allocBlock = foundAllocBlock;
        allocCall = foundAlloc;
        writeBlock = foundWriteBlock;
        writeStmt = foundWrite;
        exceptionExpr = foundWrite.Value;
        return true;
    }

    private static string? VerifyInvariant(MachineFunction function)
    {
        foreach (var block in function.Blocks)
        {
            if (block.Handler is not null)
            {
                if (block.Statements.Count == 0 || block.Statements[^1] is not (Call or Rethrow))
                    return $"异常边所在块 0x{block.Start:x} 不是以调用或再抛语句结束";
                var throwingCount = block.Statements.Count(s => s is Call or Rethrow);
                if (throwingCount != 1)
                    return $"异常边所在块 0x{block.Start:x} 含 {throwingCount} 条可抛语句（预期 1 条且位于块尾）";
            }
            if (block.IsLandingPad && block.Predecessors.Count > 0)
            {
                for (var i = 0; i < block.Predecessors.Count; i++)
                {
                    var pred = block.Predecessors[i];
                    var slot = MachineFunction.SuccessorIndex(block, i);
                    if (pred.Handler != block || slot != pred.Successors.Count - 1)
                        return $"处理入口 0x{block.Start:x} 存在非异常前驱 0x{pred.Start:x}";
                }
            }
        }
        return null;
    }

    private static NormalizedHandlerExit[] CollectHandlerExits(
        Block pad,
        HashSet<Block> body,
        Block[] allPads,
        Dominators dom,
        Func<Call, ExceptionCallRole> roleOf,
        ILiftingFacts facts)
    {
        var exits = new List<NormalizedHandlerExit>();
        foreach (var block in body.OrderBy(b => b.Index))
        {
            // 若该块属于某个嵌套在内层的处理体，则它的出口归内层处理体，不重复计入外层。
            if (allPads.Any(other => !ReferenceEquals(other, pad) && body.Contains(other) && dom.Dominates(other.Index, block.Index)))
                continue;

            foreach (var stmt in block.Statements)
            {
                switch (stmt)
                {
                    case Rethrow r:
                        exits.Add(new(block.Start, r.Address, HandlerExitKind.RethrowSame));
                        break;
                    case ContinueUnwind cu:
                        exits.Add(new(block.Start, cu.Address, HandlerExitKind.ContinueUnwind));
                        break;
                    case Return ret:
                        exits.Add(new(block.Start, ret.Address, HandlerExitKind.Normal, null));
                        break;
                    case Call { IsTail: true } tail:
                        exits.Add(new(block.Start, tail.Address, HandlerExitKind.Normal, null));
                        break;
                    case Call call when call.Op?.Kind is OpKind.Throw or OpKind.ThrowNew or OpKind.ThrowManaged or OpKind.Rethrow
                        || roleOf(call) == ExceptionCallRole.RethrowManaged
                        || call is { Kind: CallKind.Direct, Target: Const ct }
                            && facts.Helpers.At(ct.Value)?.Kind is HelperKind.Raise or HelperKind.Throw or HelperKind.Rethrow:
                        exits.Add(new(block.Start, call.Address, HandlerExitKind.ThrowNew));
                        break;
                }
            }

            foreach (var succ in block.NormalSuccessors)
            {
                if (!body.Contains(succ))
                    exits.Add(new(block.Start, block.Statements.LastOrDefault()?.Address ?? block.End, HandlerExitKind.Normal, succ.Start));
            }
        }
        return exits.ToArray();
    }

    // ---- 落地链收缩（改写自旧版 Recovery/Control/ExceptionNormalization.cs）----

    /// <summary>落地链上的语句：φ、跳转、空语句，异常值或不读内存的计算。</summary>
    private static bool Passing(Stmt statement) => statement is Phi or Jump or Nop or Define { Value: Intrinsic { Name: "eh_exception" } }
        || statement is Define { Value: var value } && Computed(value);

    /// <summary>只由变量和常量算出的值，在每个抛出点重新计算结果不变。</summary>
    private static bool Computed(Expr value) => ExprMap.Walk(value).All(e => e is not (Load or Intrinsic or Unknown));

    private abstract record Arrival;
    private sealed record Outside(Variable Variable) : Arrival;
    private sealed record Calculated(Define Definition) : Arrival;
    private sealed record Thrown(Define Definition) : Arrival;

    private sealed record Chain(Block[] Blocks, Block[] Throwers, Arrival[][] Values, long? Selector);

    /// <summary>
    /// 落地链：从落地块起，只含 φ、跳转、空语句、异常值与纯计算的直线路径，后续块只从前一块进入，止于第一个其他块（目标）。
    /// 收缩后抛出点的异常边直接指向目标，并保持合并的落地块具有相同的托管过滤序号。
    /// </summary>
    private static void ContractLandingChains(MachineFunction function, Dictionary<Block, long> padSelectors)
    {
        foreach (var target in function.Blocks.ToArray())
        {
            if (!function.Blocks.Contains(target)) continue;
            var phis = target.Statements.TakeWhile(s => s is Phi).Cast<Phi>().ToArray();
            var chains = new List<(int Predecessor, Chain Chain)>();
            for (var k = 0; k < target.Predecessors.Count; k++)
                if (Trace(function, target, k, phis, padSelectors) is { } chain) chains.Add((k, chain));
            if (chains.Count == 0 || target == function.EntryBlock) continue;

            // 只允许同一种托管过滤序号的落地链合入同一目标。
            var selectors = chains.Select(c => c.Chain.Selector).Distinct().ToArray();
            if (selectors is not [long commonSelector]) continue;
            if (padSelectors.TryGetValue(target, out var existingSel) && existingSel != commonSelector) continue;

            // 保留仍由普通代码进入的正文；只有异常入边可以直接接入落地入口。
            if (Enumerable.Range(0, target.Predecessors.Count).Except(chains.Select(c => c.Predecessor))
                .Any(i => MachineFunction.SuccessorIndex(target, i) < target.Predecessors[i].NormalSuccessors.Count())) continue;

            // 由异常值组成的 φ：目标的每个前驱都是链，且在每个抛出点都给出异常值。
            var thrown = Enumerable.Range(0, phis.Length).Where(i => chains.Any(c => c.Chain.Values.Any(v => v[i] is Thrown))).ToArray();
            if (thrown.Length > 0 && (chains.Count != target.Predecessors.Count
                || thrown.Any(i => chains.Any(c => c.Chain.Values.Any(v => v[i] is not Thrown))))) continue;

            foreach (var (_, chain) in chains)
                MachineFunction.RemoveEdge(chain.Blocks[^1], target);
            var ordinary = Enumerable.Range(0, phis.Length).Except(thrown).ToArray();
            if (thrown.Length > 0)
            {
                var entries = thrown.Select(i => (Stmt)new Define(phis[i].Address, phis[i].Target, ((Thrown)chains[0].Chain.Values[0][i]).Definition.Value)).ToArray();
                target.Statements.RemoveAll(s => s is Phi phi && thrown.Any(i => phis[i].Target == phi.Target));
                target.Statements.InsertRange(ordinary.Length, entries);
            }
            foreach (var (_, chain) in chains)
            {
                for (var t = 0; t < chain.Throwers.Length; t++)
                {
                    var thrower = chain.Throwers[t];
                    var insert = thrower.Statements.FindLastIndex(s => s is Call);
                    if (insert < 0) insert = thrower.Statements.Count;
                    var sources = new Dictionary<Variable, Variable>();
                    foreach (var index in ordinary)
                        switch (chain.Values[t][index])
                        {
                            case Outside outside: sources[phis[index].Target] = outside.Variable; break;
                            case Calculated calculated:
                                var fresh = function.FreshTemporary(calculated.Definition.Target.Width);
                                thrower.Statements.Insert(insert++, new Define(calculated.Definition.Address, fresh, calculated.Definition.Value));
                                sources[phis[index].Target] = fresh;
                                break;
                        }
                    MachineFunction.RemoveEdgeAt(thrower, thrower.Successors.Count - 1);
                    MachineFunction.AddEdge(thrower, target, phi => sources[phi.Target], exceptional: true);
                }
                for (var b = chain.Blocks.Length - 1; b > 0; b--)
                    MachineFunction.RemoveEdge(chain.Blocks[b - 1], chain.Blocks[b]);
                foreach (var block in chain.Blocks) function.Blocks.Remove(block);
            }
            target.IsLandingPad = true;
            padSelectors[target] = commonSelector;
        }
        function.Renumber();
    }

    private static Chain? Trace(MachineFunction function, Block target, int k, Phi[] phis, Dictionary<Block, long> padSelectors)
    {
        var blocks = new List<Block> { target.Predecessors[k] };
        while (true)
        {
            var current = blocks[0];
            if (current == target || current.Handler is not null || !current.Statements.All(Passing)
                || current.Successors is not [var next] || next != (blocks.Count > 1 ? blocks[1] : target)) return null;
            if (current.IsLandingPad && current.Predecessors.Count > 0 && current.Predecessors
                .Select((p, i) => p.Handler == current && MachineFunction.SuccessorIndex(current, i) == p.Successors.Count - 1).All(exceptional => exceptional)) break;
            if (blocks.Count >= 8 || current.Predecessors is not [var previous] || previous.Successors is not [_] || blocks.Contains(previous)) return null;
            blocks.Insert(0, previous);
        }
        var pad = blocks[0];
        var throwers = pad.Predecessors.ToArray();
        var definitions = new Dictionary<Variable, Stmt>();
        foreach (var statement in blocks.SelectMany(b => b.Statements))
            switch (statement)
            {
                case Define d: definitions[d.Target] = d; break;
                case Phi p: definitions[p.Target] = p; break;
            }
        // 链上的定义只能作为目标 φ 在这条入边上的输入。
        foreach (var block in function.Blocks.Where(b => !blocks.Contains(b)))
            foreach (var statement in block.Statements)
            {
                var used = statement is Phi phi
                    ? phi.Sources.Where((v, j) => v is not null && !(block == target && j == k))
                    : ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Use>().Select(u => u.Variable);
                if (used.Any(v => v is not null && definitions.ContainsKey(v))) return null;
            }
        Arrival? Arrive(Variable? value, int thrower)
        {
            for (var step = 0; step <= blocks.Count; step++)
            {
                if (value is null) return null;
                if (!definitions.TryGetValue(value, out var definition)) return new Outside(value);
                switch (definition)
                {
                    case Define { Value: Intrinsic } exception: return new Thrown(exception);
                    case Define computed:
                        var available = true;
                        var expression = ExprMap.Map(computed.Value, e =>
                        {
                            if (e is not Use use) return null;
                            switch (Arrive(use.Variable, thrower))
                            {
                                case Outside(var outside) when !Results(throwers[thrower]).Contains(outside):
                                    return use with { Variable = outside };
                                case Calculated { Definition.Value: var inner }:
                                    return inner;
                                default:
                                    available = false;
                                    return null;
                            }
                        });
                        return available ? new Calculated(computed with { Value = expression }) : null;
                    case Phi phi: value = pad.Statements.Contains(phi) ? phi.Sources[thrower] : phi.Sources[0]; break;
                }
            }
            return null;
        }
        var values = new Arrival[throwers.Length][];
        for (var t = 0; t < throwers.Length; t++)
        {
            values[t] = new Arrival[phis.Length];
            for (var i = 0; i < phis.Length; i++)
                if (Arrive(phis[i].Sources[k], t) is { } arrival) values[t][i] = arrival;
                else return null;
        }
        long? sel = padSelectors.TryGetValue(pad, out var s) ? s : null;
        return new Chain(blocks.ToArray(), throwers, values, sel);
    }

    private static IEnumerable<Variable> Results(Block thrower) => thrower.Statements.OfType<Call>().SelectMany(c => c.Defines.OfType<Variable>());
}

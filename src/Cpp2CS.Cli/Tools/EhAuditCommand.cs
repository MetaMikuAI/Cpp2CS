using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Model;
using Cpp2CS.Pipeline;
using Cpp2CS.Waist;

namespace Cpp2CS.Cli;

/// <summary>P5.2 第一步核对工具：打印 W7 归一异常形状、跑全库归一普查与 selector 极性对调对抗核验。</summary>
internal static class EhAuditCommand
{
    public static void PrintNormalizedShape(MachineFunction function, TextWriter output)
    {
        var norm = function.NormalizedExceptions;
        if (norm is null)
        {
            output.WriteLine("  [EH] 无异常表");
            return;
        }
        output.WriteLine($"  [EH] status={norm.Status} failureKind={norm.FailureKind}{(norm.FailureReason is null ? "" : $" reason={norm.FailureReason}")}");
        var s = norm.Stats;
        output.WriteLine($"  [EH] stats: nonWrapperBranches={s.EliminatedNonWrapperBranches} unmanagedCleanups={s.EliminatedUnmanagedCleanups} terminatePads={s.EliminatedTerminatePads} endCatches={s.EliminatedEndCatches} rethrows={s.TranslatedRethrows} continueUnwinds={s.TranslatedContinueUnwinds} throwManaged={s.TranslatedThrowManaged} reachableCleanupCopy={s.HasReachableCleanupCopy}");
        foreach (var h in norm.Handlers)
        {
            var entryVal = h.CaughtException is { } v ? v.ToString() : "(none)";
            var protBlocks = string.Join(", ", h.ProtectedBlocks.Select(a => $"0x{a:x}"));
            var protSites = string.Join(", ", h.ProtectedCallSites.Select(a => $"0x{a:x}"));
            output.WriteLine($"  [EH] handler entry=0x{h.EntryBlock:x} kind={h.Kind} entryValue={entryVal}");
            output.WriteLine($"       protectedBlocks=[{protBlocks}]");
            output.WriteLine($"       protectedCallSites=[{protSites}]");
            foreach (var exit in h.Exits)
            {
                var target = exit.TargetBlock is { } t ? $" -> 0x{t:x}" : "";
                output.WriteLine($"       exit block=0x{exit.BlockAddress:x} stmt=0x{exit.StatementAddress:x} kind={exit.Kind}{target}");
            }
        }
    }

    public static int Run(string binaryPath, string metadataPath, string[] options)
    {
        string? symbolsPath = null;
        var adversarial = false;
        for (var i = 0; i < options.Length; i++)
        {
            if (options[i] == "--symbols" && i + 1 < options.Length) symbolsPath = Path.GetFullPath(options[++i]);
            else if (options[i] == "--adversarial") adversarial = true;
            else throw new InvalidDataException($"未知参数：{options[i]}");
        }

        var runOptions = symbolsPath is null ? null : new Cpp2CS.Options.RecoveryOptions { SymbolsFile = symbolsPath };
        var bundle = FactsBuilder.Build(binaryPath, metadataPath, Console.Error.WriteLine, runOptions);
        var facts = bundle.Facts;

        foreach (var check in facts.Checks.All.Where(c => c.Name.StartsWith("eh.", StringComparison.Ordinal)))
            Console.WriteLine($"[FACT] {(check.Passed ? "PASS" : "FAIL")} {check.Name}: {check.Violations}/{check.Total} — {check.Detail}");

        var managedEh = facts.Code.Functions
            .Where(f => f.Region == CodeRegion.Managed && (f.HasExceptionRegions || f.ExceptionHandler is not null))
            .OrderBy(f => f.Start)
            .ToArray();

        if (adversarial)
            return RunAdversarial(bundle, managedEh);

        return RunCensus(bundle, managedEh);
    }

    private static int RunCensus(FactsBundle bundle, CodeFunction[] managedEh)
    {
        var facts = bundle.Facts;
        var lifter = new FunctionLifter(bundle.Machine, facts)
        {
            InlinesClosures = true,
            NormalizesExceptions = true,
        };

        var total = managedEh.Length;
        var liftFailed = 0;
        var succeeded = 0;
        var failed = 0;
        var failureByKind = new Dictionary<ExceptionFailureKind, List<string>>();
        var uninlinedClosureFuncs = new List<string>();
        var reachableCleanupCopies = new List<string>();

        long totalNonWrapper = 0, totalUnmanagedCleanups = 0, totalTerminatePads = 0, totalEndCatches = 0;
        long totalRethrows = 0, totalContinueUnwinds = 0, totalThrowManaged = 0;
        long totalCatchHandlers = 0, totalCleanupHandlers = 0;

        string Label(ulong entry)
        {
            var names = facts.EntriesAt(entry).Select(e => e.Method?.ToString() ?? e.ToString()).Distinct().Take(2).ToArray();
            return names.Length > 0 ? $"0x{entry:x} {string.Join(" | ", names)}" : $"0x{entry:x}";
        }

        foreach (var fn in managedEh)
        {
            var raw = lifter.ControlFlow(fn.Start);
            var lifted = lifter.Lift(raw, null, null, simplify: true, promoteFrameSlots: false);
            if (!lifted.Succeeded)
            {
                liftFailed++;
                var list = failureByKind.TryGetValue(ExceptionFailureKind.Other, out var existing) ? existing : failureByKind[ExceptionFailureKind.Other] = [];
                list.Add($"{Label(fn.Start)}: 提升失败 {lifted.Errors[0]}");
                continue;
            }

            var norm = lifted.Function.NormalizedExceptions;
            if (norm is null)
            {
                failed++;
                var list = failureByKind.TryGetValue(ExceptionFailureKind.Other, out var existing) ? existing : failureByKind[ExceptionFailureKind.Other] = [];
                list.Add($"{Label(fn.Start)}: 归一结果为空");
                continue;
            }

            var uninlinedTargets = lifted.Function.Blocks
                .SelectMany(b => b.Statements)
                .OfType<Call>()
                .Where(c => c.Kind is CallKind.Direct or CallKind.Tail && c.Op is null && c.Target is Const t
                    && !facts.HasKnownCallIdentity(t.Value)
                    && facts.Code.RegionOf(t.Value) is CodeRegion.Managed or CodeRegion.Runtime)
                .Select(c => ((Const)c.Target).Value)
                .Distinct()
                .ToArray();
            if (uninlinedTargets.Length > 0)
                uninlinedClosureFuncs.Add($"{Label(fn.Start)} -> [{string.Join(", ", uninlinedTargets.Select(a => $"0x{a:x}"))}]");

            if (norm.Succeeded)
            {
                succeeded++;
                var s = norm.Stats;
                totalNonWrapper += s.EliminatedNonWrapperBranches;
                totalUnmanagedCleanups += s.EliminatedUnmanagedCleanups;
                totalTerminatePads += s.EliminatedTerminatePads;
                totalEndCatches += s.EliminatedEndCatches;
                totalRethrows += s.TranslatedRethrows;
                totalContinueUnwinds += s.TranslatedContinueUnwinds;
                totalThrowManaged += s.TranslatedThrowManaged;
                totalCatchHandlers += norm.Handlers.Count(h => h.Kind == HandlerEntryKind.Catch);
                totalCleanupHandlers += norm.Handlers.Count(h => h.Kind == HandlerEntryKind.Cleanup);
                if (s.HasReachableCleanupCopy)
                    reachableCleanupCopies.Add($"{Label(fn.Start)} (cleanups={norm.Handlers.Count(h => h.Kind == HandlerEntryKind.Cleanup)}, catches={norm.Handlers.Count(h => h.Kind == HandlerEntryKind.Catch)})");
            }
            else
            {
                failed++;
                var list = failureByKind.TryGetValue(norm.FailureKind, out var existing) ? existing : failureByKind[norm.FailureKind] = [];
                list.Add($"{Label(fn.Start)}: {norm.FailureReason}");
            }
        }

        Console.WriteLine($"== 全库异常归一普查 ==");
        Console.WriteLine($"带异常表的托管函数总数: {total}");
        Console.WriteLine($"归一成功: {succeeded}，归一失败: {failed}，提升失败: {liftFailed}");
        Console.WriteLine($"活动处理入口: catch={totalCatchHandlers}，cleanup={totalCleanupHandlers}");
        Console.WriteLine($"K3 消去统计: 非包装 selector 分支={totalNonWrapper}，非托管清理落地块={totalUnmanagedCleanups}，terminate 落地块={totalTerminatePads}（EndCatch={totalEndCatches}）");
        Console.WriteLine($"W7 出口翻译: Rethrow={totalRethrows}，ContinueUnwind={totalContinueUnwinds}，ThrowManaged={totalThrowManaged}");
        Console.WriteLine($"含未展开无登记入口直接调用（闭包等）的 EH 函数: {uninlinedClosureFuncs.Count}");
        foreach (var ex in uninlinedClosureFuncs.Take(5)) Console.WriteLine($"  [闭包未展开] {ex}");
        Console.WriteLine($"两份清理副本且消去后清理落地块仍可达的函数: {reachableCleanupCopies.Count}");
        foreach (var ex in reachableCleanupCopies.Take(10)) Console.WriteLine($"  [清理副本可达] {ex}");

        Console.WriteLine("失败按原因分类:");
        foreach (var kind in Enum.GetValues<ExceptionFailureKind>().Where(k => k != ExceptionFailureKind.None))
        {
            var list = failureByKind.GetValueOrDefault(kind) ?? [];
            Console.WriteLine($"  {kind}: {list.Count}");
            foreach (var ex in list.Take(5)) Console.WriteLine($"    - {ex}");
        }
        return 0;
    }

    /// <summary>
    /// 对抗核验：对每个含 selector 分派分支的真实托管 EH 函数，将其 selector 分派分支的两侧对调
    /// （使托管异常进入原本的非托管清理/展开一侧），运行归一器必须全部拒绝消去（采纳数 0、崩溃 0）。
    /// </summary>
    private static int RunAdversarial(FactsBundle bundle, CodeFunction[] managedEh)
    {
        var facts = bundle.Facts;
        var lifter = new FunctionLifter(bundle.Machine, facts)
        {
            InlinesClosures = true,
            NormalizesExceptions = false,
        };

        var tested = 0;
        var accepted = 0;
        var rejected = 0;
        var crashed = 0;
        var samples = new List<string>();
        var acceptedSamples = new List<string>();

        foreach (var fn in managedEh)
        {
            var raw = lifter.ControlFlow(fn.Start);
            var lifted = lifter.Lift(raw, null, null, simplify: true, promoteFrameSlots: false);
            if (!lifted.Succeeded) continue;

            var graph = lifted.Function;
            if (!TryInvertSelectorBranches(graph, out var flippedCount) || flippedCount == 0)
                continue;

            tested++;
            try
            {
                var ok = ExceptionNormalization.Run(graph, bundle.Machine, facts);
                if (ok)
                {
                    accepted++;
                    if (acceptedSamples.Count < 10)
                        acceptedSamples.Add($"0x{fn.Start:x} flipped={flippedCount} handlers={graph.NormalizedExceptions?.Handlers.Length}");
                }
                else
                {
                    rejected++;
                    if (samples.Count < 5)
                        samples.Add($"0x{fn.Start:x}: [{graph.NormalizedExceptions?.FailureKind}] {graph.NormalizedExceptions?.FailureReason}");
                }
            }
            catch (Exception ex)
            {
                crashed++;
                samples.Add($"CRASH 0x{fn.Start:x}: {ex.GetType().Name}: {ex.Message}");
            }
        }

        Console.WriteLine($"== 对抗核验（selector 分派两侧对调） ==");
        Console.WriteLine($"produced={tested} accepted={accepted} rejected={rejected} crashed={crashed}");
        foreach (var s in samples) Console.WriteLine($"  [拒] {s}");
        foreach (var s in acceptedSamples) Console.WriteLine($"  [误采纳] {s}");
        return tested > 0 && accepted == 0 && crashed == 0 ? 0 : 1;
    }

    private static bool TryInvertSelectorBranches(MachineFunction function, out int flipped)
    {
        flipped = 0;
        var selVars = new HashSet<Variable>();
        foreach (var block in function.Blocks)
            foreach (var d in block.Statements.OfType<Define>())
                if (d.Value is Intrinsic { Name: "eh_selector" })
                    selVars.Add(d.Target);
        if (selVars.Count == 0) return false;

        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var block in function.Blocks)
                foreach (var stmt in block.Statements)
                {
                    if (stmt is Phi phi && phi.Sources.Any(s => s is not null && selVars.Contains(s)) && selVars.Add(phi.Target))
                        changed = true;
                    else if (stmt is Define d && ExprMap.Walk(d.Value).OfType<Use>().Any(u => selVars.Contains(u.Variable)) && selVars.Add(d.Target))
                        changed = true;
                }
        }

        foreach (var block in function.Blocks)
        {
            if (block.Statements.LastOrDefault() is not Branch br || !block.HasBranchSuccessors(br))
                continue;
            if (!ExprMap.Walk(br.Condition).OfType<Use>().Any(u => selVars.Contains(u.Variable)))
                continue;

            // 将条件分支的目标与顺序落空对调（等价于保留同两条物理边但反转条件，故 φ 槽无需改动）。
            block.Statements[^1] = br with { Condition = new Not(br.Condition) };
            flipped++;
        }
        return flipped > 0;
    }
}

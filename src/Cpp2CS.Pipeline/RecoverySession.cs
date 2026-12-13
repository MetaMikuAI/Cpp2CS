using System.Collections.Concurrent;
using System.Diagnostics;
using System.Text;
using System.Text.Json;
using Cpp2CS.Facts;
using Cpp2CS.Kernel.Lowering;
using Cpp2CS.Kernel.Vocabulary;

namespace Cpp2CS.Pipeline;

/// <summary>端到端恢复会话：建立事实 → 选择方法 → 新内核恢复 → 依赖闭包 → CIL 写出与 ILVerify → 报告与反编译。</summary>
public static class RecoverySession
{
    public static RecoveryRunResult Run(
        RecoveryRequest request,
        Action<string>? log = null,
        IEnumerable<IRecognizer>? catalogRecognizers = null,
        IReadOnlySet<string>? platformTags = null)
    {
        request.Validate();
        log ??= _ => { };
        var clock = Stopwatch.StartNew();
        Directory.CreateDirectory(request.Output);

        var bundle = FactsBuilder.Build(request.Binary, request.Metadata, log, request.Options);
        var facts = bundle.Facts;
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var recognizers = catalogRecognizers?.ToArray() ?? [];

        var selection = SelectionStage.Select(request, facts, log);
        var targets = selection.Targets;

        var recoverWatch = Stopwatch.StartNew();
        var finished = new ConcurrentDictionary<MethodRequest, MethodRecoveryResult>();
        var targetResults = new MethodRecoveryResult[targets.Length];

        if (request.Jobs <= 1 || targets.Length <= 1)
        {
            var recovery = new KernelRecoveryAdapter(bundle, types, recognizers, platformTags, finished);
            for (var i = 0; i < targets.Length; i++)
                targetResults[i] = RecoverOne(targets[i], recovery, request.KeepGoing);
        }
        else
        {
            var next = -1;
            var workers = new Task[Math.Min(request.Jobs, targets.Length)];
            for (var w = 0; w < workers.Length; w++)
            {
                workers[w] = Task.Run(() =>
                {
                    var recovery = new KernelRecoveryAdapter(bundle, types, recognizers, platformTags, finished);
                    while (true)
                    {
                        var idx = Interlocked.Increment(ref next);
                        if (idx >= targets.Length) break;
                        targetResults[idx] = RecoverOne(targets[idx], recovery, request.KeepGoing);
                    }
                });
            }
            Task.WaitAll(workers);
        }
        log($"recover: {recoverWatch.Elapsed.TotalSeconds:F2}s ({targets.Length} 个方法)");

        // 两步 K13 访问器折回（在全部方法基础恢复完成后按固定次序建摘要并折回）→ 依赖闭包
        var skeleton = new Skeleton(facts.Model);
        var mainRecovery = new KernelRecoveryAdapter(bundle, types, recognizers, platformTags, finished);
        var fold = AccessorFoldContext.Run(facts, types, skeleton, targetResults, mainRecovery, request.KeepGoing, verifyGenericCandidates: true, log: log);
        var dependencies = new List<MethodRecoveryResult>();
        var byDef = targetResults.GroupBy(r => r.Method.Method).ToDictionary(g => g.Key, g => g.First());
        foreach (var (def, res) in fold.CandidateResults) byDef.TryAdd(def, res);
        DependencyClosure.Complete(targetResults, dependencies, byDef, d => fold.FoldResult(mainRecovery.RecoverDefinition(d)));
        var dependencyDefs = dependencies.Select(d => d.Method.Method).ToHashSet();
        var allResults = targetResults.Concat(dependencies).ToArray();

        // 计算原生字节长度
        var bytes = allResults.Select(r => r.Entry).Distinct().ToDictionary(
            entry => entry,
            entry => entry != 0 && facts.Code.At(entry) is { } range && range.Start == entry ? (long)range.Size : 0L);

        // 写出程序集与 ILVerify
        var assembliesDir = Path.Combine(request.Output, "assemblies");
        if (Directory.Exists(assembliesDir)) Directory.Delete(assembliesDir, true);
        Directory.CreateDirectory(assembliesDir);

        skeleton.ApplyDeclarations(allResults);
        var emitter = new BodyEmitter(skeleton, types, diagnostics: request.Options.Diagnostics);

        PublishedMethods published;
        if (request.StubsOnly)
        {
            foreach (var r in allResults.Where(r => r.Declaration is null))
                emitter.MarkUnrecovered(r.Method.Method, r.Entry);
            skeleton.Write(assembliesDir);
            published = new([], [], [], new Dictionary<MethodRecoveryResult, EmissionProblem>());
        }
        else
        {
            var candidateBodies = allResults.Where(r => r.Body is not null).Select(r => r.Body!).ToArray();
            var fullProblems = request.KeepGoing
                ? emitter.CheckEach(candidateBodies, EmissionPolicy.Recovered)
                : emitter.Check(candidateBodies, EmissionPolicy.Recovered);

            // K11：泛型定义的方法体必须对注册表里同一定义、原生入口不同的其余实例成立。
            VerifyGenericDefinitions(facts, types, skeleton, emitter, mainRecovery, fold, targetResults, dependencies, allResults, fullProblems, request.KeepGoing, log);

            published = PublishStage.Write(assembliesDir, skeleton, allResults, dependencyDefs, emitter, types, fullProblems, request.KeepGoing);
        }

        // 报告与追踪输出（格式兼容旧版，holes.txt 含图纸 6.8 五类洞汇总）
        ReportStage.WritePublications(request.Output, allResults, skeleton);
        ReportStage.WriteTraces(request.Output, targetResults);
        ReportStage.WriteRecovery(request.Output, allResults, bytes, dependencyDefs, published,
            types.CorlibMethod("System.Threading.Thread", "MemoryBarrier")?.Method,
            r => r.Body is null ? null : "kernel",
            _ => null);
        ReportStage.WriteEmitted(request.Output, published.Emitted, skeleton, dependencyDefs);
        ReportStage.WriteGenericInstances(request.Output, facts, published.Emitted, dependencyDefs);
        ReportStage.WriteUnselected(request.Output, selection);
        ReportStage.WriteSourceProblems(request.Output, new Dictionary<ManagedBody, EmissionProblem>());

        var reportText = RecoveryReport.Report(targetResults,
            published.Emitted.Where(r => !dependencyDefs.Contains(r.Method.Method)).ToList(),
            published.Problems.Where(p => !dependencyDefs.Contains(p.Key.Method.Method)).ToDictionary(p => p.Key, p => p.Value),
            bytes.Where(p => targetResults.Any(t => t.Entry == p.Key)).ToDictionary(p => p.Key, p => p.Value),
            published).ToString();
        File.WriteAllText(Path.Combine(request.Output, "holes.txt"), reportText, new UTF8Encoding(false));

        DecompileStage.Write(request, facts.Model, skeleton, assembliesDir,
            published.Emitted, published.PartialEmitted.Keys, allResults, selection.Methods, log);

        var runSummary = new
        {
            schema = 1,
            status = "complete",
            elapsedSeconds = Math.Round(clock.Elapsed.TotalSeconds, 3),
            recoverSeconds = Math.Round(recoverWatch.Elapsed.TotalSeconds, 3),
            selectedMethods = targetResults.Length,
            emittedMethods = published.Emitted.Count(r => !dependencyDefs.Contains(r.Method.Method)),
            emitFailures = published.Problems.Count(p => !dependencyDefs.Contains(p.Key.Method.Method)),
            partialMethods = published.PartialEmitted.Count,
            supplementalDeclarations = skeleton.SupplementalMethods.Keys
                .OrderBy(m => m.Owner.Assembly, StringComparer.Ordinal)
                .ThenBy(m => m.Owner.FullName, StringComparer.Ordinal)
                .ThenBy(m => m.Name, StringComparer.Ordinal)
                .Select(m => new
                {
                    assembly = m.Owner.Assembly,
                    owner = m.Owner.FullName,
                    name = m.Name,
                    signature = $"{m.ReturnType} {m.Owner.FullName}::{m.Name}({string.Join(", ", m.Parameters.Select(p => p.Type))})",
                    provenance = m.SupplementalProvenance,
                })
                .ToArray(),
            inputs = new
            {
                binary = facts.Model.Image.Sha256,
                metadataVersion = facts.Model.MetadataVersion,
                symbols = new
                {
                    source = facts.Model.Image.DebugSymbolSource ?? "none",
                    sha256 = facts.Model.Image.DebugSymbolSha256,
                    functions = facts.Model.Image.DebugFunctionSymbols.Count,
                },
            },
        };
        File.WriteAllText(Path.Combine(request.Output, "run.json"),
            JsonSerializer.Serialize(runSummary, new JsonSerializerOptions { WriteIndented = true, Encoder = System.Text.Encodings.Web.JavaScriptEncoder.UnsafeRelaxedJsonEscaping }),
            new UTF8Encoding(false));

        return new RecoveryRunResult(
            request.Output,
            reportText,
            targetResults.Length,
            published.Emitted.Count(r => !dependencyDefs.Contains(r.Method.Method)),
            published.Problems.Count(p => !dependencyDefs.Contains(p.Key.Method.Method)),
            published.PartialEmitted.Count);
    }

    private static void VerifyGenericDefinitions(
        ProgramFacts facts,
        ManagedTypes types,
        Skeleton skeleton,
        BodyEmitter emitter,
        KernelRecoveryAdapter recovery,
        AccessorFoldContext fold,
        MethodRecoveryResult[] targetResults,
        List<MethodRecoveryResult> dependencies,
        MethodRecoveryResult[] allResults,
        Dictionary<ManagedBody, EmissionProblem> fullProblems,
        bool keepGoing,
        Action<string> log)
    {
        var genericTargets = new List<int>();
        for (var i = 0; i < allResults.Length; i++)
        {
            var r = allResults[i];
            if (r.Body is null || r.Declaration is not null || fullProblems.ContainsKey(r.Body)) continue;
            var def = r.Method.Method;
            if (def.GenericParameters.Count == 0 && def.Owner.GenericParameters.Count == 0) continue;
            genericTargets.Add(i);
        }
        if (genericTargets.Count == 0) return;

        var neededDefs = genericTargets.Select(i => allResults[i].Method.Method).ToHashSet();
        var byDefAndAddress = facts.Registrations.Entries
            .Where(e => e is { Kind: EntryKind.GenericMethod, Body: { } inst } && e.Address != 0 && neededDefs.Contains(inst.Method))
            .GroupBy(e => e.Body!.Method)
            .ToDictionary(
                g => g.Key,
                g => g.GroupBy(e => e.Address)
                    .OrderBy(a => a.Key)
                    .Select(a => MethodEntries.SelectDefinition(a.Select(e => new NativeMethodEntry(e.Body!, e.Address))))
                    .ToArray());

        var watch = Stopwatch.StartNew();
        var checkEmitter = new BodyEmitter(skeleton, types, diagnostics: null);
        var holedCount = 0;
        var uncheckedDefs = 0;
        var checkedInstances = 0;

        foreach (var i in genericTargets)
        {
            var r = allResults[i];
            var def = r.Method.Method;
            if (!byDefAndAddress.TryGetValue(def, out var entries)) continue;
            var others = entries.Where(e => e.Address != r.Entry).ToArray();
            if (others.Length == 0) continue;

            var witnessFp = emitter.Fingerprint(r.Body!, EmissionPolicy.Recovered);
            var witnessEntry = entries.FirstOrDefault(e => e.Address == r.Entry);
            var hasReferenceSharedWitness = MethodEntries.IsReferenceSharedWitness(witnessEntry?.Instance ?? r.Method);
            var diffs = new List<string>();
            var uncheckedCount = 0;

            foreach (var other in others)
            {
                checkedInstances++;
                var otherResult = fold.FoldResult(RecoverOne(new RecoveryTarget(other.Instance, other.Address), recovery, keepGoing));
                if (otherResult.Body is not { } otherBody
                    || checkEmitter.CheckEach([otherBody], EmissionPolicy.Recovered).Count > 0)
                {
                    uncheckedCount++;
                    continue;
                }
                if (MethodEntries.IsReferenceSharedWitness(other.Instance))
                    hasReferenceSharedWitness = true;
                var otherFp = checkEmitter.Fingerprint(otherBody, EmissionPolicy.Recovered);
                if (!otherFp.AsSpan().SequenceEqual(witnessFp))
                    diffs.Add($"{other.Instance} @ 0x{other.Address:x}");
            }

            MethodRecoveryResult updated;
            if (diffs.Count > 0)
            {
                holedCount++;
                updated = r with
                {
                    Body = null,
                    Holes = RecoveryHole.Collect([
                        .. r.Holes,
                        new RecoveryHole(r.Entry, $"各实例的方法体不同：{string.Join("；", diffs)}") { Code = "recovery.GenericInstanceMismatch" },
                    ]),
                    CheckedOtherInstances = others.Length,
                    UncheckedInstances = uncheckedCount,
                };
            }
            else if (uncheckedCount > 0 && !hasReferenceSharedWitness)
            {
                holedCount++;
                updated = r with
                {
                    Body = null,
                    Holes = RecoveryHole.Collect([
                        .. r.Holes,
                        new RecoveryHole(r.Entry, "见证是值类型实例，其余实例未核对") { Code = "recovery.GenericValueWitnessUnchecked" },
                    ]),
                    CheckedOtherInstances = others.Length,
                    UncheckedInstances = uncheckedCount,
                };
            }
            else
            {
                if (uncheckedCount > 0) uncheckedDefs++;
                updated = r with
                {
                    CheckedOtherInstances = others.Length,
                    UncheckedInstances = uncheckedCount,
                };
            }

            allResults[i] = updated;
            if (i < targetResults.Length) targetResults[i] = updated;
            else dependencies[i - targetResults.Length] = updated;
        }

        if (checkedInstances > 0)
            log($"k11: {watch.Elapsed.TotalSeconds:F2}s (核对 {checkedInstances} 个其余实例，留洞 {holedCount}，未全部核对 {uncheckedDefs})");
    }

    private static MethodRecoveryResult RecoverOne(RecoveryTarget target, KernelRecoveryAdapter recovery, bool keepGoing)
    {
        if (!keepGoing) return target.Recover(recovery);
        try { return target.Recover(recovery); }
        catch (Exception ex)
        {
            return new MethodRecoveryResult(target.Method, target.Entry, null,
                [new RecoveryHole(target.Entry, $"内部异常 {ex.GetType().Name}: {ex.Message}") { Code = "recovery.Crash" }]);
        }
    }
}

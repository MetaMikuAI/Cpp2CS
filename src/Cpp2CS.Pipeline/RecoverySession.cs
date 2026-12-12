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

        // 依赖闭包（透明构造等依赖一并补齐）
        var mainRecovery = new KernelRecoveryAdapter(bundle, types, recognizers, platformTags, finished);
        var dependencies = new List<MethodRecoveryResult>();
        var byDef = targetResults.GroupBy(r => r.Method.Method).ToDictionary(g => g.Key, g => g.First());
        DependencyClosure.Complete(targetResults, dependencies, byDef, mainRecovery);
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

        var skeleton = new Skeleton(facts.Model);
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
            published = PublishStage.Write(assembliesDir, skeleton, allResults, dependencyDefs, emitter, types, fullProblems, request.KeepGoing);
        }

        // 报告与追踪输出（格式兼容旧版，holes.txt 含图纸 6.8 五类洞汇总）
        ReportStage.WritePublications(request.Output, allResults, skeleton);
        ReportStage.WriteTraces(request.Output, targetResults);
        ReportStage.WriteRecovery(request.Output, allResults, bytes, dependencyDefs, published,
            r => r.Body is null ? null : "kernel",
            _ => null);
        ReportStage.WriteEmitted(request.Output, published.Emitted, skeleton, dependencyDefs);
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

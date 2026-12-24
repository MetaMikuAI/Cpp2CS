using System.Collections.Concurrent;
using Cpp2CS.Calls;
using Cpp2CS.Facts;
using Cpp2CS.Input;
using Cpp2CS.Kernel.Callees;
using Cpp2CS.Recovery;
using static Cpp2CS.Pipeline.RecoveryReport;

namespace Cpp2CS.Pipeline;

internal static class CoreProfile
{
    /// <summary>跳过恢复，骨架的占位体原样写出。没有方法体可以挑选，所以源码总按工程布局导出整个范围。</summary>
    private static RecoveryRunResult Stubs(RecoveryRequest request, RunManifest manifest, ProgramFacts facts, ManagedTypes types, SelectionStage.Selection selection, Action<string> Log)
    {
        var skeleton = new Skeleton(facts.Model, types);
        Directory.CreateDirectory(request.Output);
        var assemblies = Path.Combine(request.Output, "assemblies");
        manifest.Step("publication", () => { skeleton.Write(assemblies); return 0; });
        ReportStage.WriteUnselected(request.Output, selection);
        var files = manifest.Step("decompile", () => DecompileStage.Write(request with { SourceLayout = "project" }, facts, assemblies, [], [], [], selection.Methods, Log));
        var report = $"只导出桩：范围内方法 {selection.Targets.Length}，全部是占位体，没有恢复方法体；C# {files} 个类型文件\n";
        File.WriteAllText(Path.Combine(request.Output, "holes.txt"), report);
        var outcome = new RecoveryRunResult(request.Output, report, selection.Targets.Length, 0, 0, 0);
        manifest.Complete(outcome);
        return outcome;
    }

    internal static RecoveryRunResult Run(RecoveryRequest request, Action<string>? progress)
    {
        void Log(string message) => progress?.Invoke(message);
        var manifest = new RunManifest(request);
        var facts = manifest.Step("facts", () => FactsBuilder.Build(request.Binary, request.Metadata, Log, options: request.Options, derived: KernelDerivedFactsBuilder.Instance));
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var selection = manifest.Step("selection", () => SelectionStage.Select(request, facts, Log));
        if (request.StubsOnly) return Stubs(request, manifest, facts, types, selection, Log);
        // 并行恢复、补算依赖和发布前重证的恢复器共用已完成的结果。缓存只收恢复期间没有读到递归截断的结果，内容与线程和先后无关。
        var finished = new ConcurrentDictionary<MethodRequest, MethodRecoveryResult>();
        var summaryFinished = new ConcurrentDictionary<MethodRequest, MethodRecoveryResult>();
        MethodDecompiler Create() => new(facts, types, finished, summaryFinished);
        var guard = request.KeepGoing ? new MethodGuard(Create, Log, heapBytes: (long)(request.HeapLimit ?? 0) << 30) : null;
        var batch = manifest.Step("recovery", () => RecoveryStage.RecoverMethods(selection.Targets, Create, request.Jobs, Log, guard));
        var targets = batch.Targets;
        var summaries = guard is null ? new MethodSummaryService(batch.Recovery) : new MethodSummaryService(batch.Recovery, guard);
        for (var i = 0; i < targets.Length; i++) summaries.Seed(selection.Targets[i], targets[i]);
        var dependencies = new List<MethodRecoveryResult>();
        var recovered = targets.ToDictionary(r => r.Method.Method);
        var full = request.All && request.Limit == int.MaxValue;
        var local = full ? null : new LocalBodyCalls(facts, types);
        int Complete()
        {
            dependencies.Clear();
            DependencyClosure.Complete(targets, dependencies, recovered, summaries, local is null ? null : local.Of);
            return dependencies.Count;
        }
        manifest.Step("dependencies", Complete);
        var knownMismatch = LoadKnownMismatch(request.KnownMismatch, Log);
        var skeleton = new Skeleton(facts.Model, types);
        var emitter = new BodyEmitter(skeleton, types, diagnostics: request.Options.Diagnostics);
        var proofs = InlinePublication.For(batch.Recovery, guard);
        var conditions = ConditionalDefinitions.For(batch.Recovery, Create, guard);
        MethodRecoveryResult[] results;
        Dictionary<ManagedBody, EmissionProblem> problems;
        while (true)
        {
            results = targets.Concat(dependencies).ToArray();
            if (knownMismatch.Count > 0)
                results = results.Select(r => r.Declaration is null && knownMismatch.Contains(r.Entry)
                    ? r with { Body = null, Partial = null, Holes = [new RecoveryHole(r.Entry, "对照不一致")] }
                    : r).ToArray();
            skeleton.ApplyDeclarations(results);
            var bodies = results.Where(r => r.Body is not null).Select(r => r.Body!);
            problems = request.KeepGoing ? emitter.CheckEach(bodies, EmissionPolicy.Recovered) : emitter.Check(bodies, EmissionPolicy.Recovered);
            DependencyClosure.Validate(results, problems);
            if (!manifest.Step("instances", () => conditions.Run(results, emitter, problems, recovered, request.Jobs)) && !proofs.Retry(results, emitter, problems, recovered)) break;
            for (var i = 0; i < targets.Length; i++) targets[i] = recovered[targets[i].Method.Method];
            Complete();
        }
        var dependencyMethods = dependencies.Select(r => r.Method.Method).ToHashSet();
        var published = PublishStage.Run(results, dependencyMethods, emitter, problems, request.KeepGoing);
        var marked = request.KeepGoing ? PublishStage.MarkUnrecovered(results, published, emitter) : 0;
        var emitted = published.Emitted;
        var partialEmitted = published.PartialEmitted;
        var emitProblems = published.Problems;
        var output = request.Output;
        Directory.CreateDirectory(output);
        var assemblies = Path.Combine(output, "assemblies");
        var verifierFailures = new Dictionary<MethodDef, PublishedCilVerifier.Failure>();
        manifest.Step("publication", () =>
        {
            skeleton.Write(assemblies);
            var images = Directory.GetFiles(assemblies, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            var tokens = emitted.Select(r => (
                Result: r,
                Token: new PublishedCilVerifier.MethodToken(
                    Skeleton.ImageFileName(r.Method.Method.Owner.Assembly),
                    checked((int)skeleton.Method(r.Method.Method).MetadataToken.ToUInt32())))).ToArray();
            var failures = PublishedCilVerifier.CheckAll(assemblies, images, tokens.Select(t => t.Token));
            foreach (var (result, token) in tokens)
                if (failures.TryGetValue(token, out var failure)) verifierFailures[result.Method.Method] = failure;
            if (verifierFailures.Count > 0)
            {
                foreach (var method in verifierFailures.Keys) emitter.MarkIllegal(method);
                skeleton.Write(assemblies);
            }
            return emitted.Count;
        });
        string GradeOf(MethodRecoveryResult result)
        {
            if (result.Declaration is not null) return "declaration";
            if (knownMismatch.Contains(result.Entry)) return "mismatch";
            if (result.Body is null || emitProblems.ContainsKey(result)) return "hole";
            return verifierFailures.ContainsKey(result.Method.Method) ? "illegal" : "unverified";
        }
        string? ReasonOf(MethodRecoveryResult result) => GradeOf(result) switch
        {
            "mismatch" => "对照不一致",
            "hole" => result.Holes.FirstOrDefault()?.Reason ?? emitProblems.GetValueOrDefault(result) ?? "",
            "illegal" => verifierFailures.TryGetValue(result.Method.Method, out var failure) ? failure.Detail : "ILVerify 不合法",
            "declaration" => result.Declaration?.ToString() ?? "",
            "unverified" => result.FoldedCallNote,
            _ => null,
        };
        ReportStage.WritePublications(output, results, skeleton);
        ReportStage.WriteFoldedEntries(output, facts.Registrations, skeleton);
        var bytes = results.Select(r => r.Entry).Distinct().ToDictionary(e => e, e => e == 0 ? 0 : checked((long)facts.Code.At(e)!.Size));
        ReportStage.WriteRecovery(output, results, bytes, dependencyMethods, emitProblems.Concat(published.PartialFlowProblems).ToDictionary(), partialEmitted,
            _ => "native-recovery", _ => null, GradeOf, ReasonOf);
        ReportStage.WriteGrades(output, results, skeleton, bytes, GradeOf, ReasonOf);
        ReportStage.WriteTraces(output, targets);
        var access = AccessReport.Collect(results, GradeOf, ReasonOf, emitProblems.ContainsKey, r => skeleton.Method(r.Method.Method));
        AccessReport.Write(output, access, bytes);
        var waist = ReportStage.WriteWaist(output, targets);
        ReportStage.WriteEmitted(output, emitted, skeleton, dependencyMethods);
        ReportStage.WriteInstances(output, emitted, conditions.Results);
        var sourceProblems = SourceSuitability.Check(emitted.Select(r => r.Body!).Concat(partialEmitted.Select(r => r.Partial!)));
        ReportStage.WriteSourceProblems(output, sourceProblems);
        ReportStage.WriteUnselected(output, selection);
        var selectedSet = targets.ToHashSet();
        var report = Report(targets, emitted.Where(selectedSet.Contains).ToList(), emitProblems.Where(p => selectedSet.Contains(p.Key)).ToDictionary(),
            targets.Select(r => r.Entry).Distinct().ToDictionary(e => e, e => bytes[e]));
        var files = manifest.Step("decompile", () => DecompileStage.Write(request, facts, assemblies, emitted, partialEmitted, results, selection.Methods, Log));
        report.AppendLine($"core：依赖 {dependencies.Count}，部分体 {partialEmitted.Count}，C# {files} 个类型文件");
        report.Append(Grades([.. results.Select(r => (r.Entry, GradeOf(r), ReasonOf(r)))], bytes));
        report.Append(AccessReport.Summarize(access, bytes));
        report.AppendLine($"腰上不变量违例 {waist.Sum(w => w.Count)}" + string.Concat(waist.Select(w => $"；第 {w.Invariant} 条 {w.Shape} {w.Count} 处 {w.Methods} 个方法")));
        report.AppendLine($"源码形式限制 {sourceProblems.Count}（独立于 CIL 写出，不代表源码编译结果）");
        if (guard is not null) report.AppendLine($"--keep-going：标记 Unrecovered 的方法 {marked}，恢复崩溃 {guard.Crashes}" + (guard.Timeouts > 0 ? $"，恢复超时 {guard.Timeouts}" : ""));
        File.WriteAllText(Path.Combine(output, "holes.txt"), report.ToString());
        var outcome = new RecoveryRunResult(output, report.ToString(), targets.Length, emitted.Count(selectedSet.Contains),
            emitProblems.Count(p => selectedSet.Contains(p.Key)), partialEmitted.Count);
        manifest.Complete(outcome);
        return outcome;
    }

    private static HashSet<ulong> LoadKnownMismatch(string? path, Action<string> log)
    {
        var addresses = new HashSet<ulong>();
        if (string.IsNullOrEmpty(path)) return addresses;
        if (!File.Exists(path)) throw new FileNotFoundException("找不到 --known-mismatch 清单", path);
        foreach (var raw in File.ReadLines(path))
        {
            var line = raw.Trim();
            if (line.Length == 0 || line.StartsWith('#')) continue;
            var field = line.Split('\t', ' ', ',')[0].Trim();
            if (field.StartsWith("0x", StringComparison.OrdinalIgnoreCase)) field = field[2..];
            if (ulong.TryParse(field, System.Globalization.NumberStyles.HexNumber, null, out var address)) addresses.Add(address);
            else log($"--known-mismatch 忽略无法解析的行：{raw}");
        }
        return addresses;
    }
}

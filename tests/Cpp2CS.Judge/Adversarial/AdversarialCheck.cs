using System.Text;
using System.Text.Json;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Judge.Adversarial;

/// <summary>
/// J6 对抗裁判（设计图纸第 8 节）：
/// 先在不启用对抗识别器的基线上运行一次 recover，再逐个启用 <see cref="AdversarialRecognizers"/> 中的每个对抗识别器，
/// 检查每个对抗识别器均有产出（produced &gt; 0）、采纳数为 0、无崩溃、拒绝理由写入 rules.jsonl，且 publication.jsonl 与基线完全一致。
/// </summary>
internal static class AdversarialCheck
{
    private sealed class CountingRecognizer(IRecognizer inner) : IRecognizer
    {
        private int produced;

        public string Id => inner.Id;
        public string Family => inner.Family;
        public string? PlatformCondition => inner.PlatformCondition;
        public int Produced => Volatile.Read(ref produced);

        public void Recognize(IVocabulary vocabulary, IFactSink sink) =>
            inner.Recognize(vocabulary, new CountingSink(this, sink));

        private sealed class CountingSink(CountingRecognizer owner, IFactSink inner) : IFactSink
        {
            public void Emit(Fact fact)
            {
                Interlocked.Increment(ref owner.produced);
                inner.Emit(fact);
            }
        }
    }

    private sealed record AdversarialReport(
        string Id,
        int Produced,
        int Accepted,
        int Rejected,
        int Conflicted,
        int Deferred,
        int Crashed,
        int PubDiffs,
        int MissingReasons,
        int Emitted,
        string? TopRejectionReason,
        string? CrashSample);

    public static int Run(string binary, string metadata, string[] options)
    {
        string[]? assemblies = null;
        string? methodsFile = null;
        var all = false;
        string? outputDir = null;
        string? factCacheFile = null;
        HashSet<string>? onlyIds = null;
        var jobs = 1;

        for (var i = 0; i < options.Length; i++)
        {
            switch (options[i])
            {
                case "--all":
                    all = true;
                    break;
                case "--assemblies" when i + 1 < options.Length:
                    assemblies = options[++i].Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries);
                    break;
                case "--methods" when i + 1 < options.Length:
                    methodsFile = options[++i];
                    break;
                case "--output" when i + 1 < options.Length:
                    outputDir = options[++i];
                    break;
                case "--fact-cache-file" when i + 1 < options.Length:
                    factCacheFile = Path.GetFullPath(options[++i]);
                    break;
                case "--only" when i + 1 < options.Length:
                    onlyIds = options[++i].Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries)
                        .ToHashSet(StringComparer.Ordinal);
                    break;
                case "--jobs" when i + 1 < options.Length:
                    jobs = int.Parse(options[++i]);
                    break;
                default:
                    Console.Error.WriteLine($"未知参数：{options[i]}");
                    return 2;
            }
        }

        if (!all && assemblies is null && methodsFile is null)
        {
            Console.Error.WriteLine("必须指定 --assemblies、--methods 或 --all");
            return 2;
        }
        var tempRoot = outputDir is null
            ? Path.Combine(Path.GetTempPath(), $"cpp2cs-j6-{Guid.NewGuid():N}")
            : Path.GetFullPath(outputDir);
        Directory.CreateDirectory(tempRoot);
        factCacheFile ??= Path.Combine(tempRoot, "facts.cache");

        var baseOptions = new Cpp2CS.Options.RecoveryOptions { FactCacheFile = factCacheFile };
        var baselineDir = Path.Combine(tempRoot, "baseline");
        var baselineRequest = new RecoveryRequest(binary, metadata, baselineDir)
        {
            Options = baseOptions,
            All = all,
            Assemblies = assemblies,
            Methods = methodsFile,
            Jobs = jobs,
            NoSource = true,
            KeepGoing = true,
        };

        var scopeLabel = all ? "all" : assemblies is not null ? string.Join(",", assemblies) : methodsFile!;
        Console.WriteLine($"[J6] 基线运行（范围：{scopeLabel}）...");
        var baselineRun = RecoverySession.Run(baselineRequest);
        var baselinePub = ReadPublications(Path.Combine(baselineDir, "publication.jsonl"));
        var baselineCrashes = CountCrashes(Path.Combine(baselineDir, "recovery.jsonl"), out var baselineCrashSample);
        Console.WriteLine($"[J6] 基线：选择 {baselineRun.SelectedMethods}，写出 {baselineRun.EmittedMethods}，崩溃 {baselineCrashes}");
        if (baselineRun.SelectedMethods == 0)
        {
            Console.Error.WriteLine("[J6] 基线未选中任何方法，请检查 --assemblies / --methods 参数");
            return 2;
        }
        if (baselineCrashes > 0)
        {
            Console.Error.WriteLine($"[J6] 基线本身存在崩溃：{baselineCrashSample}");
            return 1;
        }

        var recognizers = AdversarialRecognizers.All();
        if (onlyIds is not null)
            recognizers = recognizers.Where(r => onlyIds.Contains(r.Id)).ToArray();

        var reports = new List<AdversarialReport>();
        foreach (var raw in recognizers)
        {
            var wrapped = new CountingRecognizer(raw);
            var safeName = raw.Id.Replace('.', '_').Replace('/', '_');
            var runDir = Path.Combine(tempRoot, safeName);
            var req = baselineRequest with { Output = runDir };

            var run = RecoverySession.Run(req, catalogRecognizers: [wrapped]);
            var (accepted, rejected, conflicted, deferred, missingReasons, topReason) =
                InspectRules(Path.Combine(runDir, "rules.jsonl"), raw.Id);
            var crashed = CountCrashes(Path.Combine(runDir, "recovery.jsonl"), out var crashSample);
            var runPub = ReadPublications(Path.Combine(runDir, "publication.jsonl"));
            var pubDiffs = DiffPublications(baselinePub, runPub);

            reports.Add(new AdversarialReport(
                raw.Id,
                wrapped.Produced,
                accepted,
                rejected,
                conflicted,
                deferred,
                crashed,
                pubDiffs,
                missingReasons,
                run.EmittedMethods,
                topReason,
                crashSample));
        }

        Console.WriteLine();
        Console.WriteLine($"{"id",-28} {"prod",6} {"acc",5} {"rej",5} {"conf",5} {"def",5} {"crash",5} {"pubΔ",5} {"emit",5}  结果 / 代表原因");
        Console.WriteLine(new string('-', 120));

        var failed = 0;
        var tsvLines = new List<string>
        {
            "id\tproduced\taccepted\trejected\tconflicted\tdeferred\tcrashed\tpub_diffs\tmissing_reasons\temitted\tpass\ttop_reason\tcrash_sample",
        };

        foreach (var r in reports)
        {
            var pass = r.Produced > 0 && r.Accepted == 0 && r.Crashed == 0 && r.PubDiffs == 0 && r.MissingReasons == 0;
            if (!pass) failed++;
            var note = r.Crashed > 0 ? $"CRASH: {r.CrashSample}"
                : r.Accepted > 0 ? $"ACCEPTED {r.Accepted}!"
                : r.Produced == 0 ? "NO OUTPUT (produced=0)!"
                : r.PubDiffs > 0 ? $"PUB DIFF ({r.PubDiffs})!"
                : r.MissingReasons > 0 ? $"MISSING REASON ({r.MissingReasons})!"
                : r.TopRejectionReason ?? "OK";

            Console.WriteLine(
                $"{r.Id,-28} {r.Produced,6} {r.Accepted,5} {r.Rejected,5} {r.Conflicted,5} {r.Deferred,5} {r.Crashed,5} {r.PubDiffs,5} {r.Emitted,5}  [{(pass ? "PASS" : "FAIL")}] {note}");

            tsvLines.Add(string.Join('\t',
                r.Id, r.Produced, r.Accepted, r.Rejected, r.Conflicted, r.Deferred,
                r.Crashed, r.PubDiffs, r.MissingReasons, r.Emitted, pass ? "PASS" : "FAIL",
                (r.TopRejectionReason ?? "").Replace('\t', ' ').Replace('\n', ' '),
                (r.CrashSample ?? "").Replace('\t', ' ').Replace('\n', ' ')));
        }

        File.WriteAllLines(Path.Combine(tempRoot, "summary.tsv"), tsvLines, new UTF8Encoding(false));
        Console.WriteLine();
        Console.WriteLine(failed == 0
            ? $"✓ J6 通过：{reports.Count}/{reports.Count} 个对抗识别器全部被拒绝，0 崩溃，publication.jsonl 与基线完全一致"
            : $"✗ J6 未通过：{failed}/{reports.Count} 个对抗识别器未达标（报告：{Path.Combine(tempRoot, "summary.tsv")}）");
        return failed == 0 ? 0 : 1;
    }

    private static (int Accepted, int Rejected, int Conflicted, int Deferred, int MissingReasons, string? TopReason) InspectRules(
        string path, string targetRuleId)
    {
        int accepted = 0, rejected = 0, conflicted = 0, deferred = 0, missingReasons = 0;
        var reasonCounts = new Dictionary<string, int>(StringComparer.Ordinal);
        if (!File.Exists(path)) return (0, 0, 0, 0, 0, null);

        foreach (var line in File.ReadLines(path))
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            using var doc = JsonDocument.Parse(line);
            var root = doc.RootElement;
            if (!root.TryGetProperty("Rule", out var ruleProp) || ruleProp.GetString() != targetRuleId)
                continue;

            var code = root.TryGetProperty("Code", out var codeProp) ? codeProp.GetString() : null;
            var status = root.TryGetProperty("status", out var statusProp) ? statusProp.GetString() : null;
            var detail = root.TryGetProperty("Detail", out var detailProp) ? detailProp.GetString() : null;

            switch (code)
            {
                case "Applied":
                    accepted++;
                    break;
                case "Rejected":
                    rejected++;
                    RecordReason(detail, reasonCounts, ref missingReasons);
                    break;
                case "Conflict":
                    conflicted++;
                    RecordReason(detail, reasonCounts, ref missingReasons);
                    break;
                case "Deferred":
                    deferred++;
                    break;
                default:
                    if (status == "Applied") accepted++;
                    else if (status == "Conflict") { conflicted++; RecordReason(detail, reasonCounts, ref missingReasons); }
                    else if (status == "Blocked") { rejected++; RecordReason(detail, reasonCounts, ref missingReasons); }
                    break;
            }
        }

        var topReason = reasonCounts.Count == 0
            ? null
            : reasonCounts.OrderByDescending(kv => kv.Value).First().Key;
        return (accepted, rejected, conflicted, deferred, missingReasons, topReason);
    }

    private static void RecordReason(string? detail, Dictionary<string, int> reasonCounts, ref int missingReasons)
    {
        if (string.IsNullOrWhiteSpace(detail)) { missingReasons++; return; }
        var colon = detail.IndexOf(": ", StringComparison.Ordinal);
        var reason = colon >= 0 ? detail[(colon + 2)..].Trim() : detail.Trim();
        if (string.IsNullOrEmpty(reason)) { missingReasons++; return; }
        reasonCounts[reason] = reasonCounts.GetValueOrDefault(reason) + 1;
    }

    private static int CountCrashes(string path, out string? sample)
    {
        sample = null;
        if (!File.Exists(path)) return 0;
        var crashes = 0;
        foreach (var line in File.ReadLines(path))
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            using var doc = JsonDocument.Parse(line);
            var root = doc.RootElement;
            if (!root.TryGetProperty("holes", out var holesProp) || holesProp.ValueKind != JsonValueKind.Array) continue;
            var method = root.TryGetProperty("method", out var mProp) ? mProp.GetString() : "?";
            foreach (var hole in holesProp.EnumerateArray())
            {
                if (hole.TryGetProperty("code", out var codeProp) && codeProp.GetString() == "recovery.Crash")
                {
                    crashes++;
                    sample ??= $"{method}: {(hole.TryGetProperty("reason", out var rProp) ? rProp.GetString() : "crash")}";
                    break;
                }
            }
        }
        return crashes;
    }

    private static Dictionary<string, string> ReadPublications(string path)
    {
        var map = new Dictionary<string, string>(StringComparer.Ordinal);
        if (!File.Exists(path)) return map;
        foreach (var line in File.ReadLines(path))
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            using var doc = JsonDocument.Parse(line);
            var root = doc.RootElement;
            var key = $"{root.GetProperty("assembly").GetString()}|{root.GetProperty("definitionToken").GetUInt32()}|{root.GetProperty("address").GetString()}";
            map[key] = line;
        }
        return map;
    }

    private static int DiffPublications(Dictionary<string, string> baseline, Dictionary<string, string> actual)
    {
        var diffs = 0;
        var allKeys = new HashSet<string>(baseline.Keys, StringComparer.Ordinal);
        allKeys.UnionWith(actual.Keys);
        foreach (var key in allKeys)
        {
            baseline.TryGetValue(key, out var b);
            actual.TryGetValue(key, out var a);
            if (!string.Equals(b, a, StringComparison.Ordinal))
                diffs++;
        }
        return diffs;
    }
}

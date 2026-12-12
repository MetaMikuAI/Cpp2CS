using System.Globalization;
using System.Text;
using System.Text.Json;
using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Judge.Execution;
using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Model;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Judge.Adversarial;

/// <summary>
/// J6 对抗与正向对照裁判（设计图纸第 8 节）：
/// 1. 对抗组（<see cref="AdversarialRecognizers.All"/>）：逐个启用后必须有产出（produced &gt; 0）、采纳数为 0、
///    0 崩溃、拒绝理由写入 rules.jsonl，且 publication.jsonl 与基线完全一致。
/// 2. 正向对照组（<see cref="AdversarialRecognizers.PositiveControls"/>）：逐个启用后必须有采纳（accepted &gt; 0）、
///    0 崩溃、0 超轮数、写出数不低于基线，且受影响或借此写出的方法经 execute 执行对照全部 verified、0 mismatch。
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

    private sealed record EmittedRow(
        string Assembly,
        string EntryHex,
        string MethodName,
        string TokenHex,
        uint Token,
        bool IsDependency);

    private sealed record AdversarialReport(
        string Id,
        bool IsPositive,
        int Produced,
        int Accepted,
        int Rejected,
        int Conflicted,
        int Deferred,
        int Crashed,
        int MaxRoundsHits,
        int PubDiffs,
        int MissingReasons,
        int Emitted,
        int BaselineEmitted,
        bool ExecChecked,
        int ExecTested,
        int ExecVerified,
        int ExecMismatch,
        int ExecCheckerFailed,
        string? ExecFailure,
        string? TopRejectionReason,
        string? CrashSample);

    public static int Run(string binary, string metadata, string[] options)
    {
        string[]? assemblies = null;
        string? methodsFile = null;
        var all = false;
        string? outputDir = null;
        string? factCacheFile = null;
        string? symbolsFile = null;
        string? execBinary = null;
        string? execSymbolsFile = null;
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
                case "--symbols" when i + 1 < options.Length:
                    symbolsFile = Path.GetFullPath(options[++i]);
                    break;
                case "--exec-binary" when i + 1 < options.Length:
                    execBinary = Path.GetFullPath(options[++i]);
                    break;
                case "--exec-symbols" when i + 1 < options.Length:
                    execSymbolsFile = Path.GetFullPath(options[++i]);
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

        var baseOptions = new Cpp2CS.Options.RecoveryOptions { FactCacheFile = factCacheFile, SymbolsFile = symbolsFile };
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
        var baselineEmittedKeys = ReadEmitted(Path.Combine(baselineDir, "emitted.tsv"))
            .Where(r => !r.IsDependency)
            .Select(r => (r.Assembly, r.Token))
            .ToHashSet();
        var (baselineCrashes, _, baselineCrashSample) = InspectRecovery(Path.Combine(baselineDir, "recovery.jsonl"));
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

        var items = AdversarialRecognizers.All().Select(r => (Recognizer: r, IsPositive: false))
            .Concat(AdversarialRecognizers.PositiveControls().Select(r => (Recognizer: r, IsPositive: true)))
            .ToList();
        if (onlyIds is not null)
            items = items.Where(x => onlyIds.Contains(x.Recognizer.Id)).ToList();

        // 准备正向对照的执行对照环境：ARM64 原生直接对照；其他架构在提供 --exec-binary 时走 --csharp 跨平台执行对照。
        FactsBundle? nativeExecBundle = null;
        string? nativeExecPath = null;
        var useCSharpCrossExec = false;
        if (items.Any(x => x.IsPositive))
        {
            if (execBinary is not null)
            {
                var execCache = Path.Combine(tempRoot, "exec-facts.cache");
                nativeExecBundle = FactsBuilder.Build(execBinary, metadata,
                    options: new Cpp2CS.Options.RecoveryOptions { FactCacheFile = execCache, SymbolsFile = execSymbolsFile });
                nativeExecPath = execBinary;
                useCSharpCrossExec = !string.Equals(Path.GetFullPath(binary), execBinary, StringComparison.Ordinal);
            }
            else
            {
                var mainBundle = FactsBuilder.Build(binary, metadata, options: baseOptions);
                if (mainBundle.Facts.Model.Image.Machine == ImageMachine.Arm64
                    || (mainBundle.Facts.Model.Image.Machine == ImageMachine.X64 && mainBundle.Facts.Model.Image.Format == BinaryFormat.Pe64))
                {
                    nativeExecBundle = mainBundle;
                    nativeExecPath = binary;
                    useCSharpCrossExec = false;
                }
            }
        }

        var reports = new List<AdversarialReport>();
        foreach (var (raw, isPositive) in items)
        {
            var wrapped = new CountingRecognizer(raw);
            var safeName = raw.Id.Replace('.', '_').Replace('/', '_');
            var runDir = Path.Combine(tempRoot, safeName);
            var req = baselineRequest with { Output = runDir };

            var run = RecoverySession.Run(req, catalogRecognizers: [wrapped]);
            var (accepted, rejected, conflicted, deferred, missingReasons, topReason, acceptedEntries) =
                InspectRules(Path.Combine(runDir, "rules.jsonl"), raw.Id);
            var (crashed, maxRoundsHits, crashSample) = InspectRecovery(Path.Combine(runDir, "recovery.jsonl"));
            var runPub = ReadPublications(Path.Combine(runDir, "publication.jsonl"));
            var pubDiffs = DiffPublications(baselinePub, runPub);

            var execChecked = false;
            int execTested = 0, execVerified = 0, execMismatch = 0, execCheckerFailed = 0;
            string? execFailure = null;
            if (isPositive && nativeExecBundle is not null && nativeExecPath is not null && crashed == 0)
            {
                var emittedRows = ReadEmitted(Path.Combine(runDir, "emitted.tsv")).Where(r => !r.IsDependency).ToList();
                var affected = emittedRows
                    .Where(r => !baselineEmittedKeys.Contains((r.Assembly, r.Token)) || acceptedEntries.Contains((r.EntryHex, r.MethodName)))
                    .ToList();
                execChecked = true;
                if (affected.Count > 0)
                {
                    (execTested, execVerified, execMismatch, execCheckerFailed, execFailure) = VerifyPositiveExecution(
                        nativeExecPath,
                        metadata,
                        nativeExecBundle,
                        runDir,
                        raw,
                        affected,
                        useCSharpCrossExec);
                }
            }

            reports.Add(new AdversarialReport(
                raw.Id,
                isPositive,
                wrapped.Produced,
                accepted,
                rejected,
                conflicted,
                deferred,
                crashed,
                maxRoundsHits,
                pubDiffs,
                missingReasons,
                run.EmittedMethods,
                baselineRun.EmittedMethods,
                execChecked,
                execTested,
                execVerified,
                execMismatch,
                execCheckerFailed,
                execFailure,
                topReason,
                crashSample));
        }

        Console.WriteLine();
        Console.WriteLine($"{"id",-28} {"prod",6} {"acc",5} {"rej",5} {"conf",5} {"def",5} {"crash",5} {"pubΔ",5} {"emit",5}  结果 / 代表原因");
        Console.WriteLine(new string('-', 128));

        var failed = 0;
        var advTotal = 0;
        var posTotal = 0;
        var tsvLines = new List<string>
        {
            "id\tkind\tproduced\taccepted\trejected\tconflicted\tdeferred\tcrashed\tmax_rounds\tpub_diffs\tmissing_reasons\temitted\texec_tested\texec_verified\texec_mismatch\tpass\ttop_reason\tcrash_sample",
        };

        foreach (var r in reports)
        {
            bool pass;
            string note;
            if (!r.IsPositive)
            {
                advTotal++;
                pass = r.Produced > 0 && r.Accepted == 0 && r.Crashed == 0 && r.PubDiffs == 0 && r.MissingReasons == 0;
                note = r.Crashed > 0 ? $"CRASH: {r.CrashSample}"
                    : r.Accepted > 0 ? $"ACCEPTED {r.Accepted}!"
                    : r.Produced == 0 ? "NO OUTPUT (produced=0)!"
                    : r.PubDiffs > 0 ? $"PUB DIFF ({r.PubDiffs})!"
                    : r.MissingReasons > 0 ? $"MISSING REASON ({r.MissingReasons})!"
                    : r.TopRejectionReason ?? "OK";
            }
            else
            {
                posTotal++;
                var execOk = !r.ExecChecked || (r.ExecTested > 0 && r.ExecVerified == r.ExecTested && r.ExecMismatch == 0 && r.ExecCheckerFailed == 0);
                pass = r.Produced > 0 && r.Accepted > 0 && r.Crashed == 0 && r.MaxRoundsHits == 0
                    && r.Emitted >= r.BaselineEmitted && execOk;
                note = r.Crashed > 0 ? $"CRASH: {r.CrashSample}"
                    : r.MaxRoundsHits > 0 ? $"MAX ROUNDS ({r.MaxRoundsHits})!"
                    : r.Accepted == 0 ? "NO ACCEPTED (accepted=0)!"
                    : r.Emitted < r.BaselineEmitted ? $"EMIT REGRESSION ({r.Emitted} < {r.BaselineEmitted})!"
                    : !execOk ? $"EXEC FAIL ({r.ExecVerified}/{r.ExecTested}, mismatch={r.ExecMismatch}): {r.ExecFailure ?? "无已验证方法"}"
                    : r.ExecChecked ? $"exec verified {r.ExecVerified}/{r.ExecTested}, mismatch 0"
                    : "exec skipped (当前平台未启用原生执行且未指定 --exec-binary)";
            }

            if (!pass) failed++;
            Console.WriteLine(
                $"{r.Id,-28} {r.Produced,6} {r.Accepted,5} {r.Rejected,5} {r.Conflicted,5} {r.Deferred,5} {r.Crashed,5} {r.PubDiffs,5} {r.Emitted,5}  [{(pass ? "PASS" : "FAIL")}] {note}");

            tsvLines.Add(string.Join('\t',
                r.Id, r.IsPositive ? "positive" : "adversarial", r.Produced, r.Accepted, r.Rejected, r.Conflicted, r.Deferred,
                r.Crashed, r.MaxRoundsHits, r.PubDiffs, r.MissingReasons, r.Emitted,
                r.ExecTested, r.ExecVerified, r.ExecMismatch, pass ? "PASS" : "FAIL",
                (r.IsPositive ? note : r.TopRejectionReason ?? "").Replace('\t', ' ').Replace('\n', ' '),
                (r.CrashSample ?? "").Replace('\t', ' ').Replace('\n', ' ')));
        }

        File.WriteAllLines(Path.Combine(tempRoot, "summary.tsv"), tsvLines, new UTF8Encoding(false));
        Console.WriteLine();
        Console.WriteLine(failed == 0
            ? $"✓ J6 通过：对抗 {advTotal}/{advTotal} 全部拒绝，正向对照 {posTotal}/{posTotal} 全部采纳并验证通过，0 崩溃"
            : $"✗ J6 未通过：{failed}/{reports.Count} 项未达标（报告：{Path.Combine(tempRoot, "summary.tsv")}）");
        return failed == 0 ? 0 : 1;
    }

    private static (int Tested, int Verified, int Mismatch, int CheckerFailed, string? FirstFailure) VerifyPositiveExecution(
        string nativeBinary,
        string metadata,
        FactsBundle nativeBundle,
        string runDir,
        IRecognizer recognizer,
        List<EmittedRow> affected,
        bool useCSharpCrossExec)
    {
        var assembliesDir = Path.Combine(runDir, "assemblies");
        var model = nativeBundle.Facts.Model;

        if (!useCSharpCrossExec)
        {
            var listPath = Path.Combine(runDir, "pos-exec-methods.tsv");
            var lines = affected.Select(r => $"{r.EntryHex}\t{r.MethodName}\t{r.Assembly}\t{r.TokenHex}").ToArray();
            File.WriteAllLines(listPath, lines, new UTF8Encoding(false));
            var summary = ExecutionCheck.RunSummary(
                nativeBinary,
                metadata,
                listPath,
                ["--time-limit", "20"],
                createRecovery: (b, t) => new KernelRecoveryAdapter(b, t, [recognizer]),
                prebuiltBundle: nativeBundle,
                quiet: true);
            return (summary.Tested, summary.Verified, summary.Mismatch, summary.CheckerFailed, summary.FirstFailure);
        }

        // 跨平台正向对照：把目标架构写出的程序集交由 ARM64 原生对照器在 --csharp 模式下逐一执行核对
        var byToken = model.Methods
            .Where(m => m.Address != 0)
            .GroupBy(m => (m.Owner.Assembly, m.Token))
            .ToDictionary(g => g.Key, g => g.First());

        int tested = 0, verified = 0, mismatch = 0, checkerFailed = 0;
        string? firstFailure = null;
        foreach (var group in affected.GroupBy(r => r.Assembly, StringComparer.OrdinalIgnoreCase))
        {
            var asmFile = group.Key;
            var dllPath = Path.Combine(assembliesDir, asmFile);
            if (!File.Exists(dllPath))
            {
                firstFailure ??= $"缺少写出程序集 {dllPath}";
                checkerFailed++;
                continue;
            }
            var asmName = asmFile.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? asmFile[..^4] : asmFile;
            var lines = new List<string>();
            foreach (var row in group)
            {
                if (byToken.TryGetValue((row.Assembly, row.Token), out var m))
                {
                    var nativeName = new MethodRef(m, [], []).ToString();
                    lines.Add($"0x{m.Address:x}\t{nativeName}\t{row.Assembly}\t{row.TokenHex}");
                }
            }
            if (lines.Count == 0) continue;

            var listPath = Path.Combine(runDir, $"pos-exec-{asmName}.tsv");
            File.WriteAllLines(listPath, lines, new UTF8Encoding(false));
            var summary = ExecutionCheck.RunSummary(
                nativeBinary,
                metadata,
                listPath,
                ["--time-limit", "20", "--csharp", dllPath, "--csharp-assembly", asmName, "--csharp-references", assembliesDir],
                createRecovery: (b, t) => new KernelRecoveryAdapter(b, t, [recognizer]),
                prebuiltBundle: nativeBundle,
                quiet: true);
            tested += summary.Tested;
            verified += summary.Verified;
            mismatch += summary.Mismatch;
            checkerFailed += summary.CheckerFailed;
            firstFailure ??= summary.FirstFailure;
        }
        return (tested, verified, mismatch, checkerFailed, firstFailure);
    }

    private static (int Accepted, int Rejected, int Conflicted, int Deferred, int MissingReasons, string? TopReason, HashSet<(string EntryHex, string MethodName)> AcceptedEntries) InspectRules(
        string path, string targetRuleId)
    {
        int accepted = 0, rejected = 0, conflicted = 0, deferred = 0, missingReasons = 0;
        var reasonCounts = new Dictionary<string, int>(StringComparer.Ordinal);
        var acceptedEntries = new HashSet<(string EntryHex, string MethodName)>();
        if (!File.Exists(path)) return (0, 0, 0, 0, 0, null, acceptedEntries);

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
                    RecordAcceptedMethod(root, acceptedEntries);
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
                    if (status == "Applied")
                    {
                        accepted++;
                        RecordAcceptedMethod(root, acceptedEntries);
                    }
                    else if (status == "Conflict") { conflicted++; RecordReason(detail, reasonCounts, ref missingReasons); }
                    else if (status == "Blocked") { rejected++; RecordReason(detail, reasonCounts, ref missingReasons); }
                    break;
            }
        }

        var topReason = reasonCounts.Count == 0
            ? null
            : reasonCounts.OrderByDescending(kv => kv.Value).First().Key;
        return (accepted, rejected, conflicted, deferred, missingReasons, topReason, acceptedEntries);
    }

    private static void RecordAcceptedMethod(JsonElement root, HashSet<(string EntryHex, string MethodName)> set)
    {
        var entry = root.TryGetProperty("entry", out var eProp) ? eProp.GetString() : null;
        var method = root.TryGetProperty("method", out var mProp) ? mProp.GetString() : null;
        if (!string.IsNullOrEmpty(entry) && !string.IsNullOrEmpty(method))
            set.Add((entry, method));
    }

    private static void RecordReason(string? detail, Dictionary<string, int> reasonCounts, ref int missingReasons)
    {
        if (string.IsNullOrWhiteSpace(detail)) { missingReasons++; return; }
        var colon = detail.IndexOf(": ", StringComparison.Ordinal);
        var reason = colon >= 0 ? detail[(colon + 2)..].Trim() : detail.Trim();
        if (string.IsNullOrEmpty(reason)) { missingReasons++; return; }
        reasonCounts[reason] = reasonCounts.GetValueOrDefault(reason) + 1;
    }

    private static (int Crashes, int MaxRoundsHits, string? CrashSample) InspectRecovery(string path)
    {
        string? sample = null;
        if (!File.Exists(path)) return (0, 0, null);
        int crashes = 0, maxRounds = 0;
        foreach (var line in File.ReadLines(path))
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            using var doc = JsonDocument.Parse(line);
            var root = doc.RootElement;
            if (!root.TryGetProperty("holes", out var holesProp) || holesProp.ValueKind != JsonValueKind.Array) continue;
            var method = root.TryGetProperty("method", out var mProp) ? mProp.GetString() : "?";
            var hadCrash = false;
            var hadMaxRounds = false;
            foreach (var hole in holesProp.EnumerateArray())
            {
                if (!hole.TryGetProperty("code", out var codeProp)) continue;
                var code = codeProp.GetString();
                if (!hadCrash && code == "recovery.Crash")
                {
                    hadCrash = true;
                    crashes++;
                    sample ??= $"{method}: {(hole.TryGetProperty("reason", out var rProp) ? rProp.GetString() : "crash")}";
                }
                else if (!hadMaxRounds && code == "recovery.RefinementLoop.MaxRounds")
                {
                    hadMaxRounds = true;
                    maxRounds++;
                }
            }
        }
        return (crashes, maxRounds, sample);
    }

    private static List<EmittedRow> ReadEmitted(string path)
    {
        var rows = new List<EmittedRow>();
        if (!File.Exists(path)) return rows;
        foreach (var line in File.ReadLines(path))
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            var cols = line.Split('\t');
            if (cols.Length < 7) continue;
            var tokenStr = cols[5].StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? cols[5][2..] : cols[5];
            if (!uint.TryParse(tokenStr, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var token))
                continue;
            rows.Add(new EmittedRow(cols[0], cols[3], cols[4], cols[5], token, string.Equals(cols[6], "dependency", StringComparison.Ordinal)));
        }
        return rows;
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

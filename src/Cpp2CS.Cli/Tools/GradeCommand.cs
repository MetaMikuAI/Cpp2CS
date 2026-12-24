using System.Text.Json;
using Cpp2CS.Managed;

namespace Cpp2CS.Cli;

/// <summary>把执行对照结果并入恢复产物的 grades.tsv。</summary>
internal static class GradeCommand
{
    private readonly record struct MethodKey(string Assembly, uint Token)
    {
        public static MethodKey Read(string assembly, string token) => new(assembly, Convert.ToUInt32(token, 16));
    }

    /// <param name="instancesPath">按别的实例执行的结果（Judge judge --instances）：一个定义有多行，有一个实例不一致就是不一致。</param>
    public static int Run(string runDirectory, string resultPath, string? instancesPath = null)
    {
        var gradesPath = Path.Combine(runDirectory, "grades.tsv");
        if (!File.Exists(gradesPath))
        {
            Console.Error.WriteLine($"找不到 {gradesPath}");
            return 1;
        }
        if (new[] { resultPath, instancesPath }.FirstOrDefault(p => p is not null && !File.Exists(p)) is { } missing)
        {
            Console.Error.WriteLine($"找不到对照结果 {missing}");
            return 1;
        }
        var wrong = instancesPath is null ? [] : File.ReadLines(instancesPath).Select(l => l.Split('\t')).Where(c => c.Length >= 13 && c[2] == "mismatch").Select(c => MethodKey.Read(c[^2], c[^1])).ToHashSet();
        if (!ReadVerdicts(runDirectory, resultPath, gradesPath, out var verdicts))
        {
            Console.Error.WriteLine("对照结果重复或无法确定具体方法，未合并");
            return 1;
        }
        var lines = new List<string>();
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        var settled = new Dictionary<string, int>(StringComparer.Ordinal);
        // 旧产物只在 recovery.jsonl 中标记折叠。两份清单由同一结果序列写出。
        var recoveryPath = Path.Combine(runDirectory, "recovery.jsonl");
        using var recovery = File.Exists(recoveryPath) ? File.ReadLines(recoveryPath).GetEnumerator() : null;
        foreach (var line in File.ReadLines(gradesPath))
        {
            var columns = line.Split('\t', 7);
            if (columns.Length < 6 || !columns[0].StartsWith("0x", StringComparison.OrdinalIgnoreCase))
            {
                if (line.Length > 0) lines.Add(line);
                continue;
            }
            if (columns.Length < 7) Array.Resize(ref columns, 7);
            string? note = null;
            if (recovery is not null)
            {
                if (!recovery.MoveNext()) return Inconsistent();
                using var row = JsonDocument.Parse(recovery.Current);
                var record = row.RootElement;
                if (record.GetProperty("address").GetString() != columns[0] || record.GetProperty("method").GetString() != columns[3])
                    return Inconsistent();
                if (record.TryGetProperty("foldedCallStatus", out var status)) note = status.GetString();
                if (columns[5] is "unverified" or "verified" && note == FoldTier.AmbiguousNote)
                {
                    columns[5] = "unverified";
                    columns[6] = note;
                }
            }
            if (columns[5] == "unverified" && verdicts.TryGetValue(MethodKey.Read(columns[1], columns[2]), out var verdict))
            {
                switch (verdict)
                {
                    case not "mismatch" when columns[6] == FoldTier.AmbiguousNote:
                        break;
                    case "verified":
                        columns[5] = "verified";
                        columns[6] = "";
                        break;
                    case "mismatch":
                        columns[5] = "mismatch";
                        columns[6] = "对照不一致";
                        break;
                    default:
                        columns[6] = verdict;
                        break;
                }
            }
            if (columns[5] is "unverified" or "verified" && wrong.Contains(MethodKey.Read(columns[1], columns[2]))) (columns[5], columns[6]) = ("mismatch", "别的实例对照不一致");
            counts[columns[5]] = counts.GetValueOrDefault(columns[5]) + 1;
            if (note == FoldTier.SettledNote) settled[columns[5]] = settled.GetValueOrDefault(columns[5]) + 1;
            lines.Add(string.Join('\t', columns));
        }
        if (recovery?.MoveNext() == true) return Inconsistent();
        var temporary = gradesPath + ".tmp";
        File.WriteAllLines(temporary, lines);
        File.Move(temporary, gradesPath, overwrite: true);
        foreach (var (grade, count) in counts.OrderBy(p => p.Key, StringComparer.Ordinal))
            Console.WriteLine($"{grade}\t{count}");
        foreach (var (grade, count) in settled.OrderBy(p => p.Key, StringComparer.Ordinal))
            Console.WriteLine($"其中{FoldTier.SettledNote}\t{grade}\t{count}");
        return 0;
    }

    private static bool ReadVerdicts(string runDirectory, string resultPath, string gradesPath,
        out Dictionary<MethodKey, string> verdicts)
    {
        verdicts = [];
        var legacy = new Dictionary<(string Address, string Name), List<string>>();
        foreach (var line in File.ReadLines(resultPath))
        {
            var columns = line.Split('\t');
            if (columns.Length < 3 || !columns[0].StartsWith("0x", StringComparison.OrdinalIgnoreCase)) continue;
            if (columns.Length >= 13)
            {
                if (columns[^2].Length == 0 && columns[^1].Length == 0) continue;
                if (!verdicts.TryAdd(MethodKey.Read(columns[^2], columns[^1]), columns[2])) return false;
                continue;
            }
            var pair = (columns[0].ToLowerInvariant(), columns[1]);
            if (!legacy.TryGetValue(pair, out var rows)) legacy[pair] = rows = [];
            rows.Add(columns[2]);
        }
        if (legacy.Count == 0) return true;
        // 旧判决只在同址同名组内依赖 emitted.tsv 的输入顺序。部分清单无法消歧时拒绝合并。
        var emitted = Path.Combine(runDirectory, "emitted.tsv");
        var hasEmitted = File.Exists(emitted);
        var groups = (hasEmitted
            ? File.ReadLines(emitted).Select(l => l.Split('\t')).Where(c => c.Length >= 6)
                .Select(c => (Pair: (c[3].ToLowerInvariant(), c[4]), Key: MethodKey.Read(c[0], c[5])))
            : File.ReadLines(gradesPath).Select(l => l.Split('\t'))
                .Where(c => c.Length >= 6 && c[5] is "illegal" or "unverified" or "verified" or "mismatch")
                .Select(c => (Pair: (c[0].ToLowerInvariant(), c[3]), Key: MethodKey.Read(c[1], c[2]))))
            .ToLookup(x => x.Pair, x => x.Key);
        foreach (var (pair, rows) in legacy)
        {
            var keys = groups[pair].ToArray();
            if (keys.Length == 0) continue;
            if (keys.Length != rows.Count || keys.Length > 1 && !hasEmitted) return false;
            for (var i = 0; i < keys.Length; i++)
                if (!verdicts.TryAdd(keys[i], rows[i])) return false;
        }
        return true;
    }

    private static int Inconsistent()
    {
        Console.Error.WriteLine("grades.tsv 与 recovery.jsonl 行序或数量不一致，未合并");
        return 1;
    }
}

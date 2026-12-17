namespace Cpp2CS.Cli;

/// <summary>把执行对照结果并入恢复产物的 grades.tsv。</summary>
internal static class GradeCommand
{
    public static int Run(string runDirectory, string resultPath)
    {
        var gradesPath = Path.Combine(runDirectory, "grades.tsv");
        if (!File.Exists(gradesPath))
        {
            Console.Error.WriteLine($"找不到 {gradesPath}");
            return 1;
        }
        if (!File.Exists(resultPath))
        {
            Console.Error.WriteLine($"找不到对照结果 {resultPath}");
            return 1;
        }
        var verdicts = new Dictionary<string, string>(StringComparer.OrdinalIgnoreCase);
        foreach (var line in File.ReadLines(resultPath))
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            var columns = line.Split('\t');
            if (columns.Length < 3 || !columns[0].StartsWith("0x", StringComparison.OrdinalIgnoreCase)) continue;
            verdicts[columns[0]] = columns[2];
        }
        var lines = new List<string>();
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var line in File.ReadLines(gradesPath))
        {
            var columns = line.Split('\t', 7);
            if (columns.Length < 6 || !columns[0].StartsWith("0x", StringComparison.OrdinalIgnoreCase))
            {
                if (line.Length > 0) lines.Add(line);
                continue;
            }
            if (columns.Length < 7) Array.Resize(ref columns, 7);
            if (columns[5] == "unverified" && verdicts.TryGetValue(columns[0], out var verdict))
            {
                switch (verdict)
                {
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
            counts[columns[5]] = counts.GetValueOrDefault(columns[5]) + 1;
            lines.Add(string.Join('\t', columns));
        }
        var temporary = gradesPath + ".tmp";
        File.WriteAllLines(temporary, lines);
        File.Move(temporary, gradesPath, overwrite: true);
        foreach (var (grade, count) in counts.OrderBy(p => p.Key, StringComparer.Ordinal))
            Console.WriteLine($"{grade}\t{count}");
        return 0;
    }
}

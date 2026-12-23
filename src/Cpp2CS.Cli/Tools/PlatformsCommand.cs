using System.Globalization;
using System.Text;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Cli;

/// <summary>
/// 同一份源码在几个平台上的恢复结果并列：三种占比、平台之间的差、各平台落后的方法、结论不一致与内容不同的方法；
/// 给了原版程序集时，再与原版 IL 比较调用、字段、常量和异常区。
/// </summary>
internal static class PlatformsCommand
{
    public static int Run(string output, string[] options)
    {
        var products = new List<(string Name, string Directory)>();
        var originals = new Dictionary<string, string>();
        for (var i = 0; i + 1 < options.Length; i += 2)
        {
            var split = options[i + 1].IndexOf('=');
            var name = split > 0 ? options[i + 1][..split] : "";
            var directory = options[i + 1][(split + 1)..];
            if (name.Length == 0 || name.IndexOfAny(Path.GetInvalidFileNameChars()) >= 0) return Fail($"{options[i]} 的参数应为 平台名=目录：{options[i + 1]}");
            if (!Directory.Exists(directory)) return Fail($"找不到目录 {directory}");
            if (options[i] == "--run")
            {
                if (products.Any(p => p.Name == name)) return Fail($"平台名重复：{name}");
                products.Add((name, directory));
            }
            else if (!originals.TryAdd(name, directory)) return Fail($"原版目录重复：{name}");
        }
        if (products.Count == 0) return Fail("至少要有一个 --run 平台名=产物目录");
        if (originals.Keys.Except(products.Select(p => p.Name)).FirstOrDefault() is { } extra) return Fail($"--original 的平台没有对应的 --run：{extra}");
        foreach (var (_, directory) in products)
            foreach (var file in new[] { "run.json", "grades.tsv", "recovery.jsonl" })
                if (!File.Exists(Path.Combine(directory, file))) return Fail($"找不到 {Path.Combine(directory, file)}");

        var runs = products.Select(p => PlatformRunReader.Read(p.Name, p.Directory, originals.GetValueOrDefault(p.Name))).ToArray();
        var comparison = PlatformComparison.Of(runs);
        Directory.CreateDirectory(output);
        var originalDifferences = runs.ToDictionary(r => r.Name, OriginalDifference.Of);
        var summary = Summary([.. runs.Select(PlatformShare.Of)], comparison) + Verdicts(comparison, runs) + Shapes(comparison, runs) + Originals(originalDifferences, runs);
        File.WriteAllText(Path.Combine(output, "summary.txt"), summary);
        foreach (var (name, behind) in comparison.Behind)
            File.WriteAllLines(Path.Combine(output, $"behind-{name}.tsv"), behind.Select(Row)
                .Prepend("address\tbytes\tcode\tgrade\twritten_on\tshared\toriginal\tidentity\treason"));
        if (runs.Length > 1)
        {
            File.WriteAllLines(Path.Combine(output, "verdicts.tsv"), comparison.Shared.Where(m => !m.SameVerdict).OrderByDescending(m => m.On.Max(p => p.Bytes)).ThenBy(m => m.Identity, StringComparer.Ordinal)
                .Select(m => string.Join('\t', [m.Identity, m.OriginalFails ? "fails" : "", .. m.On.SelectMany(p => new object?[] { p.Address, p.Bytes, p.Grade, p.Code })]))
                .Prepend(string.Join('\t', ["identity", "original", .. runs.SelectMany(r => new[] { "address", "bytes", "grade", "code" }.Select(c => $"{r.Name}_{c}"))])));
            File.WriteAllLines(Path.Combine(output, "shapes.tsv"), comparison.Shared.Where(m => m.WrittenEverywhere && Aspects.Any(a => m.Compare(a) != ShapeDifference.Same))
                .OrderByDescending(m => m.On.Max(p => p.Bytes)).ThenBy(m => m.Identity, StringComparer.Ordinal).Select(ShapeRow)
                .Prepend(string.Join('\t', ["identity", .. runs.SelectMany(r => new[] { $"{r.Name}_address", $"{r.Name}_bytes" }), .. Aspects.Select(a => a.ToString().ToLowerInvariant()), .. runs.Select(r => $"{r.Name}_only")])));
        }
        foreach (var (name, differences) in originalDifferences.Where(d => d.Value.Count > 0))
            File.WriteAllLines(Path.Combine(output, $"original-{name}.tsv"), differences.Where(d => Aspects.Any(a => d[a] != ShapeDifference.Same)).Select(OriginalRow)
                .Prepend("address\tbytes\tidentity\tcalls\tfields\tconstants\tregions\trenamed\tmissing\textra"));
        Console.Write(summary);
        return 0;
    }

    private static string Summary(PlatformShare[] shares, PlatformComparison comparison)
    {
        var text = new StringBuilder();
        text.AppendLine("## 占比（原生字节；合法写出 = verified + unverified + mismatch）");
        text.AppendLine("平台\t方法\t字节\t现行口径\t去掉声明\t再去掉原版过不了的\t声明字节\t原版过不了\t其中已写出\t不知道原版");
        foreach (var s in shares)
            text.AppendLine($"{s.Name}\t{s.Total.Methods}\t{s.Total.Bytes}\t{Percent(s.Current)}\t{Percent(s.WithoutDeclarations)}\t"
                + $"{(s.Unmatched.Methods == s.Total.Methods - s.Declarations.Methods ? "没有原版" : Percent(s.WithoutOriginalFailures))}\t"
                + $"{s.Declarations.Bytes}\t{Show(s.OriginalFails)}\t{Show(s.WrittenOriginalFails)}\t{Show(s.Unmatched)}");
        if (comparison.Gaps.Count < 2) return text.ToString();

        text.AppendLine().AppendLine($"## 一致性（{comparison.Gaps.Count} 个平台都有、都不是声明的同一批方法，{comparison.SharedMethods} 个）");
        text.AppendLine("平台\t字节\t自己写得出\t至少一个平台写得出\t差（百分点）\t落后\t其中原版没有查出不合法");
        foreach (var g in comparison.Gaps)
            text.AppendLine($"{g.Name}\t{g.Total.Bytes}\t{Percent(g.Written.Percent(g.Total))}\t{Percent(g.Anywhere.Percent(g.Total))}\t"
                + $"{g.Behind.Percent(g.Total).ToString("F2", CultureInfo.InvariantCulture)}\t{Show(g.Behind)}\t{Show(g.BehindOriginalPasses)}");

        text.AppendLine().AppendLine("## 落后部分按主因（字节/方法）");
        text.AppendLine($"代号\t说明\t{string.Join('\t', comparison.Gaps.Select(g => g.Name))}");
        foreach (var code in comparison.Gaps.SelectMany(g => g.ByCode.Keys).Distinct()
            .OrderByDescending(c => comparison.Gaps.Sum(g => g.ByCode.GetValueOrDefault(c).Bytes)).ThenBy(c => c, StringComparer.Ordinal))
            text.AppendLine($"{code}\t{RecoveryReasons.Names[code]}\t{string.Join('\t', comparison.Gaps.Select(g => Show(g.ByCode.GetValueOrDefault(code))))}");
        return text.ToString();
    }

    private static readonly ShapeAspect[] Aspects = Enum.GetValues<ShapeAspect>();

    private static readonly Dictionary<ShapeAspect, string> AspectNames = new()
    {
        [ShapeAspect.Calls] = "调用", [ShapeAspect.Fields] = "字段", [ShapeAspect.Constants] = "常量", [ShapeAspect.Regions] = "异常区",
    };

    /// <summary>哪些平台写出、哪些没写出是否一致。</summary>
    private static string Verdicts(PlatformComparison comparison, PlatformRun[] runs)
    {
        if (runs.Length < 2) return "";
        var text = new StringBuilder().AppendLine().AppendLine("## 结论不一致的方法（有的平台写出、有的没写出）");
        text.AppendLine($"范围\t平台\t方法\t一致\t不一致\t{string.Join('\t', runs.Select(r => $"占 {r.Name} 字节"))}");
        foreach (var (scope, methods) in new[] { ("全部", comparison.Shared), ("去掉原版过不了的", (IReadOnlyList<SharedMethod>)[.. comparison.Shared.Where(m => !m.OriginalFails)]) })
        {
            Line(scope, "全部平台", methods, [.. Enumerable.Range(0, runs.Length)]);
            if (runs.Length > 2)
                foreach (var (a, b) in Pairs(runs.Length)) Line(scope, $"{runs[a].Name}、{runs[b].Name}", methods, [a, b]);
        }
        return text.ToString();

        void Line(string scope, string platforms, IReadOnlyList<SharedMethod> methods, int[] sides)
        {
            var differ = methods.Where(m => sides.Any(s => m.On[s].Written != m.On[sides[0]].Written)).ToArray();
            text.AppendLine($"{scope}\t{platforms}\t{methods.Count}\t{methods.Count - differ.Length}\t{differ.Length}\t" + string.Join('\t', Enumerable.Range(0, runs.Length)
                .Select(r => sides.Contains(r) ? Percent(Amount.Of(differ.Select(m => m.On[r])).Percent(Amount.Of(methods.Select(m => m.On[r])))) : "")));
        }
    }

    /// <summary>都写出的方法，写出的内容是否相同。</summary>
    private static string Shapes(PlatformComparison comparison, PlatformRun[] runs)
    {
        if (runs.Length < 2) return "";
        var written = comparison.Shared.Where(m => m.WrittenEverywhere).ToArray();
        var text = new StringBuilder().AppendLine().AppendLine($"## 都写出的方法内容不同的（{written.Length} 个都写出；内容不同/只是次序不同）");
        var pairs = Pairs(runs.Length).ToArray();
        text.AppendLine($"内容\t{string.Join('\t', pairs.Select(p => $"{runs[p.A].Name}、{runs[p.B].Name}"))}\t任意两个之间");
        foreach (var aspect in Aspects)
            text.AppendLine($"{AspectNames[aspect]}\t{string.Join('\t', pairs.Select(p => Count(written.Select(m => m.On[p.A].Shape!.Compare(m.On[p.B].Shape!, aspect)))))}\t{Count(written.Select(m => m.Compare(aspect)))}");
        text.AppendLine($"任一项\t{string.Join('\t', pairs.Select(p => Count(written.Select(m => Aspects.Max(a => m.On[p.A].Shape!.Compare(m.On[p.B].Shape!, a))))))}\t{Count(written.Select(m => Aspects.Max(m.Compare)))}");
        return text.ToString();
    }

    /// <summary>写出的方法与原版 IL 的差别。</summary>
    private static string Originals(Dictionary<string, IReadOnlyList<OriginalDifference>> platforms, PlatformRun[] runs)
    {
        if (platforms.Values.All(d => d.Count == 0)) return "";
        var text = new StringBuilder().AppendLine().AppendLine("## 写出的方法与原版 IL 的差别（内联没折回、编译器删去的代码也算在内；内容不同的方法数/占字节，括号内为只是次序不同）");
        text.AppendLine($"平台\t比较的方法\t{string.Join('\t', Aspects.Select(a => AspectNames[a]))}\t四项都相同\t写成同一地址的另一个方法（调用/方法）\t只差类型实参\t形状相同的其他换名");
        foreach (var run in runs.Where(r => platforms[r.Name].Count > 0))
        {
            var (name, differences) = (run.Name, platforms[run.Name]);
            var total = Amount.Of(differences.Select(d => d.Method));
            string Renamed(RenameKind kind) => run.FoldedEntries is null && kind == RenameKind.SameEntry ? "产物没有同址清单"
                : $"{differences.Sum(d => d.Renamed.Count(r => r.Kind == kind))}/{differences.Count(d => d.Renamed.Any(r => r.Kind == kind))}";
            text.AppendLine($"{name}\t{total.Methods}\t" + string.Join('\t', Aspects.Select(a =>
                {
                    var content = Amount.Of(differences.Where(d => d[a] == ShapeDifference.Content).Select(d => d.Method));
                    return $"{content.Methods}/{Percent(content.Percent(total))}（{differences.Count(d => d[a] == ShapeDifference.Order)}）";
                }))
                + $"\t{differences.Count(d => Aspects.All(a => d[a] == ShapeDifference.Same))}\t{Renamed(RenameKind.SameEntry)}\t{Renamed(RenameKind.TypeArguments)}\t{Renamed(RenameKind.Other)}");
        }
        return text.ToString();
    }

    private static IEnumerable<(int A, int B)> Pairs(int count) => Enumerable.Range(0, count).SelectMany(a => Enumerable.Range(a + 1, count - a - 1).Select(b => (a, b)));

    private static string Count(IEnumerable<ShapeDifference> differences)
    {
        var counts = differences.ToLookup(d => d);
        return $"{counts[ShapeDifference.Content].Count()}/{counts[ShapeDifference.Order].Count()}";
    }

    /// <summary>各平台独有的内容：比几个平台共有的部分多出来的调用、字段、常量和异常区。</summary>
    private static string ShapeRow(SharedMethod method)
    {
        string Only(PlatformMethod platform) => string.Join(" ; ", Aspects.Where(a => method.Compare(a) == ShapeDifference.Content).SelectMany(aspect =>
        {
            var common = platform.Shape!.Of(aspect);
            foreach (var other in method.On.Where(m => m != platform)) common = [.. common.Except(MethodShape.Except(common, other.Shape!.Of(aspect)))];
            return Items(aspect, MethodShape.Except(platform.Shape.Of(aspect), common));
        }));
        return string.Join('\t', [method.Identity, .. method.On.SelectMany(m => new object[] { m.Address, m.Bytes }), .. Aspects.Select(a => method.Compare(a).ToString().ToLowerInvariant()), .. method.On.Select(Only)]);
    }

    private static string OriginalRow(OriginalDifference row) => string.Join('\t', [row.Method.Address, row.Method.Bytes, row.Method.Identity,
        .. Aspects.Select(a => row[a].ToString().ToLowerInvariant()),
        string.Join(" ; ", row.Renamed.Select(r => $"{r.Original} => {r.Recovered}{r.Kind switch { RenameKind.SameEntry => "（同一地址）", RenameKind.TypeArguments => "（类型实参）", _ => "" }}")),
        string.Join(" ; ", Aspects.SelectMany(a => Items(a, row.Missing(a)))), string.Join(" ; ", Aspects.SelectMany(a => Items(a, row.Extra(a))))]);

    /// <summary>同样的项合成一条并写次数，按首次出现的次序。</summary>
    private static IEnumerable<string> Items(ShapeAspect aspect, IEnumerable<string> items) =>
        items.GroupBy(i => i).Select(g => $"{AspectNames[aspect]} {Clean(g.Key)}{(g.Count() > 1 ? $" ×{g.Count()}" : "")}");

    /// <summary>字符串常量里可以有制表符、换行和不成对的代理字符，写成转义。</summary>
    private static string Clean(string text)
    {
        var result = new StringBuilder(text.Length);
        for (var i = 0; i < text.Length; i++)
            if (char.IsSurrogatePair(text, i)) result.Append(text, i++, 2);
            else if (text[i] == '\\' || char.IsControl(text[i]) || char.IsSurrogate(text[i])) result.Append(CultureInfo.InvariantCulture, $"\\u{(int)text[i]:x4}");
            else result.Append(text[i]);
        return result.ToString();
    }

    private static string Row(BehindMethod row) => string.Join('\t', row.Method.Address, row.Method.Bytes, row.Method.Code, row.Method.Grade,
        string.Join(',', row.WrittenOn), row.Shared ? "yes" : "no", row.Method.Original switch
        {
            OriginalStatus.Passes => "passes", OriginalStatus.Fails => "fails", _ => "unknown",
        }, row.Method.Identity, row.Method.Reason);

    private static string Percent(double value) => value.ToString("F2", CultureInfo.InvariantCulture) + "%";

    private static string Show(Amount amount) => $"{amount.Bytes}/{amount.Methods}";

    private static int Fail(string message)
    {
        Console.Error.WriteLine(message);
        return 2;
    }
}

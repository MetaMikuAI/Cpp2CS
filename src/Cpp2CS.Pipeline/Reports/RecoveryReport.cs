using System.Text;
using System.Text.Encodings.Web;
using System.Text.Json;
using Cpp2CS.Kernel.Lowering;
using Cpp2CS.Kernel.Spine;

namespace Cpp2CS.Pipeline;

internal static class RecoveryReport
{
    internal static readonly JsonSerializerOptions Json = new() { Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping };
    internal static StringBuilder Report(MethodRecoveryResult[] results, List<MethodRecoveryResult> emitted,
        Dictionary<MethodRecoveryResult, EmissionProblem> emitProblems, Dictionary<ulong, long> bytes, PublishedMethods publishedMethods)
    {
        long Bytes(IEnumerable<MethodRecoveryResult> rows) => rows.Select(r => r.Entry).Distinct().Sum(e => bytes[e]);
        var owners = results.GroupBy(r => r.Entry).ToDictionary(g => g.Key, g => g.ToArray());
        long CompleteBytes(IReadOnlySet<MethodRecoveryResult> proven) => owners
            .Where(p => p.Value.All(proven.Contains)).Sum(p => bytes[p.Key]);
        var total = Bytes(results);
        var unknownExtents = owners.Count(p => p.Key != 0 && bytes[p.Key] == 0 && p.Value.Any(r => r.Declaration is null));
        string KnownShare(long size) => total == 0 ? "无法计算" : $"{(double)size / total:P2}";
        var recovered = results.Where(r => r.Body is not null && r.Holes.Count == 0).ToHashSet();
        var published = emitted.ToHashSet();
        var publishedBytes = CompleteBytes(published);
        var report = new StringBuilder();
        report.AppendLine($"方法 {results.Length}，L3 无洞 {recovered.Count}（{(double)recovered.Count / Math.Max(1, results.Length):P1}），写出 CIL {emitted.Count}（{(double)emitted.Count / Math.Max(1, results.Length):P1}）");
        report.Append($"已知原生字节 {total}，长度未知的原生入口 {unknownExtents} 个。");
        report.AppendLine(total == 0 ? "字节覆盖率无法计算。"
            : $"已知字节中，L3 无洞占 {KnownShare(CompleteBytes(recovered))}，写出 CIL 占 {KnownShare(publishedBytes)}。");
        report.AppendLine("字节按本轮选中的入口去重，只累计已知长度。共享入口的全部选中定义均成功才算完整字节。诊断桶可重叠。“仅此”只看独立洞。");
        var declarations = results.Where(r => r.Declaration is not null).ToArray();
        report.AppendLine($"运行时声明已核验：{declarations.Length} 方法 / {Bytes(declarations)} 原生字节（未恢复为 CIL 方法体，不计入字节覆盖率）");
        var uncheckedGeneric = emitted.Where(r => r.UncheckedInstances > 0).ToArray();
        if (uncheckedGeneric.Length > 0)
            report.AppendLine($"泛型实例未全部核对（K11，不进硬数字）：{uncheckedGeneric.Length} 方法 / {Bytes(uncheckedGeneric)} 原生字节");
        var ambiguousFolded = emitted.Where(r => r.HasAmbiguousFoldedCall).ToArray();
        if (ambiguousFolded.Length > 0)
            report.AppendLine($"折叠候选不唯一（图纸 5.4）：{ambiguousFolded.Length} 方法 / {Bytes(ambiguousFolded)} 原生字节");
        var buckets = results.Where(r => r.Body is null && r.Declaration is null).Select(r => (Result: r,
            Categories: r.Holes.Where(h => !h.Derived).Select(h => h.Category).Distinct().ToArray())).ToArray();
        report.AppendLine($"状态对账：洞 {buckets.Length} / {Bytes(buckets.Select(b => b.Result))} 字节；写出失败 {emitProblems.Count} / {Bytes(emitProblems.Keys)} 字节；已写出 {emitted.Count} / {publishedBytes} 字节；运行时声明 {declarations.Length} / {Bytes(declarations)} 字节；入口并集 {bytes.Count} / {total} 字节");
        report.AppendLine();
        report.AppendLine("五类洞汇总（图纸 6.8）：方法数 / 字节数 / 仅此方法数 / 洞条数 / 类别");
        var fiveWay = new[]
        {
            HoleCategory.MissingFrontend,
            HoleCategory.MissingCallIdentity,
            HoleCategory.MissingLocation,
            HoleCategory.MissingTemplate,
            HoleCategory.ProofFailure,
        };
        var methodFiveWay = buckets.Select(b => (
            b.Result,
            Classes: b.Result.Holes.Where(h => !h.Derived).Select(HoleClassifier.Classify).Distinct().ToArray())).ToArray();
        foreach (var cat in fiveWay)
        {
            var matched = methodFiveWay.Where(m => m.Classes.Contains(cat)).ToArray();
            var only = matched.Count(m => m.Classes.Length == 1);
            var holeCount = matched.Sum(m => m.Result.Holes.Count(h => !h.Derived && HoleClassifier.Classify(h) == cat));
            report.AppendLine($"  {matched.Length,7} {Bytes(matched.Select(m => m.Result)),10} {only,7} {holeCount,8}  {HoleCategories.DisplayName(cat)}");
            foreach (var reason in matched.SelectMany(m => m.Result.Holes.Where(h => !h.Derived && HoleClassifier.Classify(h) == cat).Select(h => h.Reason))
                .GroupBy(r => r).OrderByDescending(r => r.Count()).Take(4))
                report.AppendLine($"           {reason.Count(),6}  {Shorten(reason.Key)}");
        }
        report.AppendLine();
        report.AppendLine("独立洞分桶：方法数 / 字节数 / 仅此方法数 / 仅此字节数 / 连带洞条数 / 桶");
        var derived = results.SelectMany(r => r.Holes).Where(h => h.Derived).GroupBy(h => h.Category).ToDictionary(g => g.Key, g => g.Count());
        foreach (var group in buckets.SelectMany(b => b.Categories.Select(c => (Category: c, b.Result, Only: b.Categories.Length == 1)))
            .GroupBy(x => x.Category).OrderByDescending(g => g.Count()).ThenBy(g => g.Key, StringComparer.Ordinal))
        {
            report.AppendLine($"  {group.Count(),7} {Bytes(group.Select(x => x.Result)),10} {group.Count(x => x.Only),7} {Bytes(group.Where(x => x.Only).Select(x => x.Result)),10} {derived.GetValueOrDefault(group.Key),8}  {group.Key}");
            foreach (var reason in group.SelectMany(x => x.Result.Holes.Where(h => !h.Derived && h.Category == group.Key).Select(h => h.Reason)).GroupBy(r => r).OrderByDescending(r => r.Count()).Take(4))
                report.AppendLine($"           {reason.Count(),6}  {Shorten(reason.Key)}");
            derived.Remove(group.Key);
        }
        foreach (var (category, count) in derived.OrderBy(p => p.Key, StringComparer.Ordinal))
            report.AppendLine($"  {0,7} {0,10} {0,7} {0,10} {count,8}  {category}");
        report.AppendLine($"独立洞并集：{buckets.Count(b => b.Categories.Length > 0)} 方法 / {Bytes(buckets.Where(b => b.Categories.Length > 0).Select(b => b.Result))} 字节");

        var incomplete = buckets.Where(b => b.Result.Partial is null).ToArray();
        report.AppendLine();
        report.AppendLine($"未形成部分方法体：{incomplete.Length} 方法 / {Bytes(incomplete.Select(b => b.Result))} 字节（后续缺口未知，不参与解锁估算）");
        foreach (var group in incomplete.SelectMany(b => b.Categories.Select(c => (Category: c, b.Result))).GroupBy(x => x.Category))
            report.AppendLine($"  {group.Count(),7} {Bytes(group.Select(x => x.Result)),10}  {group.Key}");

        // L3 无洞而写出失败的空集合不能被算作任意桶的收益：把已知 L4 障碍作为单独的桶。
        EmissionProblemKind? PartialBarrier(MethodRecoveryResult r) =>
            publishedMethods.PartialProblems.GetValueOrDefault(r)?.Kind
            ?? (publishedMethods.PartialEmitted.GetValueOrDefault(r)?.MissingMethods.Count > 0 ? EmissionProblemKind.Dependency : null);
        var candidates = buckets.Where(b => b.Result.Partial is not null && b.Categories.Length > 0 && !b.Categories.Contains("unclassified"))
            .Select(b => (b.Result, Categories: PartialBarrier(b.Result) is { } barrier
                ? b.Categories.Append("CIL/" + barrier).ToArray() : b.Categories))
            .Concat(emitProblems.Select(p => (Result: p.Key, Categories: new[] { "CIL/" + p.Value.Kind }))).ToArray();
        var categories = candidates.SelectMany(b => b.Categories).Distinct().Order(StringComparer.Ordinal).ToArray();
        long UnlockBytes(IEnumerable<MethodRecoveryResult> rows)
        {
            var unlocked = rows.ToHashSet();
            return unlocked.Select(r => r.Entry).Distinct()
                .Where(e => owners[e].All(r => published.Contains(r) || unlocked.Contains(r))).Sum(e => bytes[e]);
        }
        report.AppendLine();
        report.AppendLine("可解锁量（只估算已归类的部分体和已知写出障碍；修洞后仍可能暴露新洞）：");
        report.AppendLine("只差这一桶：方法数 / 新增字节数 / 桶（CIL/ 前缀表示已知写出障碍）");
        foreach (var category in categories.Select(c => (Name: c, Rows: candidates.Where(b => b.Categories.All(x => x == c)).Select(b => b.Result).ToArray()))
            .OrderByDescending(c => UnlockBytes(c.Rows)).ThenBy(c => c.Name, StringComparer.Ordinal))
            report.AppendLine($"  {category.Rows.Length,7} {UnlockBytes(category.Rows),10}  {category.Name}");
        report.AppendLine("按字节贪心清桶（并列按桶名序数排序）：步 / 新清桶 / 累计方法数 / 累计新增字节数 / 已知范围字节占比");
        var cleared = new HashSet<string>();
        for (var step = 1; step <= Math.Min(10, categories.Length); step++)
        {
            var choice = categories.Where(c => !cleared.Contains(c)).Select(c => (Name: c,
                Rows: candidates.Where(b => b.Categories.All(x => x == c || cleared.Contains(x))).Select(b => b.Result).ToArray()))
                .OrderByDescending(c => UnlockBytes(c.Rows)).ThenBy(c => c.Name, StringComparer.Ordinal).First();
            cleared.Add(choice.Name);
            report.AppendLine($"  {step,2} {choice.Name}  {choice.Rows.Length,7} {UnlockBytes(choice.Rows),10} {KnownShare(UnlockBytes(choice.Rows))}");
        }
        report.AppendLine();
        report.AppendLine("CIL 写出失败：方法数 / 字节数 / 桶");
        foreach (var group in emitProblems.GroupBy(p => p.Value.Kind).OrderByDescending(g => g.Count()))
            report.AppendLine($"  {group.Count(),7} {Bytes(group.Select(p => p.Key)),10}  {group.Key}  例：{Shorten(group.First().Value.Message)}");
        return report;
    }

    /// <summary>方法体用到的构造，用于挑选竖切集合和覆盖统计。loop 为深度优先遍历中的回边。</summary>
    internal static string[] Features(ManagedBody body)
    {
        var features = new SortedSet<string>(StringComparer.Ordinal);
        foreach (var region in body.Regions) features.Add(region.Kind switch { ManagedRegionKind.Catch => "eh-catch", ManagedRegionKind.Finally => "eh-finally", _ => "eh-fault" });
        if (body.Method.Method.Name == ".ctor") features.Add("ctor");
        foreach (var statement in body.Blocks.SelectMany(b => b.Statements))
        {
            var feature = statement switch
            {
                ManagedStore { Target: FieldValue } => "field-store",
                ManagedStore { Target: StaticFieldValue } => "static-store",
                ManagedStore { Target: ArrayElementValue or MultiArrayElementValue } => "array-store",
                ManagedCall c => c.Invocation.Virtual ? "callvirt" : "call",
                ManagedBranch => "branch",
                ManagedSwitch => "switch",
                ManagedThrow => "throw",
                ManagedRethrow => "rethrow",
                ManagedEndFault => "fault",
                ManagedHole => "hole",
                ManagedCheck => "check",
                ManagedReturn { Value: not null } => "return-value",
                _ => null,
            };
            if (feature is not null) features.Add(feature);
            var values = statement switch
            {
                // 写入目标本身不是读取
                ManagedStore s => ManagedValues.Children(s.Target).Append(s.Value),
                ManagedJump or ManagedBranch or ManagedSwitch => ManagedValues.CopiedValues(statement).Concat(ManagedValues.Of(statement)),
                _ => ManagedValues.Of(statement),
            };
            foreach (var value in values.SelectMany(ManagedValues.Walk))
            {
                feature = value switch
                {
                    FieldValue => "field-load",
                    StaticFieldValue => "static-load",
                    NewObjectValue => "newobj",
                    DelegateValue => "delegate-new",
                    NewArrayValue or NewMultiArrayValue => "newarr",
                    ArrayElementValue or MultiArrayElementValue => "array-load",
                    ArrayBoundValue => "array-length",
                    ArrayLengthValue => "array-length",
                    StringLengthValue => "string-length",
                    StringValue => "string",
                    BoxValue => "box",
                    IsInstValue => "isinst",
                    UnboxAddressValue => "unbox",
                    BinaryValue => "arith",
                    ConversionValue => "convert",
                    ChoiceValue => "select",
                    ComparisonValue => "compare",
                    _ => null,
                };
                if (feature is not null) features.Add(feature);
                if (ManagedTypes.PrimitiveName(value.Type) is "Single" or "Double") features.Add("float");
            }
        }
        if (body.Blocks.Select(b => b.Address).Distinct().Count() != body.Blocks.Count)
        {
            features.Add("invalid-control-flow");
            return features.ToArray();
        }
        var blocks = body.Blocks.ToDictionary(b => b.Address);
        if (body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Edges).Any(e => !blocks.ContainsKey(e.Target)))
        {
            features.Add("invalid-control-flow");
            return features.ToArray();
        }
        var state = new Dictionary<ulong, bool>(); // false：在栈上，true：已完成
        bool Loop(ulong address)
        {
            state[address] = false;
            foreach (var target in blocks[address].Statements.SelectMany(s => ManagedValues.Edges(s).Select(e => e.Target)))
                if (state.TryGetValue(target, out var done) ? !done : Loop(target)) return true;
            state[address] = true;
            return false;
        }
        if (Loop(body.Blocks[0].Address)) features.Add("loop");
        return features.ToArray();
    }

    internal static TypeDef Top(TypeDef type)
    {
        while (type.DeclaringType is not null) type = type.DeclaringType;
        return type;
    }

    internal static bool InNamespaces(TypeDef type, string[] namespaces)
    {
        var ns = Top(type).Namespace;
        return namespaces.Any(n => ns == n || ns.StartsWith(n + ".", StringComparison.Ordinal));
    }

    internal static string Shorten(string text) => text.Length > 150 ? text[..150] + "…" : text;
}

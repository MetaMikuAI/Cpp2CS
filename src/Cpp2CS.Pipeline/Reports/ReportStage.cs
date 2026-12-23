using System.Text.Json;
using System.Text.Json.Serialization;
using System.Security.Cryptography;
using Cpp2CS.Facts;
using static Cpp2CS.Pipeline.RecoveryReport;

namespace Cpp2CS.Pipeline;

internal static class ReportStage
{
    private sealed record CallTrace(string entry, string method, string site, ulong? NativeEntry, string Status,
        string? selected, string? selectedAssembly, uint? selectedToken, int remaining, IReadOnlyDictionary<string, int> rejections,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] IReadOnlyList<int>? survivingIndices,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] string? tier,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] IReadOnlyDictionary<string, int[]>? layer1Eliminated,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] IReadOnlyList<string>? layer1Fallbacks,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] string? layer2Rule);

    public static void WriteSourceProblems(string output, IReadOnlyDictionary<ManagedBody, EmissionProblem> problems)
    {
        File.WriteAllLines(Path.Combine(output, "source-diagnostics.jsonl"), problems.Select(p => JsonSerializer.Serialize(new
        {
            method = p.Key.Method.ToString(),
            kind = p.Value.Kind.ToString(),
            reason = p.Value.Message,
        }, Json)));
    }

    /// <summary>腰上不变量的违例，按写法汇总：第几条、写法、处数、方法数，与一个例子。没有违例的写法不列。</summary>
    public static IReadOnlyList<(int Invariant, string Shape, int Count, int Methods)> WriteWaist(string output, MethodRecoveryResult[] results)
    {
        var rows = results.SelectMany(r => r.Waist.Select(v => (r.Entry, Violation: v))).GroupBy(v => (v.Violation.Invariant, v.Violation.Shape))
            .OrderBy(g => g.Key.Invariant).ThenByDescending(g => g.Count())
            .Select(g => (g.Key.Invariant, g.Key.Shape, Count: g.Count(), Methods: g.Select(v => v.Entry).Distinct().Count(), Example: g.First())).ToArray();
        File.WriteAllLines(Path.Combine(output, "waist.tsv"), rows.Select(r =>
            $"{r.Invariant}\t{r.Shape}\t{r.Count}\t{r.Methods}\t0x{r.Example.Entry:x}\t0x{r.Example.Violation.Address:x}\t{r.Example.Violation.Text}"));
        return rows.Select(r => (r.Invariant, r.Shape, r.Count, r.Methods)).ToArray();
    }

    public static void WritePublications(string output, MethodRecoveryResult[] results, Skeleton skeleton)
    {
        File.WriteAllLines(Path.Combine(output, "publication.jsonl"), results.Select(result =>
        {
            var method = skeleton.Method(result.Method.Method);
            return JsonSerializer.Serialize(new
            {
                address = $"0x{result.Entry:x}",
                method = result.Method.ToString(),
                assembly = method.Module.Name,
                token = method.MetadataToken.ToUInt32(),
                cil = method.HasBody ? Convert.ToHexString(SHA256.HashData(CilBodyFingerprint.Describe(method))) : null,
            }, Json);
        }));
    }

    /// <summary>
    /// 同一个地址上有不止一个方法定义的入口，按具体实例列出：链接器把机器码相同的方法合并到一处。
    /// 列为地址、程序集、定义的签名、类型实参（类的在前，方法的在后，以“|”隔开）。
    /// </summary>
    public static void WriteFoldedEntries(string output, Registrations registrations, Skeleton skeleton)
    {
        var folded = registrations.Entries.Where(e => e.Address != 0 && e.Kind is EntryKind.Method or EntryKind.GenericMethod && e.Method is not null)
            .GroupBy(e => e.Address, e => e.Method!).Where(g => g.Select(m => m.Method).Distinct().Skip(1).Any()).OrderBy(g => g.Key);
        File.WriteAllLines(Path.Combine(output, "folded-entries.tsv"), folded.SelectMany(g => g.Distinct().Select(m =>
        {
            var definition = skeleton.Method(m.Method);
            string Arguments(IEnumerable<TypeRef> types) => string.Join(',', types.Select(t => skeleton.Reference(definition.Module, t, null, null).FullName));
            return $"0x{g.Key:x}\t{definition.Module.Name}\t{MemberIdentity.Of(definition)}\t{Arguments(m.TypeArguments)}|{Arguments(m.MethodArguments)}";
        }).Order(StringComparer.Ordinal)));
    }

    public static void WriteTraces(string output, MethodRecoveryResult[] targets)
    {
        File.WriteAllLines(Path.Combine(output, "analysis.jsonl"), targets.Select(r => JsonSerializer.Serialize(new
        {
            entry = $"0x{r.Entry:x}",
            method = r.Method.ToString(),
            steps = r.Analyses,
            passes = r.Passes.Where(p => p.RuleHit.HasValue).GroupBy(p => p.Name)
                .Select(g => new { name = g.Key, runs = g.Count(), hits = g.Count(p => p.RuleHit == true) }),
        }, Json)));
        File.WriteAllLines(Path.Combine(output, "rules.jsonl"), targets.SelectMany(r => r.Rules.Select(rule => JsonSerializer.Serialize(new
        {
            entry = $"0x{r.Entry:x}",
            method = r.Method.ToString(),
            rule.Rule,
            rule.Site,
            status = rule.Status.ToString(),
            rule.Code,
            rule.Detail,
            rule.Evidence,
        }, Json))));
        File.WriteAllLines(Path.Combine(output, "fold-entries.jsonl"), targets.SelectMany(r => r.Calls)
            .DistinctBy(c => c.NativeEntry).Select(c => JsonSerializer.Serialize(new
            {
                c.NativeEntry,
                candidates = c.EntryCandidates.Select(m => new { method = m.ToString(), assembly = m.Method.Owner.Assembly, token = m.Method.Token }),
            }, Json)));
        File.WriteAllLines(Path.Combine(output, "call-resolution.jsonl"), targets.SelectMany(r => r.Calls.Select(c =>
            JsonSerializer.Serialize(new CallTrace($"0x{r.Entry:x}", r.Method.ToString(), $"0x{c.Site:x}", c.NativeEntry, c.Status,
                c.Selected?.ToString(), c.Selected?.Method.Owner.Assembly, c.Selected?.Method.Token,
                c.Remaining, c.Rejections, c.SurvivingIndices, c.Tier, c.Layer1Eliminated, c.Layer1Fallbacks, c.Layer2Rule), Json))));
    }

    public static void WriteRecovery(string output, MethodRecoveryResult[] results, IReadOnlyDictionary<ulong, long> bytes,
        IReadOnlySet<MethodDef> dependencies, IReadOnlyDictionary<MethodRecoveryResult, string> emitProblems,
        IReadOnlySet<MethodRecoveryResult> partialEmitted, Func<MethodRecoveryResult, string?> bodySource,
        Func<MethodRecoveryResult, string?> accessorProof,
        Func<MethodRecoveryResult, string>? grade = null, Func<MethodRecoveryResult, string?>? gradeReason = null)
    {
        using (var writer = new StreamWriter(Path.Combine(output, "recovery.jsonl")))
            foreach (var result in results)
            {
                var status = result.Declaration is not null ? "runtime-declaration" : result.Body is null ? "hole" : emitProblems.ContainsKey(result) ? "emit-failed" : "emitted";
                object row = result.HasAmbiguousFoldedCall
                    ? new
                    {
                        address = $"0x{result.Entry:x}",
                        method = result.Method.ToString(),
                        status,
                        bytes = bytes[result.Entry],
                        dependency = dependencies.Contains(result.Method.Method),
                        bodySource = result.Declaration is not null ? "runtime-declaration" : result.Body is null ? null : bodySource(result),
                        declaration = result.Declaration?.ToString(),
                        platformImport = result.PlatformImport,
                        accessorProof = accessorProof(result),
                        holes = result.Holes.Select(h => new { address = $"0x{h.Address:x}", reason = h.Reason, derived = h.Derived, code = h.Code, category = h.Category, id = h.Id, causeId = h.CauseId }),
                        rejections = result.Body is null ? result.Rejections.Select(r => new { rule = r.Rule, address = $"0x{r.Address:x}", reason = r.Reason }) : null,
                        emitProblem = emitProblems.GetValueOrDefault(result),
                        partial = partialEmitted.Contains(result),
                        statements = result.Body?.Blocks.Sum(b => b.Statements.Count),
                        regions = result.Body?.Regions.Count,
                        features = result.Body is { } bodyA ? Features(bodyA) : null,
                        grade = grade?.Invoke(result),
                        gradeReason = gradeReason?.Invoke(result),
                        foldedCallStatus = "折叠候选不唯一",
                    }
                    : new
                    {
                        address = $"0x{result.Entry:x}",
                        method = result.Method.ToString(),
                        status,
                        bytes = bytes[result.Entry],
                        dependency = dependencies.Contains(result.Method.Method),
                        bodySource = result.Declaration is not null ? "runtime-declaration" : result.Body is null ? null : bodySource(result),
                        declaration = result.Declaration?.ToString(),
                        platformImport = result.PlatformImport,
                        accessorProof = accessorProof(result),
                        holes = result.Holes.Select(h => new { address = $"0x{h.Address:x}", reason = h.Reason, derived = h.Derived, code = h.Code, category = h.Category, id = h.Id, causeId = h.CauseId }),
                        rejections = result.Body is null ? result.Rejections.Select(r => new { rule = r.Rule, address = $"0x{r.Address:x}", reason = r.Reason }) : null,
                        emitProblem = emitProblems.GetValueOrDefault(result),
                        partial = partialEmitted.Contains(result),
                        statements = result.Body?.Blocks.Sum(b => b.Statements.Count),
                        regions = result.Body?.Regions.Count,
                        features = result.Body is { } body ? Features(body) : null,
                        grade = grade?.Invoke(result),
                        gradeReason = gradeReason?.Invoke(result),
                    };
                writer.WriteLine(JsonSerializer.Serialize(row, Json));
            }

    }

    public static void WriteGrades(string output, MethodRecoveryResult[] results, Skeleton skeleton,
        IReadOnlyDictionary<ulong, long> bytes, Func<MethodRecoveryResult, string> grade, Func<MethodRecoveryResult, string?> reason)
    {
        static string Clean(string? text) => (text ?? "").Replace('\t', ' ').Replace('\r', ' ').Replace('\n', ' ');
        File.WriteAllLines(Path.Combine(output, "grades.tsv"), results.Select(result =>
        {
            var method = skeleton.Method(result.Method.Method);
            return $"0x{result.Entry:x}\t{method.Module.Name}\t0x{method.MetadataToken.ToUInt32():x8}\t{Clean(result.Method.ToString())}\t{bytes[result.Entry]}\t{grade(result)}\t{Clean(reason(result))}";
        }));
    }

    public static void WriteEmitted(string output, IReadOnlyList<MethodRecoveryResult> emitted, Skeleton skeleton,
        IReadOnlySet<MethodDef> dependencyMethods)
    {
        File.WriteAllLines(Path.Combine(output, "emitted.tsv"), emitted.Select(r =>
        {
            var top = Top(r.Method.Method.Owner);
            return $"{top.Assembly}\t{top.Namespace}\t{top.SimpleName}\t0x{r.Entry:x}\t{r.Method}\t0x{skeleton.Method(r.Method.Method).MetadataToken.ToUInt32():x8}\t{(dependencyMethods.Contains(r.Method.Method) ? "dependency" : "target")}";
        }));
    }

    public static void WriteUnselected(string output, SelectionStage.Selection selection)
    {
        File.WriteAllLines(Path.Combine(output, "unselected-methods.tsv"), new[] { "method\tdefinition_index\tkind\tnative_entries" }.Concat(selection.Unselected.Select(m =>
            $"{MethodRef.Open(m)}\t{m.Index}\t{(m.IsAbstract ? "abstract" : selection.NativeEntries.ContainsKey(m) ? "native-omitted" : "no-native-entry")}\t{string.Join(",", selection.NativeEntries.GetValueOrDefault(m, []).Select(e => $"0x{e:x}"))}")));
    }
}

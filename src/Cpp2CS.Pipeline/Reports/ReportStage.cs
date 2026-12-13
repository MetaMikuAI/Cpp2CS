using System.Text.Json;
using System.Security.Cryptography;
using Cpp2CS.Facts;
using Cpp2CS.Kernel.Inlining;
using static Cpp2CS.Pipeline.RecoveryReport;

namespace Cpp2CS.Pipeline;

internal static class ReportStage
{
    public static void WriteSourceProblems(string output, IReadOnlyDictionary<ManagedBody, EmissionProblem> problems)
    {
        File.WriteAllLines(Path.Combine(output, "source-diagnostics.jsonl"), problems.Select(p => JsonSerializer.Serialize(new
        {
            method = p.Key.Method.ToString(),
            kind = p.Value.Kind.ToString(),
            reason = p.Value.Message,
        }, Json)));
    }

    public static (int Marked, int WithoutBody) WritePublications(string output, MethodRecoveryResult[] results, Skeleton skeleton)
    {
        using var writer = new StreamWriter(Path.Combine(output, "publication.jsonl"));
        var marked = 0;
        var withoutBody = 0;
        foreach (var result in results)
        {
            var method = skeleton.Method(result.Method.Method);
            bool? marker = method.HasBody ? skeleton.HasUnrecovered(result.Method.Method) : null;
            if (marker == true) marked++;
            else if (marker is null) withoutBody++;
            writer.WriteLine(JsonSerializer.Serialize(new
            {
                address = $"0x{result.Entry:x}",
                method = result.Method.ToString(),
                assembly = method.Module.Name,
                definitionToken = result.Method.Method.Token,
                token = method.MetadataToken.ToUInt32(),
                hasUnrecovered = marker,
                cil = method.HasBody ? Convert.ToHexString(SHA256.HashData(CilBodyFingerprint.Describe(method))) : null,
            }, Json));
        }
        return (marked, withoutBody);
    }

    public static void WriteTraces(string output, MethodRecoveryResult[] targets)
    {
        File.WriteAllLines(Path.Combine(output, "analysis.jsonl"), targets.Select(r => JsonSerializer.Serialize(new
        {
            entry = $"0x{r.Entry:x}",
            method = r.Method.ToString(),
            steps = r.Analyses,
            passes = r.Passes,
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
        File.WriteAllLines(Path.Combine(output, "call-resolution.jsonl"), targets.SelectMany(r => r.Calls.Select(c => JsonSerializer.Serialize(new
        {
            entry = $"0x{r.Entry:x}",
            method = r.Method.ToString(),
            site = $"0x{c.Site:x}",
            c.Block,
            c.NativeEntry,
            c.TypeVersion,
            c.Status,
            c.Reason,
            selected = c.Selected?.ToString(),
            selectedAssembly = c.Selected?.Method.Owner.Assembly,
            selectedToken = c.Selected?.Method.Token,
            candidates = c.Candidates.Select(p => new { method = p.Method.ToString(), assembly = p.Method.Method.Owner.Assembly,
                token = p.Method.Method.Token, parameters = p.Method.Method.Parameters.Select(a => p.Method.Concrete(a.Type).ToString()),
                p.Evidence, p.Rejection }),
        }, Json))));
    }

    public static void WriteRecovery(string output, MethodRecoveryResult[] results, IReadOnlyDictionary<ulong, long> bytes,
        IReadOnlySet<MethodDef> dependencies, PublishedMethods published, MethodDef? memoryBarrier, Func<MethodRecoveryResult, string?> bodySource,
        Func<MethodRecoveryResult, string?> accessorProof)
    {
        using (var writer = new StreamWriter(Path.Combine(output, "recovery.jsonl")))
            foreach (var result in results)
            {
                var partialProblem = published.PartialProblems.GetValueOrDefault(result);
                var problem = published.Problems.GetValueOrDefault(result);
                var partial = published.PartialEmitted.GetValueOrDefault(result);
                var status = result.Declaration is not null ? "runtime-declaration" : result.Body is null ? "hole" : problem is not null ? "emit-failed" : "emitted";
                writer.WriteLine(JsonSerializer.Serialize(new
                {
                    address = $"0x{result.Entry:x}",
                    decodedLeafBytes = result.DecodedLeafBytes,
                    verifiedNativeRanges = result.VerifiedNativeRanges.Count == 0 ? null : result.VerifiedNativeRanges
                        .Select(r => new { start = $"0x{r.Start:x}", end = $"0x{r.End:x}", evidence = r.Evidence }),
                    method = result.Method.ToString(),
                    assembly = result.Method.Method.Owner.Assembly,
                    definitionToken = result.Method.Method.Token,
                    status,
                    bytes = bytes[result.Entry],
                    dependency = dependencies.Contains(result.Method.Method),
                    bodySource = result.Declaration is not null ? "runtime-declaration" : result.Body is null ? null : bodySource(result),
                    declaration = result.Declaration?.ToString(),
                    platformImport = result.PlatformImport,
                    accessorProof = accessorProof(result),
                    holes = result.Holes.Select(h => new
                    {
                        address = $"0x{h.Address:x}", reason = h.Reason, derived = h.Derived, code = h.Code, category = h.Category, id = h.Id, causeId = h.CauseId,
                        constructionBlocker = h.ConstructionBlocker is { } b ? new { kind = b.Kind.ToString(), operation = b.Operation, address = $"0x{b.Address:x}" } : null,
                    }),
                    rejections = result.Body is null ? result.Rejections.Select(r => new { rule = r.Rule, address = $"0x{r.Address:x}", reason = r.Reason }) : null,
                    emitProblem = problem?.Message,
                    emitProblemKind = problem?.Kind.ToString(),
                    emitILOffsets = problem?.ILOffsets,
                    hasPartialBody = result.Partial is not null || partialProblem is not null || partial is not null,
                    partial = partial is not null,
                    partialDependencyHoles = partial?.MissingMethods is { Count: > 0 } sites ? sites.Select(s => new
                    {
                        address = $"0x{s.Site:x}", method = s.Method.ToString(), assembly = s.Method.Method.Owner.Assembly,
                        definitionToken = s.Method.Method.Token,
                    }) : null,
                    partialEmitProblem = partialProblem is null ? null : new { kind = partialProblem.Kind.ToString(), ilOffsets = partialProblem.ILOffsets,
                        address = partialProblem.Address is { } site ? $"0x{site:x}" : null, reason = partialProblem.Message },
                    instanceCheckStatus = result.UncheckedInstances > 0 ? "实例未全部核对" : null,
                    uncheckedInstances = result.UncheckedInstances > 0 ? result.UncheckedInstances : (int?)null,
                    foldedCallStatus = result.HasAmbiguousFoldedCall ? "折叠候选不唯一" : null,
                    explicitInitializations = status == "emitted" && result.Body is { } emittedBody ? CountExplicitInitializations(emittedBody) : (int?)null,
                    explicitBarriers = status == "emitted" && result.Body is { } barrierBody
                        ? barrierBody.Blocks.Sum(b => b.Statements.Count(s => s is ManagedCall call && call.Invocation.Method.Method == memoryBarrier))
                        : (int?)null,
                    foldedAccessors = status == "emitted" && result.Body is { } accessorBody
                        ? AccessorFolding.CountFoldedAccessors(accessorBody)
                        : (int?)null,
                    statements = result.Body?.Blocks.Sum(b => b.Statements.Count),
                    regions = result.Body?.Regions.Count,
                    features = result.Body is { } body ? Features(body) : null,
                }, Json));
            }

    }

    private static int CountExplicitInitializations(ManagedBody body)
    {
        var count = 0;
        foreach (var block in body.Blocks)
            foreach (var statement in block.Statements)
                if (statement is ManagedCall { Invocation.Method.Method: { Name: "RunClassConstructor", Owner: { Assembly: "mscorlib.dll", FullName: "System.Runtime.CompilerServices.RuntimeHelpers" } } })
                    count++;
        return count;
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

    /// <summary>K11：写出每个已发布泛型定义在注册表中的全部原生实例入口（四列清单格式，供 scripts/xinst.py 跨实例执行对照）。</summary>
    public static void WriteGenericInstances(string output, ProgramFacts facts, IReadOnlyList<MethodRecoveryResult> emitted,
        IReadOnlySet<MethodDef> dependencyMethods)
    {
        var emittedGenericDefs = emitted
            .Where(r => !dependencyMethods.Contains(r.Method.Method))
            .Select(r => r.Method.Method)
            .Where(m => m.GenericParameters.Count > 0 || m.Owner.GenericParameters.Count > 0)
            .ToHashSet();
        var lines = facts.Registrations.Entries
            .Where(e => e is { Kind: EntryKind.GenericMethod, Body: { } inst } && e.Address != 0 && emittedGenericDefs.Contains(inst.Method))
            .GroupBy(e => (e.Body!.Method, e.Address))
            .OrderBy(g => g.Key.Method.Owner.Assembly, StringComparer.Ordinal)
            .ThenBy(g => g.Key.Method.Token)
            .ThenBy(g => g.Key.Address)
            .Select(g =>
            {
                var rep = MethodEntries.SelectDefinition(g.Select(e => new NativeMethodEntry(e.Body!, e.Address)));
                return $"0x{rep.Address:x}\t{rep.Instance}\t{rep.Instance.Method.Owner.Assembly}\t0x{rep.Instance.Method.Token:x8}";
            });
        File.WriteAllLines(Path.Combine(output, "generic-instances.tsv"), lines);
    }

    public static void WriteUnselected(string output, SelectionStage.Selection selection)
    {
        File.WriteAllLines(Path.Combine(output, "unselected-methods.tsv"), new[] { "method\tdefinition_index\tkind\tnative_entries" }.Concat(selection.Unselected.Select(m =>
            $"{MethodRef.Open(m)}\t{m.Index}\t{(m.IsAbstract ? "abstract" : selection.NativeEntries.ContainsKey(m) ? "native-omitted" : "no-native-entry")}\t{string.Join(",", selection.NativeEntries.GetValueOrDefault(m, []).Select(e => $"0x{e:x}"))}")));
    }
}

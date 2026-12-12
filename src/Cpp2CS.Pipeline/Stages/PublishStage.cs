
namespace Cpp2CS.Pipeline;

internal sealed record PublishedMethods(List<MethodRecoveryResult> Emitted,
    Dictionary<MethodRecoveryResult, PartialBody> PartialEmitted, Dictionary<MethodRecoveryResult, EmissionProblem> Problems,
    IReadOnlyDictionary<MethodRecoveryResult, EmissionProblem> PartialProblems);

/// <summary>完整体与部分体分别校验，每个视图只提交一次发布体。</summary>
internal static class PublishStage
{
    public static PublishedMethods Write(string directory, Skeleton skeleton, MethodRecoveryResult[] results,
        IReadOnlySet<MethodDef> dependencies, BodyEmitter emitter, ManagedTypes types,
        Dictionary<ManagedBody, EmissionProblem> fullProblems, bool keepGoing)
    {
        var stubs = results.Where(r => r.Body is not null || r.Partial is not null)
            .ToDictionary(r => r, r => skeleton.Method(r.Method.Method).Body);
        var failedPartials = new Dictionary<MethodRecoveryResult, EmissionProblem>();
        var images = skeleton.Assemblies.ToDictionary(a => a.Name.Name, a => Skeleton.ImageFileName(a.MainModule.Name), StringComparer.OrdinalIgnoreCase);
        var installed = new Dictionary<MethodRecoveryResult, ManagedBody>();
        var writtenSupplements = 0;
        PublishedMethods? previous = null;
        while (true)
        {
            var problems = new Dictionary<ManagedBody, EmissionProblem>(fullProblems, ReferenceEqualityComparer.Instance);
            DependencyClosure.Validate(results, problems, out var unavailable);
            var plan = Plan(results, dependencies, emitter, types, problems, unavailable, failedPartials, previous, keepGoing);
            var bodies = plan.Emitted.ToDictionary(r => r, r => r.Body!);
            foreach (var (result, partial) in plan.PartialEmitted) bodies.Add(result, partial.Body);
            var changed = results.Where(r => !ReferenceEquals(installed.GetValueOrDefault(r), bodies.GetValueOrDefault(r))).ToHashSet();
            var publication = new BodyPublication(emitter);
            publication.Publish(plan.Emitted.Where(changed.Contains).Select(r => r.Body!), EmissionPolicy.Recovered);
            publication.Publish(plan.PartialEmitted.Where(p => changed.Contains(p.Key)).Select(p => p.Value.Body), EmissionPolicy.Partial);
            foreach (var result in results.Where(r => r.Declaration is null && !bodies.ContainsKey(r) && (previous is null || changed.Contains(r))))
            {
                if (previous is not null) skeleton.Method(result.Method.Method).Body = stubs[result];
                emitter.MarkUnrecovered(result.Method.Method, result.Entry);
            }
            HashSet<string>? changedImages = null;
            if (previous is not null)
            {
                changedImages = changed.Select(r => r.Method.Method.Owner.Assembly).ToHashSet();
                if (skeleton.SupplementalMethods.Count != writtenSupplements)
                    foreach (var supplemental in skeleton.SupplementalMethods.Keys) changedImages.Add(supplemental.Owner.Assembly);
            }
            skeleton.Write(directory, changedImages);
            writtenSupplements = skeleton.SupplementalMethods.Count;
            // 写盘后读取 Cecil 分配的最终令牌；失败时只替换发生变化的体并重写所属程序集。
            var tokens = bodies.Keys
                .ToDictionary(r => new PublishedCilVerifier.MethodToken(Skeleton.ImageFileName(r.Method.Method.Owner.Assembly),
                    skeleton.Method(r.Method.Method).MetadataToken.ToInt32()));
            var failures = PublishedCilVerifier.Check(directory, images, tokens.Keys);
            if (failures.Count == 0) return plan;
            foreach (var (token, failure) in failures)
            {
                var result = tokens[token];
                var problem = new EmissionProblem(failure.Kind, failure.Detail, result.Method, result.Entry) { ILOffsets = failure.ILOffsets };
                if (plan.PartialEmitted.ContainsKey(result)) failedPartials.Add(result, problem);
                else fullProblems.Add(bodies[result], problem);
            }
            installed = bodies;
            previous = plan;
        }
    }

    private static PublishedMethods Plan(MethodRecoveryResult[] results, IReadOnlySet<MethodDef> dependencies,
        BodyEmitter emitter, ManagedTypes types, IReadOnlyDictionary<ManagedBody, EmissionProblem> problems,
        IReadOnlyDictionary<ManagedBody, HashSet<MethodDef>> unavailable,
        IReadOnlyDictionary<MethodRecoveryResult, EmissionProblem> failedPartials, PublishedMethods? previous, bool keepGoing)
    {
        var emitProblems = new Dictionary<MethodRecoveryResult, EmissionProblem>();
        var emitted = new List<MethodRecoveryResult>();
        foreach (var result in results.Where(r => r.Body is not null))
        {
            if (problems.TryGetValue(result.Body!, out var problem)) emitProblems[result] = problem;
            else emitted.Add(result);
        }
        var partials = new Dictionary<MethodRecoveryResult, PartialBody>();
        var ready = emitted.Select(r => r.Method.Method).ToHashSet();
        var partialProblems = new Dictionary<MethodRecoveryResult, EmissionProblem>(failedPartials);
        foreach (var result in results.Where(r => !dependencies.Contains(r.Method.Method)))
        {
            if (failedPartials.ContainsKey(result) || (result.Body ?? result.Partial) is not { } candidate) continue;
            var missing = result.Body is null
                ? DependencyClosure.Required(candidate).Where(m => !ready.Contains(m)).ToHashSet()
                : unavailable.GetValueOrDefault(candidate);
            if (missing is null) continue;
            if (missing.Count == 0) partials.Add(result, new(candidate, []));
            else if (previous?.PartialEmitted.GetValueOrDefault(result) is { } prior
                && missing.SetEquals(prior.MissingMethods.Select(s => s.Method.Method))) partials.Add(result, prior);
            else if (PartialDependencies.Localize(candidate, missing, types) is { } localized) partials.Add(result, localized);
            else if (result.Body is null) partialProblems.Add(result, new(EmissionProblemKind.Dependency,
                $"部分体依赖的方法体没有写出：{string.Join("，", missing.OrderBy(m => m.Index))}", result.Method));
        }
        var bodies = partials.Values.Select(p => p.Body);
        var rejected = keepGoing ? emitter.CheckEach(bodies, EmissionPolicy.Partial) : emitter.Check(bodies, EmissionPolicy.Partial);
        foreach (var (result, partial) in partials)
            if (rejected.TryGetValue(partial.Body, out var problem)) partialProblems.Add(result, problem);
        var partialEmitted = partials.Where(p => !rejected.ContainsKey(p.Value.Body)).ToDictionary();
        return new(emitted, partialEmitted, emitProblems, partialProblems);
    }
}

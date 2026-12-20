using Cpp2CS.Recovery;

namespace Cpp2CS.Pipeline;

/// <summary>发布前核对证明。每次重证至少排除一个调用方曾采用的模板，新的调用和依赖仍须核对。</summary>
internal sealed class InlinePublication(MethodDecompiler recovery, MethodGuard? guard)
{
    private MethodDecompiler worker = recovery;
    private readonly Dictionary<ManagedBody, ManagedBody> normalized = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<MethodDef, Dictionary<MethodRef, ManagedBody>> rejected = [];

    private ManagedBody SourceForm(ManagedBody proof)
    {
        if (!normalized.TryGetValue(proof, out var body))
            normalized[proof] = body = worker.SourceForm(new(proof.Method, proof.Blocks[0].Address, proof, [])).Body!;
        return body;
    }

    public bool Retry(MethodRecoveryResult[] results, BodyEmitter emitter, Dictionary<ManagedBody, EmissionProblem> problems,
        Dictionary<MethodDef, MethodRecoveryResult> recovered)
    {
        var definitions = results.Where(r => r.Body is not null && !problems.ContainsKey(r.Body))
            .ToDictionary(r => r.Method.Method, r => r.Body!);
        var changed = false;
        foreach (var result in results)
        {
            if (result.Body is not { } caller) continue;
            var failures = emitter.RejectedTemplates(caller, definitions, SourceForm).ToArray();
            if (failures.Length == 0) continue;
            var method = result.Method.Method;
            if (!rejected.TryGetValue(method, out var excluded)) rejected[method] = excluded = [];
            var count = excluded.Count;
            foreach (var proof in failures) excluded.TryAdd(proof.Method, proof);
            if (excluded.Count == count) throw new InvalidOperationException($"重证仍然使用已排除的模板：{result.Method}");
            recovered[method] = guard is null ? worker.Reprove(result, excluded)
                : guard.Run(result.Method, result.Entry, ref worker, w => w.Reprove(result, excluded));
            changed = true;
        }
        return changed;
    }
}

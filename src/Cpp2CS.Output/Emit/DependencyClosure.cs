
namespace Cpp2CS.Output;

/// <summary>补齐从被调正文认回的调用、透明构造及访问器。</summary>
public static class DependencyClosure
{
    public static void Complete(IEnumerable<MethodRecoveryResult> roots, List<MethodRecoveryResult> dependencies,
        Dictionary<MethodDef, MethodRecoveryResult> recovered, IMethodResults recovery) =>
        Complete(roots, dependencies, recovered, recovery.RecoverDefinition);

    public static void Complete(IEnumerable<MethodRecoveryResult> roots, List<MethodRecoveryResult> dependencies,
        Dictionary<MethodDef, MethodRecoveryResult> recovered, Func<MethodDef, MethodRecoveryResult> recoverDefinition)
    {
        var selected = roots.ToArray();
        var scheduled = selected.Select(r => r.Method.Method).ToHashSet();
        // 选中的部分体也会写出；作为依赖补入的方法只有完整体能够发布。
        var pending = new Queue<ManagedBody>(selected.Select(r => r.Body ?? r.Partial).OfType<ManagedBody>());
        while (pending.TryDequeue(out var body))
        {
            // 输出需要定义；实例只用于模板证明，不能用首先遍历到的实例决定定义体。
            foreach (var method in Required(body).Distinct().OrderBy(m => m.Index))
            {
                if (!scheduled.Add(method)) continue;
                if (!recovered.TryGetValue(method, out var dependency))
                    recovered[method] = dependency = recoverDefinition(method);
                dependencies.Add(dependency);
                if (dependency.Body is { } complete) pending.Enqueue(complete);
            }
        }
    }

    /// <summary>发布当前方法所需的被调定义实例。</summary>
    public static IEnumerable<MethodRef> Instances(ManagedBody body)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var values = statements.SelectMany(ManagedValues.Walk).ToArray();
        var delegates = values.OfType<DelegateValue>().Where(d => d.Method.Method.HasManagedIlBody).Select(d => d.Method).ToArray();
        return values.OfType<NewObjectValue>().Where(n => n.Transparent).Select(n => n.Constructor)
            .Concat(delegates)
            .Concat(statements.OfType<ManagedCall>().Select(c => c.CacheInitializer).OfType<MethodRef>()
                .Where(init => delegates.Any(d => d.DeclaringType.Equals(init.DeclaringType))))
            .Concat(values.OfType<StaticCallValue>().Where(c => c.Inlined).Select(c => c.Method))
            .Concat(statements.OfType<ManagedCall>().Where(c => c.Inlined || c.RequiresDefinition).Select(c => c.Invocation.Method))
            .Concat(values.Select(v => v switch { FieldValue f => f.Accessor, StaticFieldValue f => f.Accessor, _ => null }).OfType<FieldAccessor>().Select(a => a.Method));
    }

    public static IEnumerable<MethodDef> Required(ManagedBody body) => Instances(body).Select(m => m.Method);

    public static void Validate(IEnumerable<MethodRecoveryResult> results, Dictionary<ManagedBody, EmissionProblem> problems) =>
        Validate(results, problems, out _);

    /// <summary>传播发布失败，同时保留各调用方缺失的全部直接定义。</summary>
    public static void Validate(IEnumerable<MethodRecoveryResult> results, Dictionary<ManagedBody, EmissionProblem> problems,
        out Dictionary<ManagedBody, HashSet<MethodDef>> unavailable)
    {
        var callers = new Dictionary<MethodDef, List<MethodRecoveryResult>>();
        var ready = new HashSet<MethodDef>();
        foreach (var result in results)
        {
            if (result.Body is not { } body) continue;
            if (result.Holes.Count != 0)
                problems.TryAdd(body, new(EmissionProblemKind.Unsupported, result.Holes[0].Reason, result.Method));
            if (problems.ContainsKey(body)) continue;
            ready.Add(result.Method.Method);
            foreach (var dependency in Required(body).Distinct())
            {
                if (!callers.TryGetValue(dependency, out var uses)) callers[dependency] = uses = [];
                uses.Add(result);
            }
        }
        unavailable = new(ReferenceEqualityComparer.Instance);
        var missing = new Queue<MethodDef>(callers.Keys.Where(m => !ready.Contains(m)).OrderBy(m => m.Index));
        while (missing.TryDequeue(out var dependency))
        {
            if (!callers.TryGetValue(dependency, out var uses)) continue;
            foreach (var result in uses)
            {
                var body = result.Body!;
                if (!unavailable.TryGetValue(body, out var definitions))
                {
                    if (!ready.Remove(result.Method.Method)) continue;
                    problems.Add(body, new(EmissionProblemKind.Dependency, $"依赖的方法体 {dependency} 没有写出", result.Method));
                    missing.Enqueue(result.Method.Method);
                    unavailable.Add(body, definitions = []);
                }
                definitions.Add(dependency);
            }
        }
    }
}

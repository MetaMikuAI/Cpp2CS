using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Pipeline;

/// <summary>
/// 发布前核对证明：折回的调用执行的是发布的定义，它须与证明所用的模板相同。不同时先看定义能否合成带类型条件的方法体
/// （<see cref="ConditionalDefinitions"/>）；不能就以发布的定义按实参代入后的方法体为模板重证，
/// 仍不成立才撤回。每次重证至少使一个模板前进一步（原模板、发布体、不再使用），新的调用和依赖仍须核对。
/// </summary>
/// <param name="sourceForm">模板整理成写出用的源码形态。</param>
/// <param name="reprove">按换用后的模板重新恢复一个调用方。</param>
/// <param name="conditional">先试着把定义合成带类型条件的方法体。</param>
internal sealed class InlinePublication(ManagedTypes types, Func<ManagedBody, ManagedBody> sourceForm,
    Func<MethodRecoveryResult, IReadOnlyDictionary<MethodRef, ReplacedTemplate>, MethodRecoveryResult> reprove, ConditionalDefinitions? conditional = null)
{
    private readonly Dictionary<ManagedBody, ManagedBody> normalized = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<MethodDef, Dictionary<MethodRef, ReplacedTemplate>> replaced = [];
    /// <summary>作为模板的发布体，已是源码形态。</summary>
    private readonly HashSet<ManagedBody> published = new(ReferenceEqualityComparer.Instance);

    public static InlinePublication For(MethodDecompiler recovery, MethodGuard? guard)
    {
        var worker = recovery;
        return new(recovery.Types, proof => worker.SourceForm(new(proof.Method, proof.Blocks[0].Address, proof, [])).Body!,
            (result, templates) => guard is null ? worker.Reprove(result, templates)
                : guard.Run(result.Method, result.Entry, ref worker, w => w.Reprove(result, templates)),
            new(recovery.Types, recovery.Instances, (entry, open) =>
            {
                MethodRecoveryResult Recover(MethodDecompiler w) => open ? new RecoveryTarget(entry.Instance, entry.Address).Recover(w) : w.SourceForm(w.Recover(entry.Instance, entry.Address));
                return (guard is null ? Recover(worker) : guard.Run(entry.Instance, entry.Address, ref worker, Recover)).Body;
            }));
    }

    private ManagedBody SourceForm(ManagedBody proof)
    {
        if (published.Contains(proof)) return proof;
        if (!normalized.TryGetValue(proof, out var body)) normalized[proof] = body = sourceForm(proof);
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
            var method = result.Method.Method;
            var failures = emitter.RejectedTemplates(caller, definitions, SourceForm, Direct).ToArray();
            if (failures.Select(p => p.Method.Method).Distinct().Count(Conditional) > 0) failures = emitter.RejectedTemplates(caller, definitions, SourceForm, Direct).ToArray();
            if (failures.Length == 0) continue;
            if (!replaced.TryGetValue(method, out var templates)) replaced[method] = templates = [];
            var advanced = false;
            // 这一轮才换用发布体的模板：还没有用它证过。
            var fresh = new HashSet<MethodRef>();
            foreach (var proof in failures.DistinctBy(p => p.Method)) advanced |= Advance(templates, fresh, proof);
            if (!advanced) throw new InvalidOperationException($"重证仍然使用已撤回的模板：{result.Method}");
            var next = reprove(result, templates);
            // 换用发布体之后的恢复崩溃或超时：退到撤回，不因此丢掉方法体。
            if (next.Body is null && templates.Values.Any(t => t.Published is not null))
            {
                foreach (var (template, replacement) in templates.ToArray()) templates[template] = replacement with { Published = null };
                next = reprove(result, templates);
            }
            recovered[method] = next;
            changed = true;
        }
        return changed;

        bool Conditional(MethodDef method)
        {
            if (!definitions.TryGetValue(method, out var definition) || conditional?.Of(definition, emitter) is not { } merged) return false;
            recovered[method] = results.First(r => ReferenceEquals(r.Body, definition)) with { Body = merged };
            definitions[method] = merged;
            return changed = true;
        }

        bool Advance(Dictionary<MethodRef, ReplacedTemplate> templates, HashSet<MethodRef> fresh, ManagedBody proof)
        {
            if (fresh.Contains(proof.Method)) return true;
            if (!templates.TryGetValue(proof.Method, out var known))
            {
                var body = Published(templates, fresh, proof.Method, []);
                templates[proof.Method] = new(proof, body);
                return true;
            }
            if (known.Published is null) return false;
            templates[proof.Method] = known with { Published = null };
            return true;
        }

        // 发布的定义里折回的调用执行的也是发布的定义：展开它时要用那一份，都能作模板才行。绕回正在展开的方法时不行：调用方自己的定义里一定折回了这个模板，也在其中。
        ManagedBody? Published(Dictionary<MethodRef, ReplacedTemplate> templates, HashSet<MethodRef> fresh, MethodRef method, HashSet<MethodDef> open)
        {
            if (!open.Add(method.Method) || !definitions.TryGetValue(method.Method, out var definition) || Template(definition, method, types) is not { } body) return null;
            foreach (var inner in Folded(body).Distinct())
            {
                if (templates.TryGetValue(inner, out var known))
                {
                    if (known.Published is null) return null;
                    continue;
                }
                if (Published(templates, fresh, inner, open) is not { } nested) return null;
                templates.Add(inner, new(nested, nested));
                fresh.Add(inner);
            }
            published.Add(body);
            return body;
        }
    }

    /// <summary>方法体里折回的调用与构造；访问器的读写就是字段的读写，不展开。</summary>
    private static IEnumerable<MethodRef> Folded(ManagedBody body) => body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Where(c => c.Inlined).Select(c => c.Invocation.Method)
        .Concat(DependencyClosure.Values(body).Select(v => v switch { NewObjectValue { Transparent: true } created => created.Constructor, StaticCallValue { Inlined: true } call => call.Method, _ => null }).OfType<MethodRef>());

    /// <summary>
    /// 受约束调用的约束是封闭的值类型、并由它自己实现目标方法时，就是对实现方法的直接调用，不装箱也不判空（ECMA-335 III.2.1）。
    /// 定义体里写成经类型形参约束的接口调用，实例的模板里是原生的直接调用：核对之前都写成直接调用。
    /// </summary>
    internal static ManagedBody Direct(ManagedBody body)
    {
        static ManagedStatement Statement(ManagedStatement statement) =>
            statement is ManagedCall { Invocation: { Constraint: not null } invocation } call && Program.Target(invocation) is var target && target != invocation.Method
                ? call with { Invocation = invocation with { Method = target, Constraint = null, Virtual = false } } : statement;
        return body.Blocks.All(b => b.Statements.All(s => ReferenceEquals(Statement(s), s))) ? body
            : body with { Blocks = body.Blocks.Select(b => b with { Statements = b.Statements.Select(Statement).ToArray() }).ToArray() };
    }

    /// <summary>
    /// 发布的定义按 method 的实参代入，作重证的模板。代入后的方法体须完整表示写出的代码，否则为 null：
    /// 有类型实参时，体内折回的调用执行的是另一个发布的定义，没有在这组实参上核对过；对类型形参的类型测试与转换写出时带一次拆箱，
    /// 代入值类型后拆箱会抛出或把零值当成不匹配，方法体里看不到。
    /// </summary>
    internal static ManagedBody? Template(ManagedBody definition, MethodRef method, ManagedTypes types)
    {
        if (method.TypeArguments.Count + method.MethodArguments.Count > 0 && DependencyClosure.Instances(definition).Any()) return null;
        var body = TypeConditions.Specialize(ManagedTypeMap.Instantiate(definition, method, types), types);
        return DependencyClosure.Values(body).Any(v => v is IsInstValue { BoxedType: null, Target: var tested } && !ManagedTypes.IsReferenceType(tested)
            || v is CheckedCastValue { Target: var cast } && !ManagedTypes.IsReferenceType(cast)) ? null : body;
    }
}

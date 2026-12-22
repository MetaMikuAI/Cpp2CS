
namespace Cpp2CS.Output;

/// <summary>补齐内联证明需要的定义，以及抽样对照需要进入的本地体。</summary>
public static class DependencyClosure
{
    // 与透明调用的进入上限一致。内联证明本身的发布依赖仍须完整。
    private const int MaxDepth = 4;

    public static void Complete(IEnumerable<MethodRecoveryResult> roots, List<MethodRecoveryResult> dependencies,
        Dictionary<MethodDef, MethodRecoveryResult> recovered, IMethodResults recovery,
        Func<MethodRecoveryResult, IEnumerable<MethodRef>>? localCalls = null)
    {
        var selected = roots.ToArray();
        var scheduled = selected.Select(r => r.Method.Method).ToHashSet();
        var pending = new Queue<(MethodRecoveryResult Result, int Depth)>(selected.Select(r => (r, 0)));
        while (pending.TryDequeue(out var item))
        {
            if (item.Result.Body is not { } body) continue;
            var instances = Instances(body);
            if (item.Depth < MaxDepth && localCalls is not null)
                instances = instances.Concat(localCalls(item.Result));
            // 输出需要定义；实例只用于模板证明，不能用首先遍历到的实例决定定义体。
            foreach (var method in Definitions(instances).Distinct().OrderBy(m => m.Index))
            {
                if (!scheduled.Add(method)) continue;
                if (!recovered.TryGetValue(method, out var dependency))
                    recovered[method] = dependency = recovery.RecoverDefinition(method);
                dependencies.Add(dependency);
                pending.Enqueue((dependency, item.Depth + 1));
            }
        }
    }

    /// <summary>方法体写出的全部值，含写入位置与合流处的复制。</summary>
    public static IEnumerable<ManagedValue> Values(ManagedBody body)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        return statements.SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)))
            .Concat(statements.OfType<ManagedStore>().Select(s => s.Target)).SelectMany(ManagedValues.Walk);
    }

    /// <summary>方法体透明依赖的方法实例：透明构造、内联调用与被内联的访问器。</summary>
    public static IEnumerable<MethodRef> Instances(ManagedBody body)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var values = Values(body).ToArray();
        return values.OfType<NewObjectValue>().Where(n => n.Transparent).Select(n => n.Constructor)
            .Concat(values.OfType<StaticCallValue>().Where(c => c.Inlined).Select(c => c.Method))
            .Concat(statements.OfType<ManagedCall>().Where(c => c.Inlined).Select(c => c.Invocation.Method))
            .Concat(values.Select(v => v switch { FieldValue f => f.Accessor, StaticFieldValue f => f.Accessor, _ => null }).OfType<FieldAccessor>().Select(a => a.Method));
    }

    // NativeImport 由骨架在引用模块中生成声明，没有对应的元数据定义。
    private static IEnumerable<MethodDef> Definitions(IEnumerable<MethodRef> instances) => instances.Select(m => m.Method)
        .Where(m => m.NativeImport is null && !m.IsSupplemental && (m.ImplAttributes & System.Reflection.MethodImplAttributes.InternalCall) == 0);

    // 本地体缺失时保留被调定义自己的洞，调用方不依赖该定义的内联证明。
    public static IEnumerable<MethodDef> Required(ManagedBody body) => Definitions(Instances(body));

    public static void Validate(IEnumerable<MethodRecoveryResult> results, Dictionary<ManagedBody, EmissionProblem> problems)
    {
        var written = results.Where(r => r.Body is not null && !problems.ContainsKey(r.Body)).ToDictionary(r => r.Method.Method);
        bool changed;
        do
        {
            changed = false;
            foreach (var result in written.Values.ToArray())
                foreach (var dependency in Required(result.Body!))
                    if (!written.ContainsKey(dependency))
                    {
                        problems[result.Body!] = new(EmissionProblemKind.Dependency, $"依赖 内联的 {dependency} 没有写出", result.Method);
                        written.Remove(result.Method.Method);
                        changed = true;
                        break;
                    }
        } while (changed);
    }
}

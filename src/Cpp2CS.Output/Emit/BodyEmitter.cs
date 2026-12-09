using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>完整检查、部分阅读体、源码视图与恢复体分别选择写出策略。</summary>
public enum EmissionPolicy { Checked, Partial, Source, Recovered }

/// <summary>批量检查与 CIL 写出入口；策略按调用传入，方法间只共享程序集符号与写出证据。</summary>
public class BodyEmitter(Skeleton skeleton, ManagedTypes types, IEmissionTransforms? transforms = null, DiagnosticOptions? diagnostics = null)
{
    private readonly EmissionSymbols symbols = new();
    private readonly Dictionary<(ManagedBody, EmissionPolicy), MethodBody> built = new(new BuiltKey());
    private readonly HashSet<(ManagedBody, EmissionPolicy)> passed = new(new BuiltKey());
    public HashSet<Instruction> ExplicitInitializations => symbols.ExplicitInitializations;
    public Dictionary<Instruction, FieldAccessor> AccessorCalls => symbols.AccessorCalls;
    public Dictionary<Instruction, MethodRef> InlineCalls => symbols.InlineCalls;

    public byte[] Fingerprint(ManagedBody recovered, EmissionPolicy policy = EmissionPolicy.Checked)
    {
        var method = skeleton.Method(recovered.Method.Method);
        return CilBodyFingerprint.Describe(method, Build(recovered, policy, method));
    }

    private MethodRef? EmptyClassInitializer(TypeRef owner) =>
        owner is DefinitionRef { Definition.NoNativeClassConstructor: true } type
        && !type.Definition.Fields.Any(f => f.IsStatic)
        && !type.Definition.Methods.Any(m => m.Name == ".cctor")
        && types.CorlibMethod("System.Runtime.CompilerServices.RuntimeHelpers", "RunClassConstructor", types.RuntimeTypeHandle)
            is { Method.IsStatic: true } run ? run : null;

    public CilControlFlow? SharedControlFlow(ManagedBody recovered)
    {
        var definition = recovered.Method.Method;
        var method = skeleton.Method(definition);
        var initializer = !definition.IsStatic && definition.Owner.IsValueType && definition.Owner.GenericParameters.Count != 0
            ? EmptyClassInitializer(recovered.Method.DeclaringType) : null;
        var runCctor = types.CorlibMethod("System.Runtime.CompilerServices.RuntimeHelpers", "RunClassConstructor", types.RuntimeTypeHandle) is { Method.IsStatic: true } run
            ? skeleton.Method(run.Method) : null;
        return CilControlFlow.From(Build(recovered, EmissionPolicy.Recovered, method), symbols.ImplicitNullThrows,
            initializer == null ? null : skeleton.Method(initializer.Method), runCctor);
    }

    public bool SameCatchControlFlow(ManagedBody left, ManagedBody right)
    {
        var def = left.Method.Method;
        if (def != right.Method.Method) return false;
        var method = skeleton.Method(def);
        var initializer = !def.IsStatic && def.Owner.IsValueType && def.Owner.GenericParameters.Count != 0
            ? EmptyClassInitializer(left.Method.DeclaringType) : null;
        return CilReferenceCatch.Same(Build(left, EmissionPolicy.Recovered, method), Build(right, EmissionPolicy.Recovered, method),
            initializer == null ? null : skeleton.Method(initializer.Method), allowReferenceBoxSkip: false);
    }

    public bool SameReferenceCatch(ManagedBody left, ManagedBody right)
    {
        var def = left.Method.Method;
        if (def != right.Method.Method || def.Owner.GenericParameters.Count != 1 || def.GenericParameters.Count != 0) return false;
        var method = skeleton.Method(def);
        var initializer = def.Owner.IsValueType ? EmptyClassInitializer(left.Method.DeclaringType) : null;
        if (def.Owner.IsValueType && initializer == null) return false;
        var cctor = initializer == null ? null : skeleton.Method(initializer.Method);
        return CilReferenceCatch.Same(Build(left, EmissionPolicy.Recovered, method), Build(right, EmissionPolicy.Recovered, method), cctor, allowReferenceBoxSkip: true);
    }

    public string FingerprintDifference(ManagedBody expected, ManagedBody actual)
    {
        MethodBody Body(ManagedBody value) => Build(value, EmissionPolicy.Recovered, skeleton.Method(value.Method.Method));
        return CilBodyFingerprint.Difference(Body(expected), Body(actual));
    }

    public string? ArraySearchFingerprint(ManagedBody input, bool readOnlyReceiver, bool nonNullable,bool reference)
    {
        if (input.Method.Method.Owner != types.CorlibDefinition("System.Array")) return null;
        var method = skeleton.Method(input.Method.Method);
        var actual = Build(input, EmissionPolicy.Recovered, method);
        var traces = CilValueSearch.Describe(actual, readOnlyReceiver, nonNullable,reference);
        return traces == null ? null : Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(
            System.Text.Encoding.UTF8.GetBytes(string.Join('\n', traces))));
    }

    public EmissionProblem? AccessorDependencyProblem(MethodDef method) =>
        transforms?.DependencyProblem(skeleton.Type(method.Owner)) is { } problem
            ? new(EmissionProblemKind.Dependency, problem, MethodRef.Open(method)) : null;

    /// <summary>
    /// 只读检查：恢复体的写出条件，以及写成的 CIL 的求值栈类型（<see cref="CilStackTypes"/>）。
    /// Source 策略另外按整批核对源码表达形式。
    /// 检查时建成的 CIL 体留到写出时使用，不改动骨架上的方法。
    /// 单个方法的检查只取决于恢复体和策略，通过后写出时不再重复；Source 策略的整批核对不缓存。
    /// </summary>
    public Dictionary<ManagedBody, EmissionProblem> Check(IEnumerable<ManagedBody> bodies, EmissionPolicy policy = EmissionPolicy.Checked)
    {
        var problems = new Dictionary<ManagedBody, EmissionProblem>(ReferenceEqualityComparer.Instance);
        var sourceBodies = new List<ManagedBody>();
        foreach (var recovered in bodies)
        {
            if (passed.Contains((recovered, policy))) continue;
            var check = new BodyValidation(types, policy, recovered.Method, diagnostics);
            var method = skeleton.Method(recovered.Method.Method);
            if (check.Check(recovered, method.HasBody) is { } problem)
            {
                problems.Add(recovered, problem);
                continue;
            }
            if (Build(recovered, policy, method) is var body && CilStackTypes.Check(method, body) is { } stack)
            {
                problems.Add(recovered, new(EmissionProblemKind.StackType, stack.Reason, recovered.Method) { ILOffsets = [stack.At.Offset] });
                if (diagnostics is { Emit: true })
                {
                    var last = body.Instructions.IndexOf(stack.At);
                    var start = Math.Max(last - 5, 0);
                    var context = string.Join("\n", body.Instructions.Skip(start).Take(last - start + 1));
                    diagnostics.Write("emit", recovered.Blocks[0].Address, $"{recovered.Method} {stack.Reason}\n{context}");
                }
                continue;
            }
            if (policy != EmissionPolicy.Source)
            {
                var marker = body.Instructions.Any(skeleton.Markers(method.Module).Calls);
                if (marker != (policy == EmissionPolicy.Partial))
                {
                    problems.Add(recovered, new(EmissionProblemKind.Unsupported,
                        marker ? "完整方法体中仍有 Unrecovered 调用" : "部分方法体缺少 Unrecovered 调用", recovered.Method));
                    continue;
                }
            }
            if (policy == EmissionPolicy.Source) sourceBodies.Add(recovered);
            else passed.Add((recovered, policy));
        }
        if (policy == EmissionPolicy.Source)
            foreach (var (body, problem) in SourceSuitability.Check(sourceBodies)) problems.Add(body, problem);
        return problems;
    }

    /// <summary>逐个检查，写出器崩溃也记为这个方法的问题（--keep-going）。</summary>
    public Dictionary<ManagedBody, EmissionProblem> CheckEach(IEnumerable<ManagedBody> bodies, EmissionPolicy policy)
    {
        var problems = new Dictionary<ManagedBody, EmissionProblem>(ReferenceEqualityComparer.Instance);
        foreach (var body in bodies)
        {
            try
            {
                foreach (var (checkedBody, problem) in Check([body], policy)) problems.Add(checkedBody, problem);
            }
            catch (Exception e)
            {
                problems.Add(body, new(EmissionProblemKind.Unsupported, $"写出 崩溃 {e.GetType().Name}：{e.Message}", body.Method));
            }
        }
        return problems;
    }

    /// <summary>检查通过的方法逐个写出；失败的方法保留原骨架或此前写出的体。</summary>
    public Dictionary<ManagedBody, EmissionProblem> Emit(IEnumerable<ManagedBody> bodies, EmissionPolicy policy = EmissionPolicy.Checked)
    {
        var selected = bodies.ToArray();
        var problems = Check(selected, policy);
        foreach (var recovered in selected)
            if (!problems.ContainsKey(recovered))
            {
                var method = skeleton.Method(recovered.Method.Method);
                method.Body = Build(recovered, policy, method);
                built.Remove((recovered, policy));
            }
        return problems;
    }

    /// <summary>显式选择的实例可能有自己的入口，补到骨架原有的标记上。</summary>
    public void MarkUnrecovered(MethodDef method, ulong address)
    {
        var definition = skeleton.Method(method);
        if (!definition.HasBody) return;
        var instructions = definition.Body.Instructions;
        if (instructions.Count < 3 || instructions[^3].OpCode != OpCodes.Ldc_I8
            || instructions[^2].Operand != skeleton.Markers(definition.Module).Fail || instructions[^1].OpCode != OpCodes.Throw)
            throw new InvalidOperationException($"待标记的方法没有占位体：{method}");
        instructions[^3].Operand = unchecked((long)address);
    }

    /// <summary>写成 CIL 但不放到骨架上：同一泛型定义的其他实例有自己的原生代码时，供执行对照使用。</summary>
    public MethodBody BuildInstance(ManagedBody recovered) =>
        new CilBodyWriter(skeleton, types, EmissionPolicy.Recovered, symbols, transforms).Build(recovered, skeleton.Method(recovered.Method.Method));

    private MethodBody Build(ManagedBody recovered, EmissionPolicy policy, Mono.Cecil.MethodDefinition method)
    {
        if (built.TryGetValue((recovered, policy), out var body)) return body;
        body = new CilBodyWriter(skeleton, types, policy, symbols, transforms).Build(transforms?.Rewrite(recovered, types) ?? recovered, method);
        built.Add((recovered, policy), body);
        return body;
    }

    private sealed class BuiltKey : IEqualityComparer<(ManagedBody Body, EmissionPolicy Policy)>
    {
        public bool Equals((ManagedBody Body, EmissionPolicy Policy) x, (ManagedBody Body, EmissionPolicy Policy) y) =>
            ReferenceEquals(x.Body, y.Body) && x.Policy == y.Policy;
        public int GetHashCode((ManagedBody Body, EmissionPolicy Policy) key) =>
            HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(key.Body), key.Policy);
    }
}

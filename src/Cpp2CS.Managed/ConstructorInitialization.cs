namespace Cpp2CS.Managed;

/// <summary>验证各可达路径上的 this 初始化与初始化前使用，不限制 C# 表达形式。</summary>
public static class ConstructorInitialization
{
    internal static bool Parameterless(MethodDef method) => method is { IsReferenceConstructor: true, Parameters.Count: 0, GenericParameters.Count: 0 } && ManagedTypes.IsVoid(method.ReturnType);

    internal static MethodRef? Parameterless(DefinitionRef type) => type.Arguments.Count == 0 && type.Definition.GenericParameters.Count == 0 &&
        type.Definition.Methods.Where(Parameterless).ToArray() is [var ctor]
        ? MethodRef.Open(ctor) : null;

    public sealed record Analysis(ConstructorValues Values, IReadOnlySet<MethodRef> Targets,
        IReadOnlyList<ManagedStatement> BeforeBase, bool InitializerStores);

    public sealed record Problem(ulong Address, string Reason);

    internal static TypeRef? DirectBase(MethodRef caller) => caller.Method.IsReferenceConstructor && caller.Method.Owner.BaseType is { } parent
        ? caller.Concrete(parent) : null;

    // 调用方的 this 只允许初始化本类或其已代入实参的直接基类。登记中的共享实参不能决定声明类型。
    internal static MethodRef? BindTarget(MethodRef caller, MethodRef entry)
    {
        if (!caller.Method.IsReferenceConstructor || !entry.Method.IsReferenceConstructor) return null;
        var owner = entry.Method.Owner == caller.Method.Owner ? caller.DeclaringType : DirectBase(caller);
        if (owner is not DefinitionRef type || type.Definition != entry.Method.Owner) return null;
        var target = entry with { TypeArguments = type.Arguments };
        return target.SameInstantiation(caller) ? null : target;
    }

    public static bool IsTarget(MethodRef caller, MethodRef callee) => BindTarget(caller, callee)?.SameInstantiation(callee) == true;

    public static Problem? Check(ManagedBody body, out Analysis? analysis)
    {
        analysis = null;
        var values = new ConstructorValues(body);
        var blocks = body.Blocks.ToDictionary(b => b.Address);
        var queue = new Queue<(ulong Address, bool Initialized)>();
        // CLI 根对象没有可供 this 调用的基类构造；其余实例构造都从尚未初始化的 this 开始。
        var root = body.Method.Method is { IsReferenceConstructor: true, Parameters.Count: 0, GenericParameters.Count: 0,
            Owner: { Assembly: "mscorlib.dll", Namespace: "System", Name: "Object", BaseType: null, DeclaringType: null, GenericParameters.Count: 0 } };
        queue.Enqueue((body.Blocks[0].Address, root));
        var visited = new HashSet<(ulong, bool)>();
        var targets = new HashSet<MethodRef>();
        var initializerStores = false;
        var beforeBase = new List<ManagedStatement>();
        while (queue.TryDequeue(out var state))
        {
            if (!visited.Add(state)) continue;
            var initialized = state.Initialized;
            foreach (var statement in blocks[state.Address].Statements)
            {
                if (statement is ManagedCall call && values.IsInitialization(call))
                {
                    var target = call.Invocation.Method;
                    if (initialized) return new(statement.Address, "构造函数路径重复初始化 this");
                    if (call.Invocation.Virtual || !IsTarget(body.Method, target))
                        return new(statement.Address, "构造函数没有调用本类或直接基类构造函数");
                    if (call.Invocation.Arguments.Any(values.UsesThis)) return new(statement.Address, "基类构造参数使用了未初始化的 this");
                    targets.Add(target);
                    initialized = true;
                }
                else if (!initialized)
                {
                    beforeBase.Add(statement);
                    initializerStores |= values.IsOwnFieldStore(statement);
                    var permitted = statement switch
                    {
                        ManagedAssignment a => values.IsThis(a.Value) || !values.UsesThis(a.Value),
                        ManagedStore s when values.IsOwnFieldStore(s) => !values.UsesThis(s.Value),
                        ManagedStore s => !values.UsesThis(s.Target) && !values.UsesThis(s.Value),
                        ManagedCall c => (c.Invocation.Receiver is null || !values.UsesThis(c.Invocation.Receiver)) && !c.Invocation.Arguments.Any(values.UsesThis),
                        ManagedJump => true,
                        ManagedBranch b => !values.UsesThis(b.Condition),
                        ManagedSwitch w => !values.UsesThis(w.Index),
                        ManagedCheck k => !values.UsesThis(k.Condition),
                        ManagedThrow t => !values.UsesThis(t.Exception),
                        // 两种标记都只在求值显式输入后调用静态方法；后续正常路径仍须完成 this 初始化。
                        ManagedHole hole => !hole.Inputs.Any(values.UsesThis),
                        ManagedReturn => false,
                        _ => false,
                    };
                    if (!permitted) return new(statement.Address, "构造函数在基类初始化前读取或泄漏 this，或直接返回");
                }
                foreach (var edge in ManagedValues.Edges(statement))
                {
                    if (!initialized && edge.Copies.Any(c => !values.IsThis(c.Value) && values.UsesThis(c.Value))) return new(statement.Address, "构造函数的边赋值使用了未初始化的 this");
                    queue.Enqueue((edge.Target, initialized));
                }
            }
        }
        analysis = new(values, targets, beforeBase, initializerStores);
        return null;
    }
}


namespace Cpp2CS.Model;

public enum NativeBindingKind { Reference, Scalar, Aggregate, Shared }

/// <summary>一个入口的布局见证；不改变泛型参数的托管身份或元数据约束。</summary>
public sealed record NativeBinding(NativeBindingKind Kind, TypeRef? Layout = null, ulong Entry = 0);

public static class NativeBindings
{
    public static readonly IEqualityComparer<MethodRef> MethodInstances = EqualityComparer<MethodRef>.Create(
        (a, b) => a is null ? b is null : b is not null && a.SameInstantiation(b, native: true), m => m.GetHashCode());

    public static string Key(TypeRef type) => type switch
    {
        GenericParameterRef g => $"{(g.IsMethod ? "M" : "T")}{ParameterKey(g)}:{g.Binding?.Kind}:{g.Binding?.Entry}:{(g.Binding?.Layout is { } layout ? Key(layout) : "")}",
        DefinitionRef d => $"{d.Definition.Assembly}:{d.Definition.Index}[{string.Join(';', d.Arguments.Select(Key))}]",
        ArrayRef a => $"array:{a.Rank}:{a.IsVector}:{Key(a.Element)}",
        ByRefRef r => $"ref:{Key(r.Element)}",
        PointerRef p => $"ptr:{Key(p.Element)}",
        _ => type.ToString()!,
    };

    // 登记的形参在同一份元数据中有唯一行号，跨进程的见证也能区分同名声明。
    private static string ParameterKey(GenericParameterRef parameter) => parameter.Parameter?.MetadataIndex is { } index
        ? $"{parameter.Position}@{index}" : $"{parameter.Position}:{parameter.Name}";

    public static string Key(MethodRef method) => string.Join(';', method.TypeArguments.Select(Key)) + "|" + string.Join(';', method.MethodArguments.Select(Key));
}

public sealed partial class ManagedTypes
{
    // 开放 CIL 保留形参。物理入口的每条登记若都给出同一种布局，可以用它解释该入口的寄存器和存储。
    public MethodRef WithRegisteredEntryLayout(MethodRef method, ulong entry, Registrations? registrations)
    {
        if (method.TypeArguments.Count + method.MethodArguments.Count == 0 || registrations == null
            || !method.SameInstantiation(MethodRef.Open(method.Method), native: true)
            || !Model.Code.TryGetValue(entry, out var code)) return method;
        var bodies = registrations.BodyMethodsAt(entry).Where(m => m.Method == method.Method).ToArray();
        if (bodies.Length == 0 || !code.Any(c => c.Method.Method == method.Method)) return method;
        var owners = bodies.Concat(code.Select(c => c.Method).Where(m => m.Method == method.Method)).Distinct(NativeBindings.MethodInstances).ToArray();
        if (owners.Any(m => !m.IsClosed)) return method;
        if (owners.Length == 1) return BindShared(owners[0], entry);
        var bindings = owners.Select(m => BindShared(m, entry)).ToArray();
        // 链接器可合并只在部分参数上不同的实例。每个位置仅保留该位置所有登记一致的布局。
        return method with
        {
            TypeArguments = Common(method.TypeArguments, m => m.TypeArguments),
            MethodArguments = Common(method.MethodArguments, m => m.MethodArguments),
        };

        TypeRef[] Common(IReadOnlyList<TypeRef> open, Func<MethodRef, IReadOnlyList<TypeRef>> arguments)
        {
            var first = arguments(bindings[0]);
            return open.Select((parameter, i) => bindings.All(m => TypeRefs.SameInstantiation(first[i], arguments(m)[i], native: true))
                ? first[i] : parameter).ToArray();
        }
    }

    /// <summary>全共享默认向量由声明的约束决定；其运行时大小和调用约定适用于本声明允许的每种 T。</summary>
    public MethodRef WithFullSharingContext(MethodRef method, ulong entry, Registrations? registrations)
    {
        if (method.TypeArguments.Count + method.MethodArguments.Count == 0 || registrations == null
            || !method.SameInstantiation(MethodRef.Open(method.Method), native: true)
            || !Model.Code.TryGetValue(entry, out var code)) return method;
        var bodies = registrations.BodyMethodsAt(entry).Where(m => m.Method == method.Method).ToArray();
        if (bodies.Length == 0 || !code.Any(o => o.Method.Method == method.Method)) return method;
        var owners = bodies.Concat(code.Select(o => o.Method).Where(m => m.Method == method.Method));
        return owners.All(m => SharedTypes.MatchesFullSharingContext(Model, m)) ? BindShared(bodies[0], entry) : method;
    }

    /// <summary>保持各泛型参数的托管身份，只附上当前注册入口的原生布局。</summary>
    public MethodRef BindShared(MethodRef instance, ulong entry)
    {
        var open = MethodRef.Open(instance.Method);
        return open with
        {
            TypeArguments = open.TypeArguments.Zip(instance.TypeArguments, Bind).ToArray(),
            MethodArguments = open.MethodArguments.Zip(instance.MethodArguments, Bind).ToArray(),
        };
        TypeRef Bind(TypeRef parameter, TypeRef actual)
        {
            if (parameter is not GenericParameterRef generic) return parameter;
            var kind = Kind(actual);
            NativeBindingKind? binding = SharedTypes.IsVariableSized(actual) ? NativeBindingKind.Shared
                : kind == TypeKind.Reference ? NativeBindingKind.Reference
                : kind == TypeKind.Struct && Size(actual) > 0 ? NativeBindingKind.Aggregate
                : ValueRepresentation.ScalarBits(actual, kind, Layouts) > 0 ? NativeBindingKind.Scalar : null;
            return generic with { Binding = binding is { } known ? new(known, actual, entry) : null };
        }
    }
}

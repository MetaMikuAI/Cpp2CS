using Cpp2CS.Ir;
using Cpp2CS.Facts;

namespace Cpp2CS.Kernel.Models.Typing;

/// <summary>
/// 方法的泛型上下文。共享泛型代码经自身 MethodInfo 与 RGCTX 得到的元数据实体以定义的类型参数表达；
/// 按当前实例（封闭实例，或带原生绑定的开放形式）代入一次，之后各层直接使用实体，不再各自代入。
/// 封闭实体代入后不变；写出定义时实例即定义本身，代入是恒等。
/// </summary>
internal static class GenericContext
{
    /// <summary>元数据实体在当前实例中的形式；不含类型参数的值原样返回。</summary>
    public static object? Instantiate(object? value, MethodRef method) => value switch
    {
        TypeRef type => Instantiate(type, method),
        MethodRef callee => Instantiate(callee, method),
        FieldRef field => Instantiate(field.DeclaringType, method) is var owner && !ReferenceEquals(owner, field.DeclaringType)
            ? field with { DeclaringType = owner } : field,
        ValueTuple<object?, int> pair => Instantiate(pair.Item1, method) is var first && !ReferenceEquals(first, pair.Item1) ? (first, pair.Item2) : pair,
        ValueTuple<TypeRef, MethodRef> constrained => ((TypeRef)Instantiate(constrained.Item1, method)!, Instantiate(constrained.Item2, method)) is var mapped
            && (!ReferenceEquals(mapped.Item1, constrained.Item1) || !ReferenceEquals(mapped.Item2, constrained.Item2)) ? mapped : constrained,
        _ => value,
    };

    internal static MethodRef Instantiate(MethodRef callee, MethodRef method)
    {
        var types = callee.TypeArguments.Select(t => Instantiate(t, method)).ToArray();
        var methods = callee.MethodArguments.Select(t => Instantiate(t, method)).ToArray();
        return types.SequenceEqual(callee.TypeArguments, ReferenceEqualityComparer.Instance) && methods.SequenceEqual(callee.MethodArguments, ReferenceEqualityComparer.Instance)
            ? callee : callee with { TypeArguments = types, MethodArguments = methods };
    }

    // 元数据槽位只在其声明者的上下文中有意义。
    internal static TypeRef Instantiate(TypeRef type, MethodRef caller) =>
        type.ContainsGenericParameter() && type.HasInstantiation(g => (g.IsMethod ? caller.Method.GenericParameters : caller.Method.Owner.GenericParameters)
            .Contains(g.Parameter!)) ? Same(type, caller.Concrete(type)) : type;

    /// <summary>调用者作用域和入口的原生绑定均一致时，保留原对象。</summary>
    private static TypeRef Same(TypeRef original, TypeRef substituted) =>
        TypeRefs.Representations.Equals(original, substituted) ? original : substituted;

    // 登记表给出槽的托管身份；读取者负责证明该次表指针快照已经发布。
    internal static Symbol? RegisteredEntry(RgctxTable table, Registrations registrations, long offset,
        int width, TargetDataLayout layout, bool bindMethod = true) =>
        table.Registered(registrations, offset, width, layout) is { } slot ? Entry(slot, bindMethod) : null;

    internal static Symbol? Entry(RgctxSlot slot, bool bindMethod = true)
    {
        return slot.Table.Owner.Value switch
        {
            DefinitionRef t => Bind(slot.Definition, value => value.ContainsGenericParameter()
                    && value.HasInstantiation(p => !p.IsMethod && t.Definition.GenericParameters.Contains(p.Parameter!)) ? value.Substitute(t.Arguments, []) : value),
            MethodRef m => Bind(slot.Definition, !bindMethod ? null : value => Instantiate(value, m)),
            _ => null,
        };
    }

    private static Symbol? Bind(RgctxEntry entry, Func<TypeRef, TypeRef>? bind)
    {
        TypeRef Type(TypeRef t) => bind?.Invoke(t) ?? t;
        MethodRef Method(MethodRef m) => bind is null ? m : m with
        {
            TypeArguments = m.TypeArguments.Select(bind).ToArray(),
            MethodArguments = m.MethodArguments.Select(bind).ToArray()
        };
        static TypeRef Element(TypeRef t) => t is ByRefRef r ? r.Element : t;
        return entry switch
        {
            { Kind: RgctxKind.Type, Value: TypeRef t } => new Symbol(SymbolKind.Type, Type(t)),
            { Kind: RgctxKind.Class, Value: TypeRef t } => new Symbol(SymbolKind.Class, Type(Element(t))),
            { Kind: RgctxKind.Array, Value: TypeRef t } => new Symbol(SymbolKind.Class, new ArrayRef(Type(Element(t)), 1)),
            { Kind: RgctxKind.Method, Value: MethodRef m } => new Symbol(SymbolKind.Method, Method(m)),
            { Kind: RgctxKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> c } => new Symbol(SymbolKind.Constrained, (Type(c.Item1), Method(c.Item2))),
            _ => null,
        };
    }
}

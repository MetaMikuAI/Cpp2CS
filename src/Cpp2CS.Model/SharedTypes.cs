using System.Reflection;
using System.Runtime.CompilerServices;

namespace Cpp2CS.Model;

public static class SharedTypes
{
    private enum ParameterDomain { Any, Value, Reference }

    private sealed record RuntimeClasses(Dictionary<ParameterDomain, TypeDef> Valid, bool HasAnyDeclaration);
    private static readonly ConditionalWeakTable<ProgramModel, RuntimeClasses> Defaults = new();

    // Runtime::Init 按映像、命名空间和顶层类型名取得默认类。
    private static ParameterDomain? DefaultName(TypeDef t) => t.DeclaringType is null ? (t.Assembly, t.Namespace, t.Name) switch
    {
        ("__Generated", "Unity.IL2CPP.Metadata", "__Il2CppFullySharedGenericType") => ParameterDomain.Any,
        ("__Generated", "Unity.IL2CPP.Metadata", "__Il2CppFullySharedGenericStructType") => ParameterDomain.Value,
        ("mscorlib.dll", "System", "Object") => ParameterDomain.Reference,
        _ => null,
    } : null;

    private static bool DefaultShape(TypeDef t, ParameterDomain domain) => t.GenericParameters.Count == 0 && !t.IsEnum
        && !t.IsInterface && t.IsValueType == (domain == ParameterDomain.Value) && t.Token is > 0x02000000 and < 0x03000000;

    private static bool IsPlaceholder(DefinitionRef d) => d.Arguments.Count == 0 && DefaultName(d.Definition) is { } name
        && name != ParameterDomain.Reference && DefaultShape(d.Definition, name);

    /// <summary>类型本身或组成它的类型中包含运行时的全共享占位类型。</summary>
    public static bool IsFullyShared(TypeRef type) => type switch
    {
        DefinitionRef d => IsPlaceholder(d) || d.Arguments.Any(IsFullyShared),
        ArrayRef a => IsFullyShared(a.Element),
        PointerRef p => IsFullyShared(p.Element),
        ByRefRef r => IsFullyShared(r.Element),
        _ => false,
    };

    /// <summary>按声明的泛型约束核对 GetFullySharedInst 的完整向量，至少一项使用全共享占位类型。</summary>
    public static bool MatchesFullSharingContext(ProgramModel model, MethodRef instance)
    {
        var defaults = RuntimeDefaults(model).Valid;
        // Runtime::IsFullGenericSharingEnabled 读取 Any 默认类。仅有结构体占位类不能启用 fallback。
        var placeholder = false;
        return defaults.ContainsKey(ParameterDomain.Any) && Matches(instance.Method.Owner.GenericParameters, instance.TypeArguments)
            && Matches(instance.Method.GenericParameters, instance.MethodArguments) && placeholder;

        bool Matches(IReadOnlyList<GenericParameterDef> parameters, IReadOnlyList<TypeRef> arguments)
        {
            if (parameters.Count != arguments.Count) return false;
            for (var i = 0; i < parameters.Count; i++)
            {
                var parameter = parameters[i];
                if (parameter.Position != i || Domain(parameter) is not { } expected
                    || !defaults.TryGetValue(expected, out var known)
                    || arguments[i] is not DefinitionRef { Arguments.Count: 0 } argument || argument.Definition != known) return false;
                placeholder |= expected != ParameterDomain.Reference;
            }
            return true;
        }
    }

    private static RuntimeClasses RuntimeDefaults(ProgramModel model) => Defaults.GetValue(model, static m =>
    {
        var declarations = m.Types.Select(t => (Type: t, Name: DefaultName(t)))
            .Where(p => p.Name.HasValue).ToLookup(p => p.Name!.Value, p => p.Type);
        return new(declarations.Where(g => g.Count() == 1 && DefaultShape(g.First(), g.Key))
            .ToDictionary(g => g.Key, g => g.First()), declarations.Contains(ParameterDomain.Any));
    });

    // Runtime::IsLazyRGCTXDataInflationEnabled 和完全共享开关读取同一个默认类。
    internal static bool LazyRgctxEnabled(ProgramModel model) => RuntimeDefaults(model).Valid.ContainsKey(ParameterDomain.Any);

    // 没有占位类型的映像无法安装完全共享默认类。重复或形态未知的声明不提供关闭证据。
    internal static bool EagerMethodRgctx(ProgramModel model) => !RuntimeDefaults(model).HasAnyDeclaration;

    private static ParameterDomain? Domain(GenericParameterDef parameter)
    {
        var flags = parameter.Attributes & (GenericParameterAttributes.ReferenceTypeConstraint | GenericParameterAttributes.NotNullableValueTypeConstraint);
        if (flags != 0) return flags switch
        {
            GenericParameterAttributes.ReferenceTypeConstraint => ParameterDomain.Reference,
            GenericParameterAttributes.NotNullableValueTypeConstraint => ParameterDomain.Value,
            _ => null,
        };
        foreach (var constraint in parameter.Constraints)
        {
            if (constraint is GenericParameterRef or DefinitionRef { Definition.IsInterface: true }) continue;
            if (constraint is not DefinitionRef d) return null;
            if (d.Definition is { Assembly: "mscorlib.dll", Namespace: "System", DeclaringType: null })
            {
                if (d.Definition.Name == "Enum") return ParameterDomain.Value;
                if (d.Definition.Name == "ValueType") continue;
            }
            return d.Definition.IsValueType ? null : ParameterDomain.Reference;
        }
        return ParameterDomain.Any;
    }

    /// <summary>
    /// 可变大小的存储：完全共享的类型参数，或实例字段（沿值类型递归）含这种类型的泛型值类型。
    /// 布局只有运行时知道，codegen 经地址传递，返回缓冲区在显式参数之后、MethodInfo 之前。
    /// 只含引用、数组或指针的实例（实参虽是占位类型）布局固定，仍按普通结构传递。
    /// </summary>
    public static bool IsVariableSized(TypeRef type) => type switch
    {
        GenericParameterRef { NativeShared: true } => true,
        DefinitionRef d when IsPlaceholder(d) => true,
        DefinitionRef { Arguments.Count: > 0, Definition.IsValueType: true } d =>
            d.Definition.Fields.Any(f => !f.IsStatic && IsVariableSized(f.Type.Substitute(d.Arguments, []))),
        _ => false,
    };
}

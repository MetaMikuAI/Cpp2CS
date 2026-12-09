using System.Reflection;

namespace Cpp2CS.Managed;

/// <summary>
/// 托管成员与类型的访问权限。原生代码内联了别的类型的访问器时，恢复出的直接访问可能越权；
/// 内联的也可能是内部类型的成员（如 Array.Empty&lt;T&gt;() 内联成 System.EmptyArray&lt;T&gt;.Value），所以成员的声明类型本身也要可访问。
/// </summary>
public static class ManagedAccess
{
    /// <summary>只读字段只允许在同一托管类型实例的相应初始化器中写入（ECMA-335 II.16.1.2）。</summary>
    public static bool CanWriteField(MethodRef caller, FieldRef field, bool onThis = true) =>
        (field.Field.Attributes & FieldAttributes.InitOnly) == 0
        || (field.Field.IsStatic || onThis) && caller.Method.IsStatic == field.Field.IsStatic && caller.Method.Name == (field.Field.IsStatic ? ".cctor" : ".ctor")
        && field.Field.Owner == caller.Method.Owner && field.DeclaringType.HasInstantiation()
        && TypeRefs.SameInstantiation(field.DeclaringType, caller.DeclaringType);

    /// <summary>泛型方法的封闭证据体仍可访问自身字段；实参的外部可见性不改变定义内的权限。</summary>
    public static bool Field(ManagedTypes types, MethodRef caller, FieldRef field, TypeRef? receiver) =>
        field.Field.Owner == caller.Method.Owner && field.DeclaringType.HasInstantiation()
            && TypeRefs.SameInstantiation(field.DeclaringType, caller.DeclaringType)
        || Field(types, caller.Method.Owner, field, receiver);

    // 组合值的目标是新的结构体局部，包括在调用方自身构造器中生成的组合值。
    internal static bool CanComposeField(ManagedTypes types, MethodRef caller, FieldRef field) =>
        CanWriteField(caller, field, onThis: false) && Field(types, caller, field, field.DeclaringType);

    internal static bool Field(ManagedTypes types, MethodRef caller, FieldRef field, TypeRef? receiver, bool requiresStorage) =>
        Field(types, caller, field, receiver) && (!requiresStorage || CanWriteField(caller, field));

    public static bool Field(ManagedTypes types, TypeDef caller, FieldRef field, TypeRef? receiver) =>
        Type(types, caller, field.DeclaringType)
        && Allowed(types, caller, field.Field.Owner, (int)(field.Field.Attributes & FieldAttributes.FieldAccessMask), receiver);

    public static bool Method(ManagedTypes types, TypeDef caller, MethodRef method, TypeRef? receiver) =>
        Type(types, caller, method.DeclaringType) && method.MethodArguments.All(a => Type(types, caller, a))
        && Allowed(types, caller, method.Method.Owner, (int)(method.Method.Attributes & MethodAttributes.MemberAccessMask),
            method.Method.IsStatic ? null : receiver);

    /// <summary>
    /// 类型能否在 caller 中按名引用（C# 的规则）：顶层类型须为 public 或在同一程序集；嵌套类型按成员规则判定，并要求外层类型可访问；
    /// 泛型实参、数组与指针元素同样要可访问。程序集内可见包括 InternalsVisibleTo 授权的程序集。
    /// </summary>
    public static bool Type(ManagedTypes types, TypeDef caller, TypeRef type) => type switch
    {
        DefinitionRef d => Definition(types, caller, d) && d.Arguments.All(a => Type(types, caller, a)),
        ArrayRef a => Type(types, caller, a.Element),
        PointerRef p => Type(types, caller, p.Element),
        ByRefRef r => Type(types, caller, r.Element),
        _ => true,
    };

    private static bool Definition(ManagedTypes types, TypeDef caller, DefinitionRef type)
    {
        var visibility = type.Definition.Attributes & TypeAttributes.VisibilityMask;
        if (type.Definition.DeclaringType is not { } outer)
            return visibility == TypeAttributes.Public || types.Model.SharesInternals(type.Definition.Assembly, caller.Assembly);
        // 嵌套类型的实参按 CLR 规则以外层类型的实参开头
        var outerType = new DefinitionRef(outer, type.Arguments.Take(outer.GenericParameters.Count).ToArray());
        var access = visibility switch
        {
            TypeAttributes.NestedPublic => 6,
            TypeAttributes.NestedPrivate => 1,
            TypeAttributes.NestedFamANDAssem => 2,
            TypeAttributes.NestedAssembly => 3,
            TypeAttributes.NestedFamily => 4,
            TypeAttributes.NestedFamORAssem => 5,
            _ => 0,
        };
        return Definition(types, caller, outerType) && Allowed(types, caller, outer, access, null);
    }

    // FieldAccessMask 与 MemberAccessMask 的 0..6 取值相同。Family 同时限制访问上下文与接收者类型。
    private static bool Allowed(ManagedTypes types, TypeDef caller, TypeDef owner, int access, TypeRef? receiver)
    {
        var sameAssembly = types.Model.SharesInternals(owner.Assembly, caller.Assembly);
        var privateAccess = false;
        var familyAccess = false;
        for (var context = caller; context is not null; context = context.DeclaringType)
        {
            privateAccess |= context == owner;
            var contextType = new DefinitionRef(context, []);
            var receiverType = receiver is ByRefRef byRef ? byRef.Element : receiver;
            familyAccess |= DerivesFrom(contextType, owner)
                && (receiverType is null || DerivesFrom(receiverType, context));
        }
        return access switch
        {
            6 => true,
            1 => privateAccess,
            2 => familyAccess && sameAssembly,
            3 => sameAssembly,
            4 => familyAccess,
            5 => familyAccess || sameAssembly,
            _ => false,
        };
    }

    private static bool DerivesFrom(TypeRef type, TypeDef definition)
    {
        if (type is GenericParameterRef { ReferenceBase: { } constraint }) type = constraint;
        return type.DeclaringInstance(definition) is not null;
    }
}

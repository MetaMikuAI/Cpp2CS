using System.Reflection;

namespace Cpp2CS.Managed;

/// <summary>
/// 判定直接调用是否必须改写为 callvirt，以及虚派发是否必然仍落到同一个目标方法。
/// 折叠消歧的派发过滤与写出阶段的派发检查共用这一套判定。
/// </summary>
public static class ManagedDispatch
{
    /// <summary>
    /// 可重写的虚方法在非当前实例的引用接收者上用 call 调用会被验证器拒绝；需要改写为 callvirt。
    /// 静态方法、值类型方法、不可重写方法、ValueType 基方法以及非值类型实例方法内对当前 this 的调用均保留 call。
    /// </summary>
    public static bool RequiresCallVirt(MethodRef target, MethodRef methodContext, bool receiverIsThis)
    {
        var method = target.Method;
        if (method.IsStatic || method.Owner.IsValueType || !method.IsOverridable) return false;
        // ValueType 的基方法常在装箱值上直接调用：具体值类型可能覆盖了该方法，改成 callvirt 会分派到覆盖实现。
        if (method.Owner.FullName == "System.ValueType") return false;
        if (receiverIsThis && !methodContext.Method.IsStatic && !methodContext.Method.Owner.IsValueType) return false;
        return true;
    }

    public static bool RequiresCallVirt(ManagedInvocation invocation, MethodRef target, MethodRef methodContext) =>
        RequiresCallVirt(target, methodContext, invocation.Receiver is ArgumentValue { Index: -1 });

    /// <summary>
    /// 在需要 callvirt 的前提下，判断接收者的已知类型信息能否证明运行时虚派发必然命中 target：
    /// 仅当目标不是接口方法、槽位在接收者类型的虚表内精确指向 target，
    /// 且不存在可重写该槽位的运行时子类型（接收者为精确类型、封闭类或值类型）时成立。
    /// </summary>
    public static bool PreservesDirectTarget(ManagedTypes types, MethodRef target, TypeRef receiverType, bool receiverIsExact)
    {
        var method = target.Method;
        if (method.Owner.IsInterface || method.Slot < 0) return false;
        if (receiverType is not DefinitionRef actual) return false;
        if (!types.IsBoxAssignable(actual, target.DeclaringType)) return false;
        var table = actual.Definition.VTable;
        if ((uint)method.Slot >= (uint)table.Count || table[method.Slot]?.Method != method) return false;
        return receiverIsExact || (actual.Definition.Attributes & TypeAttributes.Sealed) != 0 || actual.Definition.IsValueType;
    }
}

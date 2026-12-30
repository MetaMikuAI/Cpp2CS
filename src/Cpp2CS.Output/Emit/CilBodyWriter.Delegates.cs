using Cpp2CS.Facts;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

internal sealed partial class CilBodyWriter
{
    private void EmitDelegate(DelegateValue value)
    {
        Value(value.Target);
        // 委托的目标是对象：T 约束到类时装箱还是它自己。
        if (value.Target.Type is GenericParameterRef parameter && !value.Method.Method.IsStatic) BoxParameter(parameter, value.Method.DeclaringType);
        if (value.Binding == DelegateBinding.VirtualInstance)
        {
            il.Emit(OpCodes.Dup);
            il.Emit(OpCodes.Ldvirtftn, MethodReference(value.Method));
        }
        else il.Emit(OpCodes.Ldftn, MethodReference(value.Method));
        il.Emit(OpCodes.Newobj, MethodReference(DelegateFacts.Constructor(value.DelegateType)!));
    }
}

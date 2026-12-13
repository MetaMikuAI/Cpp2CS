using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

internal sealed partial class CilBodyWriter
{
    private void AccessorCall(FieldAccessor accessor)
    {
        // K13 第 4 条：引用类型的接收者写成 callvirt（求完接收者和实参后判空，与 ldfld/stfld 相同）；
        // 值类型的接收者是地址、静态访问器无接收者，写成 call。
        var opcode = !accessor.Method.Method.IsStatic && !accessor.Method.Method.Owner.IsValueType
            ? OpCodes.Callvirt
            : OpCodes.Call;
        il.Emit(opcode, MethodReference(accessor.Method));
        // 已证明 getter 直接返回该字段；若字段的具体引用类型对当前调用方可访问，则安全还原为该类型，否则保留访问器声明的公开基类/接口类型。
        if (!accessor.Write
            && !accessor.Method.Concrete(accessor.Method.Method.ReturnType).Equals(accessor.ValueType)
            && ManagedAccess.Type(types, methodContext.Method.Owner, accessor.ValueType))
            il.Emit(OpCodes.Castclass, TypeReference(accessor.ValueType));
    }
}

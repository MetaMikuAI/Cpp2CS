using Cpp2CS.Ir;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

internal sealed partial class CilBodyWriter
{
    private void Compose(ComposedValue value)
    {
        var local = Temp(value.Type);
        il.Emit(OpCodes.Ldloca, local);
        il.Emit(OpCodes.Initobj, TypeReference(value.Type));
        foreach (var (path, leaf) in value.Leaves)
        {
            il.Emit(OpCodes.Ldloca, local);
            if (LibraryContracts.Wrapping(path[^1], leaf) is { } wrapping)
            {
                foreach (var field in path.SkipLast(1)) il.Emit(OpCodes.Ldflda, FieldReference(field));
                Wrap(wrapping, leaf);
                continue;
            }
            for (var i = 0; i + 1 < path.Count; i++) il.Emit(OpCodes.Ldflda, FieldReference(path[i]));
            Value(leaf);
            il.Emit(OpCodes.Stfld, FieldReference(path[^1]));
        }
        il.Emit(OpCodes.Ldloc, local);
    }

    /// <summary>栈上是 ByReference&lt;T&gt; 的地址：把引用装进去。</summary>
    private void Wrap(MethodRef constructor, ManagedValue reference)
    {
        ValueFor(reference, constructor.Concrete(constructor.Method.Parameters[0].Type));
        il.Emit(OpCodes.Newobj, MethodReference(constructor));
        il.Emit(OpCodes.Stobj, TypeReference(constructor.DeclaringType));
    }

    private void MathCall(UnaryValue value)
    {
        var single = value.Width == 32;
        // 写出前的检查已经确认核心库有这个重载。
        var function = MathFunctions.Target(types, value.Op, value.Width) ?? throw new NotSupportedException($"核心库缺少 {value.Op} 对应的方法");
        var widened = single && !function.Method.Parameters[0].Type.Equals(types.Single);
        Floating(value.Operand);
        if (widened) il.Emit(OpCodes.Conv_R8);
        il.Emit(OpCodes.Call, MethodReference(function));
        if (widened) il.Emit(OpCodes.Conv_R4);
    }

    private void Address(ManagedValue value)
    {
        switch (value)
        {
            case ArgumentValue a when a.Index >= 0: il.Emit(OpCodes.Ldarga, destination.Parameters[a.Index]); break;
            case LocalValue l: il.Emit(OpCodes.Ldloca, Local(l)); break;
            case IndirectValue indirect: Value(indirect.Address); break;
            case FieldValue f:
                // 大小随类型实参而变的结构体没有机器上的类别，照样要先取地址。
                if (types.Kind(f.Receiver.Type) == TypeKind.Struct || f.Receiver.Type is DefinitionRef { Definition.IsValueType: true } open && SharedTypes.IsVariableSized(open)) Address(f.Receiver);
                else FieldReceiver(f, f.Receiver);
                il.Emit(OpCodes.Ldflda, FieldReference(f.Field));
                break;
            case StaticFieldValue s: il.Emit(OpCodes.Ldsflda, FieldReference(s.Field)); break;
            case ArrayElementValue element:
                Value(element.Array); ElementIndex(element.Index); il.Emit(OpCodes.Ldelema, TypeReference(element.Type)); break;
            case MultiArrayElementValue element:
                Value(element.Array); foreach (var index in element.Indices) Value(index);
                il.Emit(OpCodes.Call, ArrayMethod((ArrayRef)element.Array.Type, "Address")); break;
            default: throw new NotSupportedException($"没有可取地址的存储位置：{value}");
        }
    }
}

using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>
/// 托管地址与期望类型不一致时的写法：结构体地址沿偏移 0 的字段路径下降到目标类型；
/// 受控可变地址（只读字段、拆箱结果）在需要可写地址的位置先做局部副本。
/// </summary>
internal sealed partial class CilBodyWriter
{
    private void ValueFor(ManagedValue value, TypeRef? expected, bool copyReadonly = true)
    {
        if (expected is ByRefRef target && value.Type is ByRefRef actual && value is not HoleValue)
        {
            var path = actual.Element.Equals(target.Element)
                ? Array.Empty<FieldRef>()
                : FindZeroOffsetPath(actual.Element, target.Element);
            if (path is not null)
            {
                if (copyReadonly && path.Any(field => IsReadonlyField(field.Field)))
                {
                    var copied = IsReadonlyAddress(value) && TryEmitReadonlyCopy(value, actual.Element);
                    if (!copied) Value(value);
                    foreach (var field in path) il.Emit(OpCodes.Ldfld, FieldReference(field));
                    EmitTemporaryAddress(target.Element);
                    return;
                }
                var sourceCopy = copyReadonly && IsReadonlyAddress(value) && TryEmitReadonlyCopy(value, actual.Element);
                if (!sourceCopy) Value(value);
                foreach (var field in path) il.Emit(OpCodes.Ldflda, FieldReference(field));
                return;
            }
        }
        Value(value);
    }

    /// <summary>偏移 0 的字段路径唯一到达 target 时返回该路径；没有路径或存在歧义时为 null。</summary>
    private IReadOnlyList<FieldRef>? FindZeroOffsetPath(TypeRef from, TypeRef to)
    {
        var paths = new List<IReadOnlyList<FieldRef>>();
        CollectZeroOffsetPaths(from, to, [], [], paths);
        return paths.Count == 1 ? paths[0] : null;
    }

    private void CollectZeroOffsetPaths(TypeRef current, TypeRef target, List<FieldRef> prefix, List<DefinitionRef> active,
        List<IReadOnlyList<FieldRef>> results)
    {
        if (current is not DefinitionRef type || types.Kind(type) != TypeKind.Struct
            || types.Layouts.Of(type) is not { } layout || active.Contains(type)) return;
        active.Add(type);
        try
        {
            foreach (var slot in layout.Fields)
            {
                if (slot.Offset != TypeLayout.ObjectHeaderSize) continue;
                var field = new FieldRef(slot.Field, type);
                if (!ManagedAccess.Field(types, methodContext, field, type)) continue;
                if (slot.Type.Equals(target))
                {
                    results.Add([.. prefix, field]);
                    continue;
                }
                if (slot.Type is not DefinitionRef nested || types.Kind(nested) != TypeKind.Struct) continue;
                prefix.Add(field);
                CollectZeroOffsetPaths(nested, target, prefix, active, results);
                prefix.RemoveAt(prefix.Count - 1);
            }
        }
        finally { active.RemoveAt(active.Count - 1); }
    }

    private bool IsReadonlyAddress(ManagedValue value) => value switch
    {
        UnboxAddressValue => true,
        AddressValue a => IsReadonlyTarget(a.Target),
        FieldValue f => IsReadonlyFieldChain(f),
        StaticFieldValue s => IsReadonlyField(s.Field.Field),
        IndirectValue i => IsReadonlyAddress(i.Address),
        _ => false,
    };

    private bool IsReadonlyTarget(ManagedValue target) => target switch
    {
        FieldValue f => IsReadonlyFieldChain(f),
        StaticFieldValue s => IsReadonlyField(s.Field.Field),
        AddressValue a => IsReadonlyTarget(a.Target),
        IndirectValue i => IsReadonlyAddress(i.Address),
        UnboxAddressValue => true,
        _ => false,
    };

    private bool IsReadonlyFieldChain(FieldValue field) =>
        IsReadonlyField(field.Field.Field)
        || (field.Receiver is FieldValue or StaticFieldValue or AddressValue or IndirectValue or UnboxAddressValue
            && IsReadonlyTarget(field.Receiver));

    private bool IsReadonlyField(FieldDef field) =>
        (field.Attributes & System.Reflection.FieldAttributes.InitOnly) != 0 && !InOwnerInitializer(field);

    private bool InOwnerInitializer(FieldDef field)
    {
        var method = methodContext.Method;
        return method.Owner == field.Owner
            && (field.IsStatic ? method.Name == ".cctor" && method.IsStatic : method.Name == ".ctor" && !method.IsStatic);
    }

    private bool TryEmitReadonlyCopy(ManagedValue value, TypeRef element)
    {
        switch (value)
        {
            case UnboxAddressValue unbox:
                Value(unbox.Operand);
                il.Emit(OpCodes.Unbox_Any, TypeReference(unbox.Target));
                EmitTemporaryAddress(unbox.Target);
                return true;
            case AddressValue { Target: var target } when target is FieldValue or StaticFieldValue or IndirectValue
                or LocalValue or ArgumentValue or ArrayElementValue or MultiArrayElementValue:
                // 静态只读值类型字段的副本会改变调用实参的地址；原生代码传入字段本身的地址。
                if (HasStaticValueRoot(target)) return false;
                Value(target);
                EmitTemporaryAddress(element);
                return true;
            default:
                return false;
        }
    }

    private bool HasStaticValueRoot(ManagedValue target) => target switch
    {
        StaticFieldValue field => !ManagedTypes.IsReferenceType(field.Type),
        FieldValue field => HasStaticValueRoot(field.Receiver),
        AddressValue address => HasStaticValueRoot(address.Target),
        IndirectValue indirect => HasStaticValueRoot(indirect.Address),
        _ => false,
    };

    private void EmitTemporaryAddress(TypeRef type)
    {
        var copy = Temp(type);
        il.Emit(OpCodes.Stloc, copy);
        il.Emit(OpCodes.Ldloca, copy);
    }
}

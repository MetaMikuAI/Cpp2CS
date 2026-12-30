using Cpp2CS.Ir;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>
/// 托管地址与期望类型不一致时的写法：结构体地址沿偏移 0 的字段路径下降到目标类型；
/// 受控可变地址（只读字段、拆箱结果）在需要可写地址的位置先做局部副本。
/// </summary>
internal sealed partial class CilBodyWriter
{
    /// <param name="accessed">取得的地址就地读写：指令自己写明类型，同宽的整数不分有无符号。交给别处时要正好是那种引用。</param>
    private void ValueFor(ManagedValue value, TypeRef? expected, bool copyReadonly = true, bool accessed = false)
    {
        // 指针、空引用当作 ref：Unsafe.AsRef。
        if (expected is ByRefRef { Element: var pointee } && (value.Type is PointerRef || value is ConstantValue { Type: ByRefRef }) && Usable(BitConversions.UnsafeAsRef(types, pointee)) is { } reference)
        {
            Value(value);
            il.Emit(OpCodes.Call, MethodReference(reference));
            return;
        }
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
            // 指向别的类型：换元素类型写成 Unsafe.As，源码也只能这样写。
            if (!(accessed && types.Kind(actual.Element) is TypeKind.Int or TypeKind.Bool && types.Kind(target.Element) is TypeKind.Int or TypeKind.Bool && types.Bits(actual.Element) == types.Bits(target.Element))
                && Usable(BitConversions.UnsafeAs(types, actual.Element, target.Element)) is { } reinterpreted)
            {
                Value(value);
                il.Emit(OpCodes.Call, MethodReference(reinterpreted));
                return;
            }
        }
        // 精化读出的具体类型只在 IL 需要更具体的栈类型时才写 castclass；目标类型已经满足接收位置时不重复转换。
        if (expected is not null && value is CheckedCastValue cast && ElidesCheckedCast(cast, expected))
        {
            ValueFor(cast.Operand, expected);
            return;
        }
        if (expected is not null && value is not HoleValue && TryConvertValue(value, expected)) return;
        Value(value);
    }

    /// <summary>核心库里的帮助方法：当前方法用得到，而且不是它自己所在的类。</summary>
    private MethodRef? Usable(MethodRef? helper) =>
        helper is not null && helper.Method.Owner != methodContext.Method.Owner && ManagedAccess.Method(types, methodContext.Method.Owner, helper, null) ? helper : null;

    private bool ElidesCheckedCast(CheckedCastValue cast, TypeRef expected)
    {
        if (!ManagedTypes.IsReferenceType(expected) || expected is GenericParameterRef) return false;
        if (expected.Equals(types.Object)) return true;
        var operand = cast.Operand.Type;
        return operand is not GenericParameterRef && ManagedTypes.IsReferenceType(operand)
            && (operand.Equals(expected) || types.IsAssignable(operand, expected));
    }

    /// <summary>
    /// 泛型参数与引用类型之间的隐式转换（ECMA-335 III.1.8.1.2.3）：null/default 变成 default(T)，
    /// 引用对象变成 unbox.any T，值类型参数在引用位置变成 box T。装箱对象保存了确切装箱类型时，引用位置按该类型补 castclass。
    /// </summary>
    private bool TryConvertValue(ManagedValue value, TypeRef expected)
    {
        if (NeedsScalarPointerConversion(value.Type, expected))
        {
            Value(value);
            EmitScalarPointerConversion(value.Type, expected);
            return true;
        }
        if (expected is GenericParameterRef)
        {
            if (value is ConstantValue { Bits: 0 })
            {
                EmitDefault(expected);
                return true;
            }
            if (value.Type.Equals(expected) || value.Type is GenericParameterRef) return false;
            if (ManagedTypes.IsReferenceType(value.Type))
            {
                Value(value);
                il.Emit(OpCodes.Unbox_Any, TypeReference(expected));
                return true;
            }
            return false;
        }
        if (expected is ByRefRef or PointerRef || !ManagedTypes.IsReferenceType(expected)) return false;
        if (value.Type is GenericParameterRef actual)
        {
            Value(value);
            BoxParameter(actual, expected);
            return true;
        }
        if (expected.Equals(types.Object)) return false;
        if (value is BoxValue box)
        {
            Value(box);
            il.Emit(OpCodes.Castclass, TypeReference(expected));
            return true;
        }
        if (value is LocalValue local && boxedLocals.TryGetValue(local.Variable, out var boxed)
            && types.IsBoxAssignable(boxed, expected))
        {
            if (localDeclaredTypes.TryGetValue(local.Variable, out var declared)
                && (declared.Equals(expected) || types.IsAssignable(declared, expected)))
                return false;
            // 泛型参数的装箱没有可证明的运行时类型，补 castclass 也无法通过验证器的类型约束；保持未转换写法。
            if (boxed is GenericParameterRef) return false;
            Value(local);
            il.Emit(OpCodes.Castclass, TypeReference(expected));
            return true;
        }
        return false;
    }

    private void EmitDefault(TypeRef type)
    {
        var local = Temp(type);
        il.Emit(OpCodes.Ldloca, local);
        il.Emit(OpCodes.Initobj, TypeReference(type));
        il.Emit(OpCodes.Ldloc, local);
    }

    private static bool IsNativeInt(TypeRef type) =>
        ManagedTypes.IsNativePointer(type) || type is PrimitiveRef { Name: "nint" };

    private static MethodDef? RuntimeHandleValueGetter(TypeRef type) =>
        type is DefinitionRef { Definition: var def }
        && def.FullName is "System.RuntimeTypeHandle" or "System.RuntimeFieldHandle" or "System.RuntimeMethodHandle"
            ? def.Methods.FirstOrDefault(m => m.Name == "get_Value" && !m.IsStatic && m.Parameters.Count == 0)
            : null;

    private bool NeedsScalarPointerConversion(TypeRef actual, TypeRef expected)
    {
        if (actual.Equals(expected)) return false;
        if (IsNativeInt(expected))
            return actual is ByRefRef || RuntimeHandleValueGetter(actual) is not null
                || types.Kind(actual) == TypeKind.Int && types.ValueWidth(actual) == 64;
        if (types.Kind(expected) == TypeKind.Int && types.ValueWidth(expected) == 64) return IsNativeInt(actual);
        return expected is ByRefRef && types.Kind(actual) == TypeKind.Int && types.ValueWidth(actual) == 64;
    }

    /// <summary>栈顶的引用转成指针。conv.u 过不了 ILVerify；引用得到核心库的 Unsafe.AsPointer 时调用它，做的是同一件事。</summary>
    private void ReferenceToPointer(TypeRef reference)
    {
        if (reference is ByRefRef { Element: var element } && Usable(BitConversions.UnsafeAsPointer(types, element)) is { } pointer) il.Emit(OpCodes.Call, MethodReference(pointer));
        else il.Emit(OpCodes.Conv_U);
    }

    private void EmitScalarPointerConversion(TypeRef actual, TypeRef expected)
    {
        if (IsNativeInt(expected) && RuntimeHandleValueGetter(actual) is { } getter)
        {
            var temp = Temp(actual);
            il.Emit(OpCodes.Stloc, temp);
            il.Emit(OpCodes.Ldloca, temp);
            var arguments = actual is DefinitionRef d ? d.Arguments : [];
            var methodRef = new MethodRef(getter, arguments, []);
            il.Emit(OpCodes.Call, MethodReference(methodRef));
            var returned = methodRef.Concrete(getter.ReturnType);
            if (!expected.Equals(returned)) il.Emit(ManagedTypes.IsSigned(expected) ? OpCodes.Conv_I : OpCodes.Conv_U);
            return;
        }
        if (IsNativeInt(expected) && actual is ByRefRef) ReferenceToPointer(actual);
        else if (IsNativeInt(expected)) il.Emit(ManagedTypes.IsSigned(expected) ? OpCodes.Conv_I : OpCodes.Conv_U);
        else if (expected is ByRefRef) il.Emit(OpCodes.Conv_U);
        else IntegerWidth(64, ManagedTypes.IsSigned(expected));
    }

    /// <summary>与 ILVerify 同口径的栈上值转换：调用返回的引用对象写进泛型参数位置、泛型参数值写进引用位置，以及 native int 与 int64 间转换。</summary>
    private void ConvertStack(TypeRef actual, TypeRef expected)
    {
        if (actual.Equals(expected)) return;
        if (NeedsScalarPointerConversion(actual, expected))
        {
            EmitScalarPointerConversion(actual, expected);
            return;
        }
        if (expected is GenericParameterRef)
        {
            if (actual is not GenericParameterRef && ManagedTypes.IsReferenceType(actual))
                il.Emit(OpCodes.Unbox_Any, TypeReference(expected));
            return;
        }
        if (actual is GenericParameterRef parameter && ManagedTypes.IsReferenceType(expected))
        {
            BoxParameter(parameter, expected);
        }
    }

    /// <summary>
    /// 栈顶的 T 当作引用类型 expected 用：装箱。T 的约束说明它就是 expected 时（基类或接口），装箱的结果可以直接用（ECMA-335 III.1.8.1.2.3），
    /// 不写 castclass：源码没有这次检查，原生也没有。约束说明不了时才转换。
    /// </summary>
    private void BoxParameter(GenericParameterRef parameter, TypeRef expected)
    {
        il.Emit(OpCodes.Box, TypeReference(parameter));
        if (!types.IsBoxAssignable(parameter, expected)) il.Emit(OpCodes.Castclass, TypeReference(expected));
    }

    /// <summary>记录只有装箱赋值（或同类型装箱值的复制）的局部，供引用位置恢复装箱类型。</summary>
    private void TrackBoxedLocals(ManagedBody recovered)
    {
        boxedLocals.Clear();
        localDeclaredTypes.Clear();
        var localTypes = new Dictionary<Variable, TypeRef>();
        var definitions = new Dictionary<Variable, List<ManagedValue>?>();
        void Define(Variable variable, TypeRef type, ManagedValue value)
        {
            localTypes[variable] = type;
            if (!definitions.TryGetValue(variable, out var list)) definitions[variable] = list = [];
            list?.Add(value);
        }
        foreach (var statement in recovered.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is ManagedAssignment assignment) Define(assignment.Target.Variable, assignment.Target.Type, assignment.Value);
            if (statement is ManagedCall { Result: { } result })
            {
                definitions[result.Variable] = null;
                localTypes[result.Variable] = result.Type;
            }
            foreach (var edge in ManagedValues.Edges(statement))
                foreach (var copy in edge.Copies) Define(copy.Target.Variable, copy.Target.Type, copy.Value);
        }
        bool changed;
        do
        {
            changed = false;
            foreach (var (variable, list) in definitions)
            {
                if (list is null || list.Count == 0 || boxedLocals.ContainsKey(variable)) continue;
                TypeRef? boxed = null;
                var valid = true;
                foreach (var value in list)
                {
                    var candidate = value switch
                    {
                        BoxValue box => box.Boxed,
                        LocalValue local when boxedLocals.TryGetValue(local.Variable, out var known) => known,
                        _ => null,
                    };
                    if (candidate is null || boxed is not null && !boxed.Equals(candidate)) { valid = false; break; }
                    boxed = candidate;
                }
                if (!valid || boxed is null) continue;
                boxedLocals[variable] = boxed;
                changed = true;
            }
        } while (changed);
        PlanDeclaredLocalTypes(recovered, definitions, localTypes);
    }

    /// <summary>
    /// 装箱结果只流向引用类型位置时，把局部直接声明为该位置需要的静态类型：
    /// 具体值类型的装箱结果可以不经转换存入其基类或接口，写出体不用补只在运行时才有意义的 castclass。
    /// 几条路径各存一个对象的局部也一样：合流的类型只求到共同的基类，用处要的是各来源都实现的接口时，按用处声明。
    /// </summary>
    private void PlanDeclaredLocalTypes(ManagedBody recovered, Dictionary<Variable, List<ManagedValue>?> definitions,
        Dictionary<Variable, TypeRef> localTypes)
    {
        var candidates = new HashSet<Variable>();
        foreach (var (variable, list) in definitions)
            if (list is { Count: > 0 } && localTypes.TryGetValue(variable, out var declared)
                && ManagedTypes.IsReferenceType(declared) && declared is not GenericParameterRef
                && (list.Count > 1 || list.Any(value => value is BoxValue box && IsConcreteBoxable(box.Boxed))))
                candidates.Add(variable);
        if (candidates.Count == 0) return;
        var expected = new Dictionary<Variable, List<TypeRef>>();
        var unplannable = new HashSet<Variable>();
        void Read(Variable variable, TypeRef? type)
        {
            if (!candidates.Contains(variable)) return;
            if (type is null || type is GenericParameterRef or ByRefRef or PointerRef || !ManagedTypes.IsReferenceType(type))
            {
                unplannable.Add(variable);
                return;
            }
            if (!expected.TryGetValue(variable, out var list)) expected[variable] = list = [];
            list.Add(type);
        }
        void Walk(ManagedValue value, TypeRef? type)
        {
            switch (value)
            {
                case LocalValue local: Read(local.Variable, type); break;
                case ConstantValue or StringValue or TypeHandleValue or SizeOfValue or FieldHandleValue
                    or MethodHandleValue or StaticCallValue or StaticFieldValue or HoleValue: break;
                case BoxValue box: Walk(box.Operand, box.Boxed); break;
                case IsInstValue test: Walk(test.Operand, types.Object); break;
                case CheckedCastValue cast: Walk(cast.Operand, types.Object); break;
                case UnboxAddressValue unbox: Walk(unbox.Operand, types.Object); break;
                case UnboxValue unbox: Walk(unbox.Operand, types.Object); break;
                case FieldValue field: Walk(field.Receiver, null); break;
                case AddressValue address: Walk(address.Target, null); break;
                case PinnedArrayValue pinned: Walk(pinned.Array, null); break;
                case ArrayDataValue data: Walk(data.Array, null); break;
                case PointerOffsetValue pointer: Walk(pointer.Pointer, null); Walk(pointer.Offset, null); break;
                case IndirectValue indirect: Walk(indirect.Address, new ByRefRef(indirect.Type)); break;
                case ComposedValue composed: foreach (var leaf in composed.Leaves) Walk(leaf.Value, null); break;
                case NewArrayValue array: Walk(array.Length, null); break;
                case ArrayLengthValue length: Walk(length.Array, null); break;
                case StringLengthValue length: Walk(length.String, null); break;
                case ArrayElementValue element: Walk(element.Array, null); Walk(element.Index, null); break;
                case MultiArrayElementValue element:
                    Walk(element.Array, null); foreach (var index in element.Indices) Walk(index, null); break;
                case NewMultiArrayValue array: foreach (var length in array.Lengths) Walk(length, null); break;
                case ArrayBoundValue bound: Walk(bound.Array, null); break;
                case NewObjectValue created:
                    for (var i = 0; i < created.Arguments.Count; i++)
                        Walk(created.Arguments[i], i < created.Constructor.Method.Parameters.Count
                            ? created.Constructor.Concrete(created.Constructor.Method.Parameters[i].Type) : null);
                    break;
                case DelegateValue delegated: Walk(delegated.Target, null); break;
                case BinaryValue binary: Walk(binary.Left, null); Walk(binary.Right, null); break;
                case UnaryValue unary: Walk(unary.Operand, null); break;
                case ConversionValue conversion: Walk(conversion.Operand, null); break;
                case ComparisonValue comparison: Walk(comparison.Left, types.Object); Walk(comparison.Right, types.Object); break;
                case ChoiceValue choice: Walk(choice.Condition, null); Walk(choice.True, choice.Type); Walk(choice.False, choice.Type); break;
                case BooleanValue boolean: Walk(boolean.Left, null); Walk(boolean.Right, null); break;
                case NegatedValue negated: Walk(negated.Operand, null); break;
                case AsyncResultValue result: if (result.Value is { } completed) Walk(completed, null); break;
                default: foreach (var child in ManagedValues.Children(value)) Walk(child, null); break;
            }
        }
        void WalkEdge(ManagedEdge edge)
        {
            foreach (var copy in edge.Copies) Walk(copy.Value, copy.Target.Type);
        }
        foreach (var statement in recovered.Blocks.SelectMany(b => b.Statements))
        {
            switch (statement)
            {
                case ManagedAssignment assignment:
                    Walk(assignment.Value, assignment.Target.Type);
                    break;
                case ManagedStore store:
                    switch (store.Target)
                    {
                        case FieldValue field:
                            Walk(field.Receiver, null); Walk(store.Value, field.Type); break;
                        case StaticFieldValue field:
                            Walk(store.Value, field.Type); break;
                        case ArrayElementValue element:
                            Walk(element.Array, null); Walk(element.Index, null); Walk(store.Value, element.Type); break;
                        case MultiArrayElementValue element:
                            Walk(element.Array, null); foreach (var index in element.Indices) Walk(index, null);
                            Walk(store.Value, element.Type); break;
                        case IndirectValue indirect:
                            Walk(indirect.Address, new ByRefRef(indirect.Type)); Walk(store.Value, indirect.Type); break;
                        default:
                            Walk(store.Target, null); Walk(store.Value, null); break;
                    }
                    break;
                case ManagedCall call:
                    {
                        var invocation = call.Invocation;
                        var through = invocation.ThroughConstraint();
                        var parameter = through?.Parameter
                            ?? (invocation is { Virtual: true, Constraint: null, Receiver: { Type: GenericParameterRef open } and (LocalValue or ArgumentValue) } ? open : null);
                        var target = through?.Method ?? invocation.Method.OnReceiverInstance(invocation.Receiver?.Type);
                        if (invocation.Receiver is { } receiver)
                        {
                            if (parameter is not null && receiver.Type is GenericParameterRef) Walk(receiver, null);
                            else
                            {
                                TypeRef? receiverType = null;
                                if (through is null && invocation.Constraint is null && !invocation.Method.Method.IsStatic)
                                {
                                    if (receiver.Type is ByRefRef && invocation.Method.Method.Owner.IsValueType)
                                        receiverType = new ByRefRef(invocation.Method.DeclaringType);
                                    else if (receiver.Type is not ByRefRef) receiverType = target.DeclaringType;
                                }
                                Walk(receiver, receiverType);
                            }
                        }
                        var formalRef = through is null ? target : invocation.Method;
                        for (var i = 0; i < invocation.Arguments.Count; i++)
                        {
                            var formal = i < formalRef.Method.Parameters.Count
                                ? formalRef.Concrete(formalRef.Method.Parameters[i].Type) : null;
                            Walk(invocation.Arguments[i], formal);
                        }
                        break;
                    }
                case ManagedReturn returned:
                    if (returned.Value is { } value) Walk(value, methodContext.Concrete(methodContext.Method.ReturnType));
                    break;
                case ManagedJump jump:
                    WalkEdge(jump.Edge); break;
                case ManagedBranch branch:
                    Walk(branch.Condition, null); WalkEdge(branch.Taken); WalkEdge(branch.Fallthrough); break;
                case ManagedSwitch table:
                    Walk(table.Index, null); foreach (var edge in table.Cases) WalkEdge(edge); break;
                case ManagedThrow thrown:
                    Walk(thrown.Exception, types.Object); break;
                case ManagedCheck check:
                    Walk(check.Condition, null); break;
                case ManagedAwait awaited:
                    Walk(awaited.Task, null); break;
            }
        }
        foreach (var variable in candidates)
        {
            if (unplannable.Contains(variable) || !expected.TryGetValue(variable, out var uses) || uses.Count == 0) continue;
            var distinct = uses.Distinct().ToArray();
            TypeRef? chosen = null;
            foreach (var candidate in distinct)
                if (distinct.All(type => candidate.Equals(type) || types.IsAssignable(candidate, type)))
                {
                    chosen = candidate;
                    break;
                }
            if (chosen is null || chosen is GenericParameterRef || !ManagedTypes.IsReferenceType(chosen)) continue;
            if (!localTypes.TryGetValue(variable, out var original) || original.Equals(chosen)) continue;
            // 没有装箱时，原来的类型满足得了各处就不动它。
            if (!definitions[variable]!.Any(v => v is BoxValue) && distinct.All(type => original.Equals(type) || types.IsAssignable(original, type))) continue;
            if (definitions[variable] is not { Count: > 0 } values || values.Any(value => value is null || !CanStore(value, chosen))) continue;
            localDeclaredTypes[variable] = chosen;
        }
    }

    private bool CanStore(ManagedValue value, TypeRef target)
    {
        static bool AssignableReference(TypeRef from, TypeRef target, ManagedTypes types) =>
            from is not GenericParameterRef && ManagedTypes.IsReferenceType(from)
            && (from.Equals(target) || types.IsAssignable(from, target));
        switch (value)
        {
            case BoxValue box:
                return IsConcreteBoxable(box.Boxed) && types.IsBoxAssignable(box.Boxed, target);
            case LocalValue local:
                return AssignableReference(local.Type, target, types);
            case ArgumentValue argument:
                return AssignableReference(argument.Type, target, types);
            case FieldValue field:
                return AssignableReference(field.Type, target, types);
            case StaticFieldValue field:
                return AssignableReference(field.Type, target, types);
            case ArrayElementValue element:
                return AssignableReference(element.Type, target, types);
            case NewObjectValue created:
                return AssignableReference(created.Type, target, types);
            case IsInstValue test:
                return test.BoxedType is null && AssignableReference(test.Target, target, types);
            case CheckedCastValue cast:
                return cast.Target is not GenericParameterRef && AssignableReference(cast.Target, target, types);
            case ConstantValue { Bits: 0 } constant:
                return constant.Type is not GenericParameterRef && ManagedTypes.IsReferenceType(constant.Type);
            default:
                return false;
        }
    }

    private bool IsConcreteBoxable(TypeRef type) =>
        type is not GenericParameterRef and not ArrayRef and not ByRefRef and not PointerRef
        && !ManagedTypes.IsReferenceType(type)
        && types.Kind(type) is TypeKind.Struct or TypeKind.Bool or TypeKind.Int or TypeKind.Float or TypeKind.Double;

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

    /// <summary>
    /// 值类型实例方法的接收者是否需要防御性副本：引用类型上的只读实例字段地址按原生代码直接传入；
    /// 只读字段在值类型上、拆箱地址以及经偏移 0 路径到达只读字段的情形保留副本。
    /// </summary>
    private bool ReadonlyReceiverNeedsCopy(ManagedValue receiver) =>
        !(IsReferenceReadonlyReceiver(receiver) && !HasValueTypeReadonly(receiver));

    private bool IsReferenceReadonlyReceiver(ManagedValue value) => value switch
    {
        AddressValue a => IsReferenceReadonlyReceiver(a.Target),
        FieldValue f => (IsReadonlyField(f.Field.Field) && !f.Field.Field.IsStatic && !f.Field.Field.Owner.IsValueType)
            || IsReferenceReadonlyReceiver(f.Receiver),
        _ => false,
    };

    private bool HasValueTypeReadonly(ManagedValue value) => value switch
    {
        UnboxAddressValue => true,
        AddressValue a => HasValueTypeReadonly(a.Target),
        FieldValue f => (IsReadonlyField(f.Field.Field) && !f.Field.Field.IsStatic && f.Field.Field.Owner.IsValueType)
            || HasValueTypeReadonly(f.Receiver),
        IndirectValue i => HasValueTypeReadonly(i.Address),
        _ => false,
    };

    /// <summary>地址是对只读存储取的。从只读字段里读出来的引用或指针不算：只读的是装着它的字段，不是它所指的内存。</summary>
    private bool IsReadonlyAddress(ManagedValue value) => value switch
    {
        UnboxAddressValue => true,
        AddressValue a => IsReadonlyTarget(a.Target),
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

    /// <summary>只读沿内嵌的值类型往里传；字段里装的是对象引用时，所指对象的字段另算。</summary>
    private bool IsReadonlyFieldChain(FieldValue field) =>
        IsReadonlyField(field.Field.Field)
        || (field.Receiver is AddressValue or UnboxAddressValue || types.Kind(field.Receiver.Type) == TypeKind.Struct) && IsReadonlyTarget(field.Receiver);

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
        var copy = Temp(type, addressed: true);
        il.Emit(OpCodes.Stloc, copy);
        il.Emit(OpCodes.Ldloca, copy);
    }
}

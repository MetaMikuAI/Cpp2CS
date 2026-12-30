using Cpp2CS.Ir;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>值的 CIL 写法：每种值一处。求值栈上的整数只有 32 位与 64 位，运算之后按值的位宽与符号规范化。</summary>
internal sealed partial class CilBodyWriter
{
    private void Value(ManagedValue value)
    {
        switch (value)
        {
            case ArgumentValue a:
                if (a.Index == -1) il.Emit(OpCodes.Ldarg_0);
                else il.Emit(OpCodes.Ldarg, destination.Parameters[a.Index]);
                break;
            case LocalValue l: il.Emit(OpCodes.Ldloc, Local(l)); break;
            case AsyncResultValue result:
                if (result.Value is { } completed)
                {
                    // builder 内联后可能只剩寄存器整数类型；返回标记保留任务声明的符号与枚举类型。
                    var completedType = result.Type is DefinitionRef { Arguments: [var declared] }
                        && types.Kind(declared) == TypeKind.Int && types.Kind(completed.Type) == TypeKind.Int
                        && types.Bits(completed.Type) == types.Bits(declared)
                        ? declared : completed.Type;
                    Value(completed);
                    il.Emit(OpCodes.Call, Generic(Awaits().Result, result.Type, completedType));
                }
                else if (ManagedTypes.IsVoid(result.Type)) il.Emit(OpCodes.Call, Awaits().CompletedVoid);
                else il.Emit(OpCodes.Call, Generic(Awaits().Completed, result.Type));
                break;
            case HoleValue hole:
                il.Emit(OpCodes.Ldc_I8, unchecked((long)statementAddress));
                il.Emit(OpCodes.Call, new GenericInstanceMethod(Unrecovered().Value) { GenericArguments = { TypeReference(hole.Type) } });
                break;
            case ConstantValue c:
                if (c.Type is GenericParameterRef)
                {
                    EmitDefault(c.Type);
                }
                else if (ManagedTypes.IsReferenceType(c.Type)) il.Emit(OpCodes.Ldnull);
                else if (ManagedTypes.IsNativePointer(c.Type) || c.Type is ByRefRef)
                {
                    if (c.Bits == 0) { il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Conv_U); }
                    else { il.Emit(OpCodes.Ldc_I8, unchecked((long)c.Bits)); il.Emit(ManagedTypes.IsSigned(c.Type) ? OpCodes.Conv_I : OpCodes.Conv_U); }
                }
                // 非规范的 NaN 以整数位型输出再重解释，保留载荷。规范的静默 NaN（IL2CPP 对 float.NaN / double.NaN 的翻译，符号位不定）直接作为 NaN 常量，
                // 反编译为 float.NaN：NaN 的符号与载荷只有按位查看时才可区分
                else if (types.Kind(c.Type) == TypeKind.Float && (c.Bits & 0x7f800000) == 0x7f800000 && (c.Bits & 0x7fffff) != 0 && (c.Bits & 0x7fffffff) != 0x7fc00000)
                {
                    il.Emit(OpCodes.Ldc_I4, unchecked((int)c.Bits)); Reinterpret(types.UInt32, c.Type);
                }
                else if (types.Kind(c.Type) == TypeKind.Double && (c.Bits & 0x7ff0000000000000) == 0x7ff0000000000000 && (c.Bits & 0xfffffffffffff) != 0
                    && (c.Bits & 0x7fffffffffffffff) != 0x7ff8000000000000)
                {
                    il.Emit(OpCodes.Ldc_I8, unchecked((long)c.Bits)); Reinterpret(types.UInt64, c.Type);
                }
                else if (types.Kind(c.Type) == TypeKind.Float) il.Emit(OpCodes.Ldc_R4, BitConverter.Int32BitsToSingle(unchecked((int)c.Bits)));
                else if (types.Kind(c.Type) == TypeKind.Double) il.Emit(OpCodes.Ldc_R8, BitConverter.Int64BitsToDouble(unchecked((long)c.Bits)));
                else if (c.Width == 64) il.Emit(OpCodes.Ldc_I8, unchecked((long)c.Bits));
                else il.Emit(OpCodes.Ldc_I4, unchecked((int)c.Bits));
                break;
            case StringValue text: il.Emit(OpCodes.Ldstr, text.Text); break;
            case TypeHandleValue handle: il.Emit(OpCodes.Ldtoken, TypeReference(handle.Target)); break;
            case SizeOfValue size: il.Emit(OpCodes.Sizeof, TypeReference(size.Target)); break;
            case FieldHandleValue handle: il.Emit(OpCodes.Ldtoken, FieldReference(handle.Field)); break;
            case StaticCallValue call:
                var factory = Instruction.Create(OpCodes.Call, MethodReference(call.Method));
                il.Append(factory);
                if (call.Inlined) InlineCalls.Add(factory, call.Method);
                break;
            case MethodHandleValue handle: il.Emit(OpCodes.Ldtoken, MethodReference(handle.Method)); break;
            case BoxValue box: Value(box.Operand); il.Emit(OpCodes.Box, TypeReference(box.Boxed)); break;
            case UnboxAddressValue unbox: Value(unbox.Operand); il.Emit(OpCodes.Unbox, TypeReference(unbox.Target)); break;
            case UnboxValue unbox: Value(unbox.Operand); il.Emit(OpCodes.Unbox_Any, TypeReference(unbox.Target)); break;
            case IsInstValue test:
                ValueFor(test.Operand, types.Object);
                il.Emit(OpCodes.Isinst, TypeReference(test.Target));
                // isinst 的结果是对象引用；泛型参数局部需要恢复为 T 栈类型。
                if (test.BoxedType is null && test.Target is GenericParameterRef) il.Emit(OpCodes.Unbox_Any, TypeReference(test.Target));
                break;
            case CheckedCastValue cast:
                ValueFor(cast.Operand, types.Object);
                il.Emit(OpCodes.Castclass, TypeReference(cast.Target));
                if (cast.Target is GenericParameterRef) il.Emit(OpCodes.Unbox_Any, TypeReference(cast.Target));
                break;
            case NewObjectValue created:
                {
                    for (var i = 0; i < created.Arguments.Count; i++)
                        ValueFor(created.Arguments[i], i < created.Constructor.Method.Parameters.Count
                            ? created.Constructor.Concrete(created.Constructor.Method.Parameters[i].Type) : null);
                    var newobj = Instruction.Create(OpCodes.Newobj, MethodReference(created.Constructor));
                    il.Append(newobj);
                    if (created.Transparent) InlineCalls.Add(newobj, created.Constructor);
                    if (created.ProofBody is { } proof) symbols.Proofs.Add(newobj, (proof, created.Constructor));
                    break;
                }
            case DelegateValue delegated:
                EmitDelegate(delegated); break;
            case NewArrayValue array:
                Value(array.Length); il.Emit(OpCodes.Newarr, TypeReference(array.ArrayType.Element)); break;
            case NewMultiArrayValue array:
                foreach (var length in array.Lengths) Value(length);
                il.Emit(OpCodes.Newobj, ArrayMethod(array.ArrayType, ".ctor")); break;
            // ldlen 只用于一维向量；其他数组经 System.Array 的实例方法取总长度。
            case ArrayLengthValue { Array.Type: ArrayRef { IsVector: false } } length:
                Value(length.Array); il.Emit(OpCodes.Callvirt, ArrayInstanceMethod("get_Length", 0)); break;
            case ArrayLengthValue length:
                Value(length.Array); il.Emit(OpCodes.Ldlen); il.Emit(OpCodes.Conv_U4); break;
            case ArrayBoundValue bound:
                Value(bound.Array); il.Emit(OpCodes.Ldc_I4, bound.Dimension);
                il.Emit(OpCodes.Callvirt, ArrayInstanceMethod(bound.Lower ? "GetLowerBound" : "GetLength", 1)); break;
            case MultiArrayElementValue element:
                Value(element.Array); foreach (var index in element.Indices) Value(index);
                il.Emit(OpCodes.Call, ArrayMethod((ArrayRef)element.Array.Type, "Get")); break;
            case StringLengthValue length:
                Value(length.String);
                var stringLength = ((DefinitionRef)types.String).Definition.Methods.Single(m => m.Name == "get_Length" && !m.IsStatic && m.Parameters.Count == 0);
                il.Emit(OpCodes.Callvirt, MethodReference(new MethodRef(stringLength, [], [])));
                break;
            case ArrayElementValue element:
                Value(element.Array); ElementIndex(element.Index);
                if (PrimitiveArrayLoad(element.Type) is { } load) il.Emit(load);
                else il.Emit(OpCodes.Ldelem_Any, TypeReference(element.Type));
                break;
            case AddressValue a: Address(a.Target); break;
            case PinnedArrayValue pinned:
                PinArray(pinned); break;
            case ArrayDataValue data when UnsafeMethods.ArrayData(types, data.Element) is var (dataMethod, cast):
                Value(data.Array); il.Emit(OpCodes.Callvirt, MethodReference(dataMethod));
                if (cast is not null) il.Emit(OpCodes.Call, MethodReference(cast));
                break;
            case PointerOffsetValue pointer when UnsafeMethods.Offset(types, pointer) is var (offsetMethod, amount):
                // 偏移要加在原来的位置上：只读字段复制到临时局部再加，指到的是局部旁边的内存。
                ValueFor(pointer.Pointer, pointer.Pointer.Type, copyReadonly: false);
                Value(amount); if (amount.Width == 64) il.Emit(OpCodes.Conv_I);
                il.Emit(OpCodes.Call, MethodReference(offsetMethod));
                break;
            case PointerOffsetValue pointer:
                ValueFor(pointer.Pointer, pointer.Pointer.Type is ByRefRef || ManagedTypes.IsNativePointer(pointer.Pointer.Type) ? pointer.Pointer.Type : pointer.Type, copyReadonly: false);
                Value(pointer.Offset); il.Emit(OpCodes.Conv_I); il.Emit(OpCodes.Add);
                if (pointer.Pointer.Type is ByRefRef && ManagedTypes.IsNativePointer(pointer.Type)) ReferenceToPointer(pointer.Pointer.Type);
                break;
            // 读取存储位置上的整个结构体：直接 ldloc/ldarg/ldfld/ldsfld（不对只读静态字段取址）
            case IndirectValue { Address: AddressValue { Target: LocalValue or FieldValue or StaticFieldValue or ArgumentValue { Index: >= 0 } } location } i
                when location.Target.Type.Equals(i.Type):
                Value(location.Target); break;
            case IndirectValue i:
                if (i.Address.Type is ByRefRef actual && !actual.Element.Equals(i.Type)
                    && ReinterpretScalar(actual.Element) && ReinterpretScalar(i.Type)
                    && TryEmitBitRead(i.Address, actual.Element, i.Type)) break;
                ValueFor(i.Address, new ByRefRef(i.Type), accessed: true); il.Emit(OpCodes.Ldobj, TypeReference(i.Type)); break;
            case ComposedValue c: Compose(c); break;
            case FieldValue f:
                // 枚举的 value__ 是整个值的底层表示；以 ldobj 读取，避免 C# 泄漏不可访问的字段名。
                if (f.Field.Field is { Owner.IsEnum: true, Name: "value__" } && f.Receiver.Type is ByRefRef enumReference
                    && enumReference.Element.Equals(f.Field.DeclaringType))
                { Value(f.Receiver); il.Emit(OpCodes.Ldobj, TypeReference(enumReference.Element)); break; }
                // 值类型的访问器是实例方法：this 是该值的地址（ldloca/ldflda），不能先读出值。
                if (f.Accessor is { Method.Method.Owner.IsValueType: true } structGetter)
                {
                    // 访问器已证明等于这次字段读取，直接在变量上调用，不需要副本。
                    if (f.Receiver is LocalValue or ArgumentValue { Index: >= 0 } && f.Receiver.Type is not ByRefRef)
                    {
                        Address(f.Receiver);
                        AccessorCall(structGetter);
                        break;
                    }
                    Value(f.Receiver);
                    if (f.Receiver.Type is not ByRefRef)
                    {
                        var copy = Temp(f.Receiver.Type);
                        il.Emit(OpCodes.Stloc, copy);
                        il.Emit(OpCodes.Ldloca, copy);
                    }
                    AccessorCall(structGetter);
                    break;
                }
                FieldReceiver(f, f.Receiver is AddressValue address ? address.Target : f.Receiver);
                if (f.Accessor is { } getter) AccessorCall(getter); else il.Emit(OpCodes.Ldfld, FieldReference(f.Field)); break;
            case StaticFieldValue f:
                if (f.Accessor is { } staticGetter) AccessorCall(staticGetter); else il.Emit(OpCodes.Ldsfld, FieldReference(f.Field)); break;
            case BinaryValue when UnsafeMethods.Sum(value) is { } sum: Value(sum); break;
            case BinaryValue b: Binary(b); break;
            // 浮点的绝对值、平方根与取整写成 System.Math 的调用（float 经 double 计算：这些运算对 float 的值结果精确，转回 float 不再舍入）
            case UnaryValue math when MathFunctions.Name(math.Op) is not null:
                MathCall(math); break;
            case UnaryValue { Op: UnOp.Bswap } u:
                Integer(u.Operand, false);
                NativeArithmetic.ByteSwap(il, u.Width, name => TypeReference(types.Corlib(name)));
                Normalize(u); break;
            case UnaryValue u:
                if (u.Op == UnOp.FNeg) Floating(u.Operand); else Integer(u.Operand, false);
                il.Emit(CilOperators.Unary(u.Op) ?? throw new NotSupportedException(u.Op.ToString()));
                Normalize(u); break;
            case ConversionValue { Type: GenericParameterRef { NativeScalar: not null } } copy:
                Value(copy.Operand); break;
            case ConversionValue c: Conversion(c); break;
            case ComparisonValue c: Comparison(c); break;
            case ChoiceValue c:
                var no = Instruction.Create(OpCodes.Nop);
                var end = Instruction.Create(OpCodes.Nop);
                Value(c.Condition); il.Emit(OpCodes.Brfalse, no);
                ValueFor(c.True, c.Type); il.Emit(OpCodes.Br, end);
                il.Append(no); ValueFor(c.False, c.Type); il.Append(end); break;
            case BooleanValue b:
                var shortCircuit = Instruction.Create(OpCodes.Nop);
                var done = Instruction.Create(OpCodes.Nop);
                Value(b.Left); il.Emit(b.IsAnd ? OpCodes.Brfalse : OpCodes.Brtrue, shortCircuit);
                Value(b.Right); il.Emit(OpCodes.Br, done);
                il.Append(shortCircuit); il.Emit(OpCodes.Ldc_I4, b.IsAnd ? 0 : 1); il.Append(done); break;
            case NegatedValue n: Value(n.Operand); Invert(); break;
            default: throw new NotSupportedException(value.ToString());
        }
    }

    /// <summary>字段的接收者。T 约束到一个类时，那个类的字段从装箱的结果里取，和源码编译器写的一样：T 是引用，装箱还是它自己。</summary>
    private void FieldReceiver(FieldValue field, ManagedValue receiver)
    {
        Value(receiver);
        if (receiver.Type is GenericParameterRef parameter && ManagedTypes.IsReferenceType(field.Field.DeclaringType)) il.Emit(OpCodes.Box, TypeReference(parameter));
    }

    private void Binary(BinaryValue b)
    {
        if (CilOperators.NativeArithmetic(b.Op))
        {
            if (b.Op is BinOp.FMin or BinOp.FMax or BinOp.FMinNumber or BinOp.FMaxNumber) { Floating(b.Left); Floating(b.Right); }
            else { Integer(b.Left, b.Op is BinOp.SDiv or BinOp.SRem or BinOp.MulHighS); Integer(b.Right, b.Op is BinOp.SDiv or BinOp.SRem or BinOp.MulHighS); }
            NativeArithmetic.Emit(il, b.Op, b.Width, name => TypeReference(types.Corlib(name)), name => MethodReference(
                types.CorlibMethod("System.BitConverter", name, name switch
                {
                    "SingleToInt32Bits" => types.Single,
                    "DoubleToInt64Bits" => types.Double,
                    "Int32BitsToSingle" => types.Int32,
                    _ => types.Int64,
                }) ?? throw new NotSupportedException($"核心库缺少 BitConverter.{name}")),
                rightConstant: b.Right is ConstantValue constant ? constant.Bits : null);
            Normalize(b);
            return;
        }
        if (b.Op is BinOp.Add or BinOp.Sub && (b.Left.Type is ByRefRef || b.Right.Type is ByRefRef))
        {
            if (b.Op == BinOp.Sub && b.Left.Type is ByRefRef && b.Right.Type is ByRefRef)
            {
                Value(b.Left); Value(b.Right); il.Emit(OpCodes.Sub);
                if (b.Type is not ByRefRef) Normalize(b);
                return;
            }
            if (b.Left.Type is ByRefRef && b.Right.Type is not ByRefRef)
            {
                // 结果当指针或整数用时，先转成指针再加：引用上的加法过不了 ILVerify。
                Value(b.Left);
                if (b.Type is not ByRefRef) ReferenceToPointer(b.Left.Type);
                Integer(b.Right, true); il.Emit(OpCodes.Conv_I);
                il.Emit(b.Op == BinOp.Add ? OpCodes.Add : OpCodes.Sub);
                if (b.Type is not ByRefRef) Normalize(b);
                return;
            }
            if (b.Op == BinOp.Add && b.Right.Type is ByRefRef && b.Left.Type is not ByRefRef)
            {
                Integer(b.Left, true); il.Emit(OpCodes.Conv_I);
                Value(b.Right);
                if (b.Type is not ByRefRef) ReferenceToPointer(b.Right.Type);
                il.Emit(OpCodes.Add);
                if (b.Type is not ByRefRef) Normalize(b);
                return;
            }
        }
        if (types.Kind(b.Type) is TypeKind.Float or TypeKind.Double) { Floating(b.Left); Floating(b.Right); }
        else
        {
            Integer(b.Left, b.Op == BinOp.AShr);
            Integer(b.Right, false);
            if (b.Op is BinOp.Shl or BinOp.LShr or BinOp.AShr)
            {
                // ARM64 的移位量按位宽取模；CIL 的移位量超出位宽时结果未定义
                il.Emit(OpCodes.Conv_I4); il.Emit(OpCodes.Ldc_I4, b.Width - 1); il.Emit(OpCodes.And);
            }
        }
        il.Emit(CilOperators.Binary(b.Op) ?? throw new NotSupportedException(b.Op.ToString()));
        Normalize(b);
    }

    private void Conversion(ConversionValue c)
    {
        switch (c.Kind)
        {
            case ConvKind.Bitcast:
                Value(c.Operand); Reinterpret(c.Operand.Type, c.Type); break;
            case ConvKind.SignExtend:
                if (c.Operand.Type is ByRefRef && ManagedTypes.IsNativePointer(c.Type))
                { Value(c.Operand); il.Emit(OpCodes.Conv_I); break; }
                Integer(c.Operand, true);
                if (ManagedTypes.IsNativePointer(c.Type)) il.Emit(OpCodes.Conv_I); else IntegerWidth(c.Width, true);
                break;
            case ConvKind.ZeroExtend or ConvKind.Truncate:
                if (c.Operand.Type is ByRefRef && ManagedTypes.IsNativePointer(c.Type))
                { Value(c.Operand); ReferenceToPointer(c.Operand.Type); break; }
                Integer(c.Operand, false);
                if (ManagedTypes.IsNativePointer(c.Type)) il.Emit(OpCodes.Conv_U); else IntegerWidth(c.Width, false);
                break;
            case ConvKind.SIntToFloat or ConvKind.UIntToFloat:
                Integer(c.Operand, c.Kind == ConvKind.SIntToFloat);
                if (c.Kind == ConvKind.UIntToFloat) il.Emit(OpCodes.Conv_R_Un);
                il.Emit(c.Width == 32 ? OpCodes.Conv_R4 : OpCodes.Conv_R8); break;
            case ConvKind.FloatToFloat:
                Floating(c.Operand); il.Emit(c.Width == 32 ? OpCodes.Conv_R4 : OpCodes.Conv_R8); break;
            case ConvKind.FloatToSInt or ConvKind.FloatToUInt:
                Floating(c.Operand);
                NativeArithmetic.FloatToInteger(il, c.Operand.Width, c.Width, c.Kind == ConvKind.FloatToSInt,
                    c.FloatOverflow, name => TypeReference(types.Corlib(name))); break;
            default: throw new NotSupportedException(c.Kind.ToString());
        }
    }

    private void PinArray(PinnedArrayValue pinned)
    {
        var local = pinnedArrays[pinned];
        var pointer = Temp(pinned.Type);
        var empty = Instruction.Create(OpCodes.Ldc_I4_0);
        var address = Instruction.Create(OpCodes.Ldloc, local);
        var done = Instruction.Create(OpCodes.Nop);
        Value(pinned.Array); il.Emit(OpCodes.Dup); il.Emit(OpCodes.Stloc, local); il.Emit(OpCodes.Brfalse, empty);
        il.Emit(OpCodes.Ldloc, local); il.Emit(OpCodes.Ldlen); il.Emit(OpCodes.Conv_I4); il.Emit(OpCodes.Brtrue, address);
        il.Append(empty); il.Emit(OpCodes.Conv_U); il.Emit(OpCodes.Stloc, pointer); il.Emit(OpCodes.Br, done);
        il.Append(address); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ldelema, TypeReference(pinned.ArrayType.Element));
        ReferenceToPointer(new ByRefRef(pinned.ArrayType.Element)); il.Emit(OpCodes.Stloc, pointer);
        il.Append(done); il.Emit(OpCodes.Ldloc, pointer);
    }

    private void ClearPinnedArrays()
    {
        foreach (var local in pinnedArrays.Values) { il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Stloc, local); }
    }

    /// <summary>T 装箱后的引用；零就是 null。写成装箱的 default(T) 时，值类型的实例每判一次空就多分配两个对象。</summary>
    private void Held(ManagedValue value)
    {
        if (value is ConstantValue { Bits: 0, Type: GenericParameterRef }) il.Emit(OpCodes.Ldnull);
        else ValueFor(value, types.Object);
    }

    private void Comparison(ComparisonValue c)
    {
        if (c.Condition is Cond.FOrdered or Cond.FUnordered or Cond.FNe or Cond.FUeq)
        {
            // 两个操作数只求值一次；无序比较在任一操作数为 NaN 时成立。
            var left = Temp(c.Left.Width == 32 ? types.Single : types.Double);
            var right = Temp(c.Right.Width == 32 ? types.Single : types.Double);
            Floating(c.Left); il.Emit(OpCodes.Stloc, left);
            Floating(c.Right); il.Emit(OpCodes.Stloc, right);
            var orderedInequality = c.Condition is Cond.FNe or Cond.FUeq;
            il.Emit(OpCodes.Ldloc, left); il.Emit(OpCodes.Ldloc, right);
            il.Emit(orderedInequality ? OpCodes.Clt : OpCodes.Clt_Un);
            il.Emit(OpCodes.Ldloc, left); il.Emit(OpCodes.Ldloc, right);
            il.Emit(orderedInequality ? OpCodes.Cgt : OpCodes.Cgt_Un);
            il.Emit(orderedInequality ? OpCodes.Or : OpCodes.And);
            if (c.Condition is Cond.FOrdered or Cond.FUeq) Invert();
            return;
        }
        var floating = c.Condition is Cond.FEq or Cond.FUne or Cond.FLt or Cond.FLe or Cond.FGt or Cond.FGe or Cond.FUlt or Cond.FUle or Cond.FUgt or Cond.FUge;
        if (c.Condition is Cond.Eq or Cond.Ne && (c.Left.Type is GenericParameterRef || c.Right.Type is GenericParameterRef))
        {
            // 引用共享的代码里 T 与零、T 与 T 的比较是对象引用的比较：装箱后比较。值类型的实例不会为空，与 default(T) 比较会把全零的值当成空。
            // 只有原生实例就是标量时才按值比较。
            var leftGeneric = c.Left.Type is GenericParameterRef { NativeScalar: not null } leftScalar ? leftScalar : null;
            var rightGeneric = c.Right.Type is GenericParameterRef { NativeScalar: not null } rightScalar ? rightScalar : null;
            TypeRef? common = null;
            if (leftGeneric is not null && (c.Right is ConstantValue { Bits: 0 } || c.Right.Type is GenericParameterRef equalLeft && equalLeft.Equals(leftGeneric)))
                common = leftGeneric;
            if (rightGeneric is not null && (c.Left is ConstantValue { Bits: 0 } || c.Left.Type is GenericParameterRef equalRight && equalRight.Equals(rightGeneric)))
                common ??= rightGeneric;
            if (common is not null)
            {
                ValueFor(c.Left, common);
                ValueFor(c.Right, common);
            }
            else
            {
                Held(c.Left);
                Held(c.Right);
            }
            il.Emit(OpCodes.Ceq);
            if (c.Condition == Cond.Ne) Invert();
            return;
        }
        var byRefCompare = false;
        if (c.Left.Type is ByRefRef || c.Right.Type is ByRefRef)
        {
            if (c.Left.Type is ByRefRef && c.Right.Type is ByRefRef)
            {
                Value(c.Left); Value(c.Right);
                byRefCompare = true;
            }
            else if (c.Condition is Cond.Eq or Cond.Ne && (c.Left.Type is ByRefRef && c.Right is ConstantValue { Bits: 0 }
                || c.Right.Type is ByRefRef && c.Left is ConstantValue { Bits: 0 }))
            {
                void NullRefOperand(ManagedValue v) { if (v is ConstantValue { Bits: 0 }) { il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Conv_U); } else Value(v); }
                NullRefOperand(c.Left); NullRefOperand(c.Right);
                byRefCompare = true;
            }
            else
            {
                var signed = c.Condition is Cond.Slt or Cond.Sle or Cond.Sgt or Cond.Sge;
                void PtrOperand(ManagedValue v)
                {
                    if (v.Type is ByRefRef) { Value(v); ReferenceToPointer(v.Type); }
                    else { Integer(v, signed); il.Emit(signed ? OpCodes.Conv_I : OpCodes.Conv_U); }
                }
                PtrOperand(c.Left); PtrOperand(c.Right);
            }
        }
        else if (ManagedTypes.IsReferenceType(c.Left.Type) || ManagedTypes.IsReferenceType(c.Right.Type))
        {
            ValueFor(c.Left, types.Object);
            ValueFor(c.Right, types.Object);
        }
        else if (floating) { Floating(c.Left); Floating(c.Right); }
        else
        {
            var signed = c.Condition is Cond.Slt or Cond.Sle or Cond.Sgt or Cond.Sge;
            void Operand(ManagedValue value)
            {
                // 32 位整数已在 int32 栈上；比较符号由 clt/cgt 指令决定。反编译器追踪状态局部时不认它上面的转换。
                if (value.Width == 32 && types.Kind(value.Type) == TypeKind.Int && (c.Condition is Cond.Eq or Cond.Ne
                    || (signed || policy == EmissionPolicy.Source) && types.Bits(value.Type) == 32)) Value(value);
                else Integer(value, signed);
            }
            Operand(c.Left); Operand(c.Right);
        }
        il.Emit((byRefCompare ? c.Condition switch
        {
            Cond.Slt => Cond.Ult, Cond.Sle => Cond.Ule, Cond.Sgt => Cond.Ugt, Cond.Sge => Cond.Uge, var other => other,
        } : c.Condition) switch
        {
            Cond.Eq or Cond.Ne or Cond.FEq or Cond.FUne => OpCodes.Ceq,
            Cond.Slt or Cond.Sge or Cond.FLt or Cond.FUge => OpCodes.Clt,
            Cond.Sgt or Cond.Sle or Cond.FGt or Cond.FUle => OpCodes.Cgt,
            Cond.Ult or Cond.Uge or Cond.FUlt or Cond.FGe => OpCodes.Clt_Un,
            Cond.Ugt or Cond.Ule or Cond.FUgt or Cond.FLe => OpCodes.Cgt_Un,
            _ => throw new NotSupportedException(c.Condition.ToString()),
        });
        if (c.Condition is Cond.Ne or Cond.Sle or Cond.Sge or Cond.Ule or Cond.Uge or Cond.FUne or Cond.FLe or Cond.FGe or Cond.FUle or Cond.FUge) Invert();
    }

    private void Integer(ManagedValue value, bool signed)
    {
        Value(value);
        if (value.Type is ByRefRef) ReferenceToPointer(value.Type);
        else if (types.Kind(value.Type) is TypeKind.Float or TypeKind.Double) Reinterpret(value.Type, types.Integer(value.Width, signed));
        IntegerWidth(value.Width, signed);
    }

    private void Floating(ManagedValue value)
    {
        Value(value);
        if (types.Kind(value.Type) is not (TypeKind.Float or TypeKind.Double))
            Reinterpret(value.Type, value.Width == 32 ? types.Single : types.Double);
    }

    private bool ReinterpretScalar(TypeRef type) =>
        types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double;

    /// <summary>标量按目标类型重读，写法见 <see cref="BitConversions.Choose"/>。读取时的地址已按原元素类型给出，不经只读字段的防御性副本。</summary>
    private bool TryEmitBitRead(ManagedValue address, TypeRef from, TypeRef to)
    {
        if (BitConversions.Choose(types, methodContext.Method.Owner, from, to) is not var (conversion, byReference)) return false;
        if (byReference) Value(address);
        else
        {
            ValueFor(address, new ByRefRef(from));
            il.Emit(OpCodes.Ldobj, TypeReference(from));
        }
        il.Emit(OpCodes.Call, MethodReference(conversion));
        if (byReference) il.Emit(OpCodes.Ldobj, TypeReference(to));
        return true;
    }

    private void Reinterpret(TypeRef from, TypeRef to)
    {
        if (ManagedTypes.IsNativePointer(to) && (ManagedTypes.IsNativePointer(from) || from is ByRefRef || types.Kind(from) == TypeKind.Int))
        {
            if (from is ByRefRef) ReferenceToPointer(from);
            else il.Emit(ManagedTypes.IsSigned(to) ? OpCodes.Conv_I : OpCodes.Conv_U);
            return;
        }
        if (ManagedTypes.IsNativePointer(from) && types.Kind(to) == TypeKind.Int)
        {
            IntegerWidth(types.Bits(to), ManagedTypes.IsSigned(to));
            return;
        }
        var fromFloat = types.Kind(from) is TypeKind.Float or TypeKind.Double;
        var toFloat = types.Kind(to) is TypeKind.Float or TypeKind.Double;
        if (fromFloat == toFloat) return;
        var (conversion, byReference) = BitConversions.Choose(types, methodContext.Method.Owner, from, to) ?? throw new NotSupportedException($"缺少同宽位重解释: {from} → {to}");
        if (byReference)
        {
            var temporary = Temp(from);
            il.Emit(OpCodes.Stloc, temporary);
            il.Emit(OpCodes.Ldloca, temporary);
        }
        il.Emit(OpCodes.Call, MethodReference(conversion));
        if (byReference) il.Emit(OpCodes.Ldobj, TypeReference(to));
    }

    private void Normalize(ManagedValue value)
    {
        if (value.Type is ByRefRef) return;
        if (types.Kind(value.Type) is TypeKind.Float or TypeKind.Double) il.Emit(value.Width == 32 ? OpCodes.Conv_R4 : OpCodes.Conv_R8);
        else if (ManagedTypes.IsNativePointer(value.Type)) il.Emit(ManagedTypes.IsSigned(value.Type) ? OpCodes.Conv_I : OpCodes.Conv_U);
        else IntegerWidth(value.Width, ManagedTypes.IsSigned(value.Type));
    }

    private void IntegerWidth(int width, bool signed)
    {
        if (width == 1) { il.Emit(OpCodes.Conv_I4); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.And); return; }
        il.Emit((width, signed) switch
        {
            (8, true) => OpCodes.Conv_I1,
            (8, false) => OpCodes.Conv_U1,
            (16, true) => OpCodes.Conv_I2,
            (16, false) => OpCodes.Conv_U2,
            (32, true) => OpCodes.Conv_I4,
            (32, false) => OpCodes.Conv_U4,
            (64, true) => OpCodes.Conv_I8,
            (64, false) => OpCodes.Conv_U8,
            _ => throw new NotSupportedException($"整数宽度 {width}"),
        });
    }

    private void Invert() { il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ceq); }

    /// <summary>多维数组类型由运行时提供的方法（ECMA-335 II.14.2）：.ctor 与 Get、Address 取各维 int32 下标，Set 再取元素值。</summary>
    private MethodReference ArrayMethod(ArrayRef array, string name)
    {
        var element = TypeReference(array.Element);
        TypeReference returned = name switch { ".ctor" or "Set" => TypeReference(types.Corlib("System.Void")), "Address" => new ByReferenceType(element), _ => element };
        var method = new MethodReference(name, returned, TypeReference(array)) { HasThis = true };
        for (var i = 0; i < array.Rank; i++) method.Parameters.Add(new ParameterDefinition(TypeReference(types.Int32)));
        if (name == "Set") method.Parameters.Add(new ParameterDefinition(element));
        return method;
    }

    private static OpCode? PrimitiveArrayLoad(TypeRef element) => ManagedTypes.PrimitiveName(element) switch
    {
        "Boolean" or "Byte" => OpCodes.Ldelem_U1,
        "SByte" => OpCodes.Ldelem_I1,
        "Int16" => OpCodes.Ldelem_I2,
        "Char" or "UInt16" => OpCodes.Ldelem_U2,
        _ => null,
    };

    private static OpCode? PrimitiveArrayStore(TypeRef element) => ManagedTypes.PrimitiveName(element) switch
    {
        "Boolean" or "SByte" or "Byte" => OpCodes.Stelem_I1,
        "Char" or "Int16" or "UInt16" => OpCodes.Stelem_I2,
        _ => null,
    };

    private MethodReference ArrayInstanceMethod(string name, int parameters)
    {
        var array = types.CorlibDefinition("System.Array") ?? throw new InvalidOperationException("corlib 没有 System.Array");
        return MethodReference(new MethodRef(array.Methods.Single(m => m.Name == name && !m.IsStatic && m.Parameters.Count == parameters), [], []));
    }
}

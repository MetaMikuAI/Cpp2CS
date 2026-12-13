using Cpp2CS.Ir;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>值的 CIL 写法：每种值一处。求值栈上的整数只有 32 位与 64 位，运算之后按值的位宽与符号规范化。</summary>
internal sealed partial class CilBodyWriter
{
    private bool MarkerArgument(TypeRef type) => type is not (ByRefRef or PointerRef)
        && ManagedAccess.Type(types, methodContext.Method.Owner, type)
        && type is not DefinitionRef { Definition: { Assembly: "mscorlib.dll", FullName: "System.TypedReference" or "System.ArgIterator" or "System.RuntimeArgumentHandle" } }
        && !(type is DefinitionRef d && d.Definition.CustomAttributes.Any(a =>
            a.Constructor.Owner.FullName == "System.Runtime.CompilerServices.IsByRefLikeAttribute"));

    private void Discard(ManagedValue value)
    {
        Value(value);
        if (!ManagedTypes.IsVoid(value.Type)) il.Emit(OpCodes.Pop);
    }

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
                foreach (var input in hole.Inputs) Discard(input);
                il.Emit(OpCodes.Ldc_I8, unchecked((long)(hole.Address ?? statementAddress)));
                if (hole.Type is ByRefRef byRef && MarkerArgument(byRef.Element))
                    il.Emit(OpCodes.Call, Generic(Unrecovered().Ref, byRef.Element));
                else if (MarkerArgument(hole.Type))
                    il.Emit(OpCodes.Call, Generic(Unrecovered().Value, hole.Type));
                else
                {
                    // At 总会抛出。保留原求值点，用实际类型的局部描述后续指令的栈形状。
                    il.Emit(OpCodes.Call, Unrecovered().At);
                    il.Emit(OpCodes.Ldloc, Temp(hole.Type));
                }
                break;
            case ConstantValue c:
                if (c.Type is GenericParameterRef { IsReferenceConstrained: false })
                {
                    var zero = Temp(c.Type);
                    il.Emit(OpCodes.Ldloca, zero); il.Emit(OpCodes.Initobj, TypeReference(c.Type)); il.Emit(OpCodes.Ldloc, zero);
                }
                else if (ManagedTypes.IsReferenceType(c.Type)) il.Emit(OpCodes.Ldnull);
                // .locals init 将专用的 T& 局部置零；ldloc 在求值栈上保留托管指针类型。
                else if (c.Type is ByRefRef) il.Emit(OpCodes.Ldloc, Temp(c.Type));
                else if (ManagedTypes.IsNativePointer(c.Type))
                {
                    il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Conv_U);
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
                Value(test.Operand);
                if (test.Operand.Type is GenericParameterRef { IsReferenceConstrained: false }) il.Emit(OpCodes.Box, TypeReference(test.Operand.Type));
                il.Emit(OpCodes.Isinst, TypeReference(test.Target));
                // isinst 的结果是对象引用；开放泛型局部需要恢复为 !T 栈类型。
                if (test.BoxedType is null && test.Target is GenericParameterRef { IsReferenceConstrained: false }) il.Emit(OpCodes.Unbox_Any, TypeReference(test.Target));
                break;
            case CheckedCastValue cast:
                Value(cast.Operand); il.Emit(OpCodes.Castclass, TypeReference(cast.Target)); break;
            case NewObjectValue created:
                {
                    foreach (var argument in created.Arguments) Value(argument);
                    var newobj = Instruction.Create(OpCodes.Newobj, MethodReference(created.Constructor));
                    il.Append(newobj);
                    if (created.Transparent) InlineCalls.Add(newobj, created.Constructor);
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
                Value(length.Array); il.Emit(OpCodes.Ldlen); il.Emit(length.Width == 64 ? OpCodes.Conv_U8 : OpCodes.Conv_U4); break;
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
                ArrayElement(element); break;
            case AddressValue a: Address(a.Target); break;
            case PinnedArrayValue pinned:
                PinArray(pinned); break;
            case PointerOffsetValue pointer:
                Value(pointer.Pointer); Value(pointer.Offset); il.Emit(OpCodes.Conv_I); il.Emit(OpCodes.Add); break;
            // 读取存储位置上的整个结构体：直接 ldloc/ldarg/ldfld/ldsfld（不对只读静态字段取址）
            case IndirectValue i when i.DirectRead(i.Address) is { } storage:
                Value(storage); break;
            case IndirectValue i: Value(i.Address); il.Emit(OpCodes.Ldobj, TypeReference(i.Type)); break;
            case ComposedValue c: Compose(c); break;
            case FieldValue f:
                // 枚举的 value__ 是整个值的底层表示；以 ldobj 读取，避免 C# 泄漏不可访问的字段名。
                if (f.Field.Field is { Owner.IsEnum: true, Name: "value__" } && f.Receiver.Type is ByRefRef enumReference
                    && enumReference.Element.Equals(f.Field.DeclaringType))
                { Value(f.Receiver); il.Emit(OpCodes.Ldobj, TypeReference(enumReference.Element)); break; }
                // 值类型的访问器是实例方法：this 是该值的地址（ldloca/ldflda），不能先读出值。
                if (f.Accessor is { Method.Method.Owner.IsValueType: true } structGetter)
                {
                    var input = FieldAccessor.StructReceiver(f.Receiver);
                    Value(input);
                    if (input.Type is not ByRefRef)
                    {
                        var copy = Temp(input.Type);
                        il.Emit(OpCodes.Stloc, copy);
                        il.Emit(OpCodes.Ldloca, copy);
                    }
                    AccessorCall(structGetter);
                    break;
                }
                var fieldReceiver = f.Receiver is AddressValue address ? address.Target : f.Receiver;
                // 内层字段只读取叶子的存储宽度；作为值返回的结构体仍从它的快照取字段。
                if (f.Accessor is null && (types.Kind(fieldReceiver.Type) == TypeKind.Struct
                        || fieldReceiver.Type is DefinitionRef { Definition.IsValueType: true })
                    && BodyValidation.Addressable(types, fieldReceiver))
                    Address(fieldReceiver);
                else Value(fieldReceiver);
                if (f.Accessor is { } getter) AccessorCall(getter); else il.Emit(OpCodes.Ldfld, FieldReference(f.Field)); break;
            case StaticFieldValue f:
                if (f.Accessor is { } staticGetter) AccessorCall(staticGetter); else il.Emit(OpCodes.Ldsfld, FieldReference(f.Field)); break;
            case BinaryValue b: Binary(b); break;
            case UnaryValue swap when CilOperators.ByteSwap(types, swap):
                ReverseBytes(swap); break;
            // 浮点的绝对值、平方根与取整写成 System.Math 的调用（float 经 double 计算：这些运算对 float 的值结果精确，转回 float 不再舍入）
            case UnaryValue math when InstructionIntrinsics.MathName(math.Op) is not null:
                MathCall(math); break;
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
                Value(c.True); il.Emit(OpCodes.Br, end);
                il.Append(no); Value(c.False); il.Append(end); break;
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

    private void ReverseBytes(UnaryValue value)
    {
        var input = Temp(types.Integer(value.Width, signed: false));
        Integer(value.Operand, false);
        // 先交换相邻字节，再交换相邻的 16 位、32 位组。最后一轮的移位自然丢弃另一半。
        for (var shift = 8; shift < value.Width; shift *= 2)
        {
            void LowHalf()
            {
                if (shift * 2 == value.Width) return;
                var mask = shift == 8 ? 0x00ff00ff00ff00ffL : 0x0000ffff0000ffffL;
                if (value.Width == 32) il.Emit(OpCodes.Ldc_I4, unchecked((int)mask));
                else il.Emit(OpCodes.Ldc_I8, mask);
                il.Emit(OpCodes.And);
            }
            il.Emit(OpCodes.Stloc, input);
            il.Emit(OpCodes.Ldloc, input); LowHalf(); il.Emit(OpCodes.Ldc_I4, shift); il.Emit(OpCodes.Shl);
            il.Emit(OpCodes.Ldloc, input); il.Emit(OpCodes.Ldc_I4, shift); il.Emit(OpCodes.Shr_Un); LowHalf();
            il.Emit(OpCodes.Or);
        }
        Normalize(value);
    }

    private void Binary(BinaryValue b)
    {
        if (CilOperators.RotateRight(types, b))
        {
            // 两个操作数各求值一次；互补的两个计数均对原生位宽取模，零计数也成立。
            var input = Temp(types.Integer(b.Width, false));
            var count = Temp(types.Int32);
            Integer(b.Left, false); il.Emit(OpCodes.Stloc, input);
            Integer(b.Right, false); MaskShiftCount(b.Width); il.Emit(OpCodes.Stloc, count);
            il.Emit(OpCodes.Ldloc, input); il.Emit(OpCodes.Ldloc, count); il.Emit(OpCodes.Shr_Un);
            il.Emit(OpCodes.Ldloc, input); il.Emit(OpCodes.Ldloc, count); il.Emit(OpCodes.Neg); MaskShiftCount(b.Width); il.Emit(OpCodes.Shl);
            il.Emit(OpCodes.Or); Normalize(b);
            return;
        }
        if (CilOperators.NativeArithmetic(b.Op))
        {
            if (b.Op is BinOp.FMin or BinOp.FMax or BinOp.FMinNumber or BinOp.FMaxNumber) { Floating(b.Left); Floating(b.Right); }
            else { Integer(b.Left, b.Op is BinOp.SDiv or BinOp.SRem); Integer(b.Right, b.Op is BinOp.SDiv or BinOp.SRem); }
            NativeArithmetic.Emit(il, b.Op, b.Width, name => TypeReference(types.Corlib(name)),
                rightConstant: b.Right is ConstantValue constant ? constant.Bits : null, canCallBitConverter: canCallBitConverter);
            Normalize(b);
            return;
        }
        if (types.Kind(b.Type) is TypeKind.Float or TypeKind.Double) { Floating(b.Left); Floating(b.Right); }
        else
        {
            Integer(b.Left, b.Op == BinOp.AShr);
            Integer(b.Right, false);
            if (b.Op is BinOp.Shl or BinOp.LShr or BinOp.AShr)
            {
                // ARM64 的移位量按位宽取模；CIL 的移位量超出位宽时结果未定义
                MaskShiftCount(b.Width);
            }
        }
        il.Emit(CilOperators.Binary(b.Op) ?? throw new NotSupportedException(b.Op.ToString()));
        Normalize(b);
    }

    private void MaskShiftCount(int width)
    {
        il.Emit(OpCodes.Conv_I4); il.Emit(OpCodes.Ldc_I4, width - 1); il.Emit(OpCodes.And);
    }

    private void Conversion(ConversionValue c)
    {
        switch (c.Kind)
        {
            case ConvKind.Bitcast:
                Value(c.Operand); Reinterpret(c.Operand.Type, c.Type); break;
            case ConvKind.SignExtend:
                Integer(c.Operand, true); IntegerWidth(c.Width, true); break;
            case ConvKind.ZeroExtend or ConvKind.Truncate:
                Integer(c.Operand, false); IntegerWidth(c.Width, false); break;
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
        il.Emit(OpCodes.Conv_U); il.Emit(OpCodes.Stloc, pointer);
        il.Append(done); il.Emit(OpCodes.Ldloc, pointer);
    }

    private void ClearPinnedArrays()
    {
        foreach (var local in pinnedArrays.Values) { il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Stloc, local); }
    }

    private void Comparison(ComparisonValue c)
    {
        if (c.Condition is Cond.FOrdered or Cond.FUnordered or Cond.FNe)
        {
            // 两个操作数只求值一次；无序比较在任一操作数为 NaN 时成立。
            var left = Temp(c.Left.Width == 32 ? types.Single : types.Double);
            var right = Temp(c.Right.Width == 32 ? types.Single : types.Double);
            Floating(c.Left); il.Emit(OpCodes.Stloc, left);
            Floating(c.Right); il.Emit(OpCodes.Stloc, right);
            il.Emit(OpCodes.Ldloc, left); il.Emit(OpCodes.Ldloc, right);
            il.Emit(c.Condition == Cond.FNe ? OpCodes.Clt : OpCodes.Clt_Un);
            il.Emit(OpCodes.Ldloc, left); il.Emit(OpCodes.Ldloc, right);
            il.Emit(c.Condition == Cond.FNe ? OpCodes.Cgt : OpCodes.Cgt_Un);
            il.Emit(c.Condition == Cond.FNe ? OpCodes.Or : OpCodes.And);
            if (c.Condition == Cond.FOrdered) Invert();
            return;
        }
        var floating = c.Condition is Cond.FEq or Cond.FUne or Cond.FLt or Cond.FLe or Cond.FGt or Cond.FGe or Cond.FUlt or Cond.FUle or Cond.FUgt or Cond.FUge;
        if (ManagedTypes.IsReferenceType(c.Left.Type) || ManagedTypes.IsReferenceType(c.Right.Type))
        {
            void Reference(ManagedValue operand)
            {
                if (operand is ConstantValue { Bits: 0 }) { il.Emit(OpCodes.Ldnull); return; }
                Value(operand);
                if (operand.Type is GenericParameterRef { IsReferenceConstrained: false }) il.Emit(OpCodes.Box, TypeReference(operand.Type));
            }
            Reference(c.Left); Reference(c.Right);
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
        il.Emit(c.Condition switch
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
        if (types.Kind(value.Type) is TypeKind.Float or TypeKind.Double) Reinterpret(value.Type, types.Integer(value.Width, signed));
        IntegerWidth(value.Width, signed);
    }

    private void Floating(ManagedValue value)
    {
        Value(value);
        if (types.Kind(value.Type) is not (TypeKind.Float or TypeKind.Double))
            Reinterpret(value.Type, value.Width == 32 ? types.Single : types.Double);
    }

    private void Reinterpret(TypeRef from, TypeRef to)
    {
        if ((ManagedTypes.IsNativePointer(from) || from is ByRefRef) && ManagedTypes.IsNativePointer(to))
        {
            il.Emit(ManagedTypes.IsSigned(to) ? OpCodes.Conv_I : OpCodes.Conv_U);
            return;
        }
        var fromFloat = types.Kind(from) is TypeKind.Float or TypeKind.Double;
        var toFloat = types.Kind(to) is TypeKind.Float or TypeKind.Double;
        if (fromFloat == toFloat) return;
        if (!BitConversions.Supports(types, from, to)) throw new NotSupportedException($"不支持的位重解释: {from} → {to}");
        var storage = Temp(from);
        il.Emit(OpCodes.Stloc, storage);
        BitConversions.LoadLocal(il, storage, types.Bits(from), toFloat, canCallBitConverter);
    }

    private void Normalize(ManagedValue value)
    {
        if (types.Kind(value.Type) is TypeKind.Float or TypeKind.Double) il.Emit(value.Width == 32 ? OpCodes.Conv_R4 : OpCodes.Conv_R8);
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
        var module = destination.Module;
        var element = TypeReference(array.Element);
        TypeReference returned = name switch { ".ctor" or "Set" => module.TypeSystem.Void, "Address" => new ByReferenceType(element), _ => element };
        var method = new MethodReference(name, returned, TypeReference(array)) { HasThis = true };
        for (var i = 0; i < array.Rank; i++) method.Parameters.Add(new ParameterDefinition(module.TypeSystem.Int32));
        if (name == "Set") method.Parameters.Add(new ParameterDefinition(element));
        return method;
    }

    private MethodReference ArrayInstanceMethod(string name, int parameters)
    {
        var array = types.CorlibDefinition("System.Array") ?? throw new InvalidOperationException("corlib 没有 System.Array");
        return MethodReference(new MethodRef(array.Methods.Single(m => m.Name == name && !m.IsStatic && m.Parameters.Count == parameters), [], []));
    }
}


namespace Cpp2CS.Managed;

/// <summary>
/// 托管方法体的类型代换：把一个泛型实例的方法体换成同一定义的另一个实例（如 Awaiter&lt;X&gt;.get_IsCompleted → Awaiter&lt;bool&gt;）。
/// 值、局部变量、字段与方法引用中的类型逐一代换；方法体的托管语义与类型实参无关时（字段按名访问、调用按方法身份），两者等价。
/// </summary>
public static class ManagedTypeMap
{
    /// <summary>把类型中出现的 from 结构地换成 to。</summary>
    public static TypeRef Replace(TypeRef type, TypeRef from, TypeRef to) => type.Equals(from) ? to : type switch
    {
        DefinitionRef d when d.Arguments.Count > 0 => d with { Arguments = d.Arguments.Select(a => Replace(a, from, to)).ToArray() },
        ArrayRef a => a with { Element = Replace(a.Element, from, to) },
        ByRefRef r => r with { Element = Replace(r.Element, from, to) },
        _ => type,
    };

    /// <summary>widthOf 给出代换后类型的值位宽（结构体为 0）；类型变化的值按它重算位宽。</summary>
    public static ManagedBody Map(ManagedBody body, Func<TypeRef, TypeRef> rename, Func<TypeRef, int>? widthOf = null)
        => Map(body, rename, widthOf, instantiate: false);

    /// <summary>只代入一次调用实参。保留访问器和间接访问，禁止在核对发布体时额外化简。</summary>
    internal static ManagedBody Instantiate(ManagedBody body, MethodRef call, ManagedTypes types) =>
        call.TypeArguments.Count == 0 && call.MethodArguments.Count == 0
            ? body : Map(body, call.Concrete, types.ValueWidth, instantiate: true, types.Object);

    /// <summary>别的泛型类型的实参里出现的 witness 换成类型形参：取自 witness 那个实例的方法体，分不清那里写的是 T 还是它。</summary>
    internal static ManagedBody Generalize(ManagedBody body, TypeRef witness, TypeRef parameter) =>
        Map(body, t => t is DefinitionRef { Arguments.Count: > 0 } ? Replace(t, witness, parameter) : t, null, instantiate: true);

    private static ManagedBody Map(ManagedBody body, Func<TypeRef, TypeRef> map, Func<TypeRef, int>? widthOf, bool instantiate, TypeRef? boxed = null)
    {
        int W(TypeRef before, TypeRef after, int width) => widthOf is not null && !before.Equals(after) ? widthOf(after) : width;
        FieldRef Field(FieldRef f) => f with { DeclaringType = map(f.DeclaringType) };
        MethodRef Method(MethodRef m) => m with { TypeArguments = m.TypeArguments.Select(map).ToArray(), MethodArguments = m.MethodArguments.Select(map).ToArray() };
        FieldAccessor? Accessor(FieldAccessor? a) => !instantiate || a is null ? null : a with
        {
            Method = Method(a.Method), Field = Field(a.Field), ValueType = map(a.ValueType),
            Width = W(a.ValueType, map(a.ValueType), a.Width)
        };
        LocalValue Local(LocalValue l) => l with { Type = map(l.Type), Width = W(l.Type, map(l.Type), l.Width) };
        // 类型形参的相等比较写成装箱后比较引用（不是标量实例时）：代入值类型后仍是装箱后比较，不是两个值的比较。
        ManagedValue Compared(ManagedValue operand, ComparisonValue comparison)
        {
            var mapped = Value(operand);
            if (boxed is null || comparison.Condition is not (Cpp2CS.Ir.Cond.Eq or Cpp2CS.Ir.Cond.Ne)
                || comparison.Left.Type is GenericParameterRef { NativeScalar: not null } || comparison.Right.Type is GenericParameterRef { NativeScalar: not null }
                || !new[] { comparison.Left, comparison.Right }.Any(o => o.Type is GenericParameterRef && map(o.Type) is DefinitionRef { Definition.IsValueType: true })) return mapped;
            return mapped switch
            {
                ConstantValue { Bits: 0 } => new ConstantValue(0, boxed, 64),
                { Type: DefinitionRef { Definition.IsValueType: true } } => new BoxValue(mapped, mapped.Type, boxed),
                _ => mapped,
            };
        }
        // 类型形参的值放在要引用的位置，写出时会装箱：代入值类型后写明。
        ManagedValue Held(ManagedValue operand, TypeRef? expected) => Value(operand) is var mapped && boxed is not null && operand.Type is GenericParameterRef && mapped.Type is DefinitionRef { Definition.IsValueType: true }
            && expected is not null && ManagedTypes.IsReferenceType(expected) ? new BoxValue(mapped, mapped.Type, boxed) : mapped;
        ManagedValue[] Passed(MethodRef callee, IReadOnlyList<ManagedValue> arguments) => arguments.Select((a, i) => Held(a, i < callee.Method.Parameters.Count ? callee.Concrete(callee.Method.Parameters[i].Type) : null)).ToArray();
        ManagedValue Value(ManagedValue value) => value switch
        {
            ArgumentValue v => v with { Type = map(v.Type), Width = W(v.Type, map(v.Type), v.Width) },
            LocalValue v => Local(v),
            ConstantValue v => v with { Type = map(v.Type), Width = W(v.Type, map(v.Type), v.Width) },
            StringValue v => v,
            TypeHandleValue v => v with { Target = map(v.Target) },
            SizeOfValue v => v with { Target = map(v.Target) },
            FieldHandleValue v => v with { Field = Field(v.Field) },
            MethodHandleValue v => v with { Method = Method(v.Method) },
            StaticCallValue v => v with { Method = Method(v.Method), Type = map(v.Type), Width = W(v.Type, map(v.Type), v.Width) },
            NewArrayValue v => new NewArrayValue((ArrayRef)map(v.ArrayType), Value(v.Length)),
            NewObjectValue v => new NewObjectValue(Method(v.Constructor), Passed(Method(v.Constructor), v.Arguments)) { Transparent = v.Transparent, ProofBody = v.ProofBody },
            DelegateValue v => new DelegateValue((DefinitionRef)map(v.DelegateType), Value(v.Target), Method(v.Method), v.Binding),
            BoxValue v => new BoxValue(Value(v.Operand), map(v.Boxed), map(v.ObjectType)),
            UnboxAddressValue v => new UnboxAddressValue(Value(v.Operand), map(v.Target)),
            UnboxValue v => new UnboxValue(Value(v.Operand), map(v.Target), W(v.Type, map(v.Target), v.Width)),
            IsInstValue v => new IsInstValue(Held(v.Operand, boxed), map(v.Target), v.BoxedType is { } kept ? map(kept) : null),
            CheckedCastValue v => v with { Operand = Held(v.Operand, boxed), Target = map(v.Target) },
            ArrayLengthValue v => v with { Array = Value(v.Array), Type = map(v.Type) },
            StringLengthValue v => v with { String = Value(v.String), Type = map(v.Type) },
            ArrayElementValue v => v with { Array = Value(v.Array), Index = Value(v.Index), Type = map(v.Type), Width = W(v.Type, map(v.Type), v.Width) },
            MultiArrayElementValue v => v with { Array = Value(v.Array), Indices = v.Indices.Select(Value).ToArray(), Type = map(v.Type), Width = W(v.Type, map(v.Type), v.Width) },
            NewMultiArrayValue v => new NewMultiArrayValue((ArrayRef)map(v.ArrayType), v.Lengths.Select(Value).ToArray()),
            ArrayBoundValue v => v with { Array = Value(v.Array), Type = map(v.Type) },
            FieldValue v => v with { Receiver = Value(v.Receiver), Field = Field(v.Field), Type = map(v.Type), Width = W(v.Type, map(v.Type), v.Width), Accessor = Accessor(v.Accessor) },
            AddressValue v => new AddressValue(Value(v.Target)),
            ArrayDataValue v => new ArrayDataValue(Value(v.Array), map(v.Element)),
            PinnedArrayValue v => new PinnedArrayValue(Value(v.Array), (ArrayRef)map(v.ArrayType)),
            PointerOffsetValue v => new PointerOffsetValue(Value(v.Pointer), Value(v.Offset)) { Type = map(v.Type) },
            ComposedValue v => v with { StructType = map(v.StructType), Type = map(v.StructType), Leaves = v.Leaves.Select(l => ((IReadOnlyList<FieldRef>)l.Path.Select(Field).ToArray(), Value(l.Value))).ToArray() },
            // 结构体换成基元后，整体读取 *&x 就是 x 本身。
            IndirectValue { Address: AddressValue a } v when !instantiate && widthOf is not null && widthOf(map(v.Type)) != 0 => Value(a.Target),
            IndirectValue v => new IndirectValue(Value(v.Address), map(v.Type),
                instantiate ? W(v.Type, map(v.Type), v.Width) : widthOf?.Invoke(map(v.Type)) ?? v.Width),
            StaticFieldValue v => v with { Field = Field(v.Field), Type = map(v.Type), Width = W(v.Type, map(v.Type), v.Width), Accessor = Accessor(v.Accessor) },
            BinaryValue v => v with { Left = Value(v.Left), Right = Value(v.Right), Type = map(v.Type) },
            UnaryValue v => v with { Operand = Value(v.Operand), Type = map(v.Type) },
            ConversionValue v => v with { Operand = Value(v.Operand), Type = map(v.Type) },
            ComparisonValue v => v with { Left = Compared(v.Left, v), Right = Compared(v.Right, v), Type = map(v.Type) },
            ChoiceValue v => v with { Condition = Value(v.Condition), True = Held(v.True, map(v.Type)), False = Held(v.False, map(v.Type)), Type = map(v.Type) },
            BooleanValue v => v with { Left = Value(v.Left), Right = Value(v.Right), Type = map(v.Type) },
            NegatedValue v => v with { Operand = Value(v.Operand), Type = map(v.Type) },
            HoleValue v => v with { Type = map(v.Type) },
            AsyncResultValue v => v with { Value = v.Value is { } result ? Value(result) : null, Type = map(v.Type) },
            _ => throw new NotSupportedException(value.ToString()),
        };
        ManagedEdge Edge(ManagedEdge e) => e with { Copies = e.Copies.Select(c => new ManagedCopy(Local(c.Target), Held(c.Value, map(c.Target.Type)))).ToArray() };
        ManagedStatement Statement(ManagedStatement statement) => statement switch
        {
            ManagedAssignment a => a with { Target = Local(a.Target), Value = Held(a.Value, map(a.Target.Type)) },
            ManagedStore s => s with { Target = Value(s.Target), Value = Held(s.Value, map(s.Target.Type)) },
            // 类型形参的值上的虚调用写成受约束调用，接收者是它所在的位置。
            ManagedCall { Invocation: { Virtual: true, Constraint: null, Receiver: { Type: GenericParameterRef } and (LocalValue or ArgumentValue) and var held } invocation } c when boxed is not null && map(held.Type) is DefinitionRef { Definition.IsValueType: true } own =>
                Statement(c with { Invocation = invocation with { Receiver = new AddressValue(held), Constraint = own } }),
            ManagedCall c => c with
            {
                Invocation = c.Invocation with
                {
                    Method = Method(c.Invocation.Method),
                    Constraint = c.Invocation.Constraint is { } constraint ? map(constraint) : null,
                    Receiver = c.Invocation.Receiver is { } receiver ? Value(receiver) : null,
                    Arguments = Passed(Method(c.Invocation.Method), c.Invocation.Arguments),
                },
                Result = c.Result is { } result ? Local(result) : null,
            },
            ManagedReturn r => r with { Value = r.Value is { } returned ? Held(returned, map(body.Method.Concrete(body.Method.Method.ReturnType))) : null },
            ManagedJump j => j with { Edge = Edge(j.Edge) },
            ManagedBranch b => b with { Condition = Value(b.Condition), Taken = Edge(b.Taken), Fallthrough = Edge(b.Fallthrough) },
            ManagedSwitch w => w with { Index = Value(w.Index), Cases = w.Cases.Select(Edge).ToArray() },
            ManagedThrow t => t with { Exception = Value(t.Exception) },
            ManagedCheck c => c with { Condition = Value(c.Condition), Exception = Method(c.Exception) },
            ManagedAwait a => a with { Task = Value(a.Task), Result = a.Result is { } awaited ? Local(awaited) : null },
            ManagedRethrow or ManagedEndFault or ManagedHole => statement,
            _ => throw new NotSupportedException(statement.ToString()),
        };
        return new ManagedBody(Method(body.Method), body.Blocks.Select(b => b with { Statements = b.Statements.Select(Statement).ToArray() }).ToArray())
        {
            Regions = body.Regions.Select(r => r with
            {
                Exception = r.Exception is { } e ? Local(e) : null,
                CatchType = r.CatchType is { } caught ? map(caught) : null
            }).ToArray(),
        };
    }
}

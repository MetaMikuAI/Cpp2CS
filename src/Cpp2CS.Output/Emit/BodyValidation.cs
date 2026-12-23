using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Output;

/// <summary>单个方法的只读写出检查；不修改骨架、方法体或写出证据。</summary>
internal sealed class BodyValidation(ManagedTypes types, EmissionPolicy policy, MethodRef methodContext, DiagnosticOptions? diagnosticOptions = null)
{
    private readonly DiagnosticOptions diagnostics = diagnosticOptions ?? new();
    private TypeDef accessContext => methodContext.Method.Owner;
    private bool IgnoreAccess => policy != EmissionPolicy.Checked;
    private ulong? address;
    /// <summary>方法体从不写 this 也不取它的地址：ldarg.0 读到的始终是调用者传入的对象。</summary>
    private bool thisUnmodified;
    /// <summary>引用加偏移要靠 Unsafe 的方法写出；这些方法自己的方法体不能写成调用自己。</summary>
    private EmissionProblem? OffsetProblem(PointerOffsetValue offset) => offset.Pointer.Type is not ByRefRef ? null
        : UnsafeMethods.Offset(types, offset) is not var (method, _) || method.Method.Owner == methodContext.Method.Owner ? new(EmissionProblemKind.Unsupported, "引用偏移 核心库没有 Unsafe.Add")
        : CanAccess(method, null) ? null : new(EmissionProblemKind.AccessDenied, $"访问权限 {method}");

    private bool CanAccess(MethodRef method, TypeRef? receiver) => IgnoreAccess || ManagedAccess.Method(types, accessContext, method, receiver);
    private bool CanAccess(TypeRef type) => IgnoreAccess || ManagedAccess.Type(types, accessContext, type);
    private bool CanAccess(FieldRef field, TypeRef? receiver) => IgnoreAccess || ManagedAccess.Field(types, methodContext, field, receiver);
    /// <summary>
    /// 构造函数之外写只读字段（member 表示写的是这个字段里面的成员）：放宽访问时 CIL 照写，源码工程放宽主程序集自己的声明（SourceReferences）；
    /// 别的程序集的只读字段整个写入时，源码层把覆盖全部字段的连续写入换回构造函数，写它里面的成员则写不出来（CS1648）。
    /// </summary>
    private bool WritesReadonly(FieldRef field, bool member) => !IgnoreAccess || member && field.Field.Owner.Assembly != methodContext.Method.Owner.Assembly;

    public EmissionProblem? Check(ManagedBody recovered, bool hasBody)
    {
        var problem = Validate(recovered, hasBody);
        return problem is null ? null : problem with { Method = methodContext, Address = address };
    }

    private EmissionProblem? Validate(ManagedBody recovered, bool hasBody)
    {
        if (!hasBody) return new(EmissionProblemKind.Unsupported, "方法不允许 CIL 方法体");
        if (recovered.Blocks.Count == 0) return new(EmissionProblemKind.Unsupported, "空控制流图");
        var blockAddresses = recovered.Blocks.Select(b => b.Address).ToHashSet();
        if (blockAddresses.Count != recovered.Blocks.Count) return new(EmissionProblemKind.Unsupported, "控制流 块地址重复，无法唯一确定跳转标签");
        foreach (var edge in recovered.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Edges))
            if (!blockAddresses.Contains(edge.Target)) return new(EmissionProblemKind.Unsupported, $"控制流 跳转目标 0x{edge.Target:x} 不在方法体中");
        if (Managed.Analysis.LocalDefinitions.Check(recovered) is { } missing)
            return new(EmissionProblemKind.ControlFlow, missing);
        if (methodContext.Method.Name == ".ctor" && !methodContext.Method.IsStatic && !methodContext.Method.Owner.IsValueType)
        {
            if (ConstructorInitialization.Check(recovered, out _) is { } initializationProblem) return new(EmissionProblemKind.Constructor, initializationProblem);
        }
        thisUnmodified = !methodContext.Method.IsStatic && !recovered.Blocks.SelectMany(b => b.Statements).Any(statement =>
            statement is ManagedStore { Target: ArgumentValue { Index: -1 } }
            || ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk)
                .Any(v => v is AddressValue { Target: ArgumentValue { Index: -1 } }));
        Dictionary<Variable, List<ManagedValue>>? sources = null;
        foreach (var statement in recovered.Blocks.SelectMany(b => b.Statements))
        {
            address = statement.Address;
            if (statement is ManagedAssignment assignment && ScalarCopyProblem(assignment.Target, assignment.Value) is { } assignmentProblem)
                return assignmentProblem;
            foreach (var copy in ManagedValues.Edges(statement).SelectMany(e => e.Copies))
                if (ScalarCopyProblem(copy.Target, copy.Value) is { } copyProblem) return copyProblem;
            if (statement is ManagedCall { Invocation.Constraint: { } constraint } constrained
                && (!constrained.Invocation.Virtual || constrained.Invocation.Method.Method.IsStatic
                    || constrained.Invocation.Receiver?.Type is not ByRefRef reference || !reference.Element.Equals(constraint)))
                return new(EmissionProblemKind.Unsupported, "受约束调用需要同类型托管地址与实例 callvirt");
            if (statement is ManagedCall c && !CanAccess(c.Invocation.Method, c.Invocation.Receiver?.Type))
                return new(EmissionProblemKind.AccessDenied, $"访问权限 调用 {c.Invocation.Method}");
            if (statement is ManagedCall direct && ChangesDirectDispatch(direct.Invocation, methodContext))
                return new(EmissionProblemKind.Unsupported, $"基类直调 {direct.Invocation.Method} 写成 callvirt 会改调重写实现");
            if (statement is ManagedCall call && ConflictingReceiver(call.Invocation, recovered, ref sources))
                return new(EmissionProblemKind.Unsupported, $"基类直调 {call.Invocation.Method} 的接收者来源不能保证 callvirt 仍调用原实现");
            if (statement is ManagedCall { Inlined: true } inlined
                && !ManagedAccess.Method(types, accessContext, inlined.Invocation.Method, inlined.Invocation.Receiver?.Type))
                return new(EmissionProblemKind.AccessDenied, $"访问权限 内联证明调用 {inlined.Invocation.Method}");
            if (statement is ManagedStore store && (StaticWriteProblem(store.Target) ?? ReadonlyWriteProblem(store.Target)) is { } writeProblem)
            {
                if (diagnostics.Emit) diagnostics.Write("emit", statement.Address, $"  [写出问题] 0x{statement.Address:x} {statement}");
                return writeProblem;
            }
            if (statement is ManagedStore { Target: not (FieldValue or StaticFieldValue or ArrayElementValue or MultiArrayElementValue or IndirectValue) }) return new(EmissionProblemKind.Unsupported, "写入位置不是字段或数组元素");
            if (statement is ManagedCheck check && !CanAccess(check.Exception, null)) return new(EmissionProblemKind.AccessDenied, $"访问权限 异常构造 {check.Exception}");
            var values = ManagedValues.Of(statement).Concat(statement switch
            {
                ManagedJump or ManagedBranch or ManagedSwitch => ManagedValues.Edges(statement).SelectMany(e => e.Copies).SelectMany(c => new ManagedValue[] { c.Target, c.Value }),
                _ => [],
            });
            foreach (var value in values)
            {
                foreach (var nested in ManagedValues.Walk(value))
                {
                    // 写出时会在 isinst 之后立即拆箱：类型不符时抛出，而不是得到 null。结果须先保留为对象引用。
                    if (nested is IsInstValue { BoxedType: null, Target: GenericParameterRef { IsReferenceConstrained: false } } test)
                        return new(EmissionProblemKind.Unsupported, $"对类型形参 {test.Target} 的类型测试没有保留对象引用");
                    if (AccessorProblem(nested, statement is ManagedStore s && ReferenceEquals(nested, s.Target)) is { } accessFailure) return accessFailure;
                }
                if (Problem(value) is { } problem)
                {
                    if (diagnostics.Emit) diagnostics.Write("emit", statement.Address, $"  [写出问题] 0x{statement.Address:x} {statement}");
                    return problem;
                }
            }
        }
        return null;
    }

    /// <summary>
    /// 可重写的虚方法在非当前 this 的引用接收者上用 call 调用会被验证器拒绝；接收者是类实例时写成 callvirt。
    /// 当前实例上的直接调用保留 call，基类调用不改成分派。
    /// </summary>
    internal static bool RequiresCallVirt(ManagedInvocation invocation, MethodRef target, MethodRef methodContext) =>
        ManagedDispatch.RequiresCallVirt(invocation, target, methodContext);

    // 非当前实例的基类直调无法用可验证的 call 表示。若接收者已重写该槽，callvirt 一定改变目标。
    internal static bool ChangesDirectDispatch(ManagedInvocation invocation, MethodRef caller) =>
        invocation.CallsOverriddenBase() && RequiresCallVirt(invocation, invocation.Method, caller);

    // 直接调用升级为 callvirt 时，沿所有赋值、转换与分支核对每个实际接收者来源，
    // 只有每个非空来源都能证明虚派发必然命中同一个目标时才允许升级。
    private bool ConflictingReceiver(ManagedInvocation call, ManagedBody body, ref Dictionary<Variable, List<ManagedValue>>? sources)
    {
        if (call.Virtual || call.Constraint is not null || call.Receiver is not { } receiver) return false;
        // 与写出器保持一致：对接收者实例具体化后再判定是否需要 callvirt 与虚派发目标。
        if (receiver is { Type: ByRefRef { Element: GenericParameterRef } }
            or LocalValue { Type: GenericParameterRef }
            or ArgumentValue { Type: GenericParameterRef })
            return false;
        var target = call.Method.OnReceiverInstance(receiver.Type);
        if (!RequiresCallVirt(call, target, methodContext)) return false;
        var pending = new Stack<ManagedValue>();
        var visited = new HashSet<Variable>();
        var sawNonNull = false;
        pending.Push(receiver);
        while (pending.TryPop(out var value))
        {
            switch (value)
            {
                case LocalValue local:
                    if (!visited.Add(local.Variable)) continue;
                    sources ??= LocalSources(body);
                    if (sources.TryGetValue(local.Variable, out var assigned))
                    {
                        foreach (var source in assigned) pending.Push(source);
                        continue;
                    }
                    break;
                case CheckedCastValue cast:
                    pending.Push(cast.Operand);
                    continue;
                case IsInstValue test:
                    pending.Push(test.Operand);
                    continue;
                case ChoiceValue choice:
                    pending.Push(choice.True);
                    pending.Push(choice.False);
                    continue;
                case ConstantValue { Bits: 0 }:
                    continue;
            }
            sawNonNull = true;
            var exact = value is NewObjectValue or BoxValue;
            var type = value is BoxValue box ? box.Boxed : value.Type;
            if (!ManagedDispatch.PreservesDirectTarget(types, target, type, exact)) return true;
        }
        return !sawNonNull;
    }

    private static Dictionary<Variable, List<ManagedValue>> LocalSources(ManagedBody body)
    {
        var sources = new Dictionary<Variable, List<ManagedValue>>();
        void Add(LocalValue local, ManagedValue value)
        {
            if (!sources.TryGetValue(local.Variable, out var values)) sources[local.Variable] = values = [];
            values.Add(value);
        }
        foreach (var statement in body.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is ManagedAssignment assignment) Add(assignment.Target, assignment.Value);
            foreach (var copy in ManagedValues.Edges(statement).SelectMany(e => e.Copies)) Add(copy.Target, copy.Value);
        }
        return sources;
    }

    private EmissionProblem? ScalarCopyProblem(LocalValue target, ManagedValue value)
    {
        var to = types.Kind(target.Type);
        var from = types.Kind(value.Type);
        return to is TypeKind.Int or TypeKind.Bool && from is TypeKind.Float or TypeKind.Double
            || from is TypeKind.Int or TypeKind.Bool && to is TypeKind.Float or TypeKind.Double
            ? new(EmissionProblemKind.Unsupported, "局部赋值 整数与浮点之间缺少显式转换") : null;
    }

    private EmissionProblem? Problem(ManagedValue value)
    {
        // async void 的完成标记不产生栈值，不能按普通值要求非零位宽。
        if (value is AsyncResultValue { Value: null } && ManagedTypes.IsVoid(value.Type)) return null;
        // 开放 T 或含开放泛型参数的变长值类型（如 ValueTuple<T1, T2, T3>）的大小由 CLR 决定；仅保留有类型的复制、字段、局部和 default(T)。
        var genericStorage = (value.Type is GenericParameterRef || value.Type is DefinitionRef { Definition.IsValueType: true } d && SharedTypes.IsVariableSized(d))
            && value is ArgumentValue or LocalValue or FieldValue or IndirectValue or UnboxValue or ComposedValue { Leaves.Count: 0 };
        if (value.Width is not (1 or 8 or 16 or 32 or 64) && !(value.Width == 0 && (types.Kind(value.Type) == TypeKind.Struct || genericStorage))) return new(EmissionProblemKind.Unsupported, $"位宽 {value.Width} 尚未支持");
        // C# 里每个值的类型都可能要按名写出（局部变量声明、转换）
        if (!CanAccess(value.Type)) return new(EmissionProblemKind.AccessDenied, $"访问权限 类型 {value.Type}");
        foreach (var operand in FloatingOperands(value))
            if (operand.Width is not (32 or 64) || types.Bits(operand.Type) != operand.Width
                || types.Kind(operand.Type) is not (TypeKind.Float or TypeKind.Double)
                    && BitConversions.Find(types, operand.Type, operand.Width == 32 ? types.Single : types.Double) is null)
                return new(EmissionProblemKind.Unsupported, $"浮点操作 类型 {operand.Type}/{operand.Width} 缺少同宽标量表示");
        switch (value)
        {
            case ArgumentValue argument when argument.Index < -1 || argument.Index == -1 && methodContext.Method.IsStatic
                || argument.Index >= methodContext.Method.Parameters.Count:
                return new(EmissionProblemKind.Unsupported, $"参数 索引 {argument.Index} 不在方法签名中");
            case DelegateValue delegated:
                if (DelegateProblem(delegated) is { } delegateProblem) return delegateProblem;
                break;
            case StringValue: return value.Type.Equals(types.String) ? null : new(EmissionProblemKind.Unsupported, "字符串常量类型不符");
            case HoleValue: return null;
            case AsyncResultValue: break;
            case TypeHandleValue handle:
                if (!CanAccess(handle.Target)) return new(EmissionProblemKind.AccessDenied, $"访问权限 类型 {handle.Target}");
                return handle.Type.Equals(types.RuntimeTypeHandle) ? null : new(EmissionProblemKind.Unsupported, "类型句柄的托管类型不符");
            case SizeOfValue size:
                if (!CanAccess(size.Target)) return new(EmissionProblemKind.AccessDenied, $"访问权限 类型 {size.Target}");
                // 引用类型的 sizeof 是一个引用的大小（ECMA-335 III.4.25）。
                return size.Type.Equals(types.Int32) ? null : new(EmissionProblemKind.Unsupported, "sizeof 的类型不符");
            case FieldHandleValue handle:
                return handle.Type.Equals(types.RuntimeFieldHandle) ? null : new(EmissionProblemKind.Unsupported, "字段句柄的托管类型不符");
            case StaticCallValue call:
                return call.Method.Method is { IsStatic: true, Parameters.Count: 0 } && CanAccess(call.Method, null) ? null : new(EmissionProblemKind.Unsupported, $"静态调用 {call.Method}");
            case MethodHandleValue handle:
                return handle.Type.Equals(types.RuntimeMethodHandle) ? null : new(EmissionProblemKind.Unsupported, "方法句柄的托管类型不符");
            case NewObjectValue created:
                var constructor = created.Constructor;
                if (constructor.Method.Name != ".ctor" || constructor.Method.IsStatic || constructor.Method.Parameters.Count != created.Arguments.Count)
                    return new(EmissionProblemKind.Unsupported, "构造 不是实例构造函数或参数个数不符");
                if (!CanAccess(constructor, created.Type)) return new(EmissionProblemKind.AccessDenied, $"访问权限 构造 {constructor}");
                break;
            case NewArrayValue array:
                if (!array.ArrayType.IsVector) return new(EmissionProblemKind.Unsupported, "数组 分配需要一维向量类型");
                break;
            case BoxValue box:
                if (!CanAccess(box.Boxed)) return new(EmissionProblemKind.AccessDenied, $"访问权限 类型 {box.Boxed}");
                if (box.Boxed is not GenericParameterRef && !Boxable(box.Boxed)) return new(EmissionProblemKind.Unsupported, $"装箱 类型 {box.Boxed}");
                break;
            case UnboxAddressValue unbox:
                if (!CanAccess(unbox.Target)) return new(EmissionProblemKind.AccessDenied, $"访问权限 类型 {unbox.Target}");
                if (!Boxable(unbox.Target)
                    && unbox.Target is not GenericParameterRef { NativeScalar: not null }) return new(EmissionProblemKind.Unsupported, $"拆箱 类型 {unbox.Target} 尚未支持");
                break;
            case UnboxValue unbox:
                if (!ManagedTypes.IsReferenceType(unbox.Operand.Type)) return new(EmissionProblemKind.Unsupported, "拆箱值需要对象来源");
                break;
            case CheckedCastValue cast:
                if (!ManagedTypes.IsReferenceType(cast.Operand.Type) || !ManagedTypes.IsReferenceType(cast.Target))
                    return new(EmissionProblemKind.Unsupported, "引用转换 需要引用类型的来源与目标");
                break;
            case ArrayLengthValue length:
                if (length.Array.Type is not ArrayRef) return new(EmissionProblemKind.Unsupported, "数组 长度需要数组类型");
                break;
            case NewMultiArrayValue array:
                if (array.ArrayType.IsVector || array.ArrayType.Rank != array.Lengths.Count || array.Lengths.Any(l => l.Width != 32 || types.Kind(l.Type) != TypeKind.Int))
                    return new(EmissionProblemKind.Unsupported, "多维数组 分配的维数或长度类型不符");
                break;
            case MultiArrayElementValue element:
                if (element.Array.Type is not ArrayRef { IsVector: false } multi || multi.Rank != element.Indices.Count || !element.Type.Equals(multi.Element)
                    || element.Indices.Any(i => i.Width != 32 || types.Kind(i.Type) != TypeKind.Int)) return new(EmissionProblemKind.Unsupported, "多维数组 元素的维数或类型不符");
                break;
            case ArrayBoundValue bound:
                if (bound.Array.Type is not ArrayRef bounded || bound.Dimension < 0 || bound.Dimension >= bounded.Rank || !bound.Type.Equals(types.Int32))
                    return new(EmissionProblemKind.Unsupported, "数组 维数或长度类型不符");
                break;
            case StringLengthValue length:
                if (!length.String.Type.Equals(types.String) || !length.Type.Equals(types.Int32)) return new(EmissionProblemKind.Unsupported, "字符串 长度类型不符");
                break;
            case ArrayElementValue element:
                if (element.Array.Type is not ArrayRef { IsVector: true } a || !element.Type.Equals(a.Element)) return new(EmissionProblemKind.Unsupported, "数组 元素类型不符");
                break;
            case PinnedArrayValue pinned:
                if (!pinned.Array.Type.Equals(pinned.ArrayType) || !pinned.ArrayType.IsVector
                    || !types.Unmanaged(pinned.ArrayType.Element)) return new(EmissionProblemKind.Unsupported, "固定地址 需要非托管元素的一维数组");
                break;
            case ArrayDataValue data:
                if (data.Array.Type is not ArrayRef { IsVector: true } dataArray || !dataArray.Element.Equals(data.Element)) return new(EmissionProblemKind.Unsupported, "数组 元素类型不符");
                if (UnsafeMethods.ArrayData(types, data.Element) is not var (dataMethod, castMethod)) return new(EmissionProblemKind.Unsupported, "数组 核心库没有 GetRawSzArrayData");
                if (!CanAccess(dataMethod, null) || castMethod is not null && !CanAccess(castMethod, null)) return new(EmissionProblemKind.AccessDenied, $"访问权限 {dataMethod}");
                break;
            case PointerOffsetValue pointer:
                if (pointer.Pointer.Type is not (PointerRef or ByRefRef) || pointer.Offset.Width != 64 || types.Kind(pointer.Offset.Type) != TypeKind.Int) return new(EmissionProblemKind.Unsupported, "指针偏移 类型或位宽不符");
                if (OffsetProblem(pointer) is { } offsetProblem) return offsetProblem;
                break;
            case ConstantValue c:
                // 类型是 T 的常量只写得出 default(T)：别的数写成它就变成了零。
                if (c.Type is GenericParameterRef && c.Bits != 0) return new(EmissionProblemKind.Unsupported, $"常量 类型 {c.Type} 的 {c.Bits:x}");
                if (!(types.Kind(c.Type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double
                    || c.Bits == 0 && (ManagedTypes.IsReferenceType(c.Type) || ManagedTypes.IsNativePointer(c.Type) || c.Type is ByRefRef)))
                    return new(EmissionProblemKind.Unsupported, $"常量 类型 {c.Type}");
                break;
            case ComposedValue c:
                foreach (var leaf in c.Leaves)
                    foreach (var field in leaf.Path)
                    {
                        if (!c.Unfolded && !CanAccess(field, field.DeclaringType)) return new(EmissionProblemKind.AccessDenied, $"访问权限 字段 {field}");
                        if (!IgnoreAccess && (field.Field.Attributes & System.Reflection.FieldAttributes.InitOnly) != 0
                            && !(methodContext.Method.Name == ".ctor" && methodContext.Method.Owner == field.Field.Owner))
                            return new(EmissionProblemKind.ReadonlyInstanceField, $"只读实例字段 不能逐叶子合成 {field.DeclaringType}：{field}");
                    }
                break;
            case AddressValue takenAddress:
                if (!Addressable(takenAddress.Target)) return new(EmissionProblemKind.Unsupported, "取址 需要托管存储位置");
                // 只读字段的地址在调用接收者与只读传参位置写成局部副本；对只读字段的写入在写入语句处检查。
                break;
            case FieldValue f:
                if (f.Accessor is { } instanceAccessor ? !instanceAccessor.Matches(types, accessContext, f, instanceAccessor.Write) : !f.Unfolded && !CanAccess(f.Field, f.Receiver.Type)) return new(EmissionProblemKind.AccessDenied, $"访问权限 字段 {f.Field}");
                return Problem(f.Receiver is AddressValue address ? address.Target : f.Receiver);
            case StaticFieldValue f:
                if (!f.Field.Field.IsStatic || (f.Field.Field.Attributes & System.Reflection.FieldAttributes.Literal) != 0)
                    return new(EmissionProblemKind.Unsupported, "静态字段 存储类型不符");
                if (f.Accessor is { } staticAccessor ? !staticAccessor.Matches(types, accessContext, f, staticAccessor.Write) : !f.Unfolded && !CanAccess(f.Field, null)) return new(EmissionProblemKind.AccessDenied, $"访问权限 静态字段 {f.Field}");
                break;
            case ConversionValue { Kind: ConvKind.Bitcast } bitcast
                when (types.Kind(bitcast.Operand.Type) is TypeKind.Float or TypeKind.Double) != (types.Kind(bitcast.Type) is TypeKind.Float or TypeKind.Double):
                if (bitcast.Width != bitcast.Operand.Width || bitcast.Width != types.Bits(bitcast.Type)
                    || BitConversions.Find(types, bitcast.Operand.Type, bitcast.Type) is null)
                    return new(EmissionProblemKind.Unsupported, "转换 浮点位重解释缺少同宽核心库方法");
                break;
            case BinaryValue when UnsafeMethods.Sum(value) is { } sum:
                if (OffsetProblem(sum) is { } sumProblem) return sumProblem;
                break;
            case BinaryValue b:
                if (b.Width == 0 || b.Left.Width == 0 || b.Right.Width == 0)
                    return new(EmissionProblemKind.Unsupported, "运算 缺少标量位宽");
                if (CilOperators.Binary(b.Op) is null && !CilOperators.NativeArithmetic(b.Op))
                    return new(EmissionProblemKind.Unsupported, $"运算 {b.Op} 尚未支持 CIL 写出");
                if (CilOperators.NativeArithmetic(b.Op) && b.Width is not (32 or 64))
                    return new(EmissionProblemKind.Unsupported, $"运算 {b.Op} 需要 32 或 64 位标量");
                if (b.Left.Width != b.Width || b.Right.Width != b.Width && b.Op is not (BinOp.Shl or BinOp.LShr or BinOp.AShr)) return new(EmissionProblemKind.Unsupported, "运算 位宽不一致");
                break;
            case UnaryValue u:
                if (u.Width == 0 || u.Operand.Width == 0)
                    return new(EmissionProblemKind.Unsupported, "运算 缺少标量位宽");
                if (u.Op == UnOp.Bswap)
                {
                    if (u.Width is not (16 or 32 or 64) || u.Operand.Width != u.Width)
                        return new(EmissionProblemKind.Unsupported, $"运算 {u.Op} 需要同宽 16/32/64 位标量");
                    break;
                }
                if (CilOperators.Unary(u.Op) is null && MathFunctions.Target(types, u.Op, u.Width) is null)
                    return new(EmissionProblemKind.Unsupported, MathFunctions.Name(u.Op) is { } function ? $"运算 核心库没有 Math.{function} 的对应重载" : $"运算 {u.Op} 尚未支持 CIL 写出");
                break;
            case ConversionValue { Kind: ConvKind.FloatToUInt, FloatOverflow: FloatOverflowMode.Indefinite }:
                return new(EmissionProblemKind.Unsupported, "无符号浮点转整数不定值模式尚未支持 CIL 写出");
            case ConversionValue { Kind: ConvKind.FloatToSInt or ConvKind.FloatToUInt, Width: not (32 or 64) }:
                return new(EmissionProblemKind.Unsupported, "浮点转换 目标需要 32 或 64 位整数");
            case ConversionValue c when c.Type is not GenericParameterRef { NativeScalar: not null }
                && c.Kind != ConvKind.Bitcast && (c.Width == 0 || c.Operand.Width == 0):
                return new(EmissionProblemKind.Unsupported, "转换 缺少标量位宽");
            case ComparisonValue c:
                if ((c.Left.Width == 0 || c.Right.Width == 0)
                    && !ManagedTypes.IsReferenceType(c.Left.Type) && !ManagedTypes.IsReferenceType(c.Right.Type))
                    return new(EmissionProblemKind.Unsupported, "比较 非引用操作数缺少标量位宽");
                if (c.Condition is not (Cond.Eq or Cond.Ne or Cond.Slt or Cond.Sle or Cond.Sgt or Cond.Sge or Cond.Ult or Cond.Ule or Cond.Ugt or Cond.Uge
                    or Cond.FEq or Cond.FNe or Cond.FUeq or Cond.FUne or Cond.FLt or Cond.FLe or Cond.FGt or Cond.FGe or Cond.FUlt or Cond.FUle or Cond.FUgt or Cond.FUge
                    or Cond.FOrdered or Cond.FUnordered))
                    return new(EmissionProblemKind.Unsupported, $"比较 {c.Condition} 尚未支持");
                break;
        }
        foreach (var child in ManagedValues.Children(value))
            if (Problem(child) is { } problem) return problem;
        return null;
    }

    private IEnumerable<ManagedValue> FloatingOperands(ManagedValue value) => value switch
    {
        ConversionValue { Type: GenericParameterRef { NativeScalar: not null } } => [],
        ConversionValue { Kind: ConvKind.FloatToFloat or ConvKind.FloatToSInt or ConvKind.FloatToUInt } c => [c.Operand],
        UnaryValue { Op: UnOp.FNeg or UnOp.FAbs or UnOp.FSqrt or UnOp.FFloor or UnOp.FCeil or UnOp.FTrunc or UnOp.FRoundEven } u => [u.Operand],
        BinaryValue b when b.Op is BinOp.FMin or BinOp.FMax or BinOp.FMinNumber or BinOp.FMaxNumber
            || b.Op is not (BinOp.SDiv or BinOp.UDiv) && types.Kind(b.Type) is TypeKind.Float or TypeKind.Double => [b.Left, b.Right],
        ComparisonValue { Condition: Cond.FEq or Cond.FNe or Cond.FUeq or Cond.FUne or Cond.FLt or Cond.FLe or Cond.FGt or Cond.FGe
            or Cond.FUlt or Cond.FUle or Cond.FUgt or Cond.FUge or Cond.FOrdered or Cond.FUnordered } c => [c.Left, c.Right],
        _ => [],
    };

    private bool Addressable(ManagedValue value) => value switch
    {
        ArgumentValue { Index: >= 0 } or LocalValue or IndirectValue or StaticFieldValue or ArrayElementValue or MultiArrayElementValue => true,
        FieldValue field => types.Kind(field.Receiver.Type) != TypeKind.Struct || Addressable(field.Receiver),
        _ => false,
    };

    private EmissionProblem? StaticWriteProblem(ManagedValue target) =>
        !IgnoreAccess && target is StaticFieldValue storage && (storage.Field.Field.Attributes & System.Reflection.FieldAttributes.InitOnly) != 0
            && !(methodContext.Method is { Name: ".cctor", IsStatic: true } && methodContext.Method.Owner == storage.Field.Field.Owner)
            ? new(EmissionProblemKind.ReadonlyStaticField, $"只读静态字段 只能在本类静态构造函数中写入: {storage.Field.Field}") : null;

    private EmissionProblem? AccessorProblem(ManagedValue value, bool write)
    {
        var accessor = value switch { FieldValue f => f.Accessor, StaticFieldValue f => f.Accessor, _ => null };
        if (accessor is null) return null;
        return accessor.Matches(types, accessContext, value, write) ? null : new(EmissionProblemKind.AccessDenied, "访问权限 访问器证明与字段访问不符");
    }

    // IntPtr/UIntPtr 及含开放泛型参数的值类型（如 ValueTuple<T1, T2, T3>）均是可装箱/拆箱的 CLR 值类型；裸指针与托管地址仍不可装箱。
    private bool Boxable(TypeRef type) => types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Struct
        || type is DefinitionRef { Definition.IsValueType: true } d && SharedTypes.IsVariableSized(d)
        || type.Equals(types.IntPtr) || type.Equals(types.Corlib("System.UIntPtr"));

    private EmissionProblem? DelegateProblem(DelegateValue value)
    {
        if (DelegateFacts.Constructor(value.DelegateType) is not { } constructor) return new(EmissionProblemKind.Unsupported, "委托 缺少标准构造");
        if (!CanAccess(constructor, value.Type)) return new(EmissionProblemKind.AccessDenied, $"访问权限 委托构造 {constructor}");
        if (!CanAccess(value.Method, value.Binding == DelegateBinding.Static ? null : value.Target.Type)) return new(EmissionProblemKind.AccessDenied, $"访问权限 委托方法 {value.Method}");
        // 直接 Method 符号不能换成 ldvirtftn。非 final 的虚方法用 ldftn 绑定时，CLI 验证要求接收者类型封闭，
        // 或接收者是未被修改的 this（引用类型中 ldarg.0 后 ldftn 基类方法，即 C# 的 base.M 委托）。
        if (value.Binding != DelegateBinding.VirtualInstance && value.Method.Method.IsVirtual && (value.Method.Method.Attributes & System.Reflection.MethodAttributes.Final) == 0
            && value.Target.Type is Cpp2CS.Model.DefinitionRef d && (d.Definition.Attributes & System.Reflection.TypeAttributes.Sealed) == 0
            && !(value.Target is ArgumentValue { Index: -1 } && thisUnmodified && !methodContext.Method.Owner.IsValueType))
            return new(EmissionProblemKind.Unsupported, "委托 直接虚方法绑定的验证条件未证明");
        return null;
    }

    private EmissionProblem? ReadonlyWriteProblem(ManagedValue value, bool member = false)
    {
        if (value is AddressValue a) return ReadonlyWriteProblem(a.Target, member);
        // 经只读字段里的引用或指针写入时，写的不是这个字段。
        if (value is IndirectValue indirect) return indirect.Address is AddressValue taken ? ReadonlyWriteProblem(taken.Target, member) : null;
        if (value is not FieldValue field) return null;
        if (WritesReadonly(field.Field, member) && (field.Field.Field.Attributes & System.Reflection.FieldAttributes.InitOnly) != 0
            && !(methodContext.Method.Name == ".ctor" && methodContext.Method.Owner == field.Field.Field.Owner))
            return new(EmissionProblemKind.ReadonlyInstanceField, $"只读实例字段 不能在所属类型构造函数之外取得可写地址：{field.Field}");
        if (field.Receiver is AddressValue address) return ReadonlyWriteProblem(address.Target, true);
        return null;
    }

}

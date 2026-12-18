using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>语句与边的 CIL 写法：每种语句一处；边上的复制能排序时写成顺序赋值，否则先读出全部值再写入目标局部。</summary>
internal sealed partial class CilBodyWriter
{
    private ulong statementAddress;

    /// <summary>元素下标：int32 原样，64 位下标转为 native int（ECMA-335 III.4.7）。</summary>
    private void ElementIndex(ManagedValue index)
    {
        Value(index);
        if (index.Width == 64) il.Emit(OpCodes.Conv_I);
    }

    /// <summary>
    /// 无原生元素类型检查的数组写入是否仍需避免 stelem 的隐式检查：值类型、泛型参数、null 与静态可确定
    /// 不会触发（元素类型封闭且值静态可赋给元素类型）的情况不需要改用 ldelema; stobj。
    /// </summary>
    private bool StoreNeedsElementCheck(ArrayElementValue element, ManagedValue value)
    {
        var type = element.Type;
        if (!ManagedTypes.IsReferenceType(type) || type is GenericParameterRef) return false;
        if (value is ConstantValue { Bits: 0 }) return false;
        return !(type is DefinitionRef { Definition.Attributes: var attributes } && ((System.Reflection.TypeAttributes)attributes & System.Reflection.TypeAttributes.Sealed) != 0
            && types.IsAssignable(value.Type, type));
    }

    private void EmitBitStore(IndirectValue target, ManagedValue value)
    {
        var actual = (ByRefRef)target.Address.Type;
        if (BitConversions.UnsafeAs(types, actual.Element, target.Type) is { } conversion)
        {
            ValueFor(target.Address, new ByRefRef(actual.Element), copyReadonly: false);
            il.Emit(OpCodes.Call, MethodReference(conversion));
            ValueFor(value, target.Type);
            il.Emit(OpCodes.Stobj, TypeReference(target.Type));
            return;
        }
        if (types.Bits(actual.Element) == types.Bits(target.Type) && BitConversions.Find(types, target.Type, actual.Element) is { } bits)
        {
            ValueFor(target.Address, new ByRefRef(actual.Element), copyReadonly: false);
            ValueFor(value, target.Type);
            il.Emit(OpCodes.Call, MethodReference(bits));
            il.Emit(OpCodes.Stobj, TypeReference(actual.Element));
            return;
        }
        ValueFor(target.Address, new ByRefRef(target.Type), copyReadonly: false);
        ValueFor(value, target.Type);
        il.Emit(OpCodes.Stobj, TypeReference(target.Type));
    }

    private void Statement(ManagedStatement statement)
    {
        statementAddress = statement.Address;
        switch (statement)
        {
            case ManagedAssignment a: ValueFor(a.Value, a.Target.Type); il.Emit(OpCodes.Stloc, Local(a.Target)); break;
            case ManagedStore { Target: IndirectValue i, Value: ComposedValue { Leaves.Count: 0 } }:
                ValueFor(i.Address, new ByRefRef(i.Type), copyReadonly: false);
                var initialization = Instruction.Create(OpCodes.Initobj, TypeReference(i.Type));
                il.Append(initialization); ExplicitInitializations.Add(initialization); break;
            case ManagedStore { Target: IndirectValue i } s when i.Address.Type is ByRefRef actual && !actual.Element.Equals(i.Type)
                && ReinterpretScalar(actual.Element) && ReinterpretScalar(i.Type):
                EmitBitStore(i, s.Value);
                break;
            case ManagedStore { Target: IndirectValue i } s:
                ValueFor(i.Address, new ByRefRef(i.Type), copyReadonly: false); ValueFor(s.Value, i.Type); il.Emit(OpCodes.Stobj, TypeReference(i.Type)); break;
            // 结构体字段清零写成 ldflda; initobj，和 C# 编译器一样；反编译器认状态机清理被提升的局部时只认这个写法。
            case ManagedStore { Target: FieldValue { Accessor: null } f, Value: ComposedValue { Leaves.Count: 0 } }:
                Value(f.Receiver); il.Emit(OpCodes.Ldflda, FieldReference(f.Field)); il.Emit(OpCodes.Initobj, TypeReference(f.Type)); break;
            case ManagedStore { Target: FieldValue f } s:
                Value(f.Receiver); ValueFor(s.Value, f.Type);
                if (f.Accessor is { } setter) AccessorCall(setter); else il.Emit(OpCodes.Stfld, FieldReference(f.Field)); break;
            case ManagedStore { Target: StaticFieldValue f } s:
                ValueFor(s.Value, f.Type);
                if (f.Accessor is { } staticSetter) AccessorCall(staticSetter); else il.Emit(OpCodes.Stsfld, FieldReference(f.Field)); break;
            case ManagedStore { Target: ArrayElementValue { Checked: false } element } s when StoreNeedsElementCheck(element, s.Value):
                // 原生代码直接取元素地址后写入（如 Volatile.Write 的 GetAddressAt），没有数组元素类型检查；
                // 写成 ldelema; stobj，避免 stelem 自带检查多抛 ArrayTypeMismatchException。
                Value(element.Array); ElementIndex(element.Index);
                il.Emit(OpCodes.Ldelema, TypeReference(element.Type));
                ValueFor(s.Value, element.Type);
                il.Emit(OpCodes.Stobj, TypeReference(element.Type)); break;
            case ManagedStore { Target: ArrayElementValue element } s:
                Value(element.Array); ElementIndex(element.Index); ValueFor(s.Value, element.Type);
                if (PrimitiveArrayStore(element.Type) is { } store) il.Emit(store);
                else il.Emit(OpCodes.Stelem_Any, TypeReference(element.Type));
                break;
            case ManagedStore { Target: MultiArrayElementValue element } s:
                Value(element.Array); foreach (var index in element.Indices) Value(index); ValueFor(s.Value, element.Type);
                il.Emit(OpCodes.Call, ArrayMethod((ArrayRef)element.Array.Type, "Set")); break;
            case ManagedCall c:
                var call = Invocation(c.Invocation, out var called);
                if (c.Inlined) InlineCalls.Add(call, c.Invocation.Method);
                if (c.Result is { } result)
                {
                    ConvertStack(called.Concrete(called.Method.ReturnType), result.Type);
                    il.Emit(OpCodes.Stloc, Local(result));
                }
                else if (!ManagedTypes.IsVoid(called.Concrete(called.Method.ReturnType))) il.Emit(OpCodes.Pop);
                break;
            case ManagedReturn r:
                if (r.Value is { } returned) ValueFor(returned, methodContext.Concrete(methodContext.Method.ReturnType));
                ReturnFromBlock(); break;
            case ManagedJump j: Edge(j.Edge); break;
            case ManagedBranch b:
                var taken = Instruction.Create(OpCodes.Nop);
                Value(b.Condition); il.Emit(OpCodes.Brtrue, taken);
                Edge(b.Fallthrough);
                il.Append(taken); Edge(b.Taken); break;
            case ManagedSwitch w:
                {
                    // 越界不可达（原生代码在前驱中检查了上界）；落空时走第 0 项，保持每条路径都有出边。
                    var cases = w.Cases.Select(_ => Instruction.Create(OpCodes.Nop)).ToArray();
                    Value(w.Index); il.Emit(OpCodes.Switch, cases);
                    Edge(w.Cases[0]);
                    for (var i = 0; i < cases.Length; i++) { il.Append(cases[i]); Edge(w.Cases[i]); }
                    break;
                }
            case ManagedThrow t: ValueFor(t.Exception, types.Object); il.Emit(OpCodes.Throw); break;
            case ManagedRethrow: il.Emit(OpCodes.Rethrow); break;
            case ManagedEndFault: il.Emit(OpCodes.Endfinally); break;
            case ManagedAwait awaited:
                Value(awaited.Task);
                var helpers = Awaits();
                if (awaited.Result is { } awaitedResult)
                {
                    il.Emit(OpCodes.Call, Generic(helpers.Of, awaited.Task.Type, awaitedResult.Type));
                    il.Emit(OpCodes.Stloc, Local(awaitedResult));
                }
                else il.Emit(OpCodes.Call, Generic(helpers.Do, awaited.Task.Type));
                break;
            case ManagedHole hole:
                il.Emit(OpCodes.Ldc_I8, unchecked((long)hole.Address));
                if (hole.Terminal) { il.Emit(OpCodes.Call, Unrecovered().Fail); il.Emit(OpCodes.Throw); }
                else il.Emit(OpCodes.Call, Unrecovered().At);
                break;
            case ManagedCheck check:
                var pass = Instruction.Create(OpCodes.Nop);
                Value(check.Condition); il.Emit(OpCodes.Brfalse, pass);
                il.Emit(OpCodes.Newobj, MethodReference(check.Exception)); il.Emit(OpCodes.Throw);
                il.Append(pass); break;
            default: throw new NotSupportedException(statement.ToString());
        }
    }

    /// <summary>骨架的占位体以 ldnull; throw 结尾，前面可能有基类构造调用，那部分要留着才能编译。</summary>
    internal void MarkUnrecovered(MethodDefinition method, ulong address)
    {
        if (method.Body?.Instructions is not { Count: >= 2 } instructions || instructions[^1].OpCode != OpCodes.Throw || instructions[^2].OpCode != OpCodes.Ldnull) return;
        destination = method;
        var il = method.Body.GetILProcessor();
        var location = il.Create(OpCodes.Ldc_I8, unchecked((long)address));
        il.Replace(instructions[^2], location);
        il.InsertAfter(location, il.Create(OpCodes.Call, Unrecovered().Fail));
    }

    /// <summary>给未过 ILVerify 的方法加 Cpp2CS.Illegal 自定义特性；方法体保持不变。</summary>
    internal void MarkIllegal(MethodDefinition method)
    {
        destination = method;
        var module = method.Module;
        var marker = module.Types.FirstOrDefault(t => t.Namespace == "Cpp2CS" && t.Name == "Illegal");
        if (marker is null)
        {
            marker = new TypeDefinition("Cpp2CS", "Illegal", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit,
                TypeReference(types.Corlib("System.Attribute")));
            module.Types.Add(marker);
            var baseCtor = skeleton.Type(types.Corlib("System.Attribute").Definition).Methods
                .First(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters.Count == 0);
            var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
                TypeReference(types.Corlib("System.Void")));
            var il = ctor.Body.GetILProcessor();
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Call, module.ImportReference(baseCtor));
            il.Emit(OpCodes.Ret);
            marker.Methods.Add(ctor);
        }
        var attributeCtor = marker.Methods.First(m => m.Name == ".ctor");
        if (!method.CustomAttributes.Any(a => a.Constructor.DeclaringType?.FullName == "Cpp2CS.Illegal"))
            method.CustomAttributes.Add(new CustomAttribute(attributeCtor));
    }

    /// <summary>洞标记只携带原生地址，完整原因留在 recovery.jsonl，避免诊断文本撑爆 #US 字符串堆。</summary>
    private (MethodReference At, MethodReference Fail, MethodDefinition Value) Unrecovered()
    {
        var module = destination.Module;
        if (unrecovered.TryGetValue(module, out var known)) return known;
        var type = new TypeDefinition("Cpp2CS", "Unrecovered", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, TypeReference(types.Object));
        module.Types.Add(type);
        MethodDefinition Method(string name, TypeReference returns)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, returns);
            method.Parameters.Add(new ParameterDefinition("address", ParameterAttributes.None, TypeReference(types.UInt64)));
            var processor = method.Body.GetILProcessor();
            processor.Emit(OpCodes.Ldnull); processor.Emit(OpCodes.Throw);
            type.Methods.Add(method);
            return method;
        }
        var value = Method("Value", TypeReference(types.Object));
        var parameter = new GenericParameter("T", value);
        value.GenericParameters.Add(parameter);
        value.ReturnType = parameter;
        var created = (Method("At", TypeReference(types.Corlib("System.Void"))), Method("Fail", TypeReference(types.Corlib("System.Exception"))), value);
        unrecovered.Add(module, created);
        return created;
    }

    private GenericInstanceMethod Generic(MethodDefinition method, params TypeRef[] arguments)
    {
        var instance = new GenericInstanceMethod(method);
        foreach (var argument in arguments) instance.GenericArguments.Add(TypeReference(argument));
        return instance;
    }

    /// <summary>
    /// async 提升（源码视图提升）的标记：每个模块一个 Cpp2CS.Await 静态类，C# 输出时改写成 await / return
    /// （Of&lt;TTask,TResult&gt;、Do&lt;TTask&gt; 是 await，Result、Completed 是 async 方法的 return；void 完成使用非泛型重载）。方法体只抛出。
    /// </summary>
    private (MethodDefinition Of, MethodDefinition Do, MethodDefinition Result, MethodDefinition Completed, MethodDefinition CompletedVoid) Awaits()
    {
        var module = destination.Module;
        if (awaits.TryGetValue(module, out var known)) return known;
        var type = new TypeDefinition("Cpp2CS", "Await", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, TypeReference(types.Object));
        module.Types.Add(type);
        MethodDefinition Method(string name, string[] parameters, Func<GenericParameter[], TypeReference> returns, Func<GenericParameter[], TypeReference[]> arguments)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, TypeReference(types.Corlib("System.Void")));
            var generic = parameters.Select(p => new GenericParameter(p, method)).ToArray();
            foreach (var parameter in generic) method.GenericParameters.Add(parameter);
            method.ReturnType = returns(generic);
            foreach (var argument in arguments(generic)) method.Parameters.Add(new ParameterDefinition(argument));
            var processor = method.Body.GetILProcessor();
            processor.Emit(OpCodes.Ldnull); processor.Emit(OpCodes.Throw);
            type.Methods.Add(method);
            return method;
        }
        var created = (Method("Of", ["TTask", "TResult"], g => g[1], g => [g[0]]), Method("Do", ["TTask"], _ => TypeReference(types.Corlib("System.Void")), g => [g[0]]),
            Method("Result", ["TTask", "TResult"], g => g[0], g => [g[1]]), Method("Completed", ["TTask"], g => g[0], _ => []),
            Method("Completed", [], _ => TypeReference(types.Corlib("System.Void")), _ => []));
        awaits.Add(module, created);
        return created;
    }

    private void Edge(ManagedEdge edge)
    {
        if (Sequential(edge.Copies) is { } order)
            foreach (var copy in order)
            {
                ValueFor(copy.Value, copy.Target.Type);
                il.Emit(OpCodes.Stloc, Local(copy.Target));
            }
        else
        {
            foreach (var copy in edge.Copies) ValueFor(copy.Value, copy.Target.Type);
            for (var i = edge.Copies.Count - 1; i >= 0; i--) il.Emit(OpCodes.Stloc, Local(edge.Copies[i].Target));
        }
        il.Emit(LeavesRegion(edge.Target) ? OpCodes.Leave : OpCodes.Br, labels[edge.Target]);
    }

    /// <summary>
    /// 边上的复制是并行赋值。值不抛出、只读局部和常量时，可以排成顺序赋值：先写没有其他复制还要读的目标。有环时没有这样的次序。
    /// 取过地址的局部可能经引用读到，值里没有引用读取就不受影响。
    /// </summary>
    private static List<ManagedCopy>? Sequential(IReadOnlyList<ManagedCopy> copies)
    {
        if (copies.Count == 1) return [copies[0]];
        if (copies.Any(c => ManagedValues.Walk(c.Value).Any(v => v is not (LocalValue or ArgumentValue or ConstantValue or BinaryValue { Op: not (Cpp2CS.Ir.BinOp.SDiv or Cpp2CS.Ir.BinOp.UDiv or Cpp2CS.Ir.BinOp.SRem or Cpp2CS.Ir.BinOp.URem) } or ConversionValue)))) return null;
        var reads = copies.Select(c => ManagedValues.Walk(c.Value).OfType<LocalValue>().Select(l => l.Variable).ToHashSet()).ToArray();
        var pending = Enumerable.Range(0, copies.Count).ToList();
        var order = new List<ManagedCopy>(copies.Count);
        while (pending.Count > 0)
        {
            var next = pending.FindIndex(i => pending.All(j => j == i || !reads[j].Contains(copies[i].Target.Variable)));
            if (next < 0) return null;
            order.Add(copies[pending[next]]);
            pending.RemoveAt(next);
        }
        return order;
    }

    private Instruction Invocation(ManagedInvocation invocation, out MethodRef called)
    {
        // 虚调用的接收者是类型参数的值时走受约束调用（ECMA-335 III.2.1），CIL 才合法，C# 也不必转换。值在局部或参数里才有地址可取。
        // 非虚调用不改：受约束调用要判空，原生的这类调用不判空。
        var through = ThroughConstraint(invocation);
        var parameter = through?.Parameter
            ?? (invocation is { Virtual: true, Constraint: null, Receiver: { Type: GenericParameterRef open } and (LocalValue or ArgumentValue) } ? open : null);
        var target = through?.Method ?? invocation.Method.OnReceiverInstance(invocation.Receiver?.Type);
        called = target;
        if (parameter is not null && invocation.Receiver!.Type is GenericParameterRef) Address(invocation.Receiver);
        else if (invocation.Receiver is { } receiver)
        {
            TypeRef? expected = null;
            if (through is null && invocation.Constraint is null && !invocation.Method.Method.IsStatic)
            {
                if (receiver.Type is ByRefRef && invocation.Method.Method.Owner.IsValueType)
                    expected = new ByRefRef(invocation.Method.DeclaringType);
                else if (receiver.Type is not ByRefRef) expected = target.DeclaringType;
            }
            // 引用类型上的只读实例字段作值类型方法接收者时，原生代码直接传字段地址，不建防御性副本。
            ValueFor(receiver, expected, copyReadonly: ReadonlyReceiverNeedsCopy(receiver));
        }
        var formalRef = through is null ? target : invocation.Method;
        for (var i = 0; i < invocation.Arguments.Count; i++)
        {
            var argument = invocation.Arguments[i];
            var formal = i < formalRef.Method.Parameters.Count
                ? formalRef.Concrete(formalRef.Method.Parameters[i].Type) : null;
            ValueFor(argument, formal);
        }
        if ((invocation.Constraint ?? parameter) is { } constraint) il.Emit(OpCodes.Constrained, TypeReference(constraint));
        var callVirt = invocation.Virtual || through is not null || RequiresCallVirt(invocation, target);
        var call = Instruction.Create(callVirt ? OpCodes.Callvirt : OpCodes.Call, MethodReference(target));
        il.Append(call);
        return call;
    }

    /// <summary>
    /// 可重写的虚方法在非当前 this 的引用接收者上用 call 调用会被验证器拒绝；接收者是类实例时写成 callvirt。
    /// 当前实例上的直接调用保留 call，基类调用不改成分派。
    /// </summary>
    private bool RequiresCallVirt(ManagedInvocation invocation, MethodRef target)
    {
        var method = target.Method;
        if (method.IsStatic || method.Owner.IsValueType || !method.IsOverridable) return false;
        // ValueType 的基方法常在装箱值上直接调用：具体值类型可能覆盖了该方法，改成 callvirt 会分派到覆盖实现。
        if (method.Owner.FullName == "System.ValueType") return false;
        if (invocation.Receiver is ArgumentValue { Index: -1 } && !methodContext.Method.IsStatic && !methodContext.Method.Owner.IsValueType) return false;
        return true;
    }

    /// <summary>
    /// 泛型定义上的方法体来自值类型实例时，原生直接调用实参类型自己的方法（如 Start&lt;TStateMachine&gt; 里状态机的 MoveNext）。
    /// 接收者是类型参数的存储，被调方法按 vtable 实现了约束里的接口方法时，写成对接口方法的受约束调用：值类型自己实现了该方法时，
    /// 以存储地址直接调用，不装箱也不判空（ECMA-335 III.2.1），和原生相同；泛型定义也不再引用某个实例的具体类型。
    /// 约束是泛型接口时只接受和实例的接口完全相同的写法，其余保持原样。
    /// </summary>
    private static (GenericParameterRef Parameter, MethodRef Method)? ThroughConstraint(ManagedInvocation invocation)
    {
        if (invocation is not { Virtual: false, Constraint: null, Receiver: { } receiver }) return null;
        var parameter = receiver switch
        {
            { Type: ByRefRef { Element: GenericParameterRef open } } => open,
            LocalValue or ArgumentValue when receiver.Type is GenericParameterRef open => open,
            _ => null,
        };
        var method = invocation.Method.Method;
        if (parameter?.Parameter is null || method.IsStatic || !method.Owner.IsValueType) return null;
        var owner = method.Owner;
        for (var slot = 0; slot < owner.VTable.Count; slot++)
        {
            if (owner.VTable[slot]?.Method != method) continue;
            foreach (var (implemented, offset) in owner.InterfaceOffsets)
            {
                if (implemented is not DefinitionRef itf || slot < offset) continue;
                if (itf.Definition.Methods.FirstOrDefault(m => m.Slot == slot - offset && !m.IsStatic) is not { } declared) continue;
                var constraint = parameter.Parameter.Constraints.OfType<DefinitionRef>().FirstOrDefault(c => c.Definition == itf.Definition && c.Arguments.SequenceEqual(itf.Arguments));
                if (constraint is not null) return (parameter, new MethodRef(declared, constraint.Arguments, []));
            }
        }
        return null;
    }
}

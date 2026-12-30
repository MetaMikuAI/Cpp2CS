using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Lowering;

/// <summary>调用的下降：按机器签名重组实参、构造与内联证明、运行时操作。</summary>
internal sealed partial class BodyBuilder
{
    private Terminator? LowerCall(Block block, int index, Call call, IReadOnlyList<Sym> operands, List<ManagedStatement> output)
    {
        var arguments = operands.Skip(1).Take(call.Arguments.Length).ToArray();
        if (call.Op?.Kind == OpKind.IsInstArrayElement && arguments.Length >= 2)
            checkedArrays.Add(SymTable.Resolve(arguments[1]));
        var shape = analysis.Environment.Shape(call);
        if (call.Op is { } op && shape.IsRuntime)
            return LowerRuntime(block, index, call, op, arguments, output);
        var ancestor = analysis.ConstructorInput(call);
        var signature = ancestor is null ? shape.Signature : oracle.Abi.Machine(ancestor, out _);
        MethodRef? callee = null;
        if (analysis.FoldedCalls.TryGetValue(call.Site, out var foldedBinding))
        {
            callee = ancestor ?? (signature is not null ? oracle.Callee(call) : foldedBinding.Method);
            if (foldedBinding.FoldedAmbiguous && foldedBinding.Method is not null && signature is not null && callee is not null)
                ambiguousFoldedBlocks.Add(block);
            var targetFailure = foldedBinding.Method is null ? foldedBinding.Reason : signature is null ? "调用 目标或签名未知" : null;
            callResolutions.Add(foldedBinding.At(call.Address, call.Target is Const native ? native.Value : null,
                shape.EntryCandidates, targetFailure));
        }
        else if (shape.IsFolded)
        {
            var binding = oracle.Binding(call);
            callee = signature is not null ? binding.Method : null;
            var targetFailure = binding.Method is null ? binding.Reason : signature is null ? "调用 目标或签名未知" : null;
            callResolutions.Add(binding.At(call.Address, call.Target is Const native ? native.Value : null,
                shape.EntryCandidates, targetFailure));
        }
        if (signature is null)
        {
            output.Add(new ManagedHole(call.Address, "调用 目标或签名未知", false));
            holes.Add(new(call.Address, "调用 目标或签名未知"));
            return call.Kind is CallKind.Tail or CallKind.TailIndirect ? new Statement(new ManagedHole(call.Address, "调用 尾调用", true)) : null;
        }
        var contents = signature.Arguments.Select(v => values.ArgumentContent(call, v, arguments)).ToArray();
        callee ??= oracle.Callee(call);
        if (callee is null)
        {
            holes.Add(new(call.Address, "调用 目标未知"));
            return call.Kind is CallKind.Tail or CallKind.TailIndirect ? new Statement(new ManagedHole(call.Address, "调用 目标未知", true))
                : AddHole(output, new Statement(new ManagedHole(call.Address, "调用 目标未知", false)));
        }
        // 分配之后的实例构造：合为 newobj（委托为委托构造），接收者不作为值出现。
        var construction = callee.Method.Name == ".ctor" && !callee.Method.IsStatic && contents.Length > 0
            && SymTable.Resolve(contents[0]) is ResultSym { Site.Op.Kind: OpKind.NewObject } allocated && constructions.ContainsKey(allocated) ? allocated : null;
        // newobj 必须指名分配类型自己的构造函数。调用的是基类构造时，原生代码内联了分配类型的构造函数：
        // 先写成新对象上的基类构造调用，由内联的逆以分配类型的构造函数为模板证明（InlineConstructions）。
        LocalValue? pendingReceiver = null;
        if (construction is not null && oracle.ClassOperand(construction.Site) is DefinitionRef allocatedType && callee.DeclaringType is DefinitionRef declaring
            && allocatedType.Definition != declaring.Definition)
        {
            pendingReceiver = Local(construction, allocatedType);
            pendingConstructions.TryAdd(pendingReceiver.Variable, Awaited(construction.Site, call.Address, allocatedType, callee));
            construction = null;
        }
        if (ancestor is not null && pendingReceiver is null && (construction is not null
            || contents.Length == 0 || SymTable.Resolve(contents[0]) is not ArgSym { Index: -1 }))
        {
            const string reason = "构造 待证祖先调用的接收者不明";
            holes.Add(new(call.Address, reason));
            return AddHole(output, new Statement(new ManagedHole(call.Address, reason, false)));
        }
        var managed = new List<ManagedValue>();
        ManagedValue? receiver = null;
        for (var i = 0; i < signature.Arguments.Length; i++)
        {
            var value = signature.Arguments[i];
            if (value.Index < 0 && construction is not null) continue;
            if (value.Index < 0 && pendingReceiver is not null) { receiver = pendingReceiver; continue; }
            var type = TypeOracle.ArgumentType(call, callee, value.Index);
            if (construction is not null && DelegateFacts.IsDelegate(callee.DeclaringType) && value.Index == 1 && managed.Count == 1)
            {
                if (oracle.DelegateTargetOf(contents[i], contents[Array.FindIndex(signature.Arguments, a => a.Index == 0)]) is { } target)
                {
                    var instance = managed[0];
                    if (target is SelectedDelegateTarget && instance is not (LocalValue or ArgumentValue or ConstantValue))
                    {
                        var saved = NewLocal(instance.Type);
                        output.Add(new ManagedAssignment(call.Address, saved, instance));
                        instance = saved;
                    }
                    ManagedValue Create(DelegateTarget binding) => binding switch
                    {
                        BoundDelegateTarget bound => new DelegateValue((DefinitionRef)callee.DeclaringType, instance, bound.Method, bound.Binding),
                        SelectedDelegateTarget selected => new ChoiceValue(View(selected.Condition, types.Boolean, call.Address),
                            Create(selected.True), Create(selected.False), callee.DeclaringType, 64),
                        _ => throw new NotSupportedException(binding.ToString()),
                    };
                    var created = Create(target);
                    output.Add(new ManagedAssignment(call.Address, Local(construction, callee.DeclaringType), created));
                    return AfterConstruction(call);
                }
            }
            var argument = value.Index < 0 && call.Op?.Kind == OpKind.CallDelegate && call.DelegateReceiver is not null
                ? View(operands[1 + call.Arguments.Length], type, call.Address)
                // 被吸收的判空要求接收者就是判过的值：换成默认值后 callvirt 必然抛出。
                : value.Index < 0 && absorbedChecks.Contains(contents[i]) && oracle.ReceiverUsed(call) ? Argument(call, value, type, contents[i], arguments, output)
                : Unconstrained(shape, value, type, contents[i], output) ?? Argument(call, value, type, contents[i], arguments, output);
            if (type is not null && Overlaid(argument, type, call.Address) is { } twin) argument = twin;
            if (value.Index < 0)
            {
                receiver = argument;
                callee = callee.OnReceiverInstance(receiver.Type);
            }
            else managed.Add(argument);
        }
        if (construction is not null)
        {
            output.Add(new ManagedAssignment(call.Address, Local(construction, callee.DeclaringType), new NewObjectValue(callee, managed)
            {
                Pending = Inaccessible(callee, call.Address),
            }));
            return AfterConstruction(call);
        }
        var dispatched = Dispatches(shape);
        if (dispatched && receiver is not null && callee.Method is { IsVirtual: true, Slot: >= 0 }) callee = Calls.DispatchResolution.Reachable(types, analysis.Method.Method.Owner, callee, receiver.Type);
        var constraint = TypeOracle.ConstraintOf(call);
        // 无 constrained. 前缀的值类型方法是地址上的直接调用，callvirt 在值类型上不合法。
        var invocation = new ManagedInvocation(callee, receiver, managed,
            Virtual: VirtualCall(callee, receiver, dispatched, receiver is not null && absorbedChecks.Contains(contents[0]) && oracle.ReceiverUsed(call), constraint))
            { Constraint = constraint };
        LocalValue? result = null;
        var returnType = callee.Concrete(callee.Method.ReturnType);
        if (!ManagedTypes.IsVoid(returnType))
            result = signature.Return?.Transfer == Transfer.ResultBuffer
                ? Local(values.Syms.Out(call, MachineSignature.ReturnIndex, MethodEnvironment.ValueWidth(signature.Return)), returnType)
                : Local(values.Syms.Result(call, 0, signature.Return is { } ret ? MethodEnvironment.ValueWidth(ret) : Width(returnType)), returnType);
        var tail = call.Kind is CallKind.Tail or CallKind.TailIndirect;
        // IL2CPP 对 String 构造的生成约定：newobj String..ctor(args) 会生成为以空接收者调用同参数表的实例方法 String.CreateString(args)，
        // 不经对象分配，直接返回新字符串；还原只按声明类型、无泛型、空接收者与参数类型全同匹配。
        if (result is not null && StringConstructor(callee, receiver, managed, analysis.Method.Method.Owner) is { } stringCtor)
        {
            var returnsValue = oracle.ReturnType is { } target && !ManagedTypes.IsVoid(target);
            output.Add(new ManagedAssignment(call.Address, result, new NewObjectValue(stringCtor, managed)));
            if (tail) return new Statement(new ManagedReturn(call.Address, returnsValue ? result : null));
            if (call.DoesNotReturn && ManagedTypes.IsVoid(oracle.ReturnType))
                return new Statement(new ManagedReturn(call.Address, null));
            return null;
        }
        // 尾调用原样返回被调用者的结果寄存器；两者的返回类型不同（如按值返回的单字段结构体与其字段）时，返回值是同一段位在调用方返回类型下的值。
        if (tail && result is not null && oracle.ReturnType is { } own && !ManagedTypes.IsVoid(own) && !own.Equals(returnType)
            && !(ManagedTypes.IsReferenceType(own) && ManagedTypes.IsReferenceType(returnType))
            && signature.Return is { Transfer: Transfer.Value } returned && analysis.Signature.Return is { Transfer: Transfer.Value } caller
            && MethodEnvironment.ValueWidth(caller) <= MethodEnvironment.ValueWidth(returned))
        {
            output.Add(AccessChecked(new ManagedCall(call.Address, invocation, result)));
            var bits = values.Syms.Result(call, 0, MethodEnvironment.ValueWidth(returned));
            return new Statement(new ManagedReturn(call.Address, View(values.Syms.Slice(bits, 0, MethodEnvironment.ValueWidth(caller)), own, call.Address)));
        }
        if (tail)
        {
            // 尾调用即调用后返回：结果寄存器原样返回，调用方没有返回值时丢弃。
            var returnsValue = oracle.ReturnType is { } target && !ManagedTypes.IsVoid(target);
            if (returnsValue && result is null) return new Statement(new ManagedHole(call.Address, "调用 尾调用的被调方法没有返回值", true));
            output.Add(AccessChecked(new ManagedCall(call.Address, invocation, returnsValue ? result : null) { Inlined = call.Inlined || shape.LocalCopy, ConstructorProofOnly = ancestor is not null }));
            return new Statement(new ManagedReturn(call.Address, returnsValue ? result : null));
        }
        var lowered = AccessChecked(new ManagedCall(call.Address, invocation, result) { Inlined = call.Inlined || shape.LocalCopy, ConstructorProofOnly = ancestor is not null });
        output.Add(lowered);
        // 提升的单元由调用写出的版本承接；其他结果缓冲区（不透明返回值、未提升的可寻址局部、堆上的位置）要把结果写到调用者给出的位置。
        if (result is not null && signature.Return is { Transfer: Transfer.ResultBuffer } buffer
            && call.ArgumentIndex(buffer.Pieces[0].Register) is var position && (buffer.Size < 0 || position >= 0 && !IsPromotedCell(arguments[position])))
        {
            if (position < 0 || oracle.Locate(arguments[position], buffer.Size < 0 ? -1 : buffer.Size * 8) is not { } home)
            {
                var reason = buffer.Size < 0 ? "调用 不透明返回值的位置未知" : $"调用 结果缓冲区的位置 {arguments[position]}";
                output.Add(new ManagedHole(call.Address, reason, false));
                holes.Add(new(call.Address, reason));
            }
            else if (LocationValue(home, call.Address, store: true) is var target)
                output.Add(target is LocalValue local ? new ManagedAssignment(call.Address, local, result) : new ManagedStore(call.Address, target, result));
        }
        if (call.DoesNotReturn && ManagedTypes.IsVoid(oracle.ReturnType))
            return new Statement(new ManagedReturn(call.Address, null));
        return null;
    }

    /// <summary>
    /// IL2CPP 把 newobj String..ctor(args) 生成为以空接收者调用同参数表的实例方法 String.CreateString(args)；
    /// 新版 corlib 的 CreateString 只转调静态方法 String.Ctor(args)，内联之后剩下后者；String 自己里面的是那次转调，不还原。
    /// 只按声明类型、无泛型、接收者（静态的没有，实例的为空常量）和逐参数类型全同匹配，匹配不到返回 null。
    /// </summary>
    internal static MethodRef? StringConstructor(MethodRef callee, ManagedValue? receiver, IReadOnlyList<ManagedValue> arguments, TypeDef caller)
    {
        var method = callee.Method;
        if (method.Owner.FullName != "System.String" || !(method.IsStatic ? method.Name == "Ctor" && caller != method.Owner : method.Name == "CreateString" && receiver is ConstantValue { Bits: 0 })
            || method.GenericParameters.Count != 0 || callee.TypeArguments.Count != 0 || callee.MethodArguments.Count != 0
            || arguments.Count != method.Parameters.Count) return null;
        var constructor = method.Owner.Methods.FirstOrDefault(m => m is { Name: ".ctor", IsStatic: false }
            && m.GenericParameters.Count == 0 && m.Parameters.Count == method.Parameters.Count
            && m.Parameters.Zip(method.Parameters).All(p => TypeRefs.SameInstantiation(p.First.Type, p.Second.Type)));
        return constructor is null ? null : new MethodRef(constructor, [], []);
    }

    /// <summary>待证的构造。分配自己不写进方法体，留下它在哪个块、之前有哪些语句，供证明时定出原来的位置。</summary>
    private PendingConstruction Awaited(Call allocation, ulong address, DefinitionRef type, MethodRef? parent)
    {
        var block = values.BlockOf(allocation);
        var index = block.Statements.IndexOf(allocation);
        return new(address, type, parent) { Block = block.Start, Allocation = allocation.Address, Earlier = block.Statements.Take(index).Select(s => s.Address).Except(block.Statements.Skip(index).Select(s => s.Address)).ToHashSet() };
    }

    /// <summary>构造函数没有返回值；以尾调用进入时，构造之后就是返回。</summary>
    private static Statement? AfterConstruction(Call call) => ReturnsAfter(call) ? new Statement(new ManagedReturn(call.Address, null)) : null;

    /// <summary>尾调用（直接或经指针）进入被调方法后不再回到这里，调用之后就是返回。</summary>
    internal static bool ReturnsAfter(Call call) => call.Kind is CallKind.Tail or CallKind.TailIndirect;

    /// <summary>
    /// 调用按接收者的实际类型分派。经确定的 MethodInfo 取出的方法指针直接进入该方法体：写成 callvirt 会分派到接收者的重写，
    /// 共享代码里的 base 调用因此会回到自身。
    /// </summary>
    internal static bool Dispatches(CallShape shape) =>
        shape.IsDispatch || shape.Call is { Resolved: not null, ExactEntry: false, Kind: CallKind.Indirect or CallKind.TailIndirect };

    /// <summary>
    /// 是否写成 callvirt：有接收者且需要分派或保留被吸收的判空。
    /// 无 constrained. 前缀的值类型方法在托管地址上直接调用，不分派也不判空。
    /// </summary>
    internal static bool VirtualCall(MethodRef callee, ManagedValue? receiver, bool dispatched, bool absorbed, TypeRef? constraint) =>
        receiver is not null
        && !(callee.Method.Owner.IsValueType && constraint is null)
        && (dispatched || !callee.Method.IsOverridable && absorbed);

    /// <summary>调用对当前方法不可访问时标记为待证调用，由内联的逆按可访问包装的模板证明折回。</summary>
    private ManagedCall AccessChecked(ManagedCall call)
    {
        var invocation = call.Invocation;
        if (call.Pending is not null || call.Inlined) return call;
        if (invocation.Method.Method.Owner == analysis.Method.Method.Owner) return call;
        if (ManagedAccess.Method(types, analysis.Method.Method.Owner, invocation.Method, invocation.Method.Method.IsStatic ? null : invocation.Receiver?.Type)) return call;
        return call with { Pending = new PendingAccess(call.Address, $"内存 调用 {invocation.Method.Method} 对调用方不可访问", false) };
    }

    /// <summary>
    /// 被调方不读取的实参：原生代码不维护这些寄存器，内容与参数类型不兼容时，接收者取类型兼容的 this，ref 取一个新局部的地址，其他取默认值。
    /// 这是推断：被调方的行为与该实参无关，任何类型正确的值都等价。
    /// </summary>
    private ManagedValue? Unconstrained(Calls.CallShape shape, MachineValue value, TypeRef type, Sym content, List<ManagedStatement> output)
    {
        ManagedValue Default(TypeRef type) => types.Kind(type) == TypeKind.Struct ? new ComposedValue(type, []) : new ConstantValue(0, type, Width(type));
        switch (oracle.Supply(shape, value, type, content))
        {
            case ArgumentSupply.This:
                return new ArgumentValue(-1, oracle.Parameter(-1)!, Width(oracle.Parameter(-1)!));
            case ArgumentSupply.Default when type is ByRefRef { Element: var element }:
                var unread = NewLocal(element);
                output.Add(new ManagedAssignment(shape.Call.Address, unread, Default(element)));
                return new AddressValue(unread);
            case ArgumentSupply.Default:
                return Default(type);
            default:
                return null;
        }
    }

    /// <summary>
    /// 一个 IL 实参。按值传递时为内容的视图；按副本传递时为被指单元在调用前的内容；
    /// ref 实参指向已提升的单元时成为局部：调用前写入原内容，调用写出的值即该局部，再取其地址。
    /// </summary>
    private ManagedValue Argument(Call call, MachineValue value, TypeRef type, Sym content, IReadOnlyList<Sym> arguments, List<ManagedStatement> output)
    {
        switch (value.Transfer)
        {
            case Transfer.Value:
                return View(content, type, call.Address);
            case Transfer.Copy:
                {
                    var stored = values.CellContent(call, value, arguments, write: false);
                    if (stored is not null) return View(stored, type, call.Address);
                    return SymTable.Resolve(content) is var p && oracle.Locate(p, value.Size < 0 ? -1 : value.Size * 8) is { } location
                        ? LocationValue(location, call.Address) : Hole(call.Address, "调用 副本实参的内容未知", type);
                }
            case Transfer.Reference:
                {
                    var element = type is ByRefRef byRef ? byRef.Element : type;
                    // 不透明值没有固定位宽，只按位置定位。
                    var elementBits = SharedTypes.IsVariableSized(element) ? -1 : types.Kind(element) == TypeKind.Struct ? types.Size(element) * 8 : Math.Max(8, Width(element));
                    if (SymTable.Resolve(content) is LocalSym escaped && analysis.Memory.Find(escaped.Space, escaped.Offset, 1) is { Promoted: false })
                        return oracle.Locate(escaped, elementBits) is { } escapedLocation
                            ? new AddressValue(LocationValue(escapedLocation, call.Address)) : Hole(call.Address, $"调用 ref 实参指向的可寻址局部 {escaped}", type);
                    if (SymTable.Resolve(content) is LocalSym)
                    {
                        var local = NewLocal(element);
                        if (values.CellContent(call, value, arguments, write: false) is { } before)
                            output.Add(new ManagedAssignment(call.Address, local, View(before, element, call.Address)));
                        if (call.Memory.Any(m => m.Write && m.Value == value.Index))
                            locals[values.Syms.Out(call, value.Index, value.Size * 8)] = local;
                        return new AddressValue(local);
                    }
                    if (oracle.TypeOf(content) is ByRefRef or PointerRef)
                    {
                        // 地址同时是外层结构体和它第一个字段的：要的是字段时写成字段的地址。枚举字段就是它的底层整数。
                        if (oracle.TypeOf(content) is ByRefRef && oracle.Locate(content, elementBits) is { Path.Count: > 0 } inner && TypeOracle.SameValue(inner.Type, element))
                            return AddressOf(inner, call.Address);
                        return View(content, type, call.Address);
                    }
                    return (oracle.Locate(content, value.Size < 0 ? -1 : Math.Max(8, value.Size * 8)) ?? oracle.Pointed(content, element)) is { } target
                        ? AddressOf(target, call.Address) : Hole(call.Address, $"调用 ref 实参的位置 {content}", type);
                }
            default:
                return Hole(call.Address, $"调用 实参传递方式 {value.Transfer}", type);
        }
    }

    private bool IsPromotedCell(Sym pointer) =>
        SymTable.Resolve(pointer) is LocalSym local && analysis.Memory.Find(local.Space, local.Offset, 1) is { Promoted: true };

    private Terminator? LowerRuntime(Block block, int index, Call call, RuntimeOp op, IReadOnlyList<Sym> arguments, List<ManagedStatement> output)
    {
        var tail = call.Kind is CallKind.Tail or CallKind.TailIndirect;
        var context = new RuntimeContext(this, block, index, call, op, arguments, output);
        if (RuntimeOps.Of(op.Kind)?.Lower is { } lower && lower(context, out var terminal))
        {
            if (terminal is not null) return new Statement(terminal);
            if (!tail) return null;
            // 运行时尾调用与普通尾调用相同：结果寄存器按当前方法的返回类型解释。
            var returned = oracle.ReturnType is { } type && !ManagedTypes.IsVoid(type) ? View(context.Result, type, call.Address) : null;
            return new Statement(new ManagedReturn(call.Address, returned));
        }
        holes.Add(new(call.Address, $"运行时 {op.Kind}"));
        if (tail) return new Statement(new ManagedHole(call.Address, $"运行时 {op}", true));
        output.Add(new ManagedHole(call.Address, $"运行时 {op}", false));
        return null;
    }

    /// <summary>运行时操作下降的上下文。</summary>
    private sealed class RuntimeContext(BodyBuilder owner, Block block, int index, Call call, RuntimeOp op, IReadOnlyList<Sym> arguments, List<ManagedStatement> output) : IRuntimeLowering
    {
        public ManagedTypes Types => owner.types;
        public Call Call => call;
        public RuntimeOp Op => op;
        public bool InNativeHandler => block.Handler is not null;
        public TypeRef? ClassOperand => owner.oracle.ClassOperand(call);
        public IReadOnlyList<Sym> Arguments { get; } = arguments.Take(call.OriginalArgumentCount).ToArray();
        public Sym Result => owner.values.Syms.Result(call, 0, RuntimeOps.Of(op.Kind)?.ResultWidths?.Invoke(call) is [var width] ? width : 64);
        public Sym ResultAt(int result) => owner.values.Syms.Result(call, result + 1, RuntimeOps.Of(op.Kind)!.ResultWidths!(call)[result]);
        public ManagedValue Input(int index)
        {
            var input = RuntimeOps.Of(op.Kind)!.Inputs!(call, Arguments, owner.oracle)[index];
            if (input.Kind == RuntimeInputKind.Value) return owner.View(input.Value, input.Type, call.Address);
            if (input.Kind == RuntimeInputKind.Pointee && owner.values.CellContent(call, input.Pointee, arguments, false) is { } content)
                return owner.View(input.Width > 0 ? owner.values.Syms.Slice(content, input.Low, input.Width) : content, input.Type, call.Address);
            return input.Type is { } type && owner.oracle.Locate(input.Value, owner.types.StorageBits(type)) is { } location
                ? owner.LocationValue(location, call.Address) : owner.Hole(call.Address, "运行时 输入位置未知", input.Type);
        }
        public void Assign(int index, ManagedValue value)
        {
            var input = RuntimeOps.Of(op.Kind)!.Inputs!(call, Arguments, owner.oracle)[index];
            if (input.Type is not { } type || owner.oracle.Locate(input.Value, owner.types.StorageBits(type)) is not { } location)
            {
                output.Add(new ManagedHole(call.Address, "运行时 输出位置未知", false));
                owner.holes.Add(new(call.Address, "运行时 输出位置未知"));
                return;
            }
            var target = owner.LocationValue(location, call.Address, store: true);
            output.Add(target is LocalValue local ? new ManagedAssignment(call.Address, local, value) : new ManagedStore(call.Address, target, value));
        }
        public TypeRef? TypeOf(Sym sym) => owner.oracle.TypeOf(sym);
        public LocalValue Local(Sym sym, TypeRef type) => owner.Local(sym, type);
        public LocalValue Temporary(TypeRef type) => owner.NewLocal(type);
        public void Emit(ManagedStatement statement) => output.Add(statement);
        public void AwaitConstruction()
        {
            owner.constructions[(ResultSym)Result] = call;
            if (owner.inlinedConstructions.Find(call) is not { } inlined) return;
            var local = owner.Local(Result, inlined.Type);
            owner.pendingConstructions[local.Variable] = owner.Awaited(call, inlined.Address, inlined.Type, inlined.Base);
        }
        public MethodRef? ExceptionConstructor(string fullName) => owner.Constructor(fullName);
        public bool IsCurrent(MethodRef target) => target.Method == owner.analysis.Method.Method;
        public ManagedValue Hole(string reason, TypeRef? type) => owner.Hole(call.Address, reason, type);

        public bool InFault => owner.regions.Any(r => !r.IsCatch && r.Handler.Contains(block));

        public Sym? ClassOwner(Sym klass) => owner.oracle.ClassOwner(klass);

        public bool InitializesNext(TypeRef type) => owner.effects.Initializes(block, index + 1, type, owner.analysis.ConstructorInputs);

        public bool InCatchOf(Sym exception) => owner.regions.Any(r => r.IsCatch && r.Handler.Contains(block)
            && SymTable.Resolve(exception) is ReadSym read && owner.oracle.Decompose(read.Address) is (ResultSym { Site: var begin }, 0, null, _) && ReferenceEquals(begin, r.BeginCatch));

        public bool KnownNonNull(Sym target) => owner.effects.KnownNonNull(block, index, target);

        public bool AbsorbBounds(Sym position, Sym length) => owner.effects.BoundsAbsorbed(block, index + 1, position, length);

        public bool Absorb(Sym target)
        {
            return owner.effects.Absorbed(block, index + 1, target, owner.absorbedChecks);
        }

        public ManagedValue Field(ManagedValue receiver, FieldRef field) => owner.FieldAccess(receiver, field, owner.FieldType(field, null), true, call.Address);
    }

    private MethodRef? Constructor(string exception) => oracle.ExceptionType(exception) is { } type
        ? type.Definition.Methods.FirstOrDefault(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters.Count == 0) is { } ctor ? new MethodRef(ctor, [], []) : null
        : null;
}

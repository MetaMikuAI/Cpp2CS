using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Lowering;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>调用的下降：按机器签名重组实参、构造与内联证明、运行时操作。</summary>
internal sealed partial class BodyBuilder
{
    private Terminator? LowerCall(Block block, int index, Call call, List<ManagedStatement> output)
    {
        var arguments = values.Arguments(call);
        var shape = analysis.Environment.Shape(call);
        if (call.Op is { } op && shape.IsRuntime)
            return LowerRuntime(block, index, call, op, arguments, output);
        var signature = shape.Signature;
        var binding = oracle.Binding(call);
        var callee = binding.Method;
        var targetFailure = (shape.HasMixedAbi ? null : shape.TargetProblem) ?? (callee is null ? binding.Reason : signature is null ? "托管目标的机器签名未证" : null);
        var origin = call.Resolved is not null || call.Op is not null ? "分派" : "原生入口";
        if (callee is not null && targetFailure is null && ambiguousFoldedCalls.TryGetValue(call.Address, out var foldedSurviving) && foldedSurviving.Count > 1)
        {
            ambiguousFoldedBlocks.Add(block);
            binding = binding with { SurvivingCandidates = foldedSurviving, FoldedAmbiguous = true };
        }
        callResolutions.Add(binding.At(call.Address, call.Target is Const native ? native.Value : null, oracle.TypeRevision,
            block.Index, shape.EntryCandidates, origin, targetFailure));
        if (signature is null || callee is null)
        {
            var site = call.Target is Const address ? $"入口 0x{address.Value:x}" : "间接目标";
            return CallHole(call, output, $"调用 {site}：{targetFailure}", "recovery.CallTargets");
        }
        var contents = signature.Arguments.Select(v => values.ArgumentContent(call, v, arguments)).ToArray();
        // 分配之后的实例构造：合为 newobj（委托为委托构造），接收者不作为值出现。
        var construction = TypeOracle.AllocatedReceiver(callee, signature, contents) is { } allocated && constructions.Contains(allocated) ? allocated : null;
        if (construction is not null)
        {
            var prelude = locals.TryGetValue(construction, out var existing) && pendingConstructions.TryGetValue(existing.Variable, out var pending)
                && pending.Address == call.Address && pending.Target.Equals(callee);
            if (effects.ConstructionProblem(construction.Site, call, callee, prelude) is { } problem)
            {
                if (prelude) pendingConstructions.Remove(existing!.Variable);
                var type = oracle.ClassOperand(construction.Site) ?? callee.DeclaringType;
                var reason = $"构造 分配 0x{construction.Site.Address:x} 与构造 0x{call.Address:x} 不能合并：{problem.Reason}";
                output.Add(new ManagedAssignment(call.Address, Local(construction, type), Hole(construction.Site.Address, reason, type, ConstructionBlocker.Code, problem)));
                return call.Kind == CallKind.Tail ? new Statement(new ManagedReturn(call.Address, null)) : null;
            }
        }
        // newobj 必须指名分配类型自己的构造函数。调用的是基类构造时，原生代码内联了分配类型的构造函数：
        // 先写成新对象上的基类构造调用，由内联的逆以分配类型的构造函数为模板证明（InlineConstructions）。
        LocalValue? pendingReceiver = null;
        if (construction is not null && oracle.ClassOperand(construction.Site) is DefinitionRef allocatedType && callee.DeclaringType is DefinitionRef declaring
            && allocatedType.Definition != declaring.Definition)
        {
            pendingReceiver = Local(construction, allocatedType);
            pendingConstructions[pendingReceiver.Variable] = new(construction.Site.Address, call.Address, allocatedType, callee);
            construction = null;
        }
        var constructionOrigin = construction is null ? null : new NativeConstruction(construction.Site.Address, call.Address, (DefinitionRef)callee.DeclaringType, callee);
        var delegateTarget = construction is null ? null : oracle.ConstructedDelegate(callee, signature, contents);
        var managed = new List<ManagedValue>();
        ManagedValue? receiver = null;
        var checkedDirect = checkedDirectCalls.Contains(call);
        for (var i = 0; i < signature.Arguments.Length; i++)
        {
            var value = signature.Arguments[i];
            if (value.Index < 0 && construction is not null) continue;
            if (value.Index < 0 && pendingReceiver is not null) { receiver = pendingReceiver; continue; }
            var type = TypeOracle.ArgumentType(call, callee, value.Index);
            if (construction is not null && value.Index == 1 && managed.Count == 1 && delegateTarget is { } target)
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
                    BoundDelegateTarget bound => new DelegateValue((DefinitionRef)callee.DeclaringType, instance, bound.Method, bound.Binding) { Origin = constructionOrigin },
                    SelectedDelegateTarget selected => new ChoiceValue(View(selected.Condition, types.Boolean, call.Address),
                        Create(selected.True), Create(selected.False), callee.DeclaringType, 64),
                    _ => throw new NotSupportedException(binding.ToString()),
                };
                var created = Create(target);
                output.Add(new ManagedAssignment(call.Address, Local(construction, callee.DeclaringType), created));
                return call.Kind == CallKind.Tail ? new Statement(new ManagedReturn(call.Address, null)) : null;
            }
            var argument = value.Index < 0 && values.DelegateReceiver(call) is { } captured
                ? View(captured, type, call.Address)
                : Argument(shape, value, type, contents[i], arguments, output);
            if (value.Index < 0) receiver = argument;
            else managed.Add(argument);
        }
        if (construction is not null)
        {
            output.Add(new ManagedAssignment(call.Address, Local(construction, callee.DeclaringType), new NewObjectValue(callee, managed)
            { Origin = constructionOrigin }));
            return call.Kind == CallKind.Tail ? new Statement(new ManagedReturn(call.Address, null)) : null;
        }
        var dispatched = shape.IsDispatch || call.Resolved is not null && call.Kind is CallKind.Indirect or CallKind.TailIndirect;
        var invocation = new ManagedInvocation(callee, receiver, managed, Virtual: receiver is not null
            && (dispatched || checkedDirect)) { Constraint = TypeOracle.ConstraintOf(call) };
        LocalValue? result = null;
        var returnType = callee.Concrete(callee.Method.ReturnType);
        if (!ManagedTypes.IsVoid(returnType))
            result = signature.Return?.Transfer == Transfer.ResultBuffer
                ? Local(values.Syms.Out(call, MachineSignature.ReturnIndex, MethodEnvironment.ValueWidth(signature.Return)), returnType)
                : Local(values.Syms.Result(call, 0, signature.Return is { } ret ? MethodEnvironment.ValueWidth(ret) : Width(returnType)), returnType);
        // 尾调用原样返回被调用者的结果寄存器；两者的返回类型不同（如按值返回的单字段结构体与其字段）时，返回值是同一段位在调用方返回类型下的值。
        if (call.IsTail && result is not null && oracle.ReturnType is { } own && !ManagedTypes.IsVoid(own) && !own.Equals(returnType)
            && !(ManagedTypes.IsReferenceType(own) && ManagedTypes.IsReferenceType(returnType))
            && signature.Return is { Transfer: Transfer.Value } returned && analysis.Signature.Return is { Transfer: Transfer.Value } caller
            && MethodEnvironment.ValueWidth(caller) <= MethodEnvironment.ValueWidth(returned))
        {
            output.Add(new ManagedCall(call.Address, invocation, result));
            var bits = values.Syms.Result(call, 0, MethodEnvironment.ValueWidth(returned));
            return new Statement(new ManagedReturn(call.Address, View(values.Syms.Slice(bits, 0, MethodEnvironment.ValueWidth(caller)), own, call.Address)));
        }
        if (call.IsTail)
        {
            // 尾调用即调用后返回：结果寄存器原样返回，调用方没有返回值时丢弃。
            var returnsValue = oracle.ReturnType is { } target && !ManagedTypes.IsVoid(target);
            if (returnsValue && result is null) return Fail(call.Address, "调用 尾调用的被调方法没有返回值", true, "recovery.CallReturn");
            output.Add(new ManagedCall(call.Address, invocation, returnsValue ? result : null) { Inlined = call.Inlined });
            return new Statement(new ManagedReturn(call.Address, returnsValue ? result : null));
        }
        var lowered = new ManagedCall(call.Address, invocation, result) { Inlined = call.Inlined };
        output.Add(lowered);
        // 提升的单元由调用写出的版本承接；其他结果缓冲区（不透明返回值、未提升的可寻址局部、堆上的位置）要把结果写到调用者给出的位置。
        if (result is not null && signature.Return is { Transfer: Transfer.ResultBuffer } buffer)
        {
            var destination = SymTable.Resolve(values.ArgumentContent(call, buffer, arguments));
            if (!PointeeTransferred(call, buffer, destination, write: true))
            {
                if (destination is LocalSym loc && analysis.Memory.Find(loc.Space, loc.Offset, 1) is { Promoted: true }
                    || oracle.Locate(destination, buffer.Size < 0 ? -1 : buffer.Size * 8) is not { } home)
                    output.Add(Fail(call.Address, $"调用 结果缓冲区 {destination} 的写回位置未证", false, "recovery.CallReturn").Value);
                else if (LocationValue(home, call.Address, store: true) is var target)
                    output.Add(target is LocalValue local ? new ManagedAssignment(call.Address, local, result) : new ManagedStore(call.Address, target, result));
            }
        }
        if (call.DoesNotReturn && ManagedTypes.IsVoid(oracle.ReturnType))
            return new Statement(new ManagedReturn(call.Address, null));
        return null;
    }

    /// <summary>
    /// 一个 IL 实参。按值传递时为内容的视图；按副本传递时为被指单元在调用前的内容；
    /// ref 实参指向已提升的单元时成为局部：调用前写入原内容，调用写出的值即该局部，再取其地址。
    /// </summary>
    private ManagedValue Argument(CallShape shape, MachineValue value, TypeRef type, Sym content, IReadOnlyList<Sym> arguments, List<ManagedStatement> output)
    {
        var call = shape.Call;
        switch (oracle.Supply(shape, value, type, content))
        {
            case ArgumentSupply.Default: return ManagedValue.Default(types, type);
            case ArgumentSupply.UnprovenReceiver:
                var missing = Hole(call.Address, $"被调方未读取接收者槽，实参来源不能证明为 {type}", type, "recovery.Coerce");
                return oracle.ReceiverEdge(call, type, content) is { } edge
                    ? new ChoiceValue(View(edge.When, types.Boolean, call.Address), View(edge.Argument, type, call.Address), missing, type, Width(type))
                    : missing;
        }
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
                    if (SymTable.Resolve(content) is LocalSym pointer && analysis.Memory.Find(pointer.Space, pointer.Offset, 1) is not { Promoted: false })
                    {
                        var before = values.CellContent(call, value, arguments, write: false);
                        var reads = (value.Access & MemoryAccess.Read) != 0;
                        var writes = (value.Access & MemoryAccess.Write) != 0;
                        if (reads && (before is null || !PointeeTransferred(call, value, pointer, write: false))
                            || writes && !PointeeTransferred(call, value, pointer, write: true))
                            return Hole(call.Address, $"调用 ref 实参 {pointer} 的读取或写回范围未证", type);
                        var local = NewLocal(element);
                        if (reads) output.Add(new ManagedAssignment(call.Address, local, View(before!, element, call.Address)));
                        if (writes) locals[values.Syms.Out(call, value.Index, value.Size * 8)] = local;
                        return new AddressValue(local);
                    }
                    return oracle.ReferenceArgument(content, element) is { } target
                        ? LocationAddress(target, call.Address) : Hole(call.Address, $"调用 ref 实参 {content} 的位置不能证明为 {element}", type);
                }
            default:
                return Hole(call.Address, $"调用 实参传递方式 {value.Transfer}", type);
        }
    }

    // 调用的被指范围本身参与单元划分。只有该单元的完整输入或写回才能用托管局部承接。
    private bool PointeeTransferred(Call call, MachineValue value, Sym pointer, bool write) =>
        value.Size > 0 && pointer is LocalSym local && analysis.Memory.Find(local.Space, local.Offset, value.Size) is { Promoted: true } cell
        && call.Memory.Any(m => m.StackInput is null && m.Write == write && m.Cell == cell.Storage && m.Value == value.Index
            && m.ValueBit == 0 && m.Width == value.Size * 8 && m.ValueWidth == m.Width && m.CellBit == (local.Offset - cell.Start) * 8);

    private Terminator? LowerRuntime(Block block, int index, Call call, RuntimeOp op, IReadOnlyList<Sym> arguments, List<ManagedStatement> output)
    {
        var context = new RuntimeContext(this, block, index, call, op, arguments, output);
        var rule = RuntimeOps.Of(op.Kind);
        if (rule?.Lower is { } lower && lower(context, out var terminal))
        {
            if (terminal is not null) return new Statement(terminal);
            if (!call.IsTail) return null;
            // 运行时尾调用与普通尾调用相同：结果寄存器按当前方法的返回类型解释。
            var returned = oracle.ReturnType is { } type && !ManagedTypes.IsVoid(type) ? View(context.Result, type, call.Address) : null;
            return new Statement(new ManagedReturn(call.Address, returned));
        }
        var reason = rule?.Unrepresented?.Reason;
        MetadataCacheAccess? cache = null;
        if (op.Kind == OpKind.InitializeRuntimeMetadata && arguments.Count > 0 && SymTable.Resolve(arguments[0]) is ConstSym slot
            && types.Model.WritableUsageAt(slot.Value) is { } usage)
        {
            reason = $"元数据槽 {usage.SlotName(slot.Value)}：原子观察当前槽值。{usage.ResolutionEffect}，随后发布非空结果";
            if (arguments.Count == 1 && context.Failure is null) cache = new(MetadataCacheAction.ResolveSlot, slot.Value);
        }
        return CallHole(call, output, context.Failure ?? reason ?? $"运行时 {op}", rule?.Unrepresented?.Code ?? "recovery.RuntimeOperation", cache);
    }

    private Terminator? CallHole(Call call, List<ManagedStatement> output, string reason, string code, MetadataCacheAccess? cache = null, IReadOnlyList<ManagedValue>? inputs = null)
    {
        var hole = Fail(call.Address, reason, call.EndsNormalFlow, code, cache, failedCall: call, inputs: inputs);
        return call.EndsNormalFlow ? hole : AddHole(output, hole);
    }

    /// <summary>运行时操作下降的上下文。</summary>
    private sealed class RuntimeContext(BodyBuilder owner, Block block, int index, Call call, RuntimeOp op, IReadOnlyList<Sym> arguments, List<ManagedStatement> output) : IRuntimeLowering
    {
        public ManagedTypes Types => owner.types;
        public CallingConvention Convention => owner.oracle.Convention;
        public Call Call => call;
        public RuntimeOp Op => op;
        public TypeRef? ClassOperand => owner.oracle.ClassOperand(call);
        public bool DischargeFieldAddress()
        {
            if (owner.oracle.AddressedField(call, out var published) is not { DeclaringType: DefinitionRef declaring } field) return false;
            if (!published)
            {
                Failure = $"字段 {field} 的 FieldInfo 表及最终实例偏移未证实已发布";
                return false;
            }
            return declaring.Definition.IsValueType || KnownNonNull(Arguments[0]);
        }
        public IReadOnlyList<Sym> Arguments { get; } = arguments.Take(call.OriginalArgumentCount).ToArray();
        public Sym Result => owner.values.Syms.Result(call, 0, RuntimeOps.Of(op.Kind)?.ResultWidths?.Invoke(call) is [var width] ? width : 64);
        public Sym ResultAt(int result) => owner.values.Syms.Result(call, result + 1, RuntimeOps.Of(op.Kind)!.ResultWidths!(call)[result]);
        public ManagedValue Input(int index)
        {
            var input = RuntimeOps.Of(op.Kind)!.Inputs!(call, Arguments, owner.oracle)[index];
            if (input.Kind is RuntimeInputKind.Value or RuntimeInputKind.Address) return owner.View(input.Value, input.Type, call.Address);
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
                output.Add(owner.Fail(call.Address, "运行时 输出位置未知", false, "recovery.WriteLocation").Value);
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
            owner.constructions.Add((ResultSym)Result);
            if (Cpp2CS.Kernel.Models.Effects.ConstructionPrelude.Find(owner.analysis, owner.oracle, owner.effects, call) is { } prelude)
            {
                var local = owner.Local(Result, prelude.Type);
                owner.pendingConstructions[local.Variable] = new(call.Address, prelude.Address, prelude.Type, prelude.Base);
            }
        }
        public MethodRef? ExceptionConstructor(string fullName) => owner.Constructor(fullName);
        public ManagedValue Hole(string reason, TypeRef? type) => owner.Hole(call.Address, reason, type);

        public string? Failure { get; private set; }
        public bool DischargeDispatchLookup()
        {
            Failure = owner.effects.DispatchLookup(call).Problem;
            return Failure is null;
        }

        public bool InFault => owner.regions.Any(r => !r.IsCatch && r.Handler.Contains(block));

        public Sym? ClassOwner(Sym klass) => owner.oracle.ClassOwner(klass);

        public bool InitializesNext(TypeRef type) =>
            owner.effects.InitializationTrigger(block, index + 1, type) is not null;

        public bool InCatchOf(Sym exception) => owner.regions.Any(r => r.IsCatch && r.Handler.Contains(block)
            && SymTable.Resolve(exception) is ReadSym read && owner.oracle.Decompose(read.Address) is (ResultSym { Site: var begin }, 0, null, _) && ReferenceEquals(begin, r.BeginCatch));

        public bool KnownNonNull(Sym target) => owner.effects.KnownNonNull(block, index, target);

        public bool AbsorbBounds(Sym position, Sym length) => owner.effects.BoundsAbsorbed(block, index + 1, position, length);

        public bool AbsorbArrayElementTypeCheck(Sym value, Sym array) =>
            owner.effects.ArrayElementTypeCheckAbsorbed(block, index + 1, value, array);

        public bool Absorb(Sym target)
        {
            return owner.effects.Absorbed(block, index + 1, target, owner.checkedDirectCalls);
        }
    }

    private MethodRef? Constructor(string exception) => oracle.ExceptionType(exception) is { } type
        ? ConstructorInitialization.Parameterless(type) : null;
}

using System.Numerics;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Values;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Waist;

namespace Cpp2CS.Kernel.Models.Typing;

public sealed partial class TypeOracle
{
    private HashSet<Variable>? observedVars;
    private Dictionary<Variable, List<Stmt>>? varUsers;

    /// <summary>
    /// 代码折叠多候选按（程序集名，元数据 token）升序消歧（设计图纸 5.4）。
    /// 仅在求精循环收敛后选取，不把选中的方法写进常规绑定。
    /// </summary>
    internal CallBinding ResolveWithFoldedTieBreak(Call call)
    {
        var baseBinding = Binding(call);
        if (baseBinding.Method is not null) return baseBinding;
        if (baseBinding.SurvivingCandidates is not { Count: > 1 } surviving) return baseBinding;

        // 同一快照里其余待消歧调用的形参宽度尚未确定。只限制取首项，保留常规核对的候选和次序。
        var pendingReads = CollectReturnReadWidths(call, pendingOnly: true);
        foreach (var candidate in surviving)
        {
            if (pendingReads.Count > 0 && CandidateDefinedReturnBits(candidate.Concrete(candidate.Method.ReturnType)) is { } bits
                && (abi.Machine(candidate, out _) is not { } signature || !CoversReturnReads(signature, bits, pendingReads)))
                continue;
            return new CallBinding(candidate, "折叠候选不唯一（按程序集与 token 升序取首项）")
            {
                SurvivingCandidates = surviving,
                FoldedAmbiguous = true,
            };
        }

        // 未产生调用事实时，后续诊断仍从常规绑定读取原因。
        return callees[call] = baseBinding with { Reason = "折叠候选的返回位宽均不足以供另一未定折叠调用按寄存器全宽读取" };
    }

    private static MethodRef[] OrderFoldedCandidates(IEnumerable<MethodRef> candidates) =>
        candidates
            .Distinct(NativeBindings.MethodInstances)
            .OrderBy(static m => m.Method.Owner.Assembly, StringComparer.Ordinal)
            .ThenBy(static m => m.Method.Token)
            .ThenBy(static m => NativeBindings.Key(m), StringComparer.Ordinal)
            .ToArray();

    /// <summary>
    /// 逐个候选按其自身机器签名核对代码折叠调用点（设计图纸 5.4）：
    /// 1. 实参寄存器与隐藏 MethodInfo 槽在调用点有定义；
    /// 2. 接收者、各实参类型与候选声明相容（含 ECMA-335 构造函数合法性）；
    /// 3. 返回值寄存器的活跃度与用途类型与候选返回类型相容。
    /// 候选之间 ABI 不同时不再整体放弃，各按各的签名核对。
    /// </summary>
    private CallBinding ResolveFoldedCall(Call call, CallShape shape, IReadOnlyList<Sym> inputs)
    {
        var forms = shape.CandidateForms.Count > 0
            ? shape.CandidateForms
            : shape.Candidates.Select(c => (Method: c, Signature: shape.Signature, Problem: (string?)null)).ToArray();

        // 0. 跨所有候选的 MethodInfo 槽先检查是否有显式隐藏 MethodInfo 实体直接指名唯一实例。
        if (TryResolveFoldedHiddenMethodInfo(call, shape, forms, inputs, out var hiddenBinding))
            return hiddenBinding;

        EnsureCallUseIndex();
        var observedResultTypes = CollectObservedReturnTypes(call, out var liveResultRegs, out var resultDereferenced);
        var maxObservedReadBits = CollectReturnReadWidths(call, pendingOnly: false);

        var surviving = new List<MethodRef>();
        string? singleEvidence = null;
        string? lastGenericFailure = null;
        var allSameDefinition = forms.Count > 0 && forms.All(f => f.Method.Method == forms[0].Method.Method);

        var hasExactAllocatedCtor = false;
        var hasDirectBaseCtor = false;
        var callerIsRefCtor = method.Method.IsReferenceConstructor && method.Method.Owner.BaseType is not null;
        foreach (var (cand, candSig, _) in forms)
        {
            if (candSig is null || !cand.Method.IsReferenceConstructor) continue;
            if (callerIsRefCtor && ConstructorInitialization.IsTarget(method, cand))
                hasDirectBaseCtor = true;
            if (!hasExactAllocatedCtor && candSig.This is { Transfer: Transfer.Value } selfPiece
                && TryReadValueArg(call, selfPiece, inputs, out var selfSym)
                && SymTable.Resolve(selfSym) is ResultSym { IsAllocatedObject: true } alloc
                && ClassOperand(alloc.Site) is { } allocType
                && TypeRefs.SameInstantiation(allocType, cand.DeclaringType))
            {
                hasExactAllocatedCtor = true;
            }
        }

        foreach (var (entry, candSig, _) in forms)
        {
            if (candSig is null) continue;
            if (!TryMatchFoldedCandidate(call, shape, entry, candSig, inputs, liveResultRegs, observedResultTypes, resultDereferenced, maxObservedReadBits, hasExactAllocatedCtor, hasDirectBaseCtor, allSameDefinition,
                out var matched, out var evidence, out var genericFailure))
            {
                if (genericFailure is not null) lastGenericFailure ??= genericFailure;
                continue;
            }
            if (matched is not null)
            {
                surviving.Add(matched);
                singleEvidence ??= evidence;
            }
        }

        var ordered = OrderFoldedCandidates(surviving);
        if (ordered.Length == 1)
            return new CallBinding(ordered[0], singleEvidence ?? "调用现场与入口候选一致");

        if (ordered.Length > 1)
            return new CallBinding(null, "多个托管方法共用入口，调用现场未能区分")
            {
                SurvivingCandidates = ordered,
            };

        if (allSameDefinition && lastGenericFailure is not null)
            return new CallBinding(null, lastGenericFailure);

        return new CallBinding(null, "没有与调用现场相容的入口候选");
    }

    private bool TryResolveFoldedHiddenMethodInfo(
        Call call,
        CallShape shape,
        IReadOnlyList<(MethodRef Method, MachineSignature? Signature, string? Problem)> forms,
        IReadOnlyList<Sym> inputs,
        out CallBinding binding)
    {
        binding = null!;
        MethodRef? found = null;
        string? foundEvidence = null;
        var sawStrictMismatch = false;
        var distinctMethodInfoPieces = forms
            .Select(static f => f.Signature?.MethodInfo)
            .OfType<AbiPiece>()
            .Distinct()
            .ToArray();
        // 只有全部候选共享同一 MethodInfo 槽位且非混合 ABI 时，槽中出现不匹配实体才整体判定失败；
        // 混合 ABI 下某高元候选的 MethodInfo 槽可能正好装着调用方入口残留的自身 MethodInfo，不应阻断低元候选。
        var singleCommonMethodInfoSlot = !shape.HasMixedAbi && distinctMethodInfoPieces.Length == 1;

        foreach (var hidden in distinctMethodInfoPieces)
        {
            var ignored = IsRegisterUnused(shape, hidden.Register);
            var bound = values.BoundInput(call, hidden, MachineSignature.MethodInfoIndex);
            if (bound is null) continue;
            var meta = MetadataOperand(bound.Value.Value);
            if (meta is null) continue;

            if (meta.Kind == SymbolKind.MethodPointer)
            {
                if (singleCommonMethodInfoSlot && !ignored)
                {
                    binding = new CallBinding(null, "隐藏 MethodInfo 实参装入了可执行方法指针");
                    return true;
                }
                continue;
            }

            if (meta is { Kind: SymbolKind.Method, Value: MethodRef exact })
            {
                // 被调方不读取 MethodInfo 时（或混合 ABI 下检查高元槽），忽略调用方入口原样残留在寄存器里的自身 MethodInfo
                if ((ignored || !singleCommonMethodInfoSlot) && NativeBindings.MethodInstances.Equals(exact, method) && IsUntouchedEntryInput(call, hidden))
                    continue;
                var target = GenericContext.Instantiate(exact, method);
                if (shape.ProvesInstance(target) && abi.Machine(target, out _) is { MethodInfo: { } actualHidden } && actualHidden == hidden)
                {
                    var checkedTarget = ManagedTarget(target, bound.Value.Store is { } store
                        ? $"隐藏 MethodInfo 指名入口候选，SP+0x{hidden.Register.Index:x} 的唯一写入 0x{store:x}"
                        : "隐藏 MethodInfo 指名入口候选");
                    if (checkedTarget.Method is null)
                    {
                        if (singleCommonMethodInfoSlot && !ignored) { binding = checkedTarget; return true; }
                        continue;
                    }
                    if (found is not null && !NativeBindings.MethodInstances.Equals(found, checkedTarget.Method))
                    {
                        binding = new CallBinding(null, "隐藏 MethodInfo 指名多个相容实例");
                        return true;
                    }
                    found = checkedTarget.Method;
                    foundEvidence = checkedTarget.Reason;
                }
                else if (singleCommonMethodInfoSlot && !ignored)
                {
                    sawStrictMismatch = true;
                }
            }
            else if (meta is { Kind: SymbolKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> constrained }
                && GenericContext.Instantiate(constrained.Item1, method) is DefinitionRef owner)
            {
                var target = ConstrainedTarget(owner, GenericContext.Instantiate(constrained.Item2, method));
                if (target is not null && shape.ProvesInstance(target)
                    && abi.Machine(target, out _) is { MethodInfo: { } actualHidden } && actualHidden == hidden)
                {
                    var checkedTarget = ManagedTarget(target, "约束 RGCTX 的声明槽和目标入口一致");
                    if (checkedTarget.Method is null)
                    {
                        if (singleCommonMethodInfoSlot && !ignored) { binding = checkedTarget; return true; }
                        continue;
                    }
                    if (found is not null && !NativeBindings.MethodInstances.Equals(found, checkedTarget.Method))
                    {
                        binding = new CallBinding(null, "隐藏 MethodInfo 指名多个相容实例");
                        return true;
                    }
                    found = checkedTarget.Method;
                    foundEvidence = checkedTarget.Reason;
                }
                else if (singleCommonMethodInfoSlot && !ignored)
                {
                    sawStrictMismatch = true;
                }
            }
        }

        if (found is not null)
        {
            binding = new CallBinding(found, foundEvidence ?? "隐藏 MethodInfo 指名入口候选");
            return true;
        }
        if (sawStrictMismatch)
        {
            binding = new CallBinding(null, "隐藏 MethodInfo 与目标入口或机器签名不一致");
            return true;
        }
        return false;
    }

    private IManagedAbi abi => facts.Abi;

    private bool IsRegisterUnused(CallShape shape, Storage register) =>
        shape.UnusedRegister is { } check ? check(register) : shape.Unused.Contains(register);

    private static bool IsUntouchedEntryInput(Call call, AbiPiece piece)
    {
        if (piece.Register.Bank == Bank.Stack) return false;
        var idx = call.CapturedIndex(piece.Register, piece.Width);
        return idx >= 0 && call.Arguments[idx] is Use { Variable.Version: 0 };
    }

    private bool TryMatchFoldedCandidate(
        Call call,
        CallShape shape,
        MethodRef entry,
        MachineSignature candSig,
        IReadOnlyList<Sym> inputs,
        HashSet<Storage> liveResultRegs,
        IReadOnlyList<TypeRef> observedResultTypes,
        bool resultDereferenced,
        Dictionary<Storage, int> maxObservedReadBits,
        bool hasExactAllocatedCtor,
        bool hasDirectBaseCtor,
        bool allSameDefinition,
        out MethodRef? matched,
        out string? evidence,
        out string? genericFailure)
    {
        matched = null;
        evidence = null;
        genericFailure = null;

        // 1. 核对所有输入寄存器在调用点有定义、栈输入有栈指针（且已定位栈写入须在所需位宽上有定义）、MethodInfo 槽合法
        foreach (var (argValue, piece) in candSig.InputPieces())
        {
            if (piece.Register.Bank == Bank.Stack)
            {
                if (call.StackPointer is null) return false;
                if (argValue is { Transfer: Transfer.Value }
                    && values.BoundInput(call, piece, argValue.Index) is { Value: var stackVal }
                    && !IsDefinedAtCall(values.Syms.Slice(stackVal, 0, Math.Min(piece.Width, stackVal.Width))))
                    return false;
                continue;
            }
            if (piece.Register.Bank is not (Bank.Gpr or Bank.Vec)) continue;

            var captured = values.CapturedInput(call, piece.Register, piece.Width, inputs);
            if (captured is null) return false;
            var sliced = values.Syms.Slice(captured, 0, piece.Width);
            var unusedReg = IsRegisterUnused(shape, piece.Register);

            if (argValue is null)
            {
                // MethodInfo 槽（同一泛型定义的共享入口在 MethodInfo 未读时不因未定义而丢弃全部实例）
                if (!(allSameDefinition && unusedReg) && !IsPlausibleMethodInfo(sliced, entry, unusedReg))
                    return false;
            }
            else
            {
                if (!(allSameDefinition && unusedReg) && !IsDefinedAtCall(sliced))
                    return false;
            }
        }

        // 2. 核对返回值寄存器活跃度、用途类型与实际读取位宽（图纸 5.4）
        if (!IsReturnCompatible(call, entry, candSig, liveResultRegs, observedResultTypes, resultDereferenced, maxObservedReadBits))
            return false;

        // 3. 解析接收者与泛型声明类型代入
        var self = candSig.This;
        Sym? receiverSym = null;
        TypeRef? receiverType = null;
        if (self is not null)
        {
            if (self.PointerStorage(Layout) is { Bank: Bank.Gpr } selfReg)
            {
                receiverSym = values.CapturedInput(call, selfReg, Layout.PointerBits, inputs);
                if (receiverSym is not null) receiverSym = values.Syms.Slice(receiverSym, 0, Layout.PointerBits);
            }
            if (receiverSym is not null && call.Op?.Kind != OpKind.CallDelegate)
            {
                receiverType = self.Transfer == Transfer.Reference
                    ? WholeFact<TypeRef>(receiverSym, true, ReceiverElement, TypeRefs.Representations.Equals)
                    : Defined(receiverSym);
                if (receiverType is ByRefRef byRef) receiverType = byRef.Element;
            }
        }

        // 保留既有共享泛型接收者交叉核对（StoredReceiver）
        var corroborated = receiverType is null && self is not null && candSig.MethodInfo is { } miPiece
            && IsRegisterUnused(shape, miPiece.Register)
            && shape is { DirectInstance: not null, InferredDefinition: false }
            && entry.Method is { IsStatic: false, GenericParameters.Count: 0, Owner.GenericParameters.Count: > 0 }
            && shape.EntryCandidates.All(m => m.Method == entry.Method)
            && values.BoundInput(call, miPiece, MachineSignature.MethodInfoIndex)?.Value is { } infoVal
            && MetadataOperand(infoVal) is { Kind: SymbolKind.Method, Value: MethodRef named }
            && named.Method == entry.Method
            ? StoredReceiver(shape, self, receiverSym, inputs, GenericContext.Instantiate(named, method)) : null;
        receiverType ??= corroborated;

        var owner = !entry.Method.IsStatic && entry.Method.Owner.GenericParameters.Count > 0
            ? receiverType.DeclaringInstance(entry.Method.Owner) : null;
        var target = owner is null ? entry : entry with { TypeArguments = owner.Arguments };
        if (owner is not null && !shape.ProvesInstance(target)) return false;

        if (shape.DirectInstance is not null)
        {
            var shared = types.AmbiguousParameters(entry, method);
            if (shared.Method || shape.InferredDefinition && entry.Method.GenericParameters.Count > 0)
            {
                genericFailure = "入口无法确定方法泛型实参，缺少本次调用的 MethodInfo";
                return false;
            }
            if (owner is null && (shared.Owner || shape.InferredDefinition && entry.Method.Owner.GenericParameters.Count > 0))
            {
                genericFailure = "入口无法确定声明类型实参，缺少本次调用的接收者或 MethodInfo";
                return false;
            }
        }

        var validated = ManagedTarget(target, corroborated is not null ? "接收者存储、现场 MethodInfo 与登记入口一致"
            : owner is not null ? "接收者与入口共同确定声明类型" : "调用现场与入口候选一致");
        if (validated.Method is null)
        {
            genericFailure = validated.Reason;
            return false;
        }
        target = validated.Method;

        // 4. 核对 ECMA-335 构造函数与未初始化 this / NewObject 合法性
        if (!CheckConstructorEligibility(call, target, candSig, inputs, hasExactAllocatedCtor, hasDirectBaseCtor))
            return false;

        // 5. 核对类初始化副作用：若候选在调用前会触发声明类型 .cctor，调用方中须有该类型的初始化依据，
        //    避免在代码折叠多候选消歧时无中生有地引入原生代码不存在的 .cctor 触发（图纸 5.4）。
        if (ClassInitialization.TriggersOnCall(target, method) && !HasClassInitEvidence(call, target, candSig, inputs))
            return false;

        // 6. 逐个核对接收者与各实参类型相容性
        if (!CheckCandidateArguments(call, target, candSig, inputs))
            return false;

        matched = target;
        evidence = validated.Reason;
        return true;
    }

    private bool TryReadValueArg(Call call, MachineValue value, IReadOnlyList<Sym> inputs, out Sym sym)
    {
        sym = null!;
        if (value.Pieces is not [var piece] || piece.Register.Bank == Bank.Stack) return false;
        var captured = values.CapturedInput(call, piece.Register, piece.Width, inputs);
        if (captured is null) return false;
        sym = values.Syms.Slice(captured, 0, piece.Width);
        return true;
    }

    private bool IsDefinedAtCall(Sym? sym)
    {
        if (sym is null) return false;
        return Check(sym, 0);

        bool Check(Sym s, int depth)
        {
            if (depth > 8) return true;
            s = SymTable.Resolve(s);
            switch (s)
            {
                case UndefSym:
                    return false;
                case UnknownSym u:
                    if (u.Source is Use { Variable.Version: < 0 }) return false;
                    if (u.Kind is UnknownKind.UnboundEntry or UnknownKind.MissingDefinition)
                        return false;
                    return true;
                case SliceSym slice:
                    return Check(slice.Base, depth + 1);
                case ConcatSym concat:
                    return concat.Parts.Length > 0 && concat.Parts.All(p => Check(p, depth + 1));
                case PhiSym phi:
                    return phi.Sources.Length > 0
                        && phi.AllSources(leaf => Check(leaf, depth + 1), requireEverySource: true, limit: 64);
                case OpSym op:
                    return op.Args.Length == 0 || op.Args.All(a => Check(a, depth + 1));
                case ResultSym res when res.Index > 0:
                    var siteShape = shapes(res.Site);
                    return siteShape.Signature is null && !siteShape.IsRuntime;
                default:
                    return true;
            }
        }
    }

    private bool IsPlausibleMethodInfo(Sym sym, MethodRef candidate, bool unusedByCallee)
    {
        if (!IsDefinedAtCall(sym)) return false;
        sym = SymTable.Resolve(sym);

        // 常量只接受 NULL（0）
        if (sym is ConstSym c) return c.Value == 0;
        // 托管参数、新分配对象、局部栈地址绝不可能是 MethodInfo*
        if (sym is ArgSym or LocalSym or ResultSym { IsAllocatedObject: true }) return false;

        if (sym is EntitySym e)
        {
            if (e.Symbol.Kind == SymbolKind.Method && e.Symbol.Value is MethodRef named)
                return unusedByCallee || named.Method == candidate.Method;
            return e.Symbol.Kind == SymbolKind.Constrained;
        }

        if (MetadataOperand(sym) is { } meta)
        {
            if (meta.Kind == SymbolKind.Method && meta.Value is MethodRef named)
                return unusedByCallee || named.Method == candidate.Method;
            return meta.Kind == SymbolKind.Constrained;
        }

        // 若符号值已有明确的托管类型（对象引用、基元、结构体、ByRef、指针），不可能是 MethodInfo*
        if (Defined(sym) is not null) return false;
        // 未解析的运算/读出/合流：若严格读取且能证明不是元数据来源则保守放行无类型读（如 RGCTX 间接加载）
        return true;
    }

    private bool CheckConstructorEligibility(
        Call call,
        MethodRef candidate,
        MachineSignature candSig,
        IReadOnlyList<Sym> inputs,
        bool hasExactAllocatedCtor,
        bool hasDirectBaseCtor)
    {
        var isRefCtor = candidate.Method.IsReferenceConstructor;
        Sym? selfSym = null;
        if (candSig.This is { Transfer: Transfer.Value } selfVal && TryReadValueArg(call, selfVal, inputs, out var s))
            selfSym = SymTable.Resolve(s);

        // 情形 A：调用方自身是引用类型构造函数（非 System.Object..ctor）
        var callerIsRefCtor = method.Method.IsReferenceConstructor && method.Method.Owner.BaseType is not null;
        if (callerIsRefCtor)
        {
            var usesCallerThis = false;
            foreach (var arg in candSig.Arguments)
            {
                if (arg.Transfer == Transfer.ResultBuffer) continue;
                if (TryReadValueArg(call, arg, inputs, out var argSym) && SymTable.Resolve(argSym) is ArgSym { Index: -1 })
                {
                    usesCallerThis = true;
                    break;
                }
            }

            if (usesCallerThis)
            {
                var uninitReaches = CanReachWithoutThisInit(call);
                if (uninitReaches)
                {
                    // ECMA-335 III.1.8.1.4：this 尚未初始化时只能把 this 传给同类或基类构造函数；
                    // 若候选中存在直接基类/同类构造则精确匹配，否则允许被内联后直达的祖先构造（如 object..ctor）交由下游诊断。
                    if (!isRefCtor || selfSym is not ArgSym { Index: -1 }) return false;
                    if (hasDirectBaseCtor) return ConstructorInitialization.IsTarget(method, candidate);
                    return !candidate.SameInstantiation(method) && types.IsAssignable(method.DeclaringType, candidate.DeclaringType);
                }
                // this 已经在全部支配路径上初始化：不得再次调用构造函数
                if (isRefCtor && selfSym is ArgSym { Index: -1 }) return false;
            }
        }

        // 情形 B：接收者是 NewObject 分配出的新对象
        if (selfSym is ResultSym { IsAllocatedObject: true } allocated)
        {
            var unconstructedReaches = CanReachWithoutObjectInit(allocated, call);
            if (unconstructedReaches)
            {
                // 未构造的新对象只能调用构造函数，不能调用普通实例方法
                if (!isRefCtor) return false;
                if (ClassOperand(allocated.Site) is { } allocType)
                {
                    if (hasExactAllocatedCtor)
                        return TypeRefs.SameInstantiation(allocType, candidate.DeclaringType);
                    return types.IsAssignable(allocType, candidate.DeclaringType);
                }
                return true;
            }
            // 已构造的对象不能再次调用引用类型构造函数
            if (isRefCtor) return false;
        }

        // 情形 C：候选是引用类型构造函数，但接收者既不是 NewObject 也不是构造函数里的 this -> 违反 ECMA-335
        if (isRefCtor)
        {
            if (selfSym is ResultSym { IsAllocatedObject: true }) return true;
            if (callerIsRefCtor && selfSym is ArgSym { Index: -1 } && ConstructorInitialization.IsTarget(method, candidate))
                return true;
            return false;
        }

        // 若静态方法或其他形参直接接收了未构造的 NewObject，同样在 NewObject 构造前非法
        foreach (var arg in candSig.Arguments)
        {
            if (arg.Index < 0 || arg.Transfer == Transfer.ResultBuffer) continue;
            if (TryReadValueArg(call, arg, inputs, out var argSym)
                && SymTable.Resolve(argSym) is ResultSym { IsAllocatedObject: true } allocArg
                && CanReachWithoutObjectInit(allocArg, call))
                return false;
        }

        return true;
    }

    private bool CanReachWithoutThisInit(Call targetCall)
    {
        var targetBlock = values.BlockOf(targetCall);
        var entryBlock = values.Function.EntryBlock;
        var visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var queue = new Queue<Block>();
        visited.Add(entryBlock);
        queue.Enqueue(entryBlock);

        while (queue.TryDequeue(out var block))
        {
            var initHere = false;
            foreach (var stmt in block.Statements)
            {
                if (ReferenceEquals(stmt, targetCall)) return true;
                if (stmt is Call other && IsPotentialThisInitCall(other))
                {
                    initHere = true;
                    break;
                }
            }
            if (initHere) continue;
            foreach (var succ in block.NormalSuccessors)
                if (visited.Add(succ)) queue.Enqueue(succ);
        }
        return false;
    }

    private bool IsPotentialThisInitCall(Call other)
    {
        if (other.Op is not null) return false;
        if (other.Resolved is { } resolved)
        {
            if (!ConstructorInitialization.IsTarget(method, resolved)) return false;
            return PassesSymInReceiverSlot(other, shapes(other).Signature, s => s is ArgSym { Index: -1 });
        }
        var otherShape = shapes(other);
        foreach (var (cand, candSig, _) in otherShape.CandidateForms)
        {
            if (candSig is not null && ConstructorInitialization.IsTarget(method, cand)
                && PassesSymInReceiverSlot(other, candSig, s => s is ArgSym { Index: -1 }))
                return true;
        }
        return false;
    }

    private bool CanReachWithoutObjectInit(ResultSym allocated, Call targetCall)
    {
        var allocBlock = values.BlockOf(allocated.Site);
        var allocIndex = allocBlock.Statements.IndexOf(allocated.Site);
        var allocType = ClassOperand(allocated.Site);
        var visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var queue = new Queue<(Block Block, int StartIndex)>();
        visited.Add(allocBlock);
        queue.Enqueue((allocBlock, allocIndex + 1));

        while (queue.TryDequeue(out var item))
        {
            var (block, startIdx) = item;
            var initHere = false;
            for (var i = startIdx; i < block.Statements.Count; i++)
            {
                var stmt = block.Statements[i];
                if (ReferenceEquals(stmt, targetCall)) return true;
                if (stmt is Call other && IsPotentialObjectInitCall(other, allocated, allocType))
                {
                    initHere = true;
                    break;
                }
            }
            if (initHere) continue;
            foreach (var succ in block.NormalSuccessors)
                if (visited.Add(succ)) queue.Enqueue((succ, 0));
        }
        return false;
    }

    private bool IsPotentialObjectInitCall(Call other, ResultSym allocated, TypeRef? allocType)
    {
        if (other.Op is not null) return false;
        if (other.Resolved is { } resolved)
        {
            if (!resolved.Method.IsReferenceConstructor) return false;
            if (allocType is not null && !types.IsAssignable(allocType, resolved.DeclaringType)) return false;
            return PassesSymInReceiverSlot(other, shapes(other).Signature, s => ReferenceEquals(s, allocated));
        }
        var otherShape = shapes(other);
        foreach (var (cand, candSig, _) in otherShape.CandidateForms)
        {
            if (candSig is not null && cand.Method.IsReferenceConstructor
                && (allocType is null || types.IsAssignable(allocType, cand.DeclaringType))
                && PassesSymInReceiverSlot(other, candSig, s => ReferenceEquals(s, allocated)))
                return true;
        }
        return false;
    }

    private bool PassesSymInReceiverSlot(Call other, MachineSignature? sig, Func<Sym, bool> match)
    {
        if (sig?.This is not { Transfer: Transfer.Value } selfVal) return false;
        if (selfVal.PointerStorage(Layout) is not { Bank: Bank.Gpr } reg) return false;
        var args = values.Arguments(other);
        var cap = values.CapturedInput(other, reg, Layout.PointerBits, args);
        return cap is not null && match(SymTable.Resolve(values.Syms.Slice(cap, 0, Layout.PointerBits)));
    }

    private bool CheckCandidateArguments(Call call, MethodRef candidate, MachineSignature candSig, IReadOnlyList<Sym> inputs)
    {
        foreach (var arg in candSig.Arguments)
        {
            if (arg.Transfer == Transfer.ResultBuffer) continue;
            var expected = ArgumentType(call, candidate, arg.Index);

            if (arg.Transfer == Transfer.Reference)
            {
                var element = expected is ByRefRef byRef ? byRef.Element : expected;
                if (arg.PointerStorage(Layout) is { Bank: Bank.Gpr } ptrReg)
                {
                    var captured = values.CapturedInput(call, ptrReg, Layout.PointerBits, inputs);
                    if (captured is null) return false;
                    var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Layout.PointerBits));
                    if (!IsReferenceArgCompatible(addrSym, element)) return false;
                }
                continue;
            }

            if (arg.Transfer == Transfer.Copy)
            {
                if (arg.PointerStorage(Layout) is { Bank: Bank.Gpr } ptrReg)
                {
                    var captured = values.CapturedInput(call, ptrReg, Layout.PointerBits, inputs);
                    if (captured is null) return false;
                    var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Layout.PointerBits));
                    if (!IsCopyArgCompatible(addrSym, expected, arg.Size)) return false;
                }
                continue;
            }

            // Transfer.Value
            if (arg.Pieces is [var piece] && piece.Register.Bank != Bank.Stack)
            {
                var captured = values.CapturedInput(call, piece.Register, piece.Width, inputs);
                if (captured is null) return false;
                var valSym = SymTable.Resolve(values.Syms.Slice(captured, 0, piece.Width));
                var isDelegateMethodParam = arg.Index == 1 && candidate.Method.IsReferenceConstructor
                    && DelegateFacts.IsRuntimeMethod(candidate.Method);
                if (!IsValueArgCompatible(valSym, expected, isReceiver: arg.Index < 0, isDelegateMethodParam)) return false;
            }
        }

        // 若有 ResultBuffer 返回指针，检查它不是明显的非地址托管值/常量
        if (candSig.Return is { Transfer: Transfer.ResultBuffer } retBuf
            && retBuf.PointerStorage(Layout) is { Bank: Bank.Gpr } retPtrReg)
        {
            var captured = values.CapturedInput(call, retPtrReg, Layout.PointerBits, inputs);
            if (captured is null) return false;
            var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Layout.PointerBits));
            var retType = candidate.Concrete(candidate.Method.ReturnType);
            if (!IsCopyArgCompatible(addrSym, retType, retBuf.Size)) return false;
        }

        return true;
    }

    private bool IsReferenceArgCompatible(Sym addrSym, TypeRef expectedElement)
    {
        if (addrSym is ConstSym) return false;
        if (addrSym is EntitySym e && e.Symbol.Kind is not (SymbolKind.StaticFields or SymbolKind.ThreadStaticFields))
            return false;

        if (addrSym is LocalSym local)
        {
            var cell = memory.Find(local.Space, local.Offset, 1);
            if (cell is not null)
            {
                var cellType = DeclaredCellType(cell);
                if (cellType is not null)
                    return TypeRefs.Representations.Equals(cellType, expectedElement) || Inside(cellType, expectedElement) is not null;
            }
            return true;
        }

        if (ReferenceArgument(addrSym, expectedElement) is not null)
            return true;

        var actual = Defined(addrSym);
        if (actual is ByRefRef actualByRef)
            return TypeRefs.Representations.Equals(actualByRef.Element, expectedElement) || Inside(actualByRef.Element, expectedElement) is not null;
        if (actual is PointerRef actualPtr)
            return ManagedTypes.IsVoid(actualPtr.Element)
                || TypeRefs.Representations.Equals(actualPtr.Element, expectedElement)
                || Inside(actualPtr.Element, expectedElement) is not null;
        if (actual is not null && ManagedTypes.IsReferenceType(actual))
            return false;

        if (Locate(addrSym, -1) is { } place)
            return TypeRefs.Representations.Equals(place.Type, expectedElement) || Inside(place.Type, expectedElement) is not null;

        // 明确的非地址基元或结构体值（如直接的 int/float/struct 实参或字段读取）不能作为 ref 地址
        if (actual is not null && addrSym is ArgSym or ReadSym or ResultSym or OutSym
            && types.Kind(actual) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Struct)
            return false;

        return true;
    }

    private bool IsCopyArgCompatible(Sym addrSym, TypeRef expectedType, int expectedBytes)
    {
        if (addrSym is ConstSym) return false;
        if (addrSym is EntitySym e && e.Symbol.Kind is not (SymbolKind.StaticFields or SymbolKind.ThreadStaticFields))
            return false;

        if (addrSym is LocalSym local)
        {
            var cell = memory.Find(local.Space, local.Offset, 1);
            if (cell is not null)
            {
                var cellType = DeclaredCellType(cell);
                if (cellType is not null)
                    return TypeRefs.Representations.Equals(cellType, expectedType) || Inside(cellType, expectedType) is not null;
            }
            return true;
        }

        var actual = Defined(addrSym);
        if (actual is ByRefRef actualByRef)
            return TypeRefs.Representations.Equals(actualByRef.Element, expectedType) || Inside(actualByRef.Element, expectedType) is not null;
        if (actual is PointerRef actualPtr)
            return ManagedTypes.IsVoid(actualPtr.Element) || TypeRefs.Representations.Equals(actualPtr.Element, expectedType);
        if (actual is not null && ManagedTypes.IsReferenceType(actual))
            return false;
        if (actual is not null && addrSym is ArgSym or ReadSym or ResultSym or OutSym
            && types.Kind(actual) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Struct)
            return false;

        if (Locate(addrSym, expectedBytes > 0 ? expectedBytes * 8 : -1) is { } place)
            return TypeRefs.Representations.Equals(place.Type, expectedType) || Inside(place.Type, expectedType) is not null;

        return true;
    }

    private bool HasClassInitEvidence(Call call, MethodRef candidate, MachineSignature candSig, IReadOnlyList<Sym> inputs)
    {
        var owner = candidate.DeclaringType;
        // 引用类型 newobj 由支配当前调用的前置 NewObject 分配点触发 Runtime::ClassInit
        if (candidate.Method.IsReferenceConstructor && candSig.This is { Transfer: Transfer.Value } selfVal
            && TryReadValueArg(call, selfVal, inputs, out var selfSym)
            && SymTable.Resolve(selfSym) is ResultSym { IsAllocatedObject: true } alloc
            && ClassOperand(alloc.Site) is { } allocType
            && TypeRefs.SameInstantiation(allocType, owner)
            && ClassInitialization.TriggersOnNewObject(allocType))
            return true;

        var block = values.BlockOf(call);
        return HasClassInitEvidence(owner, block, block.Statements.IndexOf(call));
    }

    /// <summary>入口已有保证，或初始化依据严格支配当前求值点。当前位置自身的效果不能作证。</summary>
    internal bool HasClassInitEvidence(TypeRef owner, Block block, int index)
    {
        if (TypeRefs.SameInstantiation(owner, method.DeclaringType)
            && ClassInitialization.OwnerInitializedOnEntry(method.Method))
            return true;
        if (index < 0) return false;

        // 只认显式检查（含守卫合流）及按类初始化规则会触发的语句。单纯引用元数据不算依据。
        viewDominators ??= Dominators.Compute(values.Function);
        var blocks = values.Function.Blocks;
        for (var current = block; ;)
        {
            var limit = ReferenceEquals(current, block) ? index : current.Statements.Count;
            for (var i = limit - 1; i >= 0; i--)
            {
                if (StatementInitializesClass(current.Statements[i], owner))
                    return true;
            }
            if (IsDominatingClassInitGuardMerge(current, owner))
                return true;
            var parent = viewDominators.Idom[current.Index];
            if (parent < 0 || parent == current.Index) break;
            current = blocks[parent];
        }

        return false;
    }

    /// <summary>
    /// 沿支配树定位待证访问源地址（防止路径拆分命中无关副本或自身作证），核对严格支配该点的类初始化依据。
    /// </summary>
    internal bool HasClassInitEvidenceAtSite(TypeRef owner, Block block, int stmtIndex, ulong siteAddress)
    {
        if (siteAddress == 0)
            return HasClassInitEvidence(owner, block, stmtIndex);

        var pIdx = block.Statements.FindIndex(s => s.Address == siteAddress);
        if (pIdx >= 0)
        {
            var idx = stmtIndex >= 0 ? Math.Min(pIdx, stmtIndex) : pIdx;
            return HasClassInitEvidence(owner, block, idx);
        }

        viewDominators ??= Dominators.Compute(values.Function);
        var blocks = values.Function.Blocks;
        for (var current = block; ;)
        {
            var parent = viewDominators.Idom[current.Index];
            if (parent < 0 || parent == current.Index) break;
            current = blocks[parent];
            var idx = current.Statements.FindIndex(s => s.Address == siteAddress);
            if (idx >= 0)
                return HasClassInitEvidence(owner, current, idx);
        }

        return false;
    }

    private bool StatementInitializesClass(Stmt stmt, TypeRef owner)
    {
        if (stmt is Call other)
        {
            if (other.Op is { Kind: OpKind.RunClassConstructor or OpKind.InitClass }
                && ClassOperand(other) is { } initType
                && TypeRefs.SameInstantiation(initType, owner))
                return true;
            if (other.Op is { Kind: OpKind.NewObject }
                && ClassOperand(other) is { } newType
                && TypeRefs.SameInstantiation(newType, owner)
                && ClassInitialization.TriggersOnNewObject(newType))
                return true;
            if (other.Op is { Kind: OpKind.Box }
                && ClassOperand(other) is { } boxType
                && TypeRefs.SameInstantiation(boxType, owner)
                && ClassInitialization.TriggersOnBox(boxType))
                return true;
            if (other.Op is null && other.Target is Const target
                && facts.Helpers.At(target.Value)?.Kind == HelperKind.ClassInit
                && values.Operands(other) is [_, var clsArg, ..]
                && MetadataOperand(clsArg) is { Kind: SymbolKind.Class, Value: TypeRef rawType }
                && TypeRefs.SameInstantiation(rawType, owner))
                return true;
            if (other.Resolved is { } resolved
                && ClassInitialization.TriggersOnCall(resolved, method)
                && TypeRefs.SameInstantiation(resolved.DeclaringType, owner))
                return true;
        }

        if (!ClassInitialization.TriggersOnStaticField(owner))
            return false;

        if (stmt.MemoryWrite is { Width: var writeWidth } && values.Operands(stmt) is [var writeAddr, ..])
        {
            if (IsStaticFieldOf(writeAddr, writeWidth, owner))
                return true;
        }

        if (stmt is OrderedAccess { Stored: null, Width: var readWidth } && values.Operands(stmt) is [var readAddr, ..])
        {
            if (IsStaticFieldOf(readAddr, readWidth, owner))
                return true;
        }

        foreach (var op in values.Operands(stmt))
        {
            if (ContainsDominatingStaticRead(op, stmt, owner))
                return true;
        }

        return false;
    }

    private bool IsStaticFieldOf(Sym address, int width, TypeRef owner) =>
        Locate(address, width) is { Kind: LocationKind.Static or LocationKind.ThreadStatic, Owner: { } fieldOwner }
        && TypeRefs.SameInstantiation(fieldOwner, owner);

    private bool ContainsDominatingStaticRead(Sym sym, Stmt site, TypeRef owner, int depth = 0)
    {
        if (depth > 4) return false;
        sym = SymTable.Resolve(sym);
        switch (sym)
        {
            case ReadSym read:
                return ReferenceEquals(read.Site, site) && IsStaticFieldOf(read.Address, read.Width, owner);
            case SliceSym slice:
                return ContainsDominatingStaticRead(slice.Base, site, owner, depth + 1);
            case ConcatSym concat:
                foreach (var part in concat.Parts)
                    if (ContainsDominatingStaticRead(part, site, owner, depth + 1)) return true;
                return false;
            case OpSym op:
                foreach (var arg in op.Args)
                    if (ContainsDominatingStaticRead(arg, site, owner, depth + 1)) return true;
                return false;
            default:
                return false;
        }
    }

    /// <summary>识别尚未被 F2 折叠的经典类初始化守卫菱形合流块：快路径检测 cctor_finished!=0，慢路径调 ClassInit(owner) 后汇合。</summary>
    private bool IsDominatingClassInitGuardMerge(Block merge, TypeRef owner)
    {
        if (merge.Predecessors.Count != 2) return false;
        var p0 = merge.Predecessors[0];
        var p1 = merge.Predecessors[1];
        return MatchesGuardDiamond(p0, p1, merge, owner) || MatchesGuardDiamond(p1, p0, merge, owner);
    }

    private bool MatchesGuardDiamond(Block guard, Block slow, Block merge, TypeRef owner)
    {
        if (slow.Predecessors.Count != 1 || !ReferenceEquals(slow.Predecessors[0], guard)) return false;
        if (slow.NormalSuccessorCount != 1 || !ReferenceEquals(slow.Successors[0], merge)) return false;
        if (guard.NormalSuccessorCount != 2) return false;
        if (guard.Statements.LastOrDefault() is not Branch branch) return false;

        // 快路径须由 guard 直接跳到 merge，且条件判定 owner->cctor_finished_or_no_cctor != 0
        var takenBlock = guard.Successors[0];
        var fallBlock = guard.Successors[1];
        bool skipWhenTrue;
        if (ReferenceEquals(takenBlock, merge) && ReferenceEquals(fallBlock, slow)) skipWhenTrue = true;
        else if (ReferenceEquals(fallBlock, merge) && ReferenceEquals(takenBlock, slow)) skipWhenTrue = false;
        else return false;

        if (values.Operands(branch) is not [var cond]) return false;
        if (!ChecksCctorFinished(cond, skipWhenTrue, owner)) return false;

        // 慢路径须调用 ClassInit(owner)（含已被 f2.class-init-call 改写为 RunClassConstructor/InitClass 的情形）
        foreach (var s in slow.Statements)
        {
            if (s is Call c)
            {
                if (c.Op is { Kind: OpKind.RunClassConstructor or OpKind.InitClass }
                    && ClassOperand(c) is { } initType
                    && TypeRefs.SameInstantiation(initType, owner))
                    return true;
                if (c.Op is null && c.Target is Const target
                    && facts.Helpers.At(target.Value)?.Kind == HelperKind.ClassInit
                    && values.Operands(c) is [_, var clsArg, ..]
                    && MetadataOperand(clsArg) is { Kind: SymbolKind.Class, Value: TypeRef rawType }
                    && TypeRefs.SameInstantiation(rawType, owner))
                    return true;
            }
        }
        return false;
    }

    private bool ChecksCctorFinished(Sym condition, bool skipWhenTrue, TypeRef owner)
    {
        condition = SymTable.Resolve(condition);
        if (condition is not OpSym { Op.Kind: OperatorKind.Compare, Args: [var left, var right] } cmp)
            return false;
        Sym? tested = null;
        if (SymTable.Resolve(right) is ConstSym { Value: 0 }) tested = left;
        else if (SymTable.Resolve(left) is ConstSym { Value: 0 }) tested = right;
        if (tested is null) return false;

        var wantedCond = skipWhenTrue ? Cond.Ne : Cond.Eq;
        if (cmp.Op.Cond != wantedCond) return false;

        tested = SymTable.Resolve(tested);
        if (tested is SliceSym slice) tested = SymTable.Resolve(slice.Base);
        if (tested is not ReadSym read) return false;
        var addr = SymTable.Resolve(read.Address);
        if (addr is not OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add }, Args: [var cls, var off] })
            return false;
        if (SymTable.Resolve(off) is not ConstSym offset || offset.Value != (ulong)RuntimeLayout.ClassCctorFinishedOrNoCctor)
            return false;
        return MetadataOperand(cls) is { Kind: SymbolKind.Class, Value: TypeRef clsType }
            && TypeRefs.SameInstantiation(clsType, owner);
    }

    private bool IsValueArgCompatible(Sym valSym, TypeRef expected, bool isReceiver, bool isDelegateMethodParam)
    {
        var expKind = types.Kind(expected);

        if (valSym is ConstSym c)
        {
            if (expKind == TypeKind.Reference) return c.Value == 0;
            if (expected is ByRefRef) return false;
            return true;
        }

        if (valSym is LocalSym)
            return expected is ByRefRef or PointerRef || expKind == TypeKind.Pointer;

        if (valSym is EntitySym e)
        {
            return e.Symbol.Kind switch
            {
                SymbolKind.String => expKind == TypeKind.Reference && types.IsAssignable(types.String, expected),
                SymbolKind.Type => AreValueTypesCompatible(types.RuntimeTypeHandle, expected, allowStructScalarCoercion: !isReceiver),
                SymbolKind.Field => AreValueTypesCompatible(types.RuntimeFieldHandle, expected, allowStructScalarCoercion: !isReceiver),
                SymbolKind.Method or SymbolKind.MethodPointer => isDelegateMethodParam && expKind == TypeKind.Pointer,
                // Class / StaticFields / 非委托构造上的 MethodInfo 等运行时元数据实体不是托管值实参
                _ => false,
            };
        }

        // 纯地址加减等无语义整型运算：Defined 返回 null，不误判，但如果已知是托管对象偏移则不能当引用类型传入
        var actual = Defined(valSym);
        if (actual is null)
        {
            // 若是未定型的 ReadSym / OpSym 指针算术且能定位到某托管位置，它代表地址（ByRef/Pointer），不是托管对象引用
            if (expKind == TypeKind.Reference && valSym is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } })
                return false;
            return true;
        }

        return AreValueTypesCompatible(actual, expected, allowStructScalarCoercion: !isReceiver);
    }

    private bool AreValueTypesCompatible(TypeRef actual, TypeRef expected, bool allowStructScalarCoercion)
    {
        if (TypeRefs.SameInstantiation(actual, expected)) return true;

        var from = types.Kind(actual);
        var to = types.Kind(expected);
        if (from is null || to is null) return true;

        if (to == TypeKind.Reference)
        {
            if (from == TypeKind.Reference) return types.IsAssignable(actual, expected);
            if (allowStructScalarCoercion && from == TypeKind.Struct
                && Representation(actual) is [_, _, ..] && Innermost(actual).Type is var inner
                && ManagedTypes.IsReferenceType(inner) && types.IsAssignable(inner, expected))
                return true;
            return false;
        }
        if (from == TypeKind.Reference)
        {
            if (allowStructScalarCoercion && to == TypeKind.Struct
                && Representation(expected) is [_, _, ..] && Innermost(expected).Type is var inner
                && ManagedTypes.IsReferenceType(inner) && types.IsAssignable(actual, inner))
                return true;
            return false;
        }

        if (from is TypeKind.Float or TypeKind.Double || to is TypeKind.Float or TypeKind.Double)
            return from == to;

        if (actual is ByRefRef aByRef || expected is ByRefRef bByRef)
        {
            if (actual is ByRefRef ar && expected is ByRefRef er)
                return TypeRefs.Representations.Equals(ar.Element, er.Element) || Inside(ar.Element, er.Element) is not null;
            return false;
        }

        if (actual is PointerRef || expected is PointerRef)
        {
            if (actual is PointerRef && expected is PointerRef) return true;
            if (allowStructScalarCoercion && from == TypeKind.Struct && expected is PointerRef
                && Representation(actual) is [_, _, ..] && Innermost(actual).Type is PointerRef)
                return true;
            if (allowStructScalarCoercion && to == TypeKind.Struct && actual is PointerRef
                && Representation(expected) is [_, _, ..] && Innermost(expected).Type is PointerRef)
                return true;
            // PointerRef 与 IntPtr/UIntPtr/long/非指针结构体在托管签名上互不隐式相容
            return false;
        }

        if (from == TypeKind.Pointer || to == TypeKind.Pointer)
        {
            // IntPtr 与 UIntPtr 各自匹配；允许单字段包装 IntPtr/UIntPtr 的结构体表示链
            if (from == TypeKind.Pointer && to == TypeKind.Pointer)
                return TypeRefs.Representations.Equals(actual, expected);
            if (allowStructScalarCoercion && from == TypeKind.Struct && Inside(actual, expected) is not null)
                return true;
            if (allowStructScalarCoercion && to == TypeKind.Struct && Inside(expected, actual) is not null)
                return true;
            return false;
        }

        if (from == TypeKind.Struct && to == TypeKind.Struct)
            return TypeRefs.Representations.Equals(actual, expected)
                || Inside(actual, expected) is not null
                || Inside(expected, actual) is not null;

        if (from == TypeKind.Struct && to is TypeKind.Int or TypeKind.Bool)
            return allowStructScalarCoercion && Representation(actual) is [_, _, ..]
                && Innermost(actual).Type is var inner && types.Kind(inner) is TypeKind.Int or TypeKind.Bool
                && types.Size(actual) == types.Size(expected);

        if (to == TypeKind.Struct && from is TypeKind.Int or TypeKind.Bool)
            return allowStructScalarCoercion && Representation(expected) is [_, _, ..]
                && Innermost(expected).Type is var inner && types.Kind(inner) is TypeKind.Int or TypeKind.Bool
                && types.Size(expected) == types.Size(actual);

        if (from is TypeKind.Int or TypeKind.Bool && to is TypeKind.Int or TypeKind.Bool)
        {
            // 同为整数或布尔：bool 与窄/宽整数可由零扩展/截断互转，但 64 位与 32 位整数仅在无截断歧义时相容；
            // 检查是否同属 64 位或同属 <=32 位整数栈类
            var from64 = types.Bits(actual) == 64;
            var to64 = types.Bits(expected) == 64;
            return from64 == to64;
        }

        return true;
    }

    private int? ScalarIntegerBits(TypeRef type)
    {
        var kind = types.Kind(type);
        if (kind is TypeKind.Int or TypeKind.Bool)
        {
            var size = types.Size(type);
            return size > 0 ? size * 8 : null;
        }
        if (kind == TypeKind.Struct && Representation(type) is [_, _, ..]
            && Innermost(type).Type is var inner && types.Kind(inner) is TypeKind.Int or TypeKind.Bool)
        {
            var size = types.Size(inner);
            return size > 0 ? size * 8 : null;
        }
        return null;
    }

    /// <summary>图纸 5.4：候选返回类型在返回寄存器里实际定义的有效位数（计入 W4 窄返回值扩展契约）。</summary>
    private int? CandidateDefinedReturnBits(TypeRef candRet)
    {
        if (ScalarIntegerBits(candRet) is not { } bits) return null;
        return facts.Abi.Convention.NarrowReturnExtension == NarrowIntegerExtension.ExtendedTo32 && bits < 32
            ? 32 : bits;
    }

    private static bool CoversReturnReads(MachineSignature signature, int definedBits, Dictionary<Storage, int> reads) =>
        signature.Return is not { Transfer: Transfer.Value, Pieces: [var piece] }
        || !reads.TryGetValue(piece.Register, out var width) || width <= definedBits;

    private bool IsReturnCompatible(
        Call call,
        MethodRef candidate,
        MachineSignature candSig,
        HashSet<Storage> liveResultRegs,
        IReadOnlyList<TypeRef> observedResultTypes,
        bool resultDereferenced,
        Dictionary<Storage, int> maxObservedReadBits)
    {
        var candRet = candidate.Concrete(candidate.Method.ReturnType);
        var candIsVoid = ManagedTypes.IsVoid(candRet);
        var candDefinedBits = candIsVoid ? null : CandidateDefinedReturnBits(candRet);

        if (call.IsTail)
        {
            var callerRet = ReturnType;
            if (!ManagedTypes.IsVoid(callerRet))
            {
                if (candIsVoid || candSig.Return is null) return false;
                if (!AreValueTypesCompatible(candRet, callerRet, allowStructScalarCoercion: true))
                    return false;
                // 图纸 5.4：尾调用按调用方自己的返回类型算，返回类型比调用方更窄的候选出局。
                if (candDefinedBits is { } cBits && ScalarIntegerBits(callerRet) is { } callerBits && cBits < callerBits)
                    return false;
            }
            return true;
        }

        // 非尾调用：所有被真正观察到的结果寄存器必须由候选的返回 ABI 产出
        if (liveResultRegs.Count > 0)
        {
            if (candIsVoid || candSig.Return is null) return false;
            foreach (var liveReg in liveResultRegs)
            {
                var produced = candSig.Return switch
                {
                    { Transfer: Transfer.Value } val => val.Pieces.Any(p => p.Register == liveReg),
                    { Transfer: Transfer.ResultBuffer, Size: > 0 } when facts.Abi.Convention.ResultBufferReturnedInIntegerResult
                        && facts.Abi.Convention.IntegerResults.Length > 0 => liveReg == facts.Abi.Convention.IntegerResults[0],
                    _ => false,
                };
                if (!produced) return false;
            }
        }

        // 图纸 5.4：调用方未先做窄扩展就按更宽位数读取返回寄存器时，返回类型更窄的候选出局。
        if (candDefinedBits is { } definedBits && !CoversReturnReads(candSig, definedBits, maxObservedReadBits))
            return false;

        if (resultDereferenced)
        {
            if (candIsVoid) return false;
            var retKind = types.Kind(candRet);
            if (retKind is not (TypeKind.Reference or TypeKind.Pointer or null))
            {
                // 单字段包装引用/指针的结构体允许解引用
                var innerKind = retKind == TypeKind.Struct && Representation(candRet) is [_, _, ..]
                    ? types.Kind(Innermost(candRet).Type) : null;
                if (innerKind is not (TypeKind.Reference or TypeKind.Pointer))
                    return false;
            }
        }

        foreach (var expectedUse in observedResultTypes)
        {
            if (candIsVoid) return false;
            if (!AreValueTypesCompatible(candRet, expectedUse, allowStructScalarCoercion: true))
                return false;
            if (candDefinedBits is { } cBits && ScalarIntegerBits(expectedUse) is { } useBits && cBits < useBits)
                return false;
        }

        return true;
    }

    /// <summary>
    /// 懒计算函数内被真实观察到的 SSA 变量集合（排除未收窄调用对全量实参寄存器的保守捕获）以及变量到使用语句的映射。
    /// </summary>
    private void EnsureCallUseIndex()
    {
        if (observedVars is not null && varUsers is not null) return;
        observedVars = [];
        varUsers = [];
        var defByVar = new Dictionary<Variable, Stmt>();
        var roots = new Queue<Variable>();

        void AddUser(Variable v, Stmt stmt)
        {
            if (!varUsers.TryGetValue(v, out var list)) varUsers[v] = list = [];
            list.Add(stmt);
        }

        void MarkObserved(IEnumerable<Expr> exprs)
        {
            foreach (var expr in exprs)
                foreach (var use in ExprMap.Walk(expr).OfType<Use>())
                    if (observedVars.Add(use.Variable)) roots.Enqueue(use.Variable);
        }

        foreach (var block in values.Function.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                switch (stmt)
                {
                    case Define d:
                        defByVar[d.Target] = d;
                        foreach (var use in ExprMap.Walk(d.Value).OfType<Use>()) AddUser(use.Variable, d);
                        break;
                    case Phi p:
                        defByVar[p.Target] = p;
                        foreach (var src in p.Sources)
                            if (src is not null) AddUser(src, p);
                        break;
                    case Call c:
                        foreach (var use in ExprMap.Walk(c.Target).OfType<Use>()) AddUser(use.Variable, c);
                        MarkObserved([c.Target]);
                        if (c.DelegateReceiver is { } dr)
                        {
                            foreach (var use in ExprMap.Walk(dr).OfType<Use>()) AddUser(use.Variable, c);
                            MarkObserved([dr]);
                        }
                        if (c.StackPointer is { } sp)
                            foreach (var use in ExprMap.Walk(sp).OfType<Use>()) AddUser(use.Variable, c);

                        var cShape = shapes(c);
                        var isNarrowed = c.Op is not null || c.Resolved is not null || cShape.Signature is not null;
                        foreach (var arg in c.Arguments)
                            foreach (var use in ExprMap.Walk(arg).OfType<Use>()) AddUser(use.Variable, c);
                        if (isNarrowed)
                        {
                            if (cShape.Signature is { } sig)
                                MarkObserved(CallShapes.ObservedInputs(c, sig, (reg, _) => cShape.Unused.Contains(reg)));
                            else
                                MarkObserved(c.Arguments);
                        }
                        break;
                    default:
                        foreach (var op in ExprMap.Operands(stmt))
                        {
                            foreach (var use in ExprMap.Walk(op).OfType<Use>()) AddUser(use.Variable, stmt);
                            MarkObserved([op]);
                        }
                        break;
                }
            }
        }

        while (roots.TryDequeue(out var v))
        {
            if (!defByVar.TryGetValue(v, out var defStmt)) continue;
            if (defStmt is Define d) MarkObserved([d.Value]);
            else if (defStmt is Phi p)
            {
                foreach (var src in p.Sources)
                    if (src is not null && observedVars.Add(src)) roots.Enqueue(src);
            }
        }
    }

    private List<TypeRef> CollectObservedReturnTypes(Call call, out HashSet<Storage> liveRegs, out bool dereferenced)
    {
        liveRegs = [];
        dereferenced = false;
        var expectedTypes = new List<TypeRef>();
        if (call.IsTail || call.Defines.Length == 0) return expectedTypes;

        for (var r = 0; r < call.Defines.Length && r < call.Results.Length; r++)
        {
            if (call.Defines[r] is not { } defVar) continue;
            if (!observedVars!.Contains(defVar)) continue;
            liveRegs.Add(call.Results[r]);
            var sym = values.Of(defVar);
            CollectReturnTypeUses(call, defVar, sym, expectedTypes, ref dereferenced, []);
        }

        return expectedTypes;
    }

    // 用途类型只沿直接副本传递，不要求副本本身已被观察。其余定义也可能解引用返回值。
    private void CollectReturnTypeUses(
        Call originCall,
        Variable v,
        Sym originSym,
        List<TypeRef> expectedTypes,
        ref bool dereferenced,
        HashSet<Variable> visitedVars)
    {
        if (!visitedVars.Add(v)) return;
        if (!varUsers!.TryGetValue(v, out var users)) return;

        foreach (var stmt in users)
        {
            switch (stmt)
            {
                case Define d when d.Value is Use { Variable: var src } && src == v:
                    CollectReturnTypeUses(originCall, d.Target, originSym, expectedTypes, ref dereferenced, visitedVars);
                    break;
                case Return ret when !ManagedTypes.IsVoid(ReturnType) && ret.Pieces.Length > 0:
                    var retOps = values.Operands(ret);
                    var retContent = SymTable.Resolve(values.ReturnContent(ret, retOps,
                        types.ValueWidth(ReturnType) is > 0 and var w ? w : originSym.Width));
                    if (ReferenceEquals(retContent, originSym)
                        || retContent is SliceSym { Low: 0 } retSl && ReferenceEquals(SymTable.Resolve(retSl.Base), originSym))
                        expectedTypes.Add(ReturnType);
                    break;
                case Store store:
                    var storeOps = values.Operands(store);
                    if (storeOps.Count >= 2)
                    {
                        var addr = SymTable.Resolve(storeOps[0]);
                        var storedVal = SymTable.Resolve(storeOps[1]);
                        if (IsDirectOrBaseOf(addr, originSym))
                            dereferenced = true;
                        if (ReferenceEquals(storedVal, originSym)
                            || storedVal is SliceSym { Low: 0 } storeSl && ReferenceEquals(SymTable.Resolve(storeSl.Base), originSym))
                        {
                            if (Locate(storeOps[0], store.Value.Width) is { } place)
                                expectedTypes.Add(place.Type);
                        }
                    }
                    break;
                case Call other when !ReferenceEquals(other, originCall):
                    var otherShape = shapes(other);
                    if (otherShape.Signature is { } otherSig && TryKnownCallee(other, otherShape) is { } otherCallee)
                    {
                        foreach (var (index, piece, cap) in CapturedValueArguments(other, otherSig))
                        {
                            var argSym = SymTable.Resolve(values.Syms.Slice(cap, 0, piece.Width));
                            if (ReferenceEquals(argSym, originSym)
                                || argSym is SliceSym { Low: 0 } argSl && ReferenceEquals(SymTable.Resolve(argSl.Base), originSym))
                                expectedTypes.Add(ArgumentType(other, otherCallee, index));
                        }
                    }
                    else if (other.Op is { } op && otherShape.IsRuntime)
                    {
                        if (op.Kind is OpKind.NullCheck or OpKind.IsInst or OpKind.IsInstArrayElement or OpKind.Unbox or OpKind.Throw or OpKind.ThrowManaged or OpKind.InterfaceInvokeData)
                        {
                            var ops = values.Operands(other);
                            if (ops.Count > 1 && ReferenceEquals(SymTable.Resolve(ops[1]), originSym))
                                dereferenced = true;
                        }
                    }
                    break;
                default:
                    // 检查任意语句中是否将 originSym 作为内存读取的基址解引用
                    foreach (var read in values.ReadsAt(stmt))
                        if (IsDirectOrBaseOf(SymTable.Resolve(read.Address), originSym))
                            dereferenced = true;
                    break;
            }
        }
    }

    private IEnumerable<(int Index, AbiPiece Piece, Sym Value)> CapturedValueArguments(Call call, MachineSignature signature)
    {
        var args = values.Arguments(call);
        foreach (var param in signature.Arguments)
        {
            if (param.Transfer != Transfer.Value || param.Pieces is not [var piece] || piece.Register.Bank == Bank.Stack)
                continue;
            if (values.CapturedInput(call, piece.Register, piece.Width, args) is { } value)
                yield return (param.Index, piece, value);
        }
    }

    private bool IsPendingConsumer(Call origin, Call consumer) =>
        !ReferenceEquals(consumer, origin)
        && consumer is { Op: null, Resolved: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const }
        && Binding(consumer).SurvivingCandidates is { Count: > 1 };

    // 派生值只检查能否到达未定调用，读宽由首次运算决定。合流可能有回边。
    private bool ReachesPendingConsumer(Call origin, Variable start)
    {
        var seen = new HashSet<Variable>();
        var pending = new Stack<Variable>();
        pending.Push(start);
        while (pending.TryPop(out var variable))
        {
            if (!seen.Add(variable) || !varUsers!.TryGetValue(variable, out var users)) continue;
            foreach (var user in users)
            {
                switch (user)
                {
                    case Call call when IsPendingConsumer(origin, call): return true;
                    case Define d: pending.Push(d.Target); break;
                    case Phi phi: pending.Push(phi.Target); break;
                }
            }
        }
        return false;
    }

    private Dictionary<Storage, int> CollectReturnReadWidths(Call call, bool pendingOnly)
    {
        var maxObservedReadBits = new Dictionary<Storage, int>();
        if (call.IsTail) return maxObservedReadBits;
        for (var r = 0; r < call.Defines.Length && r < call.Results.Length; r++)
        {
            if (call.Defines[r] is not { } defVar || !pendingOnly && !observedVars!.Contains(defVar)) continue;
            var reg = call.Results[r];
            var maxRead = ReadWidthOfVar(call, defVar, 0, defVar.Width, pendingOnly, []);
            if (maxRead > 0)
                maxObservedReadBits[reg] = maxObservedReadBits.TryGetValue(reg, out var prev) ? Math.Max(prev, maxRead) : maxRead;
        }
        return maxObservedReadBits;
    }

    private int ReadWidthOfVar(
        Call originCall, Variable v, int lowBit, int highBit, bool pendingOnly,
        Dictionary<Variable, (int Low, int High)> visitedRange)
    {
        if (lowBit >= highBit || !varUsers!.TryGetValue(v, out var users)) return 0;
        if (visitedRange.TryGetValue(v, out var prev))
        {
            if (prev.Low <= lowBit && prev.High >= highBit) return 0;
            visitedRange[v] = (Math.Min(prev.Low, lowBit), Math.Max(prev.High, highBit));
        }
        else visitedRange[v] = (lowBit, highBit);

        int Follow(Variable target, int low, int high) => ReadWidthOfVar(originCall, target, low, high, pendingOnly, visitedRange);
        int Read(Expr expr, int limit = int.MaxValue) => ReadWidthInExpr(expr, v, highBit, limit);

        var max = 0;
        foreach (var stmt in users)
        {
            // 未收窄的实参捕获不产生观察根，取首项时仍须沿副本和合流跟到捕获点。
            if (stmt is Define d)
            {
                if (!pendingOnly && !observedVars!.Contains(d.Target)) continue;
                if (TryPassThroughWidth(d.Value, v, highBit, out var nextHigh))
                    max = Math.Max(max, Follow(d.Target, lowBit, nextHigh));
                else if (pendingOnly)
                {
                    var read = Read(d.Value);
                    if (read > lowBit && ReachesPendingConsumer(originCall, d.Target))
                        max = Math.Max(max, read);
                }
                else
                {
                    // 低位被覆写后，只有未覆盖的高位仍来自原变量。
                    if (d.Value is Insert { Base: Use { Variable: var src }, Value: var val, Low: 0 } && src == v)
                    {
                        max = Math.Max(max, Read(val));
                        max = Math.Max(max, Follow(d.Target, Math.Max(lowBit, val.Width), highBit));
                    }
                    else max = Math.Max(max, Read(d.Value));
                }
                continue;
            }
            if (stmt is Phi phi)
            {
                if (pendingOnly || observedVars!.Contains(phi.Target))
                    max = Math.Max(max, Follow(phi.Target, lowBit, highBit));
                continue;
            }
            if (pendingOnly)
            {
                if (stmt is Call consumer && IsPendingConsumer(originCall, consumer))
                    foreach (var arg in consumer.Arguments)
                        max = Math.Max(max, Read(arg));
                continue;
            }

            switch (stmt)
            {
                case Return ret when !ManagedTypes.IsVoid(ReturnType) && ret.Pieces.Length > 0:
                    var retLimit = ScalarIntegerBits(ReturnType) ?? int.MaxValue;
                    foreach (var piece in ret.Pieces)
                        max = Math.Max(max, Read(piece.Value, retLimit));
                    break;
                case Call other when !ReferenceEquals(other, originCall):
                    max = Math.Max(max, Read(other.Target));
                    if (other.DelegateReceiver is { } receiver) max = Math.Max(max, Read(receiver));
                    var shape = shapes(other);
                    if (shape.Signature is { } signature && TryKnownCallee(other, shape) is { } callee)
                    {
                        foreach (var (index, piece, _) in CapturedValueArguments(other, signature))
                        {
                            var i = other.CapturedIndex(piece.Register, piece.Width);
                            if (i < 0 || i >= other.Arguments.Length) continue;
                            var limit = ScalarIntegerBits(ArgumentType(other, callee, index)) ?? piece.Width;
                            max = Math.Max(max, Read(other.Arguments[i], limit));
                        }
                    }
                    else if (other.Op is not null && shape.IsRuntime)
                        foreach (var arg in other.Arguments)
                            max = Math.Max(max, Read(arg));
                    break;
                default:
                    foreach (var operand in ExprMap.Operands(stmt))
                        max = Math.Max(max, Read(operand));
                    break;
            }
        }
        return max > lowBit ? max : 0;
    }

    private static bool TryPassThroughWidth(Expr expr, Variable v, int throughBits, out int nextBits)
    {
        nextBits = 0;
        switch (expr)
        {
            case Use { Variable: var src, Width: var w } when src == v:
                nextBits = Math.Min(throughBits, w);
                return true;
            case Ir.Convert { Kind: ConvKind.Truncate, Operand: Use { Variable: var src, Width: var uw }, Width: var w } when src == v:
                nextBits = Math.Min(throughBits, Math.Min(uw, w));
                return true;
            // x86-64 32 位寄存器拷贝（mov r32, eax）：提升为 ZeroExtend64(Truncate32(v)) 或 ZeroExtend64(Use(v, 32))
            case Ir.Convert { Kind: ConvKind.ZeroExtend, Width: 64, Operand: Use { Variable: var src, Width: 32 } } when src == v:
                nextBits = Math.Min(throughBits, 32);
                return true;
            case Ir.Convert { Kind: ConvKind.ZeroExtend, Width: 64, Operand: Ir.Convert { Kind: ConvKind.Truncate, Width: 32, Operand: Use { Variable: var src, Width: var uw } } } when src == v:
                nextBits = Math.Min(throughBits, Math.Min(uw, 32));
                return true;
            default:
                return false;
        }
    }

    // cap 是变量中仍来自返回值的上界，limit 只约束当前表达式被观察的低位。
    private static int ReadWidthInExpr(Expr expr, Variable v, int cap, int limit = int.MaxValue)
    {
        // 标志位表达式的宽度为零，仍需访问产生标志的操作数。
        if (expr.Width > 0) limit = Math.Min(limit, expr.Width);
        if (limit <= 0) return 0;
        switch (expr)
        {
            case Use u:
                return u.Variable == v ? Math.Min(cap, limit) : 0;
            case Ir.Convert { Kind: ConvKind.Truncate or ConvKind.ZeroExtend or ConvKind.SignExtend, Operand: var sub }:
                return ReadWidthInExpr(sub, v, cap, limit);
            case Extract { Low: 0, Operand: var sub }:
                return ReadWidthInExpr(sub, v, cap, limit);
            case Binary { Op: BinOp.And, Left: var l, Right: Const { Value: var mask } } when mask != 0:
                return ReadWidthInExpr(l, v, cap, Math.Min(limit, 64 - BitOperations.LeadingZeroCount(mask)));
            case Binary { Op: BinOp.And, Left: Const { Value: var mask }, Right: var r } when mask != 0:
                return ReadWidthInExpr(r, v, cap, Math.Min(limit, 64 - BitOperations.LeadingZeroCount(mask)));
            case Binary { Op: BinOp.Add or BinOp.Sub or BinOp.Mul or BinOp.Or or BinOp.Xor or BinOp.And, Left: var l, Right: var r }:
                return Math.Max(ReadWidthInExpr(l, v, cap, limit), ReadWidthInExpr(r, v, cap, limit));
            case Unary { Op: UnOp.Neg or UnOp.Not, Operand: var sub }:
                return ReadWidthInExpr(sub, v, cap, limit);
            case Select { Condition: var c, True: var t, False: var f }:
                return Math.Max(ReadWidthInExpr(c, v, cap),
                    Math.Max(ReadWidthInExpr(t, v, cap, limit), ReadWidthInExpr(f, v, cap, limit)));
            case Insert { Base: var b, Value: var val, Low: var low }:
                var valBits = limit > low ? ReadWidthInExpr(val, v, cap, limit - low) : 0;
                var baseBits = low == 0 && limit <= val.Width ? 0 : ReadWidthInExpr(b, v, cap, limit);
                return Math.Max(baseBits, valBits);
            default:
                // 比较、标志、移位、地址等不能沿用结果的低位限制。
                var max = 0;
                foreach (var child in ExprMap.Children(expr))
                    max = Math.Max(max, ReadWidthInExpr(child, v, cap));
                return max;
        }
    }

    private MethodRef? TryKnownCallee(Call other, CallShape otherShape)
    {
        if (other.Resolved is { } resolved) return resolved;
        if (callees.TryGetValue(other, out var cached) && cached.Method is not null) return cached.Method;
        if (otherShape.Candidates is [var single] && single.TypeArguments.Count == 0 && single.MethodArguments.Count == 0)
            return single;
        return null;
    }

    private bool IsDirectOrBaseOf(Sym address, Sym candidateRoot)
    {
        if (ReferenceEquals(address, candidateRoot)) return true;
        var (root, _, _, _) = Decompose(address);
        return ReferenceEquals(SymTable.Resolve(root), candidateRoot);
    }
}

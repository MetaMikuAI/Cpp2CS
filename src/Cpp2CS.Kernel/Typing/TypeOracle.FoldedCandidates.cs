using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

// 折叠调用的候选：逐个按自己的签名核对调用现场，说不通的出局。
public sealed partial class TypeOracle
{
    /// <summary>
    /// 核对当前候选时收集的内容证据：地址所指的值、经缓冲区取走的结果、构造结果的去向，有几处原样就是候选的类型，有几处是别的类型，逐个字段说得通的有多少位。
    /// 来源的类型不等于变量的类型，位相同也不等于类型相同，所以只用来排序，不排除候选；排除只看 <see cref="Clashes"/>。
    /// </summary>
    private (int Same, int Other, int Explained) contents;

    /// <summary>当前候选缺少类初始化依据，只因单元类型相符才留下。</summary>
    private bool unsettled;

    /// <summary>实参要怎样换类型才交得给当前候选：原样、同宽的整数与 IntPtr 或指针互转、包成结构体或从里面取出。取各实参里最远的一种。</summary>
    private enum Conversion { None, Native, Wrapped }
    private Conversion conversion;

    private static void Reject(Dictionary<string, int> counts, string reason, int count = 1)
    {
        if (count > 0) counts[reason] = counts.GetValueOrDefault(reason) + count;
    }

    private static void RecordEliminated(Dictionary<string, List<int>> eliminated, string rule, IEnumerable<int> indices)
    {
        var added = indices.Order().ToArray();
        if (added.Length == 0) return;
        if (!eliminated.TryGetValue(rule, out var list)) eliminated[rule] = list = [];
        list.AddRange(added);
    }

    private static IReadOnlyDictionary<string, int[]>? FreezeEliminated(Dictionary<string, List<int>> eliminated) =>
        eliminated.Count == 0
            ? null
            : eliminated.ToDictionary(static kv => kv.Key, static kv => kv.Value.Distinct().Order().ToArray());

    /// <summary>
    /// 逐个候选按其自身机器签名核对代码折叠调用点：
    /// 1. 优先检查隐藏 MethodInfo 实参（含栈上 MethodInfo）；
    /// 2. 实参寄存器/栈槽位在调用点有定义；
    /// 3. 返回值活跃度、用途类型、指针解引用与保守读取位宽（两趟核对）；
    /// 4. 接收者、各实参类型与 ECMA-335 构造函数合法性；
    /// 5. 触发类初始化时调用方存在严格支配的初始化依据。
    /// 候选之间 ABI 不同时各按自身签名核对，不整体放弃。
    /// </summary>
    private CallBinding ResolveFoldedCall(Call call, CallShape shape, IReadOnlyList<Sym> inputs)
    {
        // 核对途中会去求别的调用的目标，那时的内容证据另算。
        var outer = (contents, unsettled, conversion);
        try { return ResolveFoldedCandidates(call, shape, inputs); }
        finally { (contents, unsettled, conversion) = outer; }
    }

    private CallBinding ResolveFoldedCandidates(Call call, CallShape shape, IReadOnlyList<Sym> inputs)
    {
        var forms = shape.CandidateForms.Count > 0
            ? shape.CandidateForms
            : shape.Candidates.Select(c => (Method: c, Signature: shape.Signature, Problem: (string?)null)).ToArray();

        coverings.Clear();
        slotContents.Clear();
        var rejected = Unreachable(shape);
        if (forms.Count == 0) return new CallBinding(null, shape.TargetProblem ?? "未取得托管调用目标") { Rejections = rejected };
        MethodRef? indicated = null;
        var hasHidden = TryResolveFoldedHiddenMethodInfo(call, shape, forms, inputs, out var hiddenBinding);
        // 各候选签名不同时，MethodInfo 也可能是刚被当数据用过的残值：别的候选同样说得通就一起比较，不单凭它认定。
        if (hasHidden && shape.FormsDiffer && call.Resolved is null && hiddenBinding.Method is { } own && forms.Any(f => f.Method.Method != own.Method))
        {
            if (!CallShapes.PassesOwnMethodInfo(own)) hasHidden = false;
            else if (forms.Any(f => f.Method.Method != own.Method && f.Signature is { } other && Fits(f.Method, other)))
            {
                hasHidden = false;
                indicated = own;
            }
        }
        bool Fits(MethodRef candidate, MachineSignature signature)
        {
            EnsureCallUseIndex();
            var observed = CollectObservedReturnTypes(call, out var live, out var dereferenced);
            conversion = Conversion.None;
            return TryMatchFoldedCandidate(call, shape, candidate, signature, inputs, live, observed, dereferenced, CollectReturnReadWidths(call, pendingOnly: false), false,
                out _, out _, out _, out _, out _, out _, out _) && conversion != Conversion.Native;
        }
        if (hasHidden)
        {
            if (hiddenBinding.Method is { } named && Abi.Machine(named, out _) is { } signature)
            {
                if (!CheckConstructorEligibility(call, named, signature, inputs, out var proofOnly))
                    hiddenBinding = new CallBinding(null, "隐藏 MethodInfo 指名的目标与对象构造状态不符");
                else if (named.Method.IsReferenceConstructor && (!CheckCandidateArguments(call, named, signature, inputs)
                    || ClassInitialization.TriggersOnCall(named, method, types.Model.MetadataVersion) && !HasClassInitEvidence(call, named, signature, inputs)))
                    hiddenBinding = new CallBinding(null, "隐藏 MethodInfo 指名的构造与调用现场不符");
                else if (shape.FormsDiffer && !CheckCandidateArguments(call, named, signature, inputs))
                    hiddenBinding = new CallBinding(null, "隐藏 MethodInfo 指名的方法与实参类型不符");
                else if (proofOnly)
                    hiddenBinding = ConstructorProof([named]);
            }
            var kept = hiddenBinding.Method is not null || hiddenBinding.ConstructorInputs.Count > 0 ? 1 : 0;
            Reject(rejected, kept == 0 ? hiddenBinding.Reason : "隐藏 MethodInfo 指名其他候选", forms.Count - kept);
            return hiddenBinding with
            {
                Rejections = rejected,
                Tier = hiddenBinding.Method is not null ? FoldTier.Unique : null,
            };
        }

        EnsureCallUseIndex();
        var observedResultTypes = CollectObservedReturnTypes(call, out var liveResultRegs, out var resultDereferenced);
        var maxObservedReadBits = CollectReturnReadWidths(call, pendingOnly: false);

        var surviving = new List<FoldCandidate>();
        var dismissed = new List<(MethodRef Method, MachineSignature Signature)>();
        var ancestors = new List<MethodRef>();
        var layer1Eliminated = new Dictionary<string, List<int>>();
        var layer1Fallbacks = new List<string>();
        string? singleEvidence = null;
        string? lastGenericFailure = null;
        var allSameDefinition = forms.Count > 0 && forms.All(f => f.Method.Method == forms[0].Method.Method);

        for (var index = 0; index < forms.Count; index++)
        {
            var (entry, candSig, _) = forms[index];
            if (indicated is not null && entry.Method == indicated.Method) (entry, candSig) = (indicated, Abi.Machine(indicated, out _));
            (contents, unsettled, conversion) = (default, false, Conversion.None);
            if (candSig is null)
            {
                Reject(rejected, "无机器签名");
                continue;
            }
            if (!TryMatchFoldedCandidate(call, shape, entry, candSig, inputs, liveResultRegs, observedResultTypes,
                resultDereferenced, maxObservedReadBits, allSameDefinition,
                out var matched, out var evidence, out var genericFailure, out var proofOnly, out var rejection,
                out var receiverSym, out var receiverType))
            {
                Reject(rejected, rejection);
                // 缺一个输入、MethodInfo 是空的或指着别的方法：现场已经说明不是它。
                if (rejection is not ("接收者或实参类型不符" or "MethodInfo 不符" or "缺少输入" or "寄存器实参无定义")) dismissed.Add((entry, candSig));
                if (rejection == "缺少类初始化依据")
                    RecordEliminated(layer1Eliminated, rejection, [index]);
                if (genericFailure is not null) lastGenericFailure ??= genericFailure;
                continue;
            }
            if (matched is not null)
            {
                if (proofOnly) { ancestors.Add(matched); continue; }
                var receiverIsExact = receiverSym is not null && SymTable.Resolve(receiverSym) is ResultSym { Site.Op.Kind: OpKind.NewObject };
                var receiverIsThis = receiverSym is not null && !method.Method.IsStatic && !method.Method.Owner.IsValueType
                    && SymTable.Resolve(receiverSym) is ArgSym { Index: -1 };
                surviving.Add(new(matched, index, receiverSym, receiverType, receiverIsExact, receiverIsThis)
                {
                    Contents = contents, Unsettled = unsettled, Conversion = conversion,
                    Indicated = indicated is not null && entry.Method == indicated.Method,
                    Overridden = receiverIsThis && method.Method is { IsVirtual: true, Slot: >= 0 } self && matched.Method is { IsVirtual: true } upper
                        && upper.Slot == self.Slot && upper.Owner != self.Owner && !upper.Owner.IsInterface,
                });
                singleEvidence ??= evidence;
            }
        }

        // 整数与 IntPtr、指针互转不留下机器码，来源的类型可能只是同一段内存的另一种读法。有原样相符的候选时不考虑，它因为依据不足
        // 出局也一样；寄存器里放着自己的 MethodInfo 的不因此出局。没有原样相符的留下来时，剩下的只排次序，一个也不算唯一。
        if (surviving.Any(c => c.Conversion == Conversion.Native && !c.Indicated))
        {
            bool Exact(MethodRef candidate, MachineSignature signature)
            {
                conversion = Conversion.None;
                return CheckCandidateArguments(call, candidate, signature, inputs, observedResultTypes.Any(u => u.Buffered)) && conversion == Conversion.None;
            }
            var exact = surviving.Any(c => c.Conversion == Conversion.None);
            if (exact || dismissed.Any(d => Exact(d.Method, d.Signature)))
                Reject(rejected, "实参要换类型", surviving.RemoveAll(c => c.Conversion == Conversion.Native && !c.Indicated));
            if (!exact) surviving = [.. surviving.Select(c => c with { Unsettled = true })];
        }

        // IL2CPP 内联中间构造后可能只剩祖先调用。逐项核对完成后，才知道有无能直接写出的构造。
        if (surviving.Any(c => c.Instance.Method.IsReferenceConstructor))
        {
            Reject(rejected, "已有可直接写出的构造候选", ancestors.Count);
            var removedNonRef = surviving.Where(c => !c.Instance.Method.IsReferenceConstructor).Select(c => c.Index).ToArray();
            RecordEliminated(layer1Eliminated, "构造状态", removedNonRef);
            Reject(rejected, "对象构造状态不符", surviving.RemoveAll(c => !c.Instance.Method.IsReferenceConstructor));
        }
        else if (ancestors.Count != 0)
        {
            var uniqueAncestors = ancestors.Distinct(NativeBindings.MethodInstances).ToArray();
            RecordEliminated(layer1Eliminated, "构造状态", surviving.Select(c => c.Index));
            Reject(rejected, "对象构造状态不符", surviving.Count);
            Reject(rejected, "代入后实例重复", ancestors.Count - uniqueAncestors.Length);
            return ConstructorProof(uniqueAncestors) with
            {
                Rejections = rejected,
                Layer1Eliminated = FreezeEliminated(layer1Eliminated),
            };
        }
        var ordered = DedupeByOrder(surviving);
        Reject(rejected, "代入后实例重复", surviving.Count - ordered.Length);
        // 构造结果原样流进已知类型的位置：声明类型相符的排前面。逐个字段搬进去的可能是另一种结构体，只在别的都分不出先后时用。
        if (ordered.Length > 1 && ordered.Any(c => ValueConstructor(c.Instance)))
        {
            var flows = ConstructedCopyTypes(call, [.. ordered.Select(c => c.Instance)], inputs).ToArray();
            var whole = flows.Any(t => t.Whole);
            if (flows.Where(t => t.Whole == whole).Select(t => t.Type).ToArray() is [var destination, ..] kinds && kinds.All(t => Interchangeable(t, destination)))
                ordered = [.. ordered.Select(c => !ValueConstructor(c.Instance) ? c : c with
                {
                    Contents = (Interchangeable(c.Instance.DeclaringType, destination), whole) switch
                    {
                        (true, true) => c.Contents with { Same = c.Contents.Same + 1 },
                        (false, true) => c.Contents with { Other = c.Contents.Other + 1 },
                        (true, false) => c.Contents with { Explained = c.Contents.Explained + types.StorageBits(destination) },
                        _ => c.Contents,
                    },
                })];
        }

        // 第一层规则 2：访问权限（含受保护成员对接收者类型的约束），全部被排空时保底不生效。
        if (ordered.Length > 1)
        {
            // 值类型显式实现的接口方法是私有的，源码经接口调用（foreach 结束时的 Dispose），按接口方法看；受约束调用里还要写出值类型自己。
            var accessible = ordered.Where(c =>
                ManagedAccess.Method(types, method.Method.Owner, c.Instance, c.Instance.Method.IsStatic ? null : c.ReceiverType)
                || ManagedInvocation.Implemented(c.Instance) is { } declared && ManagedAccess.Method(types, method.Method.Owner, declared, null) && ManagedAccess.Type(types, method.Method.Owner, c.Instance.DeclaringType)).ToArray();
            if (accessible.Length == 0)
            {
                layer1Fallbacks.Add("访问权限");
            }
            else if (accessible.Length < ordered.Length)
            {
                var kept = accessible.ToHashSet();
                var removed = ordered.Where(c => !kept.Contains(c)).Select(c => c.Index).ToArray();
                RecordEliminated(layer1Eliminated, "访问权限", removed);
                Reject(rejected, "访问权限不符", removed.Length);
                ordered = accessible;
                if (ordered.Length == 1) singleEvidence = "访问权限排除其他候选";
            }
        }

        // 第一层规则 3：派发方式（与写出阶段共用 ManagedDispatch），全部被排空时保底不生效。
        if (ordered.Length > 1)
        {
            var dispatchSafe = ordered.Where(c =>
                !ManagedDispatch.RequiresCallVirt(c.Instance, method, c.ReceiverIsThis)
                || c.ReceiverType is not null && ManagedDispatch.PreservesDirectTarget(types, c.Instance, c.ReceiverType, c.ReceiverIsExact)).ToArray();
            if (dispatchSafe.Length == 0)
            {
                layer1Fallbacks.Add("派发方式");
            }
            else if (dispatchSafe.Length < ordered.Length)
            {
                var kept = dispatchSafe.ToHashSet();
                var removed = ordered.Where(c => !kept.Contains(c)).Select(c => c.Index).ToArray();
                RecordEliminated(layer1Eliminated, "派发方式", removed);
                Reject(rejected, "派发方式不符", removed.Length);
                ordered = dispatchSafe;
                if (ordered.Length == 1) singleEvidence = "派发方式排除其他候选";
            }
        }

        // 只剩一个但内容是别的类型，类初始化的依据不足，或者自己也过不了访问权限、派发方式：按它写出，仍算不唯一。
        if (layer1Fallbacks.Count == 0 && ordered is [{ Content: not 0, Unsettled: false }])
            return new CallBinding(ordered[0].Instance, singleEvidence ?? "调用现场与入口候选一致")
            {
                SurvivingCandidates = [ordered[0].Instance],
                Rejections = rejected,
                Tier = FoldTier.Unique,
                Layer1Eliminated = FreezeEliminated(layer1Eliminated),
                Layer1Fallbacks = layer1Fallbacks.Count > 0 ? layer1Fallbacks : null,
            };

        if (ordered.Length > 0)
        {
            var (ranked, tier, layer2Rule) = OrderLayer2(ordered, layer1Fallbacks.Count > 0);
            return new CallBinding(null, tier == FoldTier.Alias ? "折叠候选为纯别名（行为等价）" : "多个托管方法共用入口，调用现场未能区分")
            {
                SurvivingCandidates = ranked.Select(c => c.Instance).ToArray(),
                SurvivingIndices = ranked.Select(c => c.Index).ToArray(),
                Rejections = rejected,
                Tier = tier,
                Layer1Eliminated = FreezeEliminated(layer1Eliminated),
                Layer1Fallbacks = layer1Fallbacks.Count > 0 ? layer1Fallbacks : null,
                Layer2Rule = layer2Rule,
                Leads = ranked is [{ } first, .., { } last] && (first.Indicated && !last.Indicated || first.Content == 2 && ranked[1].Content < 2),
            };
        }

        if (allSameDefinition && lastGenericFailure is not null)
            return new CallBinding(null, lastGenericFailure) { Rejections = rejected, Layer1Eliminated = FreezeEliminated(layer1Eliminated) };

        return new CallBinding(null, "没有与调用现场相容的入口候选") { Rejections = rejected, Layer1Eliminated = FreezeEliminated(layer1Eliminated) };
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
        // 混合 ABI 下某高元候选的 MethodInfo 槽可能正好装着调用方入口残留的自身 MethodInfo，仅在单槽非混合 ABI 时严格判定整体失配。
        var singleCommonMethodInfoSlot = !shape.HasMixedAbi && distinctMethodInfoPieces.Length == 1;

        foreach (var hidden in distinctMethodInfoPieces)
        {
            var ignored = IsRegisterUnused(shape, hidden.Register);
            if (values.CapturedInput(call, hidden.Register, inputs) is not { } bound || MetadataOperand(bound) is not { } meta) continue;

            if (meta is { Kind: SymbolKind.Method, Value: MethodRef exact })
            {
                if ((ignored || !singleCommonMethodInfoSlot) && NativeBindings.MethodInstances.Equals(exact, method) && IsUntouchedEntryInput(call, hidden))
                    continue;
                var target = exact;
                if (shape.ProvesInstance(target) && Abi.Machine(target, out _) is { MethodInfo: { } actualHidden } && actualHidden == hidden)
                {
                    var checkedTarget = ValidateManagedTarget(target, "隐藏 MethodInfo 指名入口候选");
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
                && constrained.Item1 is DefinitionRef owner)
            {
                var target = ConstrainedTarget(owner, constrained.Item2);
                if (target is not null && shape.ProvesInstance(target)
                    && Abi.Machine(target, out _) is { MethodInfo: { } actualHidden } && actualHidden == hidden)
                {
                    var checkedTarget = ValidateManagedTarget(target, "约束 RGCTX 的声明槽和目标入口一致");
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

    private static Symbol? MetadataOperand(Sym sym) =>
        SymTable.Resolve(sym) is EntitySym e ? e.Symbol : null;

    private static MethodRef? ConstrainedTarget(DefinitionRef owner, MethodRef method)
    {
        if (owner.Definition.IsValueType && method.Method.Owner == owner.Definition)
            return method with { TypeArguments = owner.Arguments };
        if (method.Method.IsVirtual && method.Method.Slot >= 0
            && DispatchResolution.Slot(owner, method.Method.Slot, interfaceOnly: false) is { } resolved)
            return resolved with { MethodArguments = method.MethodArguments };
        return null;
    }

    private bool IsRegisterUnused(CallShape shape, Storage register) =>
        shape.UnusedRegister is { } check ? check(register) : shape.Unused.Contains(register);

    private static bool IsUntouchedEntryInput(Call call, AbiPiece piece)
    {
        var idx = call.ArgumentIndex(piece.Register);
        return idx >= 0 && call.Arguments[idx] is Use { Variable.Version: 0 };
    }

    private bool TryMatchFoldedCandidate(
        Call call,
        CallShape shape,
        MethodRef entry,
        MachineSignature candSig,
        IReadOnlyList<Sym> inputs,
        HashSet<Storage> liveResultRegs,
        IReadOnlyList<ResultUse> observedResultTypes,
        bool resultDereferenced,
        Dictionary<Storage, int> maxObservedReadBits,
        bool allSameDefinition,
        out MethodRef? matched,
        out string? evidence,
        out string? genericFailure,
        out bool proofOnly,
        out string rejection,
        out Sym? receiverSym,
        out TypeRef? receiverType)
    {
        proofOnly = false;
        matched = null;
        evidence = null;
        genericFailure = null;
        receiverSym = null;
        receiverType = null;

        // 1. 核对所有输入在调用点有定义、MethodInfo 合法
        foreach (var (argValue, piece) in candSig.Inputs)
        {
            if (Unlisted(call, shape, piece.Register)) continue;
            var captured = values.CapturedInput(call, piece.Register, inputs);
            if (captured is null) { rejection = "缺少输入"; return false; }
            var sliced = values.Syms.Slice(captured, 0, piece.Width);
            var unusedReg = IsRegisterUnused(shape, piece.Register);

            if (argValue is null)
            {
                if (!(allSameDefinition && unusedReg) && !IsPlausibleMethodInfo(sliced, entry, unusedReg))
                    { rejection = "MethodInfo 不符"; return false; }
            }
            else
            {
                if (!(allSameDefinition && unusedReg) && (call.Residual.Contains(piece.Register) || !IsDefinedAtCall(sliced)))
                    { rejection = "寄存器实参无定义"; return false; }
            }
        }

        // 2. 两趟核对返回值活跃度、用途类型、指针解引用与读取位宽
        if (!IsReturnCompatible(call, entry, candSig, liveResultRegs, observedResultTypes, resultDereferenced, maxObservedReadBits))
            { rejection = "返回值用途或位宽不符"; return false; }

        // 3. 解析接收者与泛型声明类型代入
        var self = candSig.This;
        if (self is not null)
        {
            if (PointerStorage(self) is { } selfReg)
            {
                receiverSym = values.CapturedInput(call, selfReg, inputs);
                if (receiverSym is not null) receiverSym = values.Syms.Slice(receiverSym, 0, Abi.DataLayout.PointerBits);
            }
            if (receiverSym is not null && call.Op?.Kind != OpKind.CallDelegate)
            {
                receiverType = self.Transfer == Transfer.Reference
                    ? (PlaceOf(receiverSym, entry.DeclaringType) is { } inner ? new ByRefRef(inner)
                        : TypeOf(receiverSym) ?? (Locate(receiverSym, -1) is { } refPlace ? new ByRefRef(refPlace.Type) : null))
                    : Defined(receiverSym);
                if (receiverType is ByRefRef byRef) receiverType = byRef.Element;
            }
        }

        var owner = !entry.Method.IsStatic && entry.Method.Owner.GenericParameters.Count > 0
            ? DeclaringInstance(receiverType, entry.Method.Owner) : null;
        var target = owner is null ? entry : entry with { TypeArguments = owner.Arguments };
        if (receiverType is DefinitionRef defReceiver && !target.Method.IsStatic)
            target = Specialize(target, defReceiver);
        if (target.Method.IsStatic && target.Method.Owner.GenericParameters.Count > 0
            && target.Method.Owner == method.Method.Owner && method.TypeArguments.Count == target.Method.Owner.GenericParameters.Count)
            target = target with { TypeArguments = method.TypeArguments };
        target = target.OnReceiverInstance(receiverType);

        var candArgs = candSig.Arguments.Select(a => a.Transfer == Transfer.Value && a.Pieces.Length == 1
            ? values.CapturedInput(call, a.Pieces[0].Register, inputs) : null).ToArray();
        target = BindPlaceholders(target, candArgs);

        // 入口只登记共享实例，实际调用的可能是共用它的另一个实例：类型实参不能由接收者定下时，只有 MethodInfo 说得清。
        // 能取到确定值的在此之前已经指名；被调方不读它时，各实例的行为相同。
        if (allSameDefinition && candSig.MethodInfo is { } own && (owner is null && entry.Method.Owner.GenericParameters.Count > 0 || entry.Method.GenericParameters.Count > 0)
            && !IsRegisterUnused(shape, own.Register))
            { rejection = "MethodInfo 来历不明，分不出是哪个实例"; return false; }

        if (owner is not null && !shape.ProvesInstance(target)) { rejection = "接收者实例与入口不符"; return false; }

        var validated = ValidateManagedTarget(target, owner is not null ? "接收者与入口共同确定声明类型" : "调用现场与入口候选一致");
        if (validated.Method is null)
        {
            genericFailure = validated.Reason;
            rejection = validated.Reason;
            return false;
        }
        target = validated.Method;

        // 4. 核对 ECMA-335 构造函数与未初始化 this / NewObject 合法性
        if (!CheckConstructorEligibility(call, target, candSig, inputs, out proofOnly))
            { rejection = "对象构造状态不符"; return false; }

        var addressed = receiverSym;
        // 5. 触发类初始化时，调用方必须存在严格支配当前调用点的初始化依据，不带保底。
        // 值类型实例方法的调用点插不插检查随生成器版本而变，接收者的类型已经确定时不拿没有检查当反证。
        // 确定要看落点的字段，或这次调用时槽里整个写入的值；只有整个方法共用的单元类型作证时说不准，留着它但不算唯一。
        bool Settled(TypeRef declaring) => addressed is not null && (PlaceOf(addressed, declaring) is { } place ? TypeRefs.SameInstantiation(place, declaring)
            : SymTable.Resolve(addressed) is LocalSym slot && types.Size(declaring) is > 0 and var size && WholeContent(call, slot, size) is { } content && TypeRefs.SameInstantiation(content, declaring));
        var onValue = target.Method is { IsStatic: false, Owner.IsValueType: true, Name: not ".ctor" };
        if (ClassInitialization.TriggersOnCall(target, method, types.Model.MetadataVersion) && !(onValue && Settled(target.DeclaringType)) && !HasClassInitEvidence(call, target, candSig, inputs))
        {
            if (!onValue || receiverType is null || !TypeRefs.SameInstantiation(receiverType, target.DeclaringType)) { rejection = "缺少类初始化依据"; return false; }
            unsettled = true;
        }

        // 6. 逐个核对接收者与各实参类型相容性
        if (!CheckCandidateArguments(call, target, candSig, inputs, observedResultTypes.Any(u => u.Buffered)))
            { rejection = "接收者或实参类型不符"; return false; }

        rejection = "";
        matched = target;
        evidence = validated.Reason;
        return true;
    }

    private CallBinding ValidateManagedTarget(MethodRef candidate, string evidence)
    {
        if (candidate.TypeArguments.Any(SharedTypes.IsFullyShared) || candidate.MethodArguments.Any(SharedTypes.IsFullyShared))
            return new(null, "托管方法实例仍含运行时共享占位实参");
        bool ContainsParam(TypeRef type, GenericParameterRef g) => type switch
        {
            GenericParameterRef p => g.Parameter is not null ? ReferenceEquals(p.Parameter, g.Parameter) : p.Equals(g),
            DefinitionRef d => d.Arguments.Any(a => ContainsParam(a, g)),
            ArrayRef a => ContainsParam(a.Element, g),
            PointerRef p => ContainsParam(p.Element, g),
            ByRefRef r => ContainsParam(r.Element, g),
            _ => false,
        };
        bool InScope(TypeRef type) => type switch
        {
            GenericParameterRef g => method.TypeArguments.Any(t => ContainsParam(t, g))
                || method.MethodArguments.Any(t => ContainsParam(t, g)),
            DefinitionRef d => d.Arguments.All(InScope),
            ArrayRef a => InScope(a.Element),
            PointerRef p => InScope(p.Element),
            ByRefRef r => InScope(r.Element),
            _ => true,
        };
        if (candidate.TypeArguments.LengthIfAny() != candidate.Method.Owner.GenericParameters.Count
            || candidate.MethodArguments.Count != candidate.Method.GenericParameters.Count
            || !candidate.TypeArguments.All(InScope)
            || !candidate.MethodArguments.All(InScope))
            return new(null, "托管方法实例含调用方作用域外或缺失的泛型实参");
        return new(candidate, evidence);
    }

    private static DefinitionRef? DeclaringInstance(TypeRef? receiver, TypeDef owner)
    {
        for (var current = receiver; current is DefinitionRef d; current = d.Definition.BaseType?.Substitute(d.Arguments, []))
            if (d.Definition == owner) return d;
        return null;
    }

    private static Storage? PointerStorage(MachineValue value) =>
        value.Pieces.Length > 0 ? value.Pieces[0].Register : null;

    // 先还原捕获值的身份，不能让候选自身的窄参数掩盖引用或地址。
    private static Sym Unsliced(Sym value)
    {
        value = SymTable.Resolve(value);
        while (value is SliceSym slice) value = SymTable.Resolve(slice.Base);
        return value;
    }

    private Sym? ReceiverIdentity(Call call, MachineSignature signature, IReadOnlyList<Sym> inputs) =>
        signature.This is { Transfer: Transfer.Value, Pieces: [var piece] }
            && values.CapturedInput(call, piece.Register, inputs) is { } captured
            ? Unsliced(captured) : null;

    /// <param name="entryResidue">是否接受不属于调用方形参的入口寄存器：实参不接受；被调方不读的 MethodInfo 可以不设置，留着入口值。</param>
    private bool IsDefinedAtCall(Sym? sym, bool entryResidue = false)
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
                    // 不属于调用方形参的入口寄存器、被调用破坏或没有定义的寄存器都是残值，不可作为有效实参
                    return u.Kind switch { UnknownKind.Entry => entryResidue, UnknownKind.Clobbered or UnknownKind.Undefined => false, _ => true };
                case SliceSym slice:
                    return Check(slice.Base, depth + 1);
                case ConcatSym concat:
                    return concat.Parts.Length > 0 && concat.Parts.All(p => Check(p, depth + 1));
                case PhiSym phi:
                    return phi.Sources.Length > 0 && CheckPhiSources(phi, depth + 1);
                case OpSym op:
                    return op.Args.Length == 0 || op.Args.All(a => Check(a, depth + 1));
                case ResultSym res when res.Index > 0:
                    // 共用地址的调用按全部候选的并集登记结果寄存器：只有每个候选都写出它时，它才是这次调用给出的值。
                    var siteShape = shapes(res.Site);
                    return siteShape.Signature is null && !siteShape.IsRuntime && (siteShape.CandidateForms.Count == 0
                        || res.Index <= res.Site.Results.Length && siteShape.CandidateForms.All(f => f.Signature?.Return?.Pieces.Any(p => p.Register == res.Site.Results[res.Index - 1]) == true));
                default:
                    return true;
            }
        }

        bool CheckPhiSources(PhiSym root, int depth)
        {
            var seen = new HashSet<PhiSym> { root };
            var stack = new Stack<PhiSym>([root]);
            var count = 0;
            while (stack.Count > 0)
            {
                var phi = stack.Pop();
                foreach (var src in phi.Sources)
                {
                    if (src is null) return false;
                    if (++count > 64) return true;
                    var resolved = SymTable.Resolve(src);
                    if (resolved is PhiSym nested)
                    {
                        if (seen.Add(nested)) stack.Push(nested);
                    }
                    else if (!Check(resolved, depth))
                    {
                        return false;
                    }
                }
            }
            return true;
        }
    }

    private bool IsPlausibleMethodInfo(Sym sym, MethodRef candidate, bool unusedByCallee)
    {
        if (!IsDefinedAtCall(sym, entryResidue: true)) return false;
        sym = SymTable.Resolve(sym);

        // 泛型实例的调用总是传它自己的 MethodInfo，被调方要读它时不会是空；委托的构造由运行时实现，不传。
        if (sym is ConstSym c) return c.Value == 0 && (unusedByCallee || candidate.TypeArguments.Count + candidate.MethodArguments.Count == 0 || DelegateFacts.IsRuntimeMethod(candidate.Method));
        if (sym is ArgSym or LocalSym or ResultSym { Site.Op.Kind: OpKind.NewObject }) return false;

        if (sym is EntitySym e)
        {
            if (e.Symbol.Kind == SymbolKind.Method && e.Symbol.Value is MethodRef named)
                return unusedByCallee || named.Method == candidate.Method;
            return e.Symbol.Kind == SymbolKind.Constrained;
        }

        if (Defined(sym) is not null) return false;
        return true;
    }

    /// <param name="resultTaken">结果已经从返回的指针取走：缓冲区只是临时槽。</param>
    private bool CheckCandidateArguments(Call call, MethodRef candidate, MachineSignature candSig, IReadOnlyList<Sym> inputs, bool resultTaken = false)
    {
        var shape = shapes(call);
        foreach (var arg in candSig.Arguments)
        {
            if (arg.Transfer == Transfer.ResultBuffer || arg.Pieces.Any(p => Unlisted(call, shape, p.Register))) continue;
            var expected = ArgumentType(call, candidate, arg.Index);

            if (arg.Transfer == Transfer.Reference)
            {
                var element = expected is ByRefRef byRef ? byRef.Element : expected;
                if (PointerStorage(arg) is { } ptrReg)
                {
                    var captured = values.CapturedInput(call, ptrReg, inputs);
                    if (captured is null) return false;
                    var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Abi.DataLayout.PointerBits));
                    // 构造的 this 与 out 实参由被调方写入，调用前可以没有内容。
                    var written = arg.Index < 0 ? candidate.Method.Name == ".ctor"
                        : (candidate.Method.Parameters[arg.Index].Attributes & (ParameterAttributes.Out | ParameterAttributes.In)) == ParameterAttributes.Out;
                    if (!IsAddressArgCompatible(call, addrSym, element, -1, written)) return false;
                }
                continue;
            }

            if (arg.Transfer == Transfer.Copy)
            {
                if (PointerStorage(arg) is { } ptrReg)
                {
                    var captured = values.CapturedInput(call, ptrReg, inputs);
                    if (captured is null) return false;
                    var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Abi.DataLayout.PointerBits));
                    if (!IsAddressArgCompatible(call, addrSym, expected, arg.Size > 0 ? arg.Size * 8 : -1, written: false)) return false;
                }
                continue;
            }

            foreach (var piece in arg.Pieces)
            {
                var captured = values.CapturedInput(call, piece.Register, inputs);
                if (captured is null) return false;
                if (piece.Width < Abi.DataLayout.PointerBits && HasManagedIdentity(captured)) return false;
                if (arg.Pieces.Length != 1) continue;
                var valSym = SymTable.Resolve(values.Syms.Slice(captured, 0, piece.Width));
                var isDelegateMethodParam = arg.Index == 1 && candidate.Method.IsReferenceConstructor
                    && DelegateFacts.IsRuntimeMethod(candidate.Method);
                if (!IsValueArgCompatible(valSym, expected, isReceiver: arg.Index < 0, isDelegateMethodParam)) return false;
            }
        }

        if (candSig.Return is { Transfer: Transfer.ResultBuffer } retBuf && PointerStorage(retBuf) is { } retPtrReg)
        {
            var captured = values.CapturedInput(call, retPtrReg, inputs);
            if (captured is null) return false;
            var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Abi.DataLayout.PointerBits));
            var retType = candidate.Concrete(candidate.Method.ReturnType);
            // 编译器把同一个栈槽轮流用作多次调用的结果缓冲区。结果经返回的指针取走时，槽在别处放过别的类型不是反证。
            if (!(resultTaken && addrSym is LocalSym { Space.Kind: LocalKind.Frame }) && !IsAddressArgCompatible(null, addrSym, retType, retBuf.Size > 0 ? retBuf.Size * 8 : -1, written: true)) return false;
        }

        return true;
    }

    /// <summary>
    /// 地址 address 能否交给要 expected 的形参。地址本身要说得通；所指的类型不同只记作内容证据，Unsafe.As、固定缓冲区和整块复制都不留下机器码。
    /// </summary>
    /// <param name="call">读取这段内存的调用；地址是结果缓冲区时为 null，调用前的内容与它无关。</param>
    /// <param name="bits">所指内存的位宽，不明时为 -1。</param>
    /// <param name="written">这段内存由被调方写入，调用前可以没有内容。</param>
    private bool IsAddressArgCompatible(Call? call, Sym address, TypeRef expected, int bits, bool written)
    {
        if (address is ConstSym) return false;
        if (address is EntitySym e && e.Symbol.Kind is not (SymbolKind.StaticFields or SymbolKind.ThreadStaticFields))
            return false;
        if (address is LocalSym local) return HoldsAtCall(call, local, expected, written);

        if (PlaceOf(address, expected) is { } field) return Holds(field, 0, expected);
        // 地址是引用加上常量偏移，落在所引用的值中间。
        if (address is OpSym && Decompose(address) is (var root, not 0 and var offset, null, _)
            && Defined(root) is ByRefRef { Element: var element } && types.Size(element) is > 0 and var size && offset % size != 0)
            return Holds(element, (offset % size + size) % size, expected);

        var actual = Defined(address);
        if (actual is ByRefRef { Element: var referent }) return Holds(referent, 0, expected);
        if (actual is PointerRef { Element: var pointee }) return ManagedTypes.IsVoid(pointee) || Holds(pointee, 0, expected);
        if (actual is not null && ManagedTypes.IsReferenceType(actual)) return false;
        if (Locate(address, bits) is { } located) return Holds(located.Type, 0, expected);
        return !(actual is not null && address is ArgSym or ReadSym or ResultSym or OutSym
            && types.Kind(actual) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Struct);
    }

    /// <summary>
    /// 所指的内存放着 held，从它的第 at 字节起按 expected 使用：记下是否相符，只有硬冲突时不成立。
    /// 类型参数的值只能经约束调用，被调方是哪个类型的方法由实例决定，具体类型的候选都不成立。
    /// </summary>
    private bool Holds(TypeRef held, long at, TypeRef expected)
    {
        if (Leaves(held).Any(l => l.Bit <= at * 8 && at * 8 < l.Bit + Math.Max(8, l.Width) && l.Type is GenericParameterRef && !TypeRefs.SameInstantiation(l.Type, expected)) && !Nested(held, at, expected) && !TypeRefs.SameInstantiation(held, expected)) return false;
        Note(held, at, expected);
        return !Clashes(held, (int)at * 8, expected);
    }

    /// <summary>
    /// 对外层结构体的第一个字段调用时地址与外层相同，只包着一个字段的结构体与字段本身也分不开，这两种都说不清是哪一层；
    /// 枚举就是它的底层整数，同样说得通。
    /// </summary>
    private void Note(TypeRef held, long at, TypeRef expected)
    {
        if (at == 0 && TypeRefs.SameInstantiation(held, expected)) contents = contents with { Same = contents.Same + 1, Explained = contents.Explained + Math.Max(0, types.StorageBits(expected)) };
        else if (!(at == 0 && (Interchangeable(held, expected) || SameValue(held, expected)) || Nested(held, at, expected))) contents = contents with { Other = contents.Other + 1 };
    }

    /// <summary>
    /// 唯一能排除候选的内容证据：同一段字节一边是对象引用，另一边是整数、浮点数或布尔值。
    /// 指针、IntPtr 与 ref 之间、它们与引用之间的转换都没有机器码，不算冲突；其余类型不同也不算。
    /// </summary>
    private bool Clashes(TypeRef held, int bit, TypeRef expected) =>
        Leaves(expected).Any(leaf => Leaves(held).Any(part => leaf.Bit + bit < part.Bit + part.Width && part.Bit < leaf.Bit + bit + leaf.Width && Opposed(part.Type, leaf.Type)));

    private bool Opposed(TypeRef a, TypeRef b)
    {
        bool Scalar(TypeRef type) => types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double;
        return ManagedTypes.IsReferenceType(a) && Scalar(b) || Scalar(a) && ManagedTypes.IsReferenceType(b);
    }

    /// <summary>值里不再细分的一段；Owner 是直接含有它的结构体。</summary>
    private readonly record struct ValueLeaf(int Bit, int Width, TypeRef Type, DefinitionRef? Owner);

    private IEnumerable<ValueLeaf> Leaves(TypeRef type) => type is DefinitionRef structure && types.Kind(type) == TypeKind.Struct
        ? types.Projections(structure).Select(p => new ValueLeaf(p.Bit, p.Width, p.Type, p.Path[^1].DeclaringType as DefinitionRef)) : [new(0, types.StorageBits(type), type, null)];

    private bool HasManagedIdentity(Sym value)
    {
        var full = Unsliced(value);
        if (full is LocalSym or EntitySym or ResultSym { Site.Op.Kind: OpKind.NewObject }) return true;
        if (Defined(full) is not { } type) return false;
        var inner = types.Kind(type) == TypeKind.Struct ? Innermost(type).Type : type;
        return inner is ByRefRef || types.Kind(inner) == TypeKind.Reference;
    }

    private bool IsValueArgCompatible(Sym valSym, TypeRef expected, bool isReceiver, bool isDelegateMethodParam)
    {
        if (valSym is SliceSym slice && slice.Width < Abi.DataLayout.PointerBits && HasManagedIdentity(slice.Base))
            return false;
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
                SymbolKind.Method => isDelegateMethodParam && expKind == TypeKind.Pointer,
                _ => false,
            };
        }

        // 刚装箱的对象是什么类型是知道的，不止是 object。
        if (valSym is ResultSym { Index: 0, Site: { Op.Kind: OpKind.Box } boxing } && ClassOperand(boxing) is { } boxed)
            return expKind == TypeKind.Reference && types.IsBoxAssignable(boxed, expected);

        // 数组、对象或指针加偏移是地址，与下标相加的次序不同时按求值规则会得到下标的整数类型。
        if (expected is PointerRef && valSym is OpSym && Decompose(valSym) is (var root, _, _, _) && IsAddressRoot(root)) return true;

        var actual = Defined(valSym);
        if (actual is null)
        {
            if (expKind == TypeKind.Reference && valSym is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } })
                return false;
            return true;
        }

        if (!AreValueTypesCompatible(actual, expected, allowStructScalarCoercion: !isReceiver))
        {
            if (isReceiver || !(NativeWord(actual) && NativeWord(expected)) && !Fixed(actual, expected)) return false;
            Convert(Conversion.Native);
        }
        else if ((types.Kind(actual) == TypeKind.Struct) != (expKind == TypeKind.Struct)) Convert(Conversion.Wrapped);
        return true;

        void Convert(Conversion needed) { if (needed > conversion) conversion = needed; }
    }

    /// <summary>64 位整数、IntPtr 和指针在寄存器里没有区别。ref 不算：它必须指向所说类型的一个值。</summary>
    private bool NativeWord(TypeRef type) => type is PointerRef || types.Kind(type) == TypeKind.Pointer && type is not ByRefRef || types.Kind(type) == TypeKind.Int && types.Bits(type) == Abi.DataLayout.PointerBits;

    /// <summary>fixed 语句把 ref T 当作 T* 或 void* 用，不留下机器码。只认这一个方向、同一种元素。</summary>
    private bool Fixed(TypeRef from, TypeRef to) =>
        from is ByRefRef { Element: var referenced } && to is PointerRef { Element: var pointed } && (ManagedTypes.IsVoid(pointed) || TypeRefs.SameInstantiation(referenced, pointed));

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

        if (actual is ByRefRef || expected is ByRefRef)
        {
            if (actual is ByRefRef ar && expected is ByRefRef er)
                return SameOrInside(ar.Element, er.Element);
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
            return false;
        }

        if (from == TypeKind.Pointer || to == TypeKind.Pointer)
        {
            if (from == TypeKind.Pointer && to == TypeKind.Pointer)
                return TypeRefs.SameInstantiation(actual, expected);
            if (allowStructScalarCoercion && from == TypeKind.Struct && Inside(actual, expected) is not null)
                return true;
            if (allowStructScalarCoercion && to == TypeKind.Struct && Inside(expected, actual) is not null)
                return true;
            return false;
        }

        if (from == TypeKind.Struct && to == TypeKind.Struct)
            return TypeRefs.SameInstantiation(actual, expected)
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

    private int? CandidateDefinedReturnBits(TypeRef candRet)
    {
        if (ScalarIntegerBits(candRet) is not { } bits) return null;
        return Abi.Convention.NarrowReturnExtension == NarrowIntegerExtension.ExtendedTo32 && bits < 32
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
        IReadOnlyList<ResultUse> observedResultTypes,
        bool resultDereferenced,
        Dictionary<Storage, int> maxObservedReadBits)
    {
        var candRet = candidate.Concrete(candidate.Method.ReturnType);
        var candIsVoid = ManagedTypes.IsVoid(candRet);
        var candDefinedBits = candIsVoid ? null : CandidateDefinedReturnBits(candRet);

        if (call.Kind is CallKind.Tail or CallKind.TailIndirect)
        {
            var callerRet = ReturnType;
            if (!ManagedTypes.IsVoid(callerRet))
            {
                if (candIsVoid || candSig.Return is null) return false;
                if (!AreValueTypesCompatible(candRet, callerRet, allowStructScalarCoercion: true))
                    return false;
                if (candDefinedBits is { } cBits && ScalarIntegerBits(callerRet) is { } callerBits && cBits < callerBits)
                    return false;
            }
            return true;
        }

        if (liveResultRegs.Count > 0)
        {
            if (candIsVoid || candSig.Return is null) return false;
            foreach (var liveReg in liveResultRegs)
            {
                var produced = candSig.Return switch
                {
                    { Transfer: Transfer.Value } val => val.Pieces.Any(p => p.Register == liveReg),
                    { Transfer: Transfer.ResultBuffer, Size: > 0 } when Abi.Convention.ResultBufferReturnedInIntegerResult
                        && Abi.Convention.IntegerResults.Length > 0 => liveReg == Abi.Convention.IntegerResults[0],
                    _ => false,
                };
                if (!produced) return false;
            }
        }

        if (candDefinedBits is { } definedBits && !CoversReturnReads(candSig, definedBits, maxObservedReadBits))
            return false;

        // 经缓冲区返回时，返回的指针指向结果本身：经它的读写按结果的布局核对，不要求返回类型是引用。
        var buffered = candSig.Return is { Transfer: Transfer.ResultBuffer };
        if (resultDereferenced && !buffered)
        {
            if (candIsVoid) return false;
            var retKind = types.Kind(candRet);
            if (retKind is not (TypeKind.Reference or TypeKind.Pointer or null))
            {
                var innerKind = retKind == TypeKind.Struct && Representation(candRet) is [_, _, ..]
                    ? types.Kind(Innermost(candRet).Type) : null;
                if (innerKind is not (TypeKind.Reference or TypeKind.Pointer))
                    return false;
            }
        }

        foreach (var use in observedResultTypes)
        {
            if (use.Buffered)
            {
                if (!buffered) continue;
                if (use.Bit + use.Width > candSig.Return!.Size * 8 || use.Type is not null && Clashes(candRet, use.Bit, use.Type)) return false;
                // 取走的那一段按别的类型用，可能是同宽的重解释。
                if (use.Type is not null) contents = MatchesAt(candRet, use.Bit, use.Type) ? contents with { Explained = contents.Explained + use.Width } : contents with { Other = contents.Other + 1 };
                continue;
            }
            if (candIsVoid) return false;
            if (use.Type is not { } expectedUse) continue;
            var piece = candSig.Return is { Transfer: Transfer.Value } value ? value.Pieces.FirstOrDefault(p => p.Register == use.Register) : null;
            if (!MatchesAt(candRet, (piece?.Offset ?? 0) * 8 + use.Bit, expectedUse)) return false;
            if (candDefinedBits is { } cBits && ScalarIntegerBits(expectedUse) is { } useBits && cBits < useBits)
                return false;
        }

        return true;
    }

    /// <summary>
    /// 类型为 actual 的值从第 bit 位起能否按 expected 使用。用到的只是结构体的一段时按布局取那一段的字段比较：
    /// 小结构体整个放在一个寄存器里返回，取其中一个字段就是取寄存器的一段。整个值按原来的规则比较。
    /// </summary>
    private bool MatchesAt(TypeRef actual, int bit, TypeRef expected)
    {
        var width = types.StorageBits(expected);
        if (actual is not DefinitionRef structure || types.Kind(actual) != TypeKind.Struct || width <= 0 || bit == 0 && width >= types.StorageBits(actual))
            return bit != 0 || AreValueTypesCompatible(actual, expected, allowStructScalarCoercion: true);
        if (types.Project(structure, bit, width) is { } field) return AreValueTypesCompatible(field.Type, expected, allowStructScalarCoercion: true);
        return expected is DefinitionRef part && types.Kind(expected) == TypeKind.Struct && types.Projections(part).ToArray() is { Length: > 0 } leaves
            && leaves.All(l => types.Project(structure, bit + l.Bit, l.Width) is { } leaf && AreValueTypesCompatible(leaf.Type, l.Type, allowStructScalarCoercion: true));
    }
}

file static class CollectionExtensions
{
    public static int LengthIfAny<T>(this IReadOnlyList<T> list) => list.Count;
}

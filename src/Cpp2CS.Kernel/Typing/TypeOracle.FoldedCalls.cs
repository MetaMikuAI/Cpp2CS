using System.Numerics;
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

public sealed partial class TypeOracle
{
    private HashSet<Variable>? observedVars;
    private Dictionary<Variable, List<Stmt>>? varUsers;

    /// <summary>
    /// 代码折叠多候选在收敛后按第二层次序消歧（形参贴合、程序集与 token）。
    /// 若返回值（或经定义/运算/合流到达的结果）流向本方法内另一未定折叠调用，按寄存器全宽重新过滤；
    /// 若无候选满足，调用保留缺口。只有纯别名不封顶，其余仍标记为折叠候选不唯一。
    /// </summary>
    internal CallBinding ResolveWithFoldedTieBreak(Call call)
    {
        var baseBinding = Binding(call);
        if (baseBinding.Method is not null) return baseBinding;
        if (baseBinding.SurvivingCandidates is not { Count: > 1 } surviving) return baseBinding;

        var pendingReads = CollectReturnReadWidths(call, pendingOnly: true);
        var rejected = new Dictionary<string, int>(baseBinding.Rejections);
        var skipped = 0;
        foreach (var candidate in surviving)
        {
            if (pendingReads.Count > 0 && CandidateDefinedReturnBits(candidate.Concrete(candidate.Method.ReturnType)) is { } bits
                && (Abi.Machine(candidate, out _) is not { } signature || !CoversReturnReads(signature, bits, pendingReads)))
            {
                Reject(rejected, "待决调用读取的返回位宽不足");
                skipped++;
                continue;
            }
            var isPureAlias = baseBinding.Tier == "纯别名";
            var finalIndices = baseBinding.SurvivingIndices is { } si
                ? (skipped == 0 ? si : si.Skip(skipped).ToArray())
                : null;
            return new CallBinding(candidate, isPureAlias ? "折叠候选为纯别名（行为等价）" : "折叠候选不唯一")
            {
                SurvivingCandidates = surviving,
                SurvivingIndices = finalIndices,
                Rejections = rejected,
                FoldedAmbiguous = !isPureAlias,
                Tier = isPureAlias ? "纯别名" : "封顶",
                Layer1Eliminated = baseBinding.Layer1Eliminated,
                Layer1Fallbacks = baseBinding.Layer1Fallbacks,
                Layer2Rule = baseBinding.Layer2Rule,
            };
        }

        return callees[call] = baseBinding with { Rejections = rejected, Reason = "折叠候选的返回位宽均不足以供另一未定折叠调用按寄存器全宽读取" };
    }

    private sealed record FoldCandidate(
        MethodRef Instance,
        int Index,
        Sym? ReceiverSym,
        TypeRef? ReceiverType,
        bool ReceiverIsExact,
        bool ReceiverIsThis);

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

    private static FoldCandidate[] DedupeByOrder(IEnumerable<FoldCandidate> candidates) =>
        candidates
            .OrderBy(static c => c.Instance.Method.Owner.Assembly, StringComparer.Ordinal)
            .ThenBy(static c => c.Instance.Method.Token)
            .ThenBy(static c => NativeBindings.Key(c.Instance), StringComparer.Ordinal)
            .DistinctBy(static c => c.Instance, NativeBindings.MethodInstances)
            .ToArray();

    private static int CompareStable(FoldCandidate a, FoldCandidate b)
    {
        var cmp = StringComparer.Ordinal.Compare(a.Instance.Method.Owner.Assembly, b.Instance.Method.Owner.Assembly);
        if (cmp != 0) return cmp;
        cmp = a.Instance.Method.Token.CompareTo(b.Instance.Method.Token);
        if (cmp != 0) return cmp;
        return StringComparer.Ordinal.Compare(NativeBindings.Key(a.Instance), NativeBindings.Key(b.Instance));
    }

    private bool StrictSubtype(TypeRef narrow, TypeRef wide) =>
        !TypeRefs.SameInstantiation(narrow, wide)
        && ManagedTypes.IsReferenceType(narrow) && ManagedTypes.IsReferenceType(wide)
        && types.IsAssignable(narrow, wide) && !types.IsAssignable(wide, narrow);

    private bool IsStrictlyTighter(MethodRef better, MethodRef worse)
    {
        if (better.Method.IsStatic != worse.Method.IsStatic) return false;
        if (better.Method.Parameters.Count != worse.Method.Parameters.Count) return false;
        var anyNarrower = false;
        if (!better.Method.IsStatic)
        {
            var bt = better.DeclaringType;
            var wt = worse.DeclaringType;
            if (!TypeRefs.SameInstantiation(bt, wt))
            {
                if (!StrictSubtype(bt, wt)) return false;
                anyNarrower = true;
            }
        }
        for (var i = 0; i < better.Method.Parameters.Count; i++)
        {
            var bt = better.Concrete(better.Method.Parameters[i].Type);
            var wt = worse.Concrete(worse.Method.Parameters[i].Type);
            if (TypeRefs.SameInstantiation(bt, wt)) continue;
            if (!StrictSubtype(bt, wt)) return false;
            anyNarrower = true;
        }
        return anyNarrower;
    }

    // 第二层只排序不排除：先按形参贴合（取未被支配前沿），最后按（程序集名，token，实例键）稳定排序。
    private (FoldCandidate[] Ordered, string Rule) OrderLayer2(FoldCandidate[] candidates)
    {
        if (candidates.Length <= 1) return (candidates, "");
        var front = new List<FoldCandidate>();
        var dominated = new List<FoldCandidate>();
        for (var i = 0; i < candidates.Length; i++)
        {
            var isDominated = false;
            for (var j = 0; j < candidates.Length; j++)
            {
                if (i != j && IsStrictlyTighter(candidates[j].Instance, candidates[i].Instance))
                {
                    isDominated = true;
                    break;
                }
            }
            if (isDominated) dominated.Add(candidates[i]);
            else front.Add(candidates[i]);
        }
        front.Sort(CompareStable);
        dominated.Sort(CompareStable);
        var steps = new List<string>(2);
        if (dominated.Count > 0) steps.Add("形参贴合");
        if (front.Count > 1) steps.Add("程序集与token");
        return ([.. front, .. dominated], string.Join(">", steps));
    }

    // 纯别名：声明类型（含泛型实例）、静态性、泛型方法实参、形参与返回类型（含 ref/out/in）逐个相同，且都不可重写、对调用方都可访问。
    private bool ArePureAliases(FoldCandidate[] candidates)
    {
        if (candidates.Length < 2) return false;
        static bool IsReadOnly(ParameterDef p) =>
            p.CustomAttributes.Any(a => a.Constructor.Owner is { Namespace: "System.Runtime.CompilerServices", Name: "IsReadOnlyAttribute" });
        const ParameterAttributes RefFlags = ParameterAttributes.In | ParameterAttributes.Out;
        var first = candidates[0].Instance;
        var firstRet = first.Concrete(first.Method.ReturnType);
        var firstParams = first.Method.Parameters;
        var firstParamTypes = firstParams.Select(p => first.Concrete(p.Type)).ToArray();
        var firstMethodArgs = first.MethodArguments;
        foreach (var cand in candidates)
        {
            var inst = cand.Instance;
            if (inst.Method.IsOverridable) return false;
            if (inst.Method.IsStatic != first.Method.IsStatic) return false;
            if (!TypeRefs.SameInstantiation(inst.DeclaringType, first.DeclaringType)) return false;
            if (inst.Method.GenericParameters.Count != first.Method.GenericParameters.Count) return false;
            if (inst.MethodArguments.Count != firstMethodArgs.Count) return false;
            for (var i = 0; i < firstMethodArgs.Count; i++)
                if (!TypeRefs.SameInstantiation(inst.MethodArguments[i], firstMethodArgs[i]))
                    return false;
            if (inst.Method.Parameters.Count != firstParams.Count) return false;
            if (!TypeRefs.SameInstantiation(inst.Concrete(inst.Method.ReturnType), firstRet)) return false;
            for (var i = 0; i < firstParams.Count; i++)
            {
                var p = inst.Method.Parameters[i];
                var fp = firstParams[i];
                if (!TypeRefs.SameInstantiation(inst.Concrete(p.Type), firstParamTypes[i]))
                    return false;
                if ((p.Attributes & RefFlags) != (fp.Attributes & RefFlags))
                    return false;
                if (IsReadOnly(p) != IsReadOnly(fp))
                    return false;
            }
            if (!ManagedAccess.Method(types, method.Method.Owner, inst, inst.Method.IsStatic ? null : cand.ReceiverType))
                return false;
        }
        return true;
    }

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
        var forms = shape.CandidateForms.Count > 0
            ? shape.CandidateForms
            : shape.Candidates.Select(c => (Method: c, Signature: shape.Signature, Problem: (string?)null)).ToArray();

        var rejected = new Dictionary<string, int>();
        if (TryResolveFoldedHiddenMethodInfo(call, shape, forms, inputs, out var hiddenBinding))
        {
            if (hiddenBinding.Method is { } named && Abi.Machine(named, out _) is { } signature)
            {
                if (!CheckConstructorEligibility(call, named, signature, inputs, out var proofOnly))
                    hiddenBinding = new CallBinding(null, "隐藏 MethodInfo 指名的目标与对象构造状态不符");
                else if (named.Method.IsReferenceConstructor && (!CheckCandidateArguments(call, named, signature, inputs)
                    || ClassInitialization.TriggersOnCall(named, method, types.Model.MetadataVersion) && !HasClassInitEvidence(call, named, signature, inputs)))
                    hiddenBinding = new CallBinding(null, "隐藏 MethodInfo 指名的构造与调用现场不符");
                else if (proofOnly)
                    hiddenBinding = ConstructorProof([named]);
                else if (ValueConstructor(named))
                {
                    EnsureCallUseIndex();
                    if (FilterConstructors(call, [named], inputs).Length == 0)
                        hiddenBinding = new(null, "隐藏 MethodInfo 指名的构造与整值用途冲突");
                }
            }
            var kept = hiddenBinding.Method is not null || hiddenBinding.ConstructorInputs.Count > 0 ? 1 : 0;
            Reject(rejected, kept == 0 ? hiddenBinding.Reason : "隐藏 MethodInfo 指名其他候选", forms.Count - kept);
            return hiddenBinding with
            {
                Rejections = rejected,
                Tier = hiddenBinding.Method is not null ? "唯一" : null,
            };
        }

        EnsureCallUseIndex();
        var observedResultTypes = CollectObservedReturnTypes(call, out var liveResultRegs, out var resultDereferenced);
        var maxObservedReadBits = CollectReturnReadWidths(call, pendingOnly: false);

        var surviving = new List<FoldCandidate>();
        var ancestors = new List<MethodRef>();
        var layer1Eliminated = new Dictionary<string, List<int>>();
        var layer1Fallbacks = new List<string>();
        string? singleEvidence = null;
        string? lastGenericFailure = null;
        var allSameDefinition = forms.Count > 0 && forms.All(f => f.Method.Method == forms[0].Method.Method);

        for (var index = 0; index < forms.Count; index++)
        {
            var (entry, candSig, _) = forms[index];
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
                surviving.Add(new(matched, index, receiverSym, receiverType, receiverIsExact, receiverIsThis));
                singleEvidence ??= evidence;
            }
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
        if (ordered.Any(c => ValueConstructor(c.Instance)))
        {
            var compatible = FilterConstructors(call, ordered.Select(c => c.Instance).ToArray(), inputs);
            if (compatible.Length == 0)
            {
                RecordEliminated(layer1Eliminated, "构造复制", ordered.Select(c => c.Index));
                Reject(rejected, "值类型构造与整值用途冲突", ordered.Length);
                return new(null, "值类型构造与整值用途冲突")
                {
                    Rejections = rejected,
                    Layer1Eliminated = FreezeEliminated(layer1Eliminated),
                };
            }
            if (compatible.Length != ordered.Length)
            {
                var allowed = compatible.ToHashSet(NativeBindings.MethodInstances);
                var removedCopy = ordered.Where(c => !allowed.Contains(c.Instance)).Select(c => c.Index).ToArray();
                RecordEliminated(layer1Eliminated, "构造复制", removedCopy);
                Reject(rejected, "构造结果复制类型不符", removedCopy.Length);
                ordered = ordered.Where(c => allowed.Contains(c.Instance)).ToArray();
                singleEvidence = "构造结果原样流入已知类型的位置";
            }
        }

        // 第一层规则 2：访问权限（含受保护成员对接收者类型的约束），全部被排空时保底不生效。
        if (ordered.Length > 1)
        {
            var accessible = ordered.Where(c =>
                ManagedAccess.Method(types, method.Method.Owner, c.Instance, c.Instance.Method.IsStatic ? null : c.ReceiverType)).ToArray();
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

        if (ordered.Length == 1)
            return new CallBinding(ordered[0].Instance, singleEvidence ?? "调用现场与入口候选一致")
            {
                SurvivingCandidates = [ordered[0].Instance],
                Rejections = rejected,
                Tier = "唯一",
                Layer1Eliminated = FreezeEliminated(layer1Eliminated),
                Layer1Fallbacks = layer1Fallbacks.Count > 0 ? layer1Fallbacks : null,
            };

        if (ordered.Length > 1)
        {
            var (ranked, layer2Rule) = OrderLayer2(ordered);
            var isPureAlias = ArePureAliases(ranked);
            return new CallBinding(null, isPureAlias ? "折叠候选为纯别名（行为等价）" : "多个托管方法共用入口，调用现场未能区分")
            {
                SurvivingCandidates = ranked.Select(c => c.Instance).ToArray(),
                SurvivingIndices = ranked.Select(c => c.Index).ToArray(),
                Rejections = rejected,
                Tier = isPureAlias ? "纯别名" : "封顶",
                Layer1Eliminated = FreezeEliminated(layer1Eliminated),
                Layer1Fallbacks = layer1Fallbacks.Count > 0 ? layer1Fallbacks : null,
                Layer2Rule = layer2Rule,
            };
        }

        if (allSameDefinition && lastGenericFailure is not null)
            return new CallBinding(null, lastGenericFailure) { Rejections = rejected, Layer1Eliminated = FreezeEliminated(layer1Eliminated) };

        return new CallBinding(null, "没有与调用现场相容的入口候选") { Rejections = rejected, Layer1Eliminated = FreezeEliminated(layer1Eliminated) };
    }

    private static bool ValueConstructor(MethodRef candidate) =>
        candidate.Method is { Name: ".ctor", IsStatic: false, Owner.IsValueType: true };

    private MethodRef[] FilterConstructors(Call call, MethodRef[] candidates, IReadOnlyList<Sym> inputs)
    {
        DefinitionRef? required = null;
        foreach (var expected in ConstructedCopyTypes(call, candidates, inputs))
        {
            if (required is not null && !TypeRefs.SameInstantiation(required, expected)) return [];
            required = expected;
        }
        if (required is null) return candidates;
        return candidates.Where(c => !ValueConstructor(c) || !NonOverlappingLayout(c.DeclaringType)
            || TypeRefs.SameInstantiation(c.DeclaringType, required)).ToArray();
    }

    // IL2CPP 对按值传递的结构体可能只复制栈上的位或把栈槽地址传给下一个调用。每条原样流入的路径独立约束构造类型。
    private IEnumerable<DefinitionRef> ConstructedCopyTypes(Call call, MethodRef[] candidates, IReadOnlyList<Sym> inputs)
    {
        var writes = call.Memory.Where(m => m.Write && m.Value == -1).ToArray();
        var promoted = writes is [var write] && WholeCell(write)
            && !call.Memory.Any(m => m.Write && m.Cell == write.Cell && m.Value != -1)
            && memory.Cells.FirstOrDefault(c => c.Storage == write.Cell) is { Promoted: true } cell
            && Array.IndexOf(call.Results, write.Cell) is (>= 0 and var position)
            && call.Defines[position] is { } result
            && values.Of(result) is OutSym { Argument: -1 } output && ReferenceEquals(output.Site, call)
            && output.Width == cell.Size * 8
            ? (cell, result, output)
            : ((Cell, Variable, OutSym)?)null;

        if (promoted is not { } p)
        {
            foreach (var expected in UnpromotedFrameConstructedTypes(call, candidates, inputs))
                yield return expected;
            yield break;
        }

        var (promotedCell, promotedResult, promotedOutput) = p;
        var storageType = promotedCell.Space.Kind switch
        {
            LocalKind.Argument => Parameter(promotedCell.Space.Argument),
            LocalKind.Result => ReturnType,
            _ => promotedCell.Space.Element,
        };
        if (promotedCell.Start == 0 && Known(storageType, promotedCell.Size) is { } storage) yield return storage;

        // 只沿等宽 SSA 复制与整槽取址传递身份。重解释即使在符号化后仍是同一段位，也不能据此认定类型。
        var pending = new Stack<Variable>();
        var seen = new HashSet<Variable>();
        pending.Push(promotedResult);
        while (pending.TryPop(out var variable))
        {
            if (!seen.Add(variable) || !varUsers!.TryGetValue(variable, out var users)) continue;
            bool Whole(Expr? expression) => expression is Use use && use.Variable == variable && use.Width == promotedOutput.Width;
            bool ReadsWhole(Call other, int value) =>
                other.Memory.Where(m => !m.Write && m.Value == value).ToArray() is [var read] && WholeCell(read)
                && other.ArgumentIndex(read.Cell) is >= 0 and var index && Whole(other.Arguments[index])
                && ReferenceEquals(values.CellContent(other, value, values.Arguments(other), write: false), promotedOutput);
            bool ReferencesWhole(Call other, MachineValue argument, IReadOnlyList<Sym> otherArgs)
            {
                if (PointerStorage(argument) is not { } ptrReg) return false;
                if (values.CapturedInput(other, ptrReg, Abi.DataLayout.PointerBits, otherArgs) is not { } ptrSym) return false;
                var resolvedPtr = SymTable.Resolve(values.Syms.Slice(ptrSym, 0, Abi.DataLayout.PointerBits));
                if (resolvedPtr is not LocalSym loc || loc.Space != promotedCell.Space || loc.Offset != promotedCell.Start) return false;
                var accesses = other.Memory.Where(m => m.Cell == promotedCell.Storage && m.Value == argument.Index).ToArray();
                if (accesses.Length == 0) return false;
                return ReferenceEquals(values.CellContent(other, argument.Index, otherArgs, write: false), promotedOutput);
            }
            foreach (var user in users)
            {
                switch (user)
                {
                    case Define copy when Whole(copy.Value) && copy.Target.Width == promotedOutput.Width
                        && ReferenceEquals(values.Of(copy.Target), promotedOutput):
                        pending.Push(copy.Target);
                        break;
                    case Store store when Whole(store.Value):
                        if (Locate(values.Operands(store)[0], promotedOutput.Width) is { } place
                            && Known(place.Type, promotedCell.Size) is { } field && place.Path.All(f =>
                                !f.Field.Owner.IsValueType || NonOverlappingLayout(f.DeclaringType)))
                            yield return field;
                        break;
                    case Return ret when Whole(ret.Value) || ret.Pieces is [{ Offset: 0 } piece] && Whole(piece.Value):
                        if (Known(ReturnType, promotedCell.Size) is { } returned) yield return returned;
                        break;
                    case Call { Op: { } op } runtime when shapes(runtime).IsRuntime && runtime.Memory.Any(m => !m.Write):
                        // 装箱等操作由运行时合同给出指针所指的完整类型和逻辑值编号。
                        var runtimeInputs = values.Arguments(runtime).Take(runtime.OriginalArgumentCount).ToArray();
                        foreach (var input in RuntimeOps.Of(op.Kind)?.Inputs?.Invoke(runtime, runtimeInputs, this) ?? [])
                            if (input.Kind == RuntimeInputKind.Pointee && input.Low == 0
                                && (input.Width == 0 || input.Width == promotedOutput.Width) && ReadsWhole(runtime, input.Pointee)
                                && Known(input.Type, promotedCell.Size) is { } pointee) yield return pointee;
                        break;
                    case Call other when !ReferenceEquals(other, call):
                        if (shapes(other) is not { IsFolded: false, Signature: { } signature } shape
                            || TryKnownCallee(other, shape) is not { } callee) break;
                        var otherArgs = values.Arguments(other);
                        foreach (var argument in signature.Arguments)
                        {
                            if (argument.Size != promotedCell.Size && argument.Transfer != Transfer.Reference) continue;
                            if (argument.Pieces.All(piece => shape.Unused.Contains(piece.Register))) continue;
                            if (argument.Transfer == Transfer.Reference)
                            {
                                if (!ReferencesWhole(other, argument, otherArgs)) continue;
                            }
                            else if (argument.Index < 0) continue;
                            else if (argument.Transfer == Transfer.Copy)
                            {
                                if (!ReadsWhole(other, argument.Index)) continue;
                            }
                            else if (argument.Transfer != Transfer.Value || argument.Pieces is not [{ Offset: 0 } part]
                                || part.Width != promotedOutput.Width || other.ArgumentIndex(part.Register) is not (>= 0 and var slot)
                                || !Whole(other.Arguments[slot])) continue;
                            var rawType = ArgumentType(other, callee, argument.Index);
                            if (argument.Transfer == Transfer.Reference && rawType is ByRefRef byRef) rawType = byRef.Element;
                            if (Known(rawType, promotedCell.Size) is { } expected) yield return expected;
                        }
                        break;
                }
            }
        }

        DefinitionRef? Known(TypeRef? type, int expectedSize) => type is DefinitionRef definition && types.Kind(type) == TypeKind.Struct
            && types.Size(type) == expectedSize && NonOverlappingLayout(type) ? definition : null;

        static bool WholeCell(CellAccess access) => access.ValueBit == 0 && access.CellBit == 0
            && access.Width == access.ValueWidth && access.Width == access.Cell.Width;
    }

    // 针对没有提升的局部帧槽：仅在同一基本块内、整槽等宽且无重叠写或重解释时，从后继已知调用的参数类型推断构造类型。
    private IEnumerable<DefinitionRef> UnpromotedFrameConstructedTypes(Call call, MethodRef[] candidates, IReadOnlyList<Sym> inputs)
    {
        var valueCtors = candidates.Where(ValueConstructor).ToArray();
        if (valueCtors.Length == 0) yield break;
        Storage? commonThisReg = null;
        var commonSize = -1;
        foreach (var ctor in valueCtors)
        {
            if (Abi.Machine(ctor, out _) is not { This: { } self } || PointerStorage(self) is not { } reg) yield break;
            var size = types.Size(ctor.DeclaringType);
            if (size <= 0) yield break;
            if (commonThisReg is null) { commonThisReg = reg; commonSize = size; }
            else if (commonThisReg != reg || commonSize != size) yield break;
        }
        if (commonThisReg is not { } thisReg) yield break;
        if (values.CapturedInput(call, thisReg, Abi.DataLayout.PointerBits, inputs) is not { } rawThis) yield break;
        if (SymTable.Resolve(values.Syms.Slice(rawThis, 0, Abi.DataLayout.PointerBits)) is not LocalSym { Space.Kind: LocalKind.Frame, Offset: var slotOffset })
            yield break;

        var block = values.BlockOf(call);
        var start = block.Statements.IndexOf(call);
        if (start < 0) yield break;
        var slotBits = commonSize * 8;

        bool TryFrameOffset(Sym sym, out long off)
        {
            sym = SymTable.Resolve(sym);
            if (sym is LocalSym { Space.Kind: LocalKind.Frame, Offset: var direct }) { off = direct; return true; }
            if (sym is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add }, Args: [var a, var b] })
            {
                if (TryFrameOffset(a, out var ba) && SymTable.Resolve(b) is ConstSym ca) { off = ba + (long)ca.Value; return true; }
                if (TryFrameOffset(b, out var bb) && SymTable.Resolve(a) is ConstSym cb) { off = bb + (long)cb.Value; return true; }
            }
            off = 0;
            return false;
        }
        bool Overlaps(long otherOff, int otherBytes) =>
            otherBytes <= 0 || otherOff < slotOffset + commonSize && slotOffset < otherOff + otherBytes;
        bool ExactSlot(Sym sym) => TryFrameOffset(sym, out var off) && off == slotOffset;

        for (var i = start + 1; i < block.Statements.Count; i++)
        {
            var stmt = block.Statements[i];
            if (stmt is Jump or Branch or IndirectJump or Return or Trap) yield break;
            foreach (var read in values.ReadsAt(stmt))
            {
                if (TryFrameOffset(read.Address, out var rOff) && Overlaps(rOff, Math.Max(1, read.Width / 8))
                    && (rOff != slotOffset || read.Width != slotBits))
                    yield break;
            }
            switch (stmt)
            {
                case Define:
                    continue;
                case Store store:
                    var ops = values.Operands(store);
                    if (ops.Count == 0 || !TryFrameOffset(ops[0], out var wOff) || Overlaps(wOff, Math.Max(1, store.Value.Width / 8)))
                        yield break;
                    continue;
                case OrderedAccess:
                    yield break;
                case Call other:
                    var otherShape = shapes(other);
                    if (otherShape is not { IsFolded: false, Signature: { } otherSig }
                        || TryKnownCallee(other, otherShape) is not { } otherCallee)
                    {
                        var unkArgs = values.Arguments(other);
                        if (unkArgs.Any(a => TryFrameOffset(a, out var aOff) && aOff < slotOffset + commonSize))
                            yield break;
                        continue;
                    }
                    var otherArgs = values.Arguments(other);
                    var mayWrite = false;
                    foreach (var argument in otherSig.Arguments)
                    {
                        if (argument.Pieces.All(piece => otherShape.Unused.Contains(piece.Register))) continue;
                        if (PointerStorage(argument) is not { } argReg) continue;
                        if (values.CapturedInput(other, argReg, Abi.DataLayout.PointerBits, otherArgs) is not { } argSym) continue;
                        var sliced = SymTable.Resolve(values.Syms.Slice(argSym, 0, Abi.DataLayout.PointerBits));
                        if (!TryFrameOffset(sliced, out var argOff)) continue;
                        if (argument.Transfer is Transfer.Reference or Transfer.Copy)
                        {
                            if (!Overlaps(argOff, argument.Size > 0 ? argument.Size : commonSize)) continue;
                            if (!ExactSlot(sliced)) yield break;
                            if (argument.Transfer == Transfer.Copy && argument.Size != commonSize) yield break;
                            var rawType = ArgumentType(other, otherCallee, argument.Index);
                            if (argument.Transfer == Transfer.Reference && rawType is ByRefRef byRef) rawType = byRef.Element;
                            if (rawType is DefinitionRef def && types.Kind(rawType) == TypeKind.Struct
                                && types.Size(rawType) == commonSize && NonOverlappingLayout(rawType))
                                yield return def;
                            if (argument.Transfer == Transfer.Reference) mayWrite = true;
                        }
                        else if (Overlaps(argOff, 1))
                        {
                            yield break;
                        }
                    }
                    if (otherSig.Return is { Transfer: Transfer.ResultBuffer } rb && PointerStorage(rb) is { } rbReg
                        && values.CapturedInput(other, rbReg, Abi.DataLayout.PointerBits, otherArgs) is { } rbSym
                        && TryFrameOffset(rbSym, out var rbOff) && Overlaps(rbOff, Math.Max(1, rb.Size)))
                        yield break;
                    if (mayWrite) yield break;
                    continue;
                default:
                    continue;
            }
        }
    }

    private bool NonOverlappingLayout(TypeRef type)
    {
        if (type is not DefinitionRef structure || types.Layouts.Of(structure) is not { IsValueType: true } layout) return false;
        var end = 0;
        foreach (var field in types.Fields(structure))
        {
            if (field.Bit < end || !field.Fits(layout.ValueSize * 8)
                || field.Type is DefinitionRef inner && types.Kind(inner) == TypeKind.Struct && !NonOverlappingLayout(inner))
                return false;
            end = field.Bit + field.Width;
        }
        return true;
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
            var bound = BoundInputOrStackStore(call, hidden, MachineSignature.MethodInfoIndex);
            if (bound is null) continue;
            var meta = MetadataOperand(bound.Value.Value);
            if (meta is null) continue;

            if (meta is { Kind: SymbolKind.Method, Value: MethodRef exact })
            {
                if ((ignored || !singleCommonMethodInfoSlot) && NativeBindings.MethodInstances.Equals(exact, method) && IsUntouchedEntryInput(call, hidden))
                    continue;
                var target = InContext(exact);
                if (shape.ProvesInstance(target) && Abi.Machine(target, out _) is { MethodInfo: { } actualHidden } && actualHidden == hidden)
                {
                    var checkedTarget = ValidateManagedTarget(target, bound.Value.Store is { } store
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
                var instantiated = InContext(constrained.Item2);
                var target = ConstrainedTarget(owner, instantiated);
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

    private (Sym Value, ulong? Store)? BoundInputOrStackStore(Call call, AbiPiece piece, int valueIndex)
    {
        if (values.BoundInput(call, piece, valueIndex) is { } direct)
            return direct;
        if (piece.Register.Bank != Bank.Stack || call.StackPointer is null)
            return null;
        var ops = values.Operands(call);
        if (ops.Count == 0 || SymTable.Resolve(ops[^1]) is not LocalSym { Space.Kind: LocalKind.Frame } spLocal)
            return null;
        var argBase = Abi.Convention.CallStackArgumentOffset(Abi.DataLayout, call.Kind is CallKind.Tail or CallKind.TailIndirect);
        var targetOffset = spLocal.Offset + argBase + piece.Register.Index;
        var block = values.BlockOf(call);
        var idx = block.Statements.IndexOf(call);
        for (var i = idx - 1; i >= 0; i--)
        {
            if (block.Statements[i] is Call) break;
            if (block.Statements[i] is Store store)
            {
                var storeOps = values.Operands(store);
                if (storeOps.Count >= 2 && Decompose(storeOps[0]) is (LocalSym { Space.Kind: LocalKind.Frame } sl, var off, null, _)
                    && sl.Offset + off == targetOffset)
                    return (values.Syms.Slice(storeOps[1], 0, Math.Min(piece.Width, store.Value.Width)), store.Address);
            }
        }
        return null;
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
        if (piece.Register.Bank == Bank.Stack) return false;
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

        // 1. 核对所有输入寄存器与栈槽位在调用点有定义、MethodInfo 槽合法
        foreach (var (argValue, piece) in CallShapes.InputPieces(candSig))
        {
            if (piece.Register.Bank == Bank.Stack)
            {
                if (call.StackPointer is null) { rejection = "缺少栈指针"; return false; }
                if (argValue is { Transfer: Transfer.Value }
                    && BoundInputOrStackStore(call, piece, argValue.Index) is { Value: var stackVal }
                    && !IsDefinedAtCall(values.Syms.Slice(stackVal, 0, Math.Min(piece.Width, stackVal.Width))))
                    { rejection = "栈实参无定义"; return false; }
                continue;
            }
            if (piece.Register.Bank is not (Bank.Gpr or Bank.Vec)) continue;

            var captured = values.CapturedInput(call, piece.Register, piece.Width, inputs);
            if (captured is null) { rejection = "缺少输入寄存器"; return false; }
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
                receiverSym = values.CapturedInput(call, selfReg, Abi.DataLayout.PointerBits, inputs);
                if (receiverSym is not null) receiverSym = values.Syms.Slice(receiverSym, 0, Abi.DataLayout.PointerBits);
            }
            if (receiverSym is not null && call.Op?.Kind != OpKind.CallDelegate)
            {
                receiverType = self.Transfer == Transfer.Reference
                    ? (TypeOf(receiverSym) ?? (Locate(receiverSym, -1) is { } refPlace ? new ByRefRef(refPlace.Type) : null))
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

        var candArgs = candSig.Arguments.Select(a => a.Transfer == Transfer.Value && a.Pieces.Length == 1 && a.Pieces[0].Register.Bank != Bank.Stack
            ? values.CapturedInput(call, a.Pieces[0].Register, a.Pieces[0].Width, inputs) : null).ToArray();
        target = BindPlaceholders(target, candArgs);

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

        // 5. 触发类初始化时，调用方必须存在严格支配当前调用点的初始化依据，不带保底。
        if (ClassInitialization.TriggersOnCall(target, method, types.Model.MetadataVersion) && !HasClassInitEvidence(call, target, candSig, inputs))
            { rejection = "缺少类初始化依据"; return false; }

        // 6. 逐个核对接收者与各实参类型相容性
        if (!CheckCandidateArguments(call, target, candSig, inputs))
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
        value.Pieces.Length > 0 && value.Pieces[0].Register.Bank is Bank.Gpr or Bank.Vec ? value.Pieces[0].Register : null;

    // 先还原捕获值的身份，不能让候选自身的窄参数掩盖引用或地址。
    private static Sym Unsliced(Sym value)
    {
        value = SymTable.Resolve(value);
        while (value is SliceSym slice) value = SymTable.Resolve(slice.Base);
        return value;
    }

    private Sym? ReceiverIdentity(Call call, MachineSignature signature, IReadOnlyList<Sym> inputs) =>
        signature.This is { Transfer: Transfer.Value, Pieces: [var piece] } && piece.Register.Bank != Bank.Stack
            && values.CapturedInput(call, piece.Register, piece.Width, inputs) is { } captured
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
                    if (!entryResidue && u.Reason.StartsWith("入口 ", StringComparison.Ordinal)
                        || u.Reason.Contains("被调用破坏", StringComparison.Ordinal)
                        || u.Reason.Contains("没有定义", StringComparison.Ordinal))
                        return false;
                    return true;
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

        if (sym is ConstSym c) return c.Value == 0;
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

    private static bool IsDirectBase(TypeRef type, TypeRef candidate) =>
        type is DefinitionRef d && d.Definition.BaseType?.Substitute(d.Arguments, []) is { } baseType
        && TypeRefs.SameInstantiation(candidate, baseType);

    private static bool IsDirectCtorTarget(MethodRef caller, MethodRef candidate) =>
        candidate.Method.IsReferenceConstructor
        && (TypeRefs.SameInstantiation(candidate.DeclaringType, caller.DeclaringType)
            || IsDirectBase(caller.DeclaringType, candidate.DeclaringType));

    private static CallBinding ConstructorProof(IReadOnlyList<MethodRef> ancestors) =>
        new(null, "祖先构造仅供内联证明") { ConstructorInputs = ancestors };

    private bool CheckConstructorEligibility(
        Call call,
        MethodRef candidate,
        MachineSignature candSig,
        IReadOnlyList<Sym> inputs,
        out bool proofOnly)
    {
        proofOnly = false;
        var isRefCtor = candidate.Method.IsReferenceConstructor;
        var selfSym = ReceiverIdentity(call, candSig, inputs);
        var callerIsRefCtor = method.Method.IsReferenceConstructor && method.Method.Owner.BaseType is not null;
        foreach (var arg in candSig.Arguments)
        {
            if (arg.Transfer == Transfer.ResultBuffer) continue;
            foreach (var piece in arg.Pieces)
            {
                if (piece.Register.Bank == Bank.Stack
                    || values.CapturedInput(call, piece.Register, piece.Width, inputs) is not { } captured) continue;
                var identity = Unsliced(captured);
                if (arg.Index == -1 && ReferenceEquals(identity, selfSym)) continue;
                if (callerIsRefCtor && identity is ArgSym { Index: -1 } && CanReachWithoutThisInit(call))
                    return false;
                if (identity is ResultSym { Site.Op.Kind: OpKind.NewObject } allocArg && CanReachWithoutObjectInit(allocArg, call))
                    return false;
            }
        }

        if (callerIsRefCtor && selfSym is ArgSym { Index: -1 })
        {
            if (!CanReachWithoutThisInit(call)) return !isRefCtor;
            proofOnly = !IsDirectCtorTarget(method, candidate);
            return OnChain(method.DeclaringType);
        }

        // 新分配对象的构造链可能已被内联多层，入口只能约束声明类型在这条继承链上。
        if (selfSym is ResultSym { Site.Op.Kind: OpKind.NewObject } allocated && CanReachWithoutObjectInit(allocated, call))
        {
            if (ClassOperand(allocated.Site) is not { } type || !OnChain(type)) return false;
            proofOnly = !TypeRefs.SameInstantiation(type, candidate.DeclaringType);
            return true;
        }

        return !isRefCtor;

        bool OnChain(TypeRef? type) => isRefCtor && DeclaringInstance(type, candidate.Method.Owner) is { } owner
            && TypeRefs.SameInstantiation(owner, candidate.DeclaringType);
    }

    private bool CanReachWithoutThisInit(Call targetCall)
    {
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
            if (!IsDirectCtorTarget(method, resolved)) return false;
            return PassesSymInReceiverSlot(other, shapes(other).Signature, s => s is ArgSym { Index: -1 });
        }
        var otherShape = shapes(other);
        if (otherShape.IsFolded) return CheckedInitialization(other, s => s is ArgSym { Index: -1 });
        foreach (var (cand, candSig, _) in otherShape.CandidateForms)
        {
            if (candSig is not null && IsDirectCtorTarget(method, cand)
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
        var otherShape = shapes(other);
        if (other.Resolved is { } resolved)
            return Constructs(other, resolved, otherShape.Signature, allocType) && PassesSymInReceiverSlot(other, otherShape.Signature, s => ReferenceEquals(s, allocated));
        if (otherShape.IsFolded) return CheckedInitialization(other, s => ReferenceEquals(s, allocated));
        foreach (var (cand, candSig, _) in otherShape.CandidateForms)
        {
            if (candSig is not null && Constructs(other, cand, candSig, allocType)
                && PassesSymInReceiverSlot(other, candSig, s => ReferenceEquals(s, allocated)))
                return true;
        }
        return false;
    }

    /// <summary>
    /// 入口登记的构造 candidate 能否初始化刚分配的 allocated：声明类型按定义在分配类型的继承链上找，类型实参取自那一层。
    /// 共享代码只登记共享实例，登记的声明类型与分配类型不是同一实例，不能直接比较。MethodInfo 实参指名了实例时以指名的为准。
    /// </summary>
    private bool Constructs(Call call, MethodRef candidate, MachineSignature? signature, TypeRef? allocated)
    {
        if (!candidate.Method.IsReferenceConstructor) return false;
        if (allocated is null) return true;
        if (DeclaringInstance(allocated, candidate.Method.Owner) is not { } owner) return false;
        if (signature?.MethodInfo is { } info && BoundInputOrStackStore(call, info, MachineSignature.MethodInfoIndex) is { Value: var hidden }
            && MetadataOperand(hidden) is { Kind: SymbolKind.Method, Value: MethodRef named } && named.Method == candidate.Method)
            return TypeRefs.SameInstantiation(InContext(named).DeclaringType, owner);
        return owner.Arguments.Zip(candidate.TypeArguments).All(p => TypeRefs.SameInstantiation(p.First, p.Second)
            || p.Second.Equals(types.SharedGenericArgument(p.First)) || SharedTypes.IsFullyShared(p.Second));
    }

    // 前序折叠调用也只能用核对后的构造身份截断未初始化路径。待证调用若失败，整个方法会留洞。
    private bool CheckedInitialization(Call call, Func<Sym, bool> receiver)
    {
        var binding = Binding(call);
        var targets = binding.Method is { } target ? [target] : binding.SurvivingCandidates ?? binding.ConstructorInputs;
        return targets.Count != 0 && targets.All(m => m.Method.IsReferenceConstructor
            && PassesSymInReceiverSlot(call, Abi.Machine(m, out _), receiver));
    }

    private bool PassesSymInReceiverSlot(Call other, MachineSignature? sig, Func<Sym, bool> match)
    {
        if (sig?.This is not { Transfer: Transfer.Value } selfVal) return false;
        if (PointerStorage(selfVal) is not { } reg) return false;
        var args = values.Arguments(other);
        var cap = values.CapturedInput(other, reg, Abi.DataLayout.PointerBits, args);
        return cap is not null && match(SymTable.Resolve(values.Syms.Slice(cap, 0, Abi.DataLayout.PointerBits)));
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
                if (PointerStorage(arg) is { } ptrReg)
                {
                    var captured = values.CapturedInput(call, ptrReg, Abi.DataLayout.PointerBits, inputs);
                    if (captured is null) return false;
                    var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Abi.DataLayout.PointerBits));
                    if (!IsReferenceArgCompatible(addrSym, element)) return false;
                }
                continue;
            }

            if (arg.Transfer == Transfer.Copy)
            {
                if (PointerStorage(arg) is { } ptrReg)
                {
                    var captured = values.CapturedInput(call, ptrReg, Abi.DataLayout.PointerBits, inputs);
                    if (captured is null) return false;
                    var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Abi.DataLayout.PointerBits));
                    if (!IsCopyArgCompatible(addrSym, expected, arg.Size)) return false;
                }
                continue;
            }

            foreach (var piece in arg.Pieces)
            {
                if (piece.Register.Bank == Bank.Stack) continue;
                var captured = values.CapturedInput(call, piece.Register, piece.Width, inputs);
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
            var captured = values.CapturedInput(call, retPtrReg, Abi.DataLayout.PointerBits, inputs);
            if (captured is null) return false;
            var addrSym = SymTable.Resolve(values.Syms.Slice(captured, 0, Abi.DataLayout.PointerBits));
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
            if (cell is not null && CellType(cell) is { } cellType)
                return SameOrInside(cellType, expectedElement);
            return true;
        }

        var actual = Defined(addrSym);
        if (actual is ByRefRef actualByRef)
            return SameOrInside(actualByRef.Element, expectedElement);
        if (actual is PointerRef actualPtr)
            return ManagedTypes.IsVoid(actualPtr.Element) || SameOrInside(actualPtr.Element, expectedElement);
        if (actual is not null && ManagedTypes.IsReferenceType(actual))
            return false;

        if (Locate(addrSym, -1) is { } place)
            return SameOrInside(place.Type, expectedElement);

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
            if (cell is not null && CellType(cell) is { } cellType)
                return SameOrInside(cellType, expectedType);
            return true;
        }

        var actual = Defined(addrSym);
        if (actual is ByRefRef actualByRef)
            return SameOrInside(actualByRef.Element, expectedType);
        if (actual is PointerRef actualPtr)
            return ManagedTypes.IsVoid(actualPtr.Element) || TypeRefs.SameInstantiation(actualPtr.Element, expectedType);
        if (actual is not null && ManagedTypes.IsReferenceType(actual))
            return false;
        if (actual is not null && addrSym is ArgSym or ReadSym or ResultSym or OutSym
            && types.Kind(actual) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Struct)
            return false;

        if (Locate(addrSym, expectedBytes > 0 ? expectedBytes * 8 : -1) is { } place)
            return SameOrInside(place.Type, expectedType);

        return true;
    }

    private bool SameOrInside(TypeRef outer, TypeRef inner) =>
        TypeRefs.SameInstantiation(outer, inner) || Inside(outer, inner) is not null;

    private bool HasClassInitEvidence(Call call, MethodRef candidate, MachineSignature candSig, IReadOnlyList<Sym> inputs)
    {
        var owner = candidate.DeclaringType;
        if (candidate.Method.IsReferenceConstructor
            && ReceiverIdentity(call, candSig, inputs) is ResultSym { Site.Op.Kind: OpKind.NewObject } alloc
            && ClassOperand(alloc.Site) is { } allocType
            && TypeRefs.SameInstantiation(allocType, owner)
            && ClassInitialization.TriggersOnNewObject(allocType))
            return true;

        var block = values.BlockOf(call);
        return HasClassInitEvidence(owner, block, block.Statements.IndexOf(call));
    }

    /// <summary>入口已有保证，或初始化依据严格支配当前求值点（只认显式类初始化与会触发同类 .cctor 的语句，纯元数据引用不算）。</summary>
    internal bool HasClassInitEvidence(TypeRef owner, Block block, int index)
    {
        if (TypeRefs.SameInstantiation(owner, method.DeclaringType)
            && ClassInitialization.OwnerInitializedOnEntry(method.Method))
            return true;
        if (index < 0) return false;

        viewDominators ??= Dominators.Compute(values.Function);
        var blocks = values.Function.Blocks;
        for (var current = block; ;)
        {
            var limit = ReferenceEquals(current, block) ? index : current.Statements.Count;
            for (var i = limit - 1; i >= 0; i--)
                if (StatementInitializesClass(current.Statements[i], owner))
                    return true;
            if (IsDominatingClassInitGuardMerge(current, owner))
                return true;
            var parent = viewDominators.Idom[current.Index];
            if (parent < 0 || parent == current.Index) break;
            current = blocks[parent];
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
                && ClassInitialization.TriggersOnCall(resolved, method, types.Model.MetadataVersion)
                && TypeRefs.SameInstantiation(resolved.DeclaringType, owner))
                return true;
        }

        if (!ClassInitialization.TriggersOnStaticField(owner))
            return false;

        if (stmt is Store store && values.Operands(store) is [var writeAddr, ..])
        {
            if (IsStaticFieldOf(writeAddr, store.Value.Width, owner))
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
                return concat.Parts.Any(p => ContainsDominatingStaticRead(p, site, owner, depth + 1));
            case OpSym op:
                return op.Args.Any(a => ContainsDominatingStaticRead(a, site, owner, depth + 1));
            default:
                return false;
        }
    }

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
        if (slow.NormalSuccessors.Count() != 1 || !ReferenceEquals(slow.NormalSuccessors.First(), merge)) return false;
        if (guard.NormalSuccessors.Count() != 2) return false;
        if (guard.Statements.LastOrDefault() is not Branch branch) return false;

        var takenBlock = guard.NormalSuccessors.FirstOrDefault(b => b.Start == branch.Target);
        var fallBlock = guard.NormalSuccessors.FirstOrDefault(b => b.Start == branch.Fallthrough);
        if (takenBlock is null || fallBlock is null) return false;
        bool skipWhenTrue;
        if (ReferenceEquals(takenBlock, merge) && ReferenceEquals(fallBlock, slow)) skipWhenTrue = true;
        else if (ReferenceEquals(fallBlock, merge) && ReferenceEquals(takenBlock, slow)) skipWhenTrue = false;
        else return false;

        if (values.Operands(branch) is not [var cond]) return false;
        if (!ChecksCctorFinished(cond, skipWhenTrue, owner)) return false;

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

        var actual = Defined(valSym);
        if (actual is null)
        {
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
                if (buffered && (use.Bit + use.Width > candSig.Return!.Size * 8 || use.Type is not null && !MatchesAt(candRet, use.Bit, use.Type))) return false;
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
    /// 返回值的一处用途：结果寄存器 Register 的第 Bit 位起的 Width 位按 Type 使用，类型不明时为 null。
    /// Buffered 时说的是返回的指针所指的内存，Bit 从指针处算起。
    /// </summary>
    private sealed record ResultUse(Storage Register, int Bit, int Width, TypeRef? Type, bool Buffered = false);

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

    // 内存提升把 this 的写回也放进 Results。观察这个单元不能推断调用必须有返回寄存器。
    private static bool IsReceiverWriteBack(Call call, Storage result) =>
        result.Bank == Bank.Local && call.Memory.Any(m => m.Write && m.Value == -1 && m.Cell == result);

    private List<ResultUse> CollectObservedReturnTypes(Call call, out HashSet<Storage> liveRegs, out bool dereferenced)
    {
        liveRegs = [];
        dereferenced = false;
        var expectedTypes = new List<ResultUse>();
        if (call.Kind is CallKind.Tail or CallKind.TailIndirect || call.Defines.Length == 0) return expectedTypes;

        for (var r = 0; r < call.Defines.Length && r < call.Results.Length; r++)
        {
            if (call.Defines[r] is not { } defVar) continue;
            if (!observedVars!.Contains(defVar) || IsReceiverWriteBack(call, call.Results[r])) continue;
            liveRegs.Add(call.Results[r]);
            var sym = values.Of(defVar);
            CollectReturnTypeUses(call, defVar, sym, new(call.Results[r], 0, 0, null), expectedTypes, ref dereferenced, []);
        }

        return expectedTypes;
    }

    /// <summary>origin 是 currentSym 在返回值里的位置，用途按它换算；经返回的指针读出的值继续追踪它的用途。</summary>
    private void CollectReturnTypeUses(
        Call originCall,
        Variable v,
        Sym currentSym,
        ResultUse origin,
        List<ResultUse> uses,
        ref bool dereferenced,
        HashSet<Variable> visitedVars)
    {
        if (!visitedVars.Add(v)) return;
        if (!varUsers!.TryGetValue(v, out var users)) return;

        // value 是 currentSym 或它的一段时的低位。
        int? Low(Sym value) => ReferenceEquals(value, currentSym) ? 0
            : value is SliceSym slice && ReferenceEquals(SymTable.Resolve(slice.Base), currentSym) ? slice.Low : null;
        void Typed(Sym value, TypeRef type)
        {
            if (Low(value) is { } low) uses.Add(origin with { Bit = origin.Bit + low, Width = value.Width, Type = type });
        }
        // 经返回的指针访问内存；缓冲区内再经读出的指针访问的是别的内存。
        bool Accessed(Sym address, int width)
        {
            if (OffsetFrom(address, currentSym) is not { } offset) return IsDirectOrBaseOf(address, currentSym);
            if (!origin.Buffered) uses.Add(origin with { Bit = (int)offset * 8, Width = width, Type = null, Buffered = true });
            return true;
        }

        foreach (var stmt in users)
        {
            switch (stmt)
            {
                case Define d when d.Value is Use { Variable: var src } && src == v:
                    CollectReturnTypeUses(originCall, d.Target, currentSym, origin, uses, ref dereferenced, visitedVars);
                    break;
                case Phi phi when phi.Sources.Contains(v):
                    CollectReturnTypeUses(originCall, phi.Target, SymTable.Resolve(values.Of(phi.Target)), origin, uses, ref dereferenced, visitedVars);
                    break;
                case Return ret when !ManagedTypes.IsVoid(ReturnType) && ret.Pieces.Length > 0:
                    var retOps = values.Operands(ret);
                    var retContent = SymTable.Resolve(values.ReturnContent(ret, retOps,
                        types.ValueWidth(ReturnType) is > 0 and var w ? w : currentSym.Width));
                    Typed(retContent, ReturnType);
                    break;
                case Store store:
                    var storeOps = values.Operands(store);
                    if (storeOps.Count >= 2)
                    {
                        if (Accessed(SymTable.Resolve(storeOps[0]), store.Value.Width) && !origin.Buffered) dereferenced = true;
                        if (Low(SymTable.Resolve(storeOps[1])) is not null && Locate(storeOps[0], store.Value.Width) is { } place) Typed(SymTable.Resolve(storeOps[1]), place.Type);
                    }
                    break;
                case Call other when !ReferenceEquals(other, originCall):
                    var otherShape = shapes(other);
                    if (otherShape.Signature is { } otherSig && TryKnownCallee(other, otherShape) is { } otherCallee)
                    {
                        foreach (var (index, piece, cap) in CapturedValueArguments(other, otherSig))
                        {
                            var argSym = SymTable.Resolve(values.Syms.Slice(cap, 0, piece.Width));
                            if (Low(argSym) is not null) Typed(argSym, ArgumentType(other, otherCallee, index));
                        }
                    }
                    else if (other.Op is { } op && otherShape.IsRuntime)
                    {
                        if (op.Kind is OpKind.NullCheck or OpKind.IsInst or OpKind.IsInstArrayElement or OpKind.Unbox or OpKind.Throw or OpKind.ThrowManaged or OpKind.InterfaceInvokeData)
                        {
                            var ops = values.Operands(other);
                            // 这些操作要求对象引用：返回的指针指向缓冲区时不成立，按引用类型的用途记录。
                            if (ops.Count > 1 && ReferenceEquals(SymTable.Resolve(ops[1]), currentSym))
                            {
                                if (origin.Buffered) Typed(currentSym, types.Object);
                                else { dereferenced = true; uses.Add(origin with { Width = 64, Type = types.Object }); }
                            }
                        }
                    }
                    break;
                default:
                    foreach (var read in values.ReadsAt(stmt))
                        if (Accessed(SymTable.Resolve(read.Address), read.Width) && !origin.Buffered)
                        {
                            dereferenced = true;
                            if (stmt is Define { Value: Load } loaded && OffsetFrom(SymTable.Resolve(read.Address), currentSym) is { } at && ReferenceEquals(SymTable.Resolve(values.Of(loaded.Target)), read))
                                CollectReturnTypeUses(originCall, loaded.Target, read, origin with { Bit = (int)at * 8, Buffered = true }, uses, ref dereferenced, visitedVars);
                        }
                    break;
            }
        }
    }

    /// <summary>address 相对指针 pointer 的常量偏移；不是同一个根或含下标时为 null。</summary>
    private long? OffsetFrom(Sym address, Sym pointer)
    {
        if (ReferenceEquals(address, pointer)) return 0;
        if (pointer is LocalSym from) return address is LocalSym to && to.Space == from.Space && to.Offset >= from.Offset ? to.Offset - from.Offset : null;
        var (root, offset, index, _) = Decompose(address);
        return index is null && offset >= 0 && ReferenceEquals(SymTable.Resolve(root), pointer) ? offset : null;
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
        && shapes(consumer).IsFolded
        && Binding(consumer).SurvivingCandidates is { Count: > 1 };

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
        if (call.Kind is CallKind.Tail or CallKind.TailIndirect) return maxObservedReadBits;
        for (var r = 0; r < call.Defines.Length && r < call.Results.Length; r++)
        {
            if (call.Defines[r] is not { } defVar || !pendingOnly && !observedVars!.Contains(defVar)) continue;
            var reg = call.Results[r];
            if (IsReceiverWriteBack(call, reg)) continue;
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
                            var i = other.ArgumentIndex(piece.Register);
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
            // 32 位寄存器拷贝在 64 位寄存器中提升为 ZeroExtend64(Truncate32(v)) 或 ZeroExtend64(Use(v, 32))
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

    private static int ReadWidthInExpr(Expr expr, Variable v, int cap, int limit = int.MaxValue)
    {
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

file static class CollectionExtensions
{
    public static int LengthIfAny<T>(this IReadOnlyList<T> list) => list.Count;
}

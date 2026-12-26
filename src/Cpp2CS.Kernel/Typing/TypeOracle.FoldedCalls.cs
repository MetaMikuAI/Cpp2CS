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
    /// 依次定下这一轮仍不唯一的调用。有证据的先定：选定的目标给出栈槽的类型，别的调用据此重新核对；都分不开了才按次序选，其中证据多的在前。
    /// 靠前面的选择作证才分得开的，把握不比那次选择大：前面都有证据时算证据定下，前面按次序选过就同样封顶。
    /// </summary>
    internal IEnumerable<(Call Call, CallBinding Binding)> ResolveFoldedTieBreaks(IReadOnlyList<Call> pending)
    {
        var before = pending.Select(c => (Call: c, Binding: Binding(c))).ToArray();
        var shared = SharedSlotTypes(before);
        foreach (var (call, _) in before.Where(b => b.Binding.Tier != FoldTier.Ambiguous)) yield return (call, ResolveWithFoldedTieBreak(call, shared));
        var guessed = false;
        foreach (var (call, _) in before.Where(b => b.Binding.Tier == FoldTier.Ambiguous).Select(b => (b.Call, Binding: Binding(b.Call)))
            .OrderBy(b => b.Binding.Tier == FoldTier.Ambiguous).ThenByDescending(b => b.Binding.Leads).ToArray())
        {
            var resolved = ResolveWithFoldedTieBreak(call, shared);
            if (resolved is { Method: not null, FoldedAmbiguous: false })
                resolved = guessed ? resolved with { FoldedAmbiguous = true, Tier = FoldTier.Ambiguous, Reason = FoldTier.AmbiguousNote }
                    : resolved with { Tier = FoldTier.Settled, Reason = FoldTier.SettledNote };
            guessed |= resolved.FoldedAmbiguous;
            yield return (call, resolved);
        }
    }

    /// <summary>
    /// 几个还没定下的调用收同一个局部的地址：各自的候选里都有的那种类型。逐个按次序选会选出互相矛盾的类型，局部就没有类型可写；
    /// 共有几种时机器码完全相同，取次序最前的一种。
    /// </summary>
    private Dictionary<(LocalSpace Space, long Offset), TypeRef> SharedSlotTypes(IReadOnlyList<(Call Call, CallBinding Binding)> pending)
    {
        var accepted = new Dictionary<(LocalSpace, long), List<TypeRef>>();
        var conflicting = new HashSet<(LocalSpace, long)>();
        var uses = new Dictionary<(LocalSpace, long), int>();
        foreach (var (call, binding) in pending)
        {
            if (binding is not { Method: null, SurvivingCandidates: { Count: > 0 } candidates }) continue;
            foreach (var group in candidates.SelectMany(c => LentSlots(call, c)).GroupBy(s => s.Slot))
            {
                var offered = group.Select(s => s.Type).Distinct().ToArray();
                uses[group.Key] = uses.GetValueOrDefault(group.Key) + 1;
                if (!accepted.TryGetValue(group.Key, out var kept)) accepted.Add(group.Key, [.. offered]);
                else if (kept.RemoveAll(t => !offered.Any(o => TypeRefs.SameInstantiation(o, t))) >= 0 && kept.Count == 0) conflicting.Add(group.Key);
            }
        }
        return accepted.Where(p => uses[p.Key] > 1 && !conflicting.Contains(p.Key)).ToDictionary(p => p.Key, p => p.Value
            .OrderBy(t => (t as DefinitionRef)?.Definition.Assembly, StringComparer.Ordinal).ThenBy(t => (t as DefinitionRef)?.Definition.Token ?? 0).First());
    }

    /// <summary>候选按地址收的各个局部，与它要求的类型。</summary>
    private IEnumerable<((LocalSpace Space, long Offset) Slot, TypeRef Type)> LentSlots(Call call, MethodRef candidate)
    {
        if (Abi.Machine(candidate, out _) is not { } form) yield break;
        foreach (var value in form.Arguments.Where(v => v.Transfer == Transfer.Reference))
            if (call.ArgumentIndex(value.Pieces[0].Register) is >= 0 and var position && SymTable.Resolve(values.Operands(call)[1 + position]) is LocalSym local
                && (value.Type is ByRefRef byRef ? byRef.Element : value.Index < 0 ? candidate.DeclaringType : null) is { } type) yield return ((local.Space, local.Offset), type);
    }

    /// <summary>
    /// 代码折叠多候选在收敛后按第二层次序消歧。
    /// 若返回值（或经定义/运算/合流到达的结果）流向本方法内另一未定折叠调用，按寄存器全宽重新过滤；
    /// 若无候选满足，调用保留缺口。证据定下和纯别名不封顶，其余标记为折叠候选不唯一。
    /// </summary>
    internal CallBinding ResolveWithFoldedTieBreak(Call call, IReadOnlyDictionary<(LocalSpace Space, long Offset), TypeRef>? shared = null)
    {
        var baseBinding = Binding(call);
        if (baseBinding.Method is not null) return baseBinding;
        if (baseBinding.SurvivingCandidates is not { Count: > 0 } surviving) return baseBinding;
        // 除了程序集与 token 没有别的分先后时，先选与收同一个局部的其他调用说得到一起的。
        if (shared is { Count: > 0 } && baseBinding.Layer2Rule == ByName && baseBinding.SurvivingIndices is { } known && known.Count == surviving.Count)
        {
            var order = Enumerable.Range(0, surviving.Count).OrderBy(i => LentSlots(call, surviving[i]).All(s => !shared.TryGetValue(s.Slot, out var type) || TypeRefs.SameInstantiation(type, s.Type)) ? 0 : 1).ToArray();
            baseBinding = baseBinding with { SurvivingCandidates = surviving = order.Select(i => surviving[i]).ToArray(), SurvivingIndices = order.Select(i => known[i]).ToArray() };
        }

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
            // 排在前面的因位宽出局，证据说的就不是现在这一个。
            var tier = skipped == 0 ? baseBinding.Tier : FoldTier.Ambiguous;
            var finalIndices = baseBinding.SurvivingIndices is { } si
                ? (skipped == 0 ? si : si.Skip(skipped).ToArray())
                : null;
            var decided = new CallBinding(candidate, tier switch { FoldTier.Alias => "折叠候选为纯别名（行为等价）", FoldTier.Settled => FoldTier.SettledNote, _ => FoldTier.AmbiguousNote })
            {
                SurvivingCandidates = surviving,
                SurvivingIndices = finalIndices,
                Rejections = rejected,
                FoldedAmbiguous = tier == FoldTier.Ambiguous,
                Tier = tier,
                Layer1Eliminated = baseBinding.Layer1Eliminated,
                Layer1Fallbacks = baseBinding.Layer1Fallbacks,
                Layer2Rule = baseBinding.Layer2Rule,
            };
            // 选定的目标按地址收栈槽时，它给出槽的类型和内容的证据：其余还没定下的调用重新核对、排序。
            if (Abi.Machine(candidate, out _) is { } form && form.Indirections.Any(v => v.Pieces[0].Register is var register
                && call.ArgumentIndex(register) is >= 0 and var position && SymTable.Resolve(values.Operands(call)[1 + position]) is LocalSym)) ClearCaches();
            return tieBreaks[call] = callees[call] = decided;
        }

        return callees[call] = baseBinding with { Rejections = rejected, Reason = "折叠候选的返回位宽均不足以供另一未定折叠调用按寄存器全宽读取" };
    }

    /// <summary>候选不唯一、按次序选定的调用。类型重新求解时仍按它，不再改选。</summary>
    private readonly Dictionary<Call, CallBinding> tieBreaks = new(ReferenceEqualityComparer.Instance);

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

    private sealed record FoldCandidate(
        MethodRef Instance,
        int Index,
        Sym? ReceiverSym,
        TypeRef? ReceiverType,
        bool ReceiverIsExact,
        bool ReceiverIsThis)
    {
        public (int Same, int Other, int Explained) Contents { get; init; }
        /// <summary>内容证据：原样就是候选的类型为 2，说不清为 1，有别的类型为 0。</summary>
        public int Content => Contents.Other > 0 ? 0 : Contents.Same > 0 ? 2 : 1;
        /// <summary>缺少类初始化依据，只因单元类型相符才留下。</summary>
        public bool Unsettled { get; init; }
        /// <summary>寄存器里放着它的 MethodInfo。</summary>
        public bool Indicated { get; init; }
        public Conversion Conversion { get; init; }
        /// <summary>正在恢复的方法重写的就是它：在重写里对 this 直接调用同一个虚槽的上层实现，即 base.X()。</summary>
        public bool Overridden { get; init; }
    }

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

    private const string ByName = "程序集与token";

    /// <summary>
    /// 第二层：给剩下的候选排次序，只排序不排除。依次看寄存器里的 MethodInfo、内容、换类型、形参贴合、虚槽，每一步只比还并列的；
    /// 最后还并列的，是纯别名就挑读得懂的名字，否则按（程序集名，token，实例键）取第一个。
    /// 选中的对其余每个候选都有一条证据时算证据定下，全体互为纯别名时算纯别名，其余封顶。依据只记真正分出先后的那几步。
    /// </summary>
    private (FoldCandidate[] Ordered, string Tier, string Rule) OrderLayer2(FoldCandidate[] candidates)
    {
        FoldCandidate[] stable = [.. candidates.Order(Comparer<FoldCandidate>.Create(CompareStable))];
        var front = Undominated(stable);
        // 同宽的整数与 IntPtr、指针互转比包成结构体直接；没有互转的候选时不比这个。
        var converts = stable.Any(c => c.Conversion == Conversion.Native);
        FoldCandidate[] ranked = [.. stable.OrderByDescending(c => c.Indicated).ThenByDescending(c => c.Content).ThenByDescending(c => c.Contents.Explained)
            .ThenBy(c => converts ? c.Conversion : Conversion.None).ThenByDescending(front.Contains)];
        var tied = ranked;
        var steps = new List<string>(4);
        void Keep(string rule, Func<FoldCandidate, bool> ahead)
        {
            var kept = tied.Where(ahead).ToArray();
            if (kept.Length == 0 || kept.Length == tied.Length) return;
            tied = kept;
            if (!steps.Contains(rule)) steps.Add(rule);
        }
        Keep("MethodInfo", c => c.Indicated);
        Keep("内容", c => c.Content == tied[0].Content);
        Keep("内容", c => c.Contents.Explained == tied[0].Contents.Explained);
        if (converts) Keep("换类型", c => c.Conversion == tied[0].Conversion);
        Keep("形参贴合", front.Contains);
        Keep("同槽", c => c.Overridden);

        var lead = tied[0];
        bool Beaten(FoldCandidate other) => IsStrictlyTighter(lead.Instance, other.Instance) || lead.Content == 2 && other.Content < 2 || lead.Overridden && !other.Overridden;
        var tier = FoldTier.Ambiguous;
        if (tied.All(c => c is { Content: not 0, Unsettled: false }) && (tied.Length == 1 || ArePureAliases(tied)) && ranked.All(c => tied.Contains(c) || Beaten(c)))
            tier = tied.Length == ranked.Length ? FoldTier.Alias : FoldTier.Settled;
        if (tier != FoldTier.Ambiguous) Keep("别名写法", c => Spelling(c.Instance.Method) == tied.Min(o => Spelling(o.Instance.Method)));
        if (tied.Length > 1) steps.Add(ByName);
        return ([.. tied, .. ranked.Where(c => !tied.Contains(c))], tier, string.Join('>', steps));
    }

    /// <summary>没有别的候选比它更贴合的那些。</summary>
    private HashSet<FoldCandidate> Undominated(FoldCandidate[] candidates)
    {
        var front = new List<FoldCandidate>();
        foreach (var candidate in candidates)
        {
            if (front.Any(f => IsStrictlyTighter(f.Instance, candidate.Instance))) continue;
            front.RemoveAll(f => IsStrictlyTighter(candidate.Instance, f.Instance));
            front.Add(candidate);
        }
        return [.. front];
    }

    /// <summary>同一行为的几个名字里源码会用的那个：运算符、公开成员、其余、显式接口实现。</summary>
    private static int Spelling(MethodDef method) =>
        method.IsStatic && method.Name.StartsWith("op_", StringComparison.Ordinal) ? 0
        : (method.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public ? 1
        : method.Name.IndexOf('.', 1) < 0 ? 2 : 3;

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

        // 只剩一个但内容是别的类型，或类初始化的依据不足：按它写出，仍算不唯一。
        if (ordered is [{ Content: not 0, Unsettled: false }])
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
            var (ranked, tier, layer2Rule) = OrderLayer2(ordered);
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

    private static bool ValueConstructor(MethodRef candidate) =>
        candidate.Method is { Name: ".ctor", IsStatic: false, Owner.IsValueType: true };

    /// <summary>两个值类型是同一个，或一个只包着另一个（表示链上的两层）。</summary>
    private bool Interchangeable(TypeRef a, TypeRef b) => SameOrInside(a, b) || Inside(b, a) is not null;

    // IL2CPP 对按值传递的结构体可能只复制栈上的位或把栈槽地址传给下一个调用。每条原样流入的路径独立约束构造类型。
    private IEnumerable<(DefinitionRef Type, bool Whole)> ConstructedCopyTypes(Call call, MethodRef[] candidates, IReadOnlyList<Sym> inputs)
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
                yield return (expected, true);
            yield break;
        }

        var (promotedCell, promotedResult, promotedOutput) = p;
        var storageType = promotedCell.Space.Kind switch
        {
            LocalKind.Argument => Parameter(promotedCell.Space.Argument),
            LocalKind.Result => ReturnType,
            _ => promotedCell.Space.Element,
        };
        if (promotedCell.Start == 0 && Known(storageType, promotedCell.Size) is { } storage) yield return (storage, true);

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
                if (values.CapturedInput(other, ptrReg, otherArgs) is not { } ptrSym) return false;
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
                        if (Locate(values.Operands(store)[0], promotedOutput.Width) is { } place && Destination(place) is { } field) yield return (field, true);
                        break;
                    case Return ret when Whole(ret.Value) || ret.Pieces is [{ Offset: 0 } piece] && Whole(piece.Value):
                        if (Known(ReturnType, promotedCell.Size) is { } returned) yield return (returned, true);
                        break;
                    case Call { Op: { } op } runtime when shapes(runtime).IsRuntime && runtime.Memory.Any(m => !m.Write):
                        // 装箱等操作由运行时合同给出指针所指的完整类型和逻辑值编号。
                        var runtimeInputs = values.Arguments(runtime).Take(runtime.OriginalArgumentCount).ToArray();
                        foreach (var input in RuntimeOps.Of(op.Kind)?.Inputs?.Invoke(runtime, runtimeInputs, this) ?? [])
                            if (input.Kind == RuntimeInputKind.Pointee && input.Low == 0
                                && (input.Width == 0 || input.Width == promotedOutput.Width) && ReadsWhole(runtime, input.Pointee)
                                && Known(input.Type, promotedCell.Size) is { } pointee) yield return (pointee, true);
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
                            if (Known(rawType, promotedCell.Size) is { } expected) yield return (expected, true);
                        }
                        break;
                }
            }
        }

        // 大结构体按段搬进同一个位置：各段恰好铺满它、合起来就是整个值时，与一次整值写入相同。
        // 每一段都由完整的字段组成时，也可能是逐个字段抄进另一种结构体，不算整值写入。
        foreach (var store in PartialStores(promotedOutput))
            if (StoreGroupOf(store) is { } group && ReferenceEquals(group.Members[0], store) && ReferenceEquals(SymTable.Resolve(group.Value), promotedOutput)
                && Destination(group.Target) is { } moved) yield return (moved, group.Members.Any(m => values.Operands(m)[1] is SliceSym part
                    && types.Fields(moved).Any(f => Inner(f, part.Low) || Inner(f, part.Low + part.Width))));
        static bool Inner(ValueProjection field, int bit) => field.Bit < bit && bit < field.Bit + field.Width;

        // 写入位置的类型能作证：由字段、签名或分配点给出，不是从用途推断的栈槽；同一段字节也没有别的解释。
        DefinitionRef? Destination(Location place) => place.Path.All(Separate) && (place.Kind != LocationKind.Local
            || place.Base is LocalSym { Space: { Element: not null } or { Kind: LocalKind.Argument } }) ? Known(place.Type, promotedCell.Size) : null;
        DefinitionRef? Known(TypeRef? type, int expectedSize) => type is DefinitionRef definition && types.Kind(type) == TypeKind.Struct
            && types.Size(type) == expectedSize && NonOverlappingLayout(type) ? definition : null;

        static bool WholeCell(CellAccess access) => access.ValueBit == 0 && access.CellBit == 0
            && access.Width == access.ValueWidth && access.Width == access.Cell.Width;
    }

    /// <summary>把 whole 的一段写进内存的各条语句。</summary>
    private IReadOnlyList<Store> PartialStores(Sym whole)
    {
        if (partialStores is null)
        {
            partialStores = [];
            foreach (var store in values.Function.Blocks.SelectMany(b => b.Statements).OfType<Store>())
                if (values.Operands(store) is [_, SliceSym part, ..])
                {
                    var source = SymTable.Resolve(part.Base);
                    if (!partialStores.TryGetValue(source, out var stores)) partialStores[source] = stores = [];
                    stores.Add(store);
                }
        }
        return partialStores.GetValueOrDefault(whole) ?? [];
    }

    private Dictionary<Sym, List<Store>>? partialStores;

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
        if (values.CapturedInput(call, thisReg, inputs) is not { } rawThis) yield break;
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
                        if (values.CapturedInput(other, argReg, otherArgs) is not { } argSym) continue;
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
                        && values.CapturedInput(other, rbReg, otherArgs) is { } rbSym
                        && TryFrameOffset(rbSym, out var rbOff) && Overlaps(rbOff, Math.Max(1, rb.Size)))
                        yield break;
                    if (mayWrite) yield break;
                    continue;
                default:
                    continue;
            }
        }
    }

    /// <summary>这个字段占的字节没有别的字段共用。</summary>
    private bool Separate(FieldRef field)
    {
        if (field.Field.Owner.IsValueType) return NonOverlappingLayout(field.DeclaringType);
        if (field.DeclaringType is not DefinitionRef owner || types.Layouts.Of(owner)?.Fields is not { } slots || slots.FirstOrDefault(s => s.Field == field.Field) is not { Field: not null } own) return true;
        int End(TypeRef type, int offset) => offset + types.StorageBits(type) / 8;
        return !slots.Any(s => s.Field != own.Field && s.Offset < End(own.Type, own.Offset) && own.Offset < End(s.Type, s.Offset));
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
                if (values.CapturedInput(call, piece.Register, inputs) is not { } captured) continue;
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
            // 基类是泛型实例时，入口登记的是共享实例。
            if (candSig is not null && (IsDirectCtorTarget(method, cand) || cand.Method.Owner == (method.Method.Owner.BaseType as DefinitionRef)?.Definition && Constructs(other, cand, candSig, method.DeclaringType))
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
        if (signature?.MethodInfo is { } info && values.CapturedInput(call, info.Register, values.Arguments(call)) is { } hidden
            && MetadataOperand(hidden) is { Kind: SymbolKind.Method, Value: MethodRef named } && named.Method == candidate.Method)
            return TypeRefs.SameInstantiation(named.DeclaringType, owner);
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
        var cap = values.CapturedInput(other, reg, args);
        return cap is not null && match(SymTable.Resolve(values.Syms.Slice(cap, 0, Abi.DataLayout.PointerBits)));
    }

    /// <summary>被调方不读的栈实参没有列在目标未定的调用上，既不支持也不否定候选。</summary>
    private static bool Unlisted(Call call, CallShape shape, Storage location) =>
        location.Bank == Bank.Stack && call.ArgumentIndex(location) < 0 && shape.ReadsStack?.Invoke(location) == false;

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

    /// <summary>
    /// 栈槽在这次调用时放着的值能否是 expected。同一个槽可以先后放不同类型的值，来源的类型也不等于变量的类型，所以只有硬冲突算不能；其余只记作内容证据：
    /// 调用点处的内容有完整类型时以它为准，否则看整个方法共用的单元类型；单元也没有类型时逐个字段看写入的值像不像这个字段。
    /// </summary>
    private bool HoldsAtCall(Call? call, LocalSym slot, TypeRef expected, bool written)
    {
        var cell = memory.Find(slot.Space, slot.Offset, 1);
        var cellType = cell is null ? null : CellType(cell);
        if (written || call is null || types.StorageBits(expected) is not (> 0 and var width) || width % 8 != 0)
        {
            if (cellType is not null) Note(cellType, slot.Offset - cell!.Start, expected);
            return true;
        }
        var whole = types.Kind(expected) == TypeKind.Struct ? WholeContent(call, slot, width / 8) : null;
        if (whole is not null) Note(whole, 0, expected);
        else if (cellType is not null) Note(cellType, slot.Offset - cell!.Start, expected);

        var parts = SlotContent(call, slot, width / 8);
        var unlike = new List<ValueLeaf>();
        var alike = new List<ValueLeaf>();
        foreach (var leaf in Leaves(expected))
        {
            var writes = parts.Where(p => p.Bit < leaf.Bit + leaf.Width && leaf.Bit < p.Bit + p.Width).ToArray();
            if (writes.Length == 0) unlike.Add(leaf);
            // 一个字段分几段写入时不逐段比较类型。
            if (writes is not [var part] || part.Bit > leaf.Bit || part.Bit + part.Width < leaf.Bit + leaf.Width) continue;
            var low = part.Low + leaf.Bit - part.Bit;
            if (part.Value is null)
            {
                if (part.Type is null) continue;
                if (Clashes(part.Type, low, leaf.Type)) return false;
                (MatchesAt(part.Type, low, leaf.Type) ? alike : unlike).Add(leaf);
                continue;
            }
            var stored = SymTable.Resolve(values.Syms.Slice(part.Value, low, leaf.Width));
            if (Held(stored is SliceSym { Width: < 64 } slice ? slice.Base : stored) is { } held && Opposed(held, leaf.Type)) return false;
            if (Resembles(stored, leaf) is { } like) (like ? alike : unlike).Add(leaf);
        }
        // 联合体里几个字段共用一段字节，有一个说得通就行。
        var strange = unlike.Any(u => !alike.Any(a => a.Bit < u.Bit + u.Width && u.Bit < a.Bit + a.Width));
        if (whole is null && cellType is null) contents = contents with { Other = contents.Other + (strange ? 1 : 0), Explained = contents.Explained + alike.Sum(a => a.Width) };
        return true;
    }

    /// <summary>写入的值本身是什么类型；只包着一个字段的结构体看里面那个字段。常量与来历不明的值没有类型。</summary>
    private TypeRef? Held(Sym value) => SymTable.Resolve(value) is var resolved && resolved is EntitySym { Symbol.Kind: SymbolKind.String } ? types.String
        : resolved is ConstSym or LocalSym or EntitySym ? null : Defined(resolved) is { } type ? types.Kind(type) == TypeKind.Struct ? Innermost(type).Type : type : null;

    /// <summary>写入的值像不像这个字段；说不清时为 null。</summary>
    private bool? Resembles(Sym stored, ValueLeaf leaf)
    {
        if (!IsDefinedAtCall(stored)) return false;
        // 引用存进 ByReference<T>：字段声明成 IntPtr，放的是 ref T。
        if (Defined(stored) is ByRefRef { Element: var referent } && leaf.Owner is { } holder && Referent(holder) is { } element) return SameOrInside(referent, element);
        // 指针、IntPtr、ref 与同宽整数互转没有机器码；两个引用类型之间，合流之后只剩公共的基类。
        bool Word(TypeRef type) => type is ByRefRef or PointerRef || types.Kind(type) is TypeKind.Pointer || types.Kind(type) == TypeKind.Int && types.Bits(type) == 64;
        if (stored is LocalSym) return Word(leaf.Type) ? null : false;
        if (Held(stored) is not { } held) return stored is ConstSym { Value: not 0 } && ManagedTypes.IsReferenceType(leaf.Type) ? false : null;
        if (Word(held) && Word(leaf.Type) || ManagedTypes.IsReferenceType(held) && (Word(leaf.Type) || ManagedTypes.IsReferenceType(leaf.Type) && types.IsAssignable(leaf.Type, held)))
            return TypeRefs.SameInstantiation(held, leaf.Type) ? true : null;
        return AreValueTypesCompatible(held, leaf.Type, allowStructScalarCoercion: true);
    }

    /// <summary>同一个类型，或枚举与它的底层整数。</summary>
    internal static bool SameValue(TypeRef a, TypeRef b) => TypeRefs.SameInstantiation(ManagedTypes.Underlying(a), ManagedTypes.Underlying(b));

    /// <summary>outer 的第 at 字节处沿嵌套的结构体字段能走到类型为 inner 的字段。</summary>
    private bool Nested(TypeRef outer, long at, TypeRef inner)
    {
        if (at < 0 || outer is not DefinitionRef structure || types.Kind(outer) != TypeKind.Struct) return false;
        foreach (var field in types.Fields(structure))
            if (field.Bit <= at * 8 && at * 8 < field.Bit + Math.Max(8, field.Width))
                if (field.Bit == at * 8 && SameValue(field.Type, inner) || Nested(field.Type, at - field.Bit / 8, inner)) return true;
        return false;
    }

    /// <summary>
    /// 调用时从 slot 开始的完整结构体值的类型。整个值一次写入时就是那个值的类型；分几段从同一个结构体复制过来时，按来源处的结构体认定。
    /// 值可以比 bytes 大：槽里放着整个结构体，被调方只按它开头的一部分使用。
    /// </summary>
    private DefinitionRef? WholeContent(Call call, LocalSym slot, int bytes)
    {
        DefinitionRef? Covering(int size) => coverings.TryGetValue((call, slot, size), out var known) ? known : coverings[(call, slot, size)] = Copied(size);
        DefinitionRef? Copied(int size)
        {
            var parts = SlotContent(call, slot, size).OrderBy(p => p.Bit).ToArray();
            if (parts is [{ Low: 0, Type: DefinitionRef single } only] && only.Width == size * 8 && types.Kind(single) == TypeKind.Struct && types.Size(single) == size) return single;
            return parts.Length > 1 && parts.All(p => p.Value is not null)
                && TypeOf(values.Syms.Concat(parts.Select(p => values.Syms.Slice(p.Value!, p.Low, p.Width)))) is DefinitionRef copied
                && types.Kind(copied) == TypeKind.Struct && types.Size(copied) == size ? copied : null;
        }
        // 候选里有更大的结构体时，槽里可能是那样一个完整的值，bytes 只是它的开头。
        foreach (var larger in shapes(call).CandidateForms.SelectMany(f => StructSizes(f.Method)).Where(s => s > bytes).Distinct().OrderDescending())
            if (Covering(larger) is { } covering) return covering;
        return Covering(bytes);
    }

    /// <summary>核对一次调用的各候选时共用的结果；类型求解会推进，换一次调用就清空。</summary>
    private readonly Dictionary<(Call Call, LocalSym Slot, int Size), DefinitionRef?> coverings = [];
    private readonly Dictionary<(Call Call, LocalSym Slot, int Size), List<SlotPart>> slotContents = [];

    private IEnumerable<int> StructSizes(MethodRef candidate) => candidate.Method.Parameters.Select(p => candidate.Concrete(p.Type)).Append(candidate.DeclaringType)
        .Where(t => types.Kind(t) == TypeKind.Struct).Select(t => types.Size(t));

    /// <summary>栈槽第 Bit 位起的 Width 位来自 Value（类型为 Type）的第 Low 位起；Value 与 Type 都为 null 时写过但内容不明。</summary>
    private sealed record SlotPart(int Bit, int Width, Sym? Value, TypeRef? Type, int Low);

    /// <summary>
    /// 调用时栈槽 [slot, slot + bytes) 的内容，按最后写入的各段给出；到达这里之前都没有写过的部分不在结果里。
    /// 值只沿唯一前驱往回找：到了合流处或落地块，前面可能写过的部分算内容不明；遇到可能改写它的语句，剩下的部分都算内容不明。
    /// </summary>
    private List<SlotPart> SlotContent(Call call, LocalSym slot, int bytes) =>
        slotContents.TryGetValue((call, slot, bytes), out var known) ? known : slotContents[(call, slot, bytes)] = TraceSlot(call, slot, bytes);

    private List<SlotPart> TraceSlot(Call call, LocalSym slot, int bytes)
    {
        var found = new List<SlotPart>();
        var open = new List<(int From, int To)> { (0, bytes * 8) };
        void Cover(int bit, int width, Sym? value, TypeRef? type)
        {
            var rest = new List<(int, int)>();
            foreach (var (from, to) in open)
            {
                var (low, high) = (Math.Max(from, bit), Math.Min(to, bit + width));
                if (low >= high) { rest.Add((from, to)); continue; }
                found.Add(new(low, high - low, value, type, low - bit));
                if (from < low) rest.Add((from, low));
                if (high < to) rest.Add((high, to));
            }
            open = rest;
        }
        void Unknown() => Cover(0, bytes * 8, null, null);
        // 已提升的单元随调用给出内容；一个结构体可能分在几个单元里。
        if (memory.Find(slot.Space, slot.Offset, 1) is { Promoted: true })
        {
            foreach (var cell in memory.Cells.Where(c => c.Promoted && c.Space == slot.Space && c.Start < slot.Offset + bytes && slot.Offset < c.End))
                if (call.ArgumentIndex(cell.Storage) is >= 0 and var at && values.Arguments(call)[at] is var held)
                    Cover((int)(cell.Start - slot.Offset) * 8, held.Width, held, TypeOf(held));
            Unknown();
            return found;
        }
        int? Bit(Sym address) => Decompose(address) is (LocalSym root, var offset, null, _) && root.Space == slot.Space ? (int)(root.Offset + offset - slot.Offset) * 8 : null;
        // 槽的后一部分可能单独成了一个已提升的单元，写入它就是给这个单元的新版本赋值。这次调用没有带上它时，赋值可能已经当成死代码删去。
        Cell? Part(Define define) => memory.Of(define.Target.Storage) is { Promoted: true } part && part.Space == slot.Space ? part : null;
        void Assign(Define define, Sym? value)
        {
            if (Part(define) is { } part) Cover((int)(part.Start - slot.Offset) * 8, define.Target.Width, value, value is null ? null : TypeOf(value));
        }
        // 一条语句写入的部分。exact 为 false 时只记下可能写过，不认内容。
        void Visit(Stmt statement, bool exact)
        {
            switch (statement)
            {
                case Store store when values.Operands(store) is [var target, var stored, ..]:
                    if (Bit(target) is { } bit) Cover(bit, stored.Width, exact ? stored : null, exact ? TypeOf(stored) : null);
                    // 同一帧内下标未知的写入、来历不明的地址都可能落在槽里；写到对象里的不会。
                    else if (SymTable.Resolve(Decompose(target).Root) is var root
                        && (root is LocalSym same ? same.Space == slot.Space : TypeOf(root) is not { } owner || !ManagedTypes.IsReferenceType(owner))) Unknown();
                    break;
                case Define define:
                    Assign(define, exact ? values.Of(define.Target) : null);
                    break;
                case OrderedAccess:
                    Unknown();
                    break;
                case Call other:
                    // 地址流到寄存器实参以外的地方之后，任何调用都可能经它写入。
                    if (Leaked(other, slot, bytes)) { Unknown(); break; }
                    // 结果缓冲区的内容就是返回值；按 ref T 交给已知的方法之后，那里仍是一个 T。其余拿到槽的地址或它前面地址的调用都可能写入。
                    var arguments = values.Arguments(other);
                    var known = new List<Sym>();
                    if (Callee(other) is { } callee && (shapes(other).Signature ?? Abi.Machine(callee, out _)) is { } signature)
                        foreach (var place in signature.Indirections)
                            if (PointerStorage(place) is { } register && values.CapturedInput(other, register, arguments) is { } pointer && Bit(pointer) is { } start)
                            {
                                var type = place.Transfer == Transfer.ResultBuffer ? callee.Concrete(callee.Method.ReturnType) : ArgumentType(other, callee, place.Index);
                                if (type is ByRefRef { Element: var element }) type = element;
                                if (place.Size <= 0 || !WritesOnly(callee, place)) continue;
                                Cover(start, place.Size * 8, null, exact ? type : null);
                                known.Add(SymTable.Resolve(pointer));
                            }
                    if (arguments.Any(a => Bit(a) < bytes * 8 && !known.Contains(SymTable.Resolve(a)))) Unknown();
                    break;
            }
        }
        var removed = values.Function.Dead.Where(d => Part(d.Define) is not null).ToArray();
        // 所在的块已经并入别处时，不知道它排在哪里，那个单元的内容不明。
        foreach (var (from, define) in removed)
            if (!values.Function.Blocks.Contains(from)) Assign(define, null);
        var block = values.BlockOf(call);
        var index = block.Statements.IndexOf(call);
        var visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        while (visited.Add(block))
        {
            // 删去的赋值只记着机器地址。拆分、复制过的块内地址不单调，插不回原来的位置，它写过的单元内容不明。
            var here = removed.Where(d => d.Block == block).Select(d => d.Define).ToArray();
            if (here.Length > 0 && block.Statements.Zip(block.Statements.Skip(1)).Any(p => p.First.Address > p.Second.Address))
            {
                foreach (var define in here) Assign(define, null);
                here = [];
            }
            var dead = new Stack<Define>(here.Where(d => index == block.Statements.Count || d.Address < block.Statements[index].Address).OrderBy(d => d.Address));
            for (var i = index - 1; i >= 0 && open.Count > 0; i--)
            {
                while (dead.TryPeek(out var later) && later.Address >= block.Statements[i].Address)
                    // 与另一条可能写槽的语句同一地址时，先后不明。
                    Assign(dead.Pop(), later.Address == block.Statements[i].Address && block.Statements[i] is Store or Call or OrderedAccess ? null : values.OfRemoved(later.Target));
                Visit(block.Statements[i], exact: true);
            }
            while (dead.TryPop(out var first)) Assign(first, values.OfRemoved(first.Target));
            if (open.Count == 0 || block.Predecessors.Count == 0 && block == values.Function.EntryBlock) return found;
            if (block.IsLandingPad || block.Predecessors is not [var previous]) break;
            block = previous;
            index = block.Statements.Count;
        }
        // 合流处往前的每条路径上都可能写过。异常路径不知道是从哪条语句离开的，不细分。
        var pending = new Stack<Block>([block]);
        var earlier = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        while (pending.TryPop(out var at) && open.Count > 0)
        {
            if (at.IsLandingPad) Unknown();
            foreach (var previous in at.Predecessors.Where(earlier.Add))
            {
                foreach (var statement in previous.Statements) Visit(statement, exact: false);
                foreach (var (from, define) in removed)
                    if (from == previous) Assign(define, null);
                pending.Push(previous);
            }
        }
        return found;
    }

    /// <summary>
    /// 被调方经这个形参至多写一个该类型的值。ref byte 之类的标量再带一个个数时，它是一段内存的起点；形参是方法自己的 T 时同样可能是一段。
    /// 返回引用、指针或装着引用的结构体的方法把地址交了回去，之后还会从那里写。
    /// </summary>
    private bool WritesOnly(MethodRef callee, MachineValue place)
    {
        if (place.Transfer == Transfer.ResultBuffer) return true;
        if (HandsBack(callee.Concrete(callee.Method.ReturnType))) return false;
        if (place.Index < 0 || place.Transfer != Transfer.Reference) return true;
        var declared = callee.Method.Parameters[place.Index].Type is ByRefRef { Element: var element } ? element : callee.Method.Parameters[place.Index].Type;
        return declared is not GenericParameterRef && types.Kind(declared) == TypeKind.Struct
            || !callee.Method.Parameters.Where((_, i) => i != place.Index).Any(p => types.Kind(callee.Concrete(p.Type)) is TypeKind.Int or TypeKind.Pointer);
    }

    private bool HandsBack(TypeRef returned) => returned is ByRefRef or PointerRef || ManagedTypes.IsNativePointer(returned)
        || returned is DefinitionRef structure && types.Kind(returned) == TypeKind.Struct && types.Projections(structure).Any(l => l.Type is PointerRef or ByRefRef || ManagedTypes.IsNativePointer(l.Type));

    /// <summary>
    /// 栈槽的地址流到寄存器实参以外的地方：存进内存（含经栈传出的实参）、随别的单元或拼接的值传走、在合流处与别的值并在一起、
    /// 交给来历不明的调用、由被调方交还。
    /// </summary>
    private List<(Block Block, int Index, LocalSpace Space, long Offset)>? leaks;
    private readonly Dictionary<Block, HashSet<Block>> reachable = new(ReferenceEqualityComparer.Instance);

    private bool Leaked(Call call, LocalSym slot, int bytes)
    {
        if (leaks is null)
        {
            leaks = [];
            foreach (var block in values.Function.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                {
                    var (at, index) = (block, i);
                    // direct 为 false 时，值本身就是地址不算（寄存器实参另外按形参判断）。
                    void Note(Sym value, bool direct)
                    {
                        value = SymTable.Resolve(value);
                        if (direct && Decompose(value).Root is LocalSym local) leaks.Add((at, index, local.Space, local.Offset));
                        else if (value is ConcatSym concat) foreach (var part in concat.Parts) Note(part, true);
                    }
                    switch (block.Statements[i])
                    {
                        case Store store when values.Operands(store) is [_, var stored, ..]: Note(stored, true); break;
                        case OrderedAccess access: foreach (var operand in values.Operands(access).Skip(1)) Note(operand, true); break;
                        case Phi phi: foreach (var source in values.Of(phi.Target) is PhiSym merged ? merged.Sources : []) if (source is not null) Note(source, true); break;
                        case Call other:
                            // 只看入口登记的候选，不在这里核对目标：别的调用的核对还可能依赖正在核对的这一个。
                            var shape = shapes(other);
                            var kept = !shape.IsRuntime && (shape.Candidates.Count == 0 || shape.Candidates.Any(c => HandsBack(c.Concrete(c.Method.ReturnType))));
                            foreach (var argument in values.Arguments(other)) Note(argument, kept);
                            break;
                    }
                }
        }
        if (leaks.Count == 0) return false;
        var target = values.BlockOf(call);
        var position = -1;
        foreach (var leak in leaks)
        {
            if (leak.Space != slot.Space || leak.Offset >= slot.Offset + bytes) continue;
            if (ReferenceEquals(leak.Block, target))
            {
                if (position < 0) position = target.Statements.IndexOf(call);
                if (leak.Index < position) return true;
            }
            if (!reachable.TryGetValue(leak.Block, out var after))
            {
                reachable[leak.Block] = after = new(ReferenceEqualityComparer.Instance);
                var pending = new Stack<Block>([leak.Block]);
                while (pending.TryPop(out var from))
                    foreach (var next in from.Successors.Concat(from.Handler is { } handler ? [handler] : [])) if (after.Add(next)) pending.Push(next);
            }
            if (after.Contains(target)) return true;
        }
        return false;
    }

    /// <summary>
    /// 引用加偏移得到的地址指向的字段，宽度与 expected 相同；表示链上有同一定义的类型时给出那一层。
    /// 加偏移后的引用仍带着原来的引用类型，不能拿它当所指内容的类型。
    /// </summary>
    private TypeRef? PlaceOf(Sym address, TypeRef expected)
    {
        if (SymTable.Resolve(address) is not OpSym sum || types.StorageBits(expected) is not (> 0 and var bits) || Locate(sum, bits) is not { } place) return null;
        return expected is DefinitionRef { Definition: var definition } && Representation(place.Type).FirstOrDefault(l => l.Type is DefinitionRef d && d.Definition == definition) is { Type: { } same }
            ? same : place.Type;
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

    private List<ResultUse> CollectObservedReturnTypes(Call call, out HashSet<Storage> liveRegs, out bool dereferenced)
    {
        liveRegs = [];
        dereferenced = false;
        var expectedTypes = new List<ResultUse>();
        if (call.Kind is CallKind.Tail or CallKind.TailIndirect || call.Defines.Length == 0) return expectedTypes;

        for (var r = 0; r < call.Defines.Length && r < call.Results.Length; r++)
        {
            if (call.Defines[r] is not { } defVar) continue;
            // 内存提升把调用写出的单元（this、out 实参、结果缓冲区）也放进 Results：有人用它们，不说明调用必须有返回寄存器。
            if (!observedVars!.Contains(defVar) || call.Results[r].Bank == Bank.Local) continue;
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
                        // 几个字段共用这些字节时，写进去的是哪一个的类型说不准。
                        if (Low(SymTable.Resolve(storeOps[1])) is not null && Locate(storeOps[0], store.Value.Width) is { } place && place.Path.All(Separate)
                            && (types.Kind(place.Type) != TypeKind.Struct || NonOverlappingLayout(place.Type))) Typed(SymTable.Resolve(storeOps[1]), place.Type);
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
                        // 按引用或副本传入时，被调方收到的是单元里的内容，按所指的类型使用，与存进那个类型的位置一样。
                        foreach (var passed in otherSig.Arguments.Where(p => p.Transfer is Transfer.Reference or Transfer.Copy))
                            if (values.CellContent(other, passed, values.Arguments(other), write: false) is { } content)
                                Typed(SymTable.Resolve(content), ArgumentType(other, otherCallee, passed.Index) is var type && type is ByRefRef { Element: var element } ? element : type);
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
            if (param.Transfer != Transfer.Value || param.Pieces is not [var piece]) continue;
            if (values.CapturedInput(call, piece.Register, args) is { } value)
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
            if (reg.Bank == Bank.Local) continue;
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
            case Extract { Low: var from, Operand: var sub }:
                return ReadWidthInExpr(sub, v, cap, Above(from));
            // 移位换算用到的位：左移之后只用低 limit 位，移位前就只用低 limit - k 位；右移反过来。
            case Binary { Op: BinOp.Shl, Left: var l, Right: Const { Value: < 128 and var by } }:
                return ReadWidthInExpr(l, v, cap, limit == int.MaxValue ? limit : limit - (int)by);
            case Binary { Op: BinOp.LShr or BinOp.AShr, Left: var l, Right: Const { Value: < 128 and var by } }:
                return ReadWidthInExpr(l, v, cap, Above((int)by));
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
        int Above(int low) => limit == int.MaxValue ? limit : limit + low;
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

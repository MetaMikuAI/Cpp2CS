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

// 折叠调用的决胜：剩下几个候选时排次序、分档。
public sealed partial class TypeOracle
{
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
    /// 第二层：给剩下的候选排次序，只排序不排除。依次看寄存器里的 MethodInfo、内容、换类型、虚槽、形参贴合，每一步只比还并列的；
    /// 最后还并列的，是纯别名就挑读得懂的名字，否则按（程序集名，token，实例键）取第一个。
    /// 选中的对其余每个候选都有一条证据、又没有候选反过来胜过它时算证据定下，全体互为纯别名时算纯别名，其余封顶。依据只记真正分出先后的那几步。
    /// </summary>
    /// <param name="fallback">候选全都过不了访问权限或派发方式，没有排除才留下：选哪个都封顶。</param>
    private (FoldCandidate[] Ordered, string Tier, string Rule) OrderLayer2(FoldCandidate[] candidates, bool fallback)
    {
        FoldCandidate[] stable = [.. candidates.Order(Comparer<FoldCandidate>.Create(CompareStable))];
        var front = Undominated(stable);
        // 同宽的整数与 IntPtr、指针互转比包成结构体直接；没有互转的候选时不比这个。
        var converts = stable.Any(c => c.Conversion == Conversion.Native);
        FoldCandidate[] ranked = [.. stable.OrderByDescending(c => c.Indicated).ThenByDescending(c => c.Content).ThenByDescending(c => c.Contents.Explained)
            .ThenBy(c => converts ? c.Conversion : Conversion.None).ThenByDescending(c => c.Overridden).ThenByDescending(front.Contains)];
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
        Keep("同槽", c => c.Overridden);
        Keep("形参贴合", front.Contains);

        var tier = FoldTier.Ambiguous;
        if (!fallback && tied.All(c => c is { Content: not 0, Unsettled: false }) && (tied.Length == 1 || ArePureAliases(tied)))
        {
            var spelling = tied.Min(c => Spelling(c.Instance.Method));
            var lead = tied.First(c => Spelling(c.Instance.Method) == spelling);
            if (ranked.All(c => tied.Contains(c) || Proves(lead, c) && !Proves(c, lead)))
            {
                tier = tied.Length == ranked.Length ? FoldTier.Alias : FoldTier.Settled;
                Keep("别名写法", c => Spelling(c.Instance.Method) == spelling);
            }
        }
        if (tied.Length > 1) steps.Add(ByName);
        return ([.. tied, .. ranked.Where(c => !tied.Contains(c))], tier, string.Join('>', steps));
    }

    /// <summary>
    /// 有证据说明调用的是前一个而不是后一个：内容原样是它的类型，它是正在重写的虚槽的上层实现，或者源码是同一种写法而它的形参更贴合。
    /// 折叠的几个方法机器码相同，实参放得进更窄的形参不说明调的是它；只有源码写法相同，才是编译器在重载、声明类型之间选了更窄的。
    /// </summary>
    private bool Proves(FoldCandidate one, FoldCandidate other) => one.Content == 2 && other.Content < 2 || one.Overridden && !other.Overridden
        || SpelledAlike(one.Instance, other.Instance) && IsStrictlyTighter(one.Instance, other.Instance);

    /// <summary>两个方法同名，或者前一个是相等运算符而后一个按 object 比较：写 a == b 时编译器按声明类型选最贴合的运算符。</summary>
    private bool SpelledAlike(MethodRef one, MethodRef other) => one.Method.Name == other.Method.Name
        || one.Method is { IsStatic: true, Name: "op_Equality" or "op_Inequality" } && (one.Method.Attributes & MethodAttributes.SpecialName) != 0
            && other.Method is { Name: "ReferenceEquals" or "Equals", Parameters.Count: > 0 } && other.Method.Parameters.All(p => TypeRefs.SameInstantiation(other.Concrete(p.Type), types.Object));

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
}

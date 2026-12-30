using System.Collections.Concurrent;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Lifting;
using static Cpp2CS.Facts.UnregisteredMethods;

using Cpp2CS.Facts;

namespace Cpp2CS.Kernel.Callees;

public static partial class UnregisteredInference
{
    private sealed class Observation(ulong caller, CodeRef reference)
    {
        public ulong Caller { get; } = caller;
        public CodeRef Reference { get; } = reference;
        public bool Failed { get; set; }
        public Dictionary<Storage, MethodRef[]> Symbols { get; } = [];
        public List<MethodRef> Positive { get; } = [];
    }

    public static UnregisteredMethods Build(BaseFacts facts, Action<string>? log = null)
    {
        return new Builder(facts, log).Run();
    }

    private sealed partial class Builder(BaseFacts facts, Action<string>? log)
    {
        private readonly IManagedAbi abi = facts.Abi;
        private readonly ConcurrentDictionary<MethodRef, AbiSignature?> signatures = [];
        private readonly Dictionary<ulong, HashSet<ulong>> guards = [];
        private readonly Dictionary<ulong, HashSet<ulong>> guardBranches = [];
        private readonly Dictionary<ulong, bool> addressProofs = [];
        private readonly List<string> analysisErrors = [];
        private AbiSignature? Signature(MethodRef method)
        {
            // 开放参数的相等性只包含名称和槽位，不包含调用者的约束；不能跨调用者复用分类。
            return IsClosed(method) ? signatures.GetOrAdd(method, m => ClassifyInstance(m, abi)) : ClassifyInstance(method, abi);
        }

        public UnregisteredMethods Run()
        {
            var result = new UnregisteredMethods();
            var functions = facts.Code.Functions.Where(f => f.Region == CodeRegion.Managed && facts.EntriesAt(f.Start).Length == 0
                && !facts.IsInternalCallImplementation(f.Start)).ToDictionary(f => f.Start);
            var sites = facts.Scan.All.Where(r => r.Kind is RefKind.Call or RefKind.TailCall && functions.ContainsKey(r.Target))
                .Select(r => new Observation(facts.Code.At(r.Site)!.Start, r)).ToArray();
            Observe(sites);
            // 整个注册集合参与歧义否决；不能先按 A 的定义过滤再宣布 B 唯一。
            var shapes = RegisteredShapes();
            var conflicts = new List<string>();
            var abiProblems = new List<string>();
            var contradictions = new List<string>();
            var groups = sites.GroupBy(s => s.Reference.Target).OrderBy(g => g.Key).ToArray();
            var copies = Copies(groups, functions, shapes);
            foreach (var (group, copy) in groups.Zip(copies))
            {
                var observations = group.ToArray();
                var positive = observations.SelectMany(s => s.Positive).Distinct().ToArray();
                var complete = positive.Where(IsComplete).ToArray();
                var definitions = positive.Select(m => m.Method).Distinct().ToArray();
                var definition = definitions.Length == 1 ? definitions[0] : null;
                var reason = "A/无见证";
                AbiSignature? signature = null;
                ulong[] matches = [];
                var adjustors = Adjustors(group.Key, observations);
                // IL2CPP 在调用方的翻译单元生成的 inline 副本：非泛型方法不传 MethodInfo，没有见证。
                // 机器码（含引用的数据）与唯一一个注册的非泛型定义同形时，它就是这个方法的副本。
                // 它的身份只由方法体决定，个别调用方分析不完整不影响结论。
                var copied = copy.Unique;
                // 机器码不同时再比归一后的形状：副本不转传 MethodInfo，寄存器分配与初始化守卫也可以不同。
                var normalized = copy.Normalized;
                copied ??= normalized?.Method;
                if (copied is not null)
                {
                    definition = copied.Method;
                    complete = [copied];
                }
                if (definitions.Length > 1) reason = "A/不同定义冲突";
                else if (definition is not null && complete.Length == 0) reason = "A/不完整实例";
                else if (definition is not null)
                {
                    signature = Signature(complete[0])!;
                    var register = signature.MethodInfo!.Register;
                    reason = observations.Any(s => s.Symbols.TryGetValue(register, out var symbols) && symbols.Any(m => m.Method != definition)) ? "A/不同定义冲突"
                        : copied is null && observations.Any(s => s.Failed) ? "A/分析不完整"
                        : complete.Any(m => Signature(m) is not { } sig || Shape(sig) != Shape(signature)) ? "ABI/正见证不吻合"
                        : "A/通过";
                    // 非单值符号也不能掩盖 ABI 冲突；它不给正见证，但有否决权。
                    if (reason == "A/通过" && observations.SelectMany(s => s.Symbols.GetValueOrDefault(register) ?? [])
                        .Where(IsComplete).Any(m => Signature(m) is { } sig && Shape(sig) != Shape(signature))) reason = "ABI/候选槽位不吻合";
                    if (reason == "A/通过")
                    {
                        if (normalized is var (_, original)) (reason, matches) = ("接受", [original]);
                        else reason = Compare(functions[group.Key], definition, signature, shapes, out matches);
                        // 机器码同形、只是守卫或地址的用途逐条核对不出来的，归一之后再比。
                        if (reason != "接受" && copy.Unique is not null && NormalizedCopy(functions[group.Key]) is var (again, source) && again.Method == definition) (reason, matches) = ("接受", [source]);
                        // ABI 由本调用的完整实例分类；开放参数不替换成任意封闭见证。
                    }
                }
                if (reason == "A/不同定义冲突") conflicts.Add($"0x{group.Key:x}: {string.Join(';', positive.Select(m => m.ToString()))}");
                if (reason.StartsWith("ABI/", StringComparison.Ordinal)) abiProblems.Add($"0x{group.Key:x}: {reason}");
                if (definition is not null && adjustors.Any(e => e.Method!.Method != definition))
                {
                    reason = "注册调整器/定义矛盾";
                    contradictions.Add($"0x{group.Key:x}: A={definition.Index}, adjustors={string.Join(';', adjustors.Select(e => e.ToString()))}");
                }
                if (reason == "接受")
                    result.accepted.Add(group.Key, new(group.Key, definition!, signature!,
                        observations.SelectMany(s => s.Positive.Where(IsComplete).Select(m => new MethodWitness(s.Caller, s.Reference.Site, m))).ToArray(), matches, adjustors));
                result.decisions.Add(new(group.Key, reason, observations.Length, observations.Count(s => s.Positive.Count > 0), positive.Length, definition?.Index));
            }
            facts.Checks.Add("unregistered.definition-conflict", "Warning", functions.Count, conflicts, "不同定义的 MethodInfo 见证，拒绝身份推断");
            facts.Checks.Add("unregistered.abi", "Warning", functions.Count, abiProblems, "正见证或注册同形体 ABI 不吻合，拒绝身份推断");
            facts.Checks.Add("unregistered.analysis", "Warning", sites.Length, analysisErrors, "调用者提升/L2 不完整，相关目标不接受");
            facts.Checks.Add("unregistered.registration", "Error", functions.Count, contradictions, "A 与注册调整器精确跳转的定义矛盾");
            facts.Checks.Info("unregistered.definitions", result.All.Count, string.Join("；", result.Decisions.GroupBy(d => d.Reason).OrderBy(g => g.Key).Select(g => $"{g.Key}={g.Count()}")));
            log?.Invoke($"未注册定义：{result.All.Count}/{functions.Count}；原始调用点 {sites.Length}");
            return result;
        }

        /// <summary>没有见证的函数各是哪个登记方法的副本。求归一形状很慢，而各个函数互不相干，一起算。</summary>
        private (MethodRef? Unique, (MethodRef Method, ulong Entry)? Normalized)[] Copies(IGrouping<ulong, Observation>[] groups, Dictionary<ulong, CodeFunction> functions,
            Dictionary<string, List<RegisteredShape>> shapes)
        {
            var copies = new (MethodRef? Unique, (MethodRef Method, ulong Entry)? Normalized)[groups.Length];
            var remaining = new List<int>();
            for (var i = 0; i < groups.Length; i++)
                if (groups[i].Any(s => s.Positive.Count > 0)) continue;
                else if ((copies[i].Unique = UniqueCopy(functions[groups[i].Key], shapes)) is null) remaining.Add(i);
            if (remaining.Count == 0) return copies;
            IndexRegistered();
            Workers.Run(remaining.Count, at => copies[remaining[at]].Normalized = NormalizedCopy(functions[groups[remaining[at]].Key]));
            return copies;
        }

        private MethodRef? UniqueCopy(CodeFunction function, Dictionary<string, List<RegisteredShape>> shapes) =>
            facts.ShapeEvidence.TryBuildKey(function, out _) is { } key
            && shapes.TryGetValue(key.Hash, out var bucket) && bucket.Select(m => m.Method).Distinct().ToArray() is [var only]
            && only.TypeArguments.Count + only.MethodArguments.Count == 0 && IsComplete(only) && Signature(only) is { MethodInfo: not null } ? only : null;

        private CodeEntry[] Adjustors(ulong target, Observation[] sites) => sites.Select(s => s.Caller).Distinct()
            .Where(entry => facts.Patterns.IsDirectTrampolineTo(entry, target))
            .SelectMany(facts.EntriesAt).Where(e => e.Method is not null && e.Kind is EntryKind.AdjustorThunk or EntryKind.GenericAdjustorThunk).ToArray();

        private void Observe(Observation[] sites)
        {
            // 每个调用者各自提升、改写，互不相干；每个线程用自己的一套，结果按原来的次序合并。
            var groups = sites.GroupBy(s => s.Caller).ToArray();
            var results = new (HashSet<ulong> Guards, HashSet<ulong> Branches, string? Error)[groups.Length];
            using var workers = new ThreadLocal<(FunctionLifter Lifter, IdiomRewriter Rewriter)>(() => (new(facts), new(facts)));
            Workers.Run(groups.Length, index =>
            {
                var group = groups[index];
                var (lifter, rewriter) = workers.Value;
                var lifted = lifter.Lift(group.Key);
                var rewritten = lifted.Succeeded ? rewriter.Run(lifted.Function) : null;
                if (!lifted.Succeeded || rewritten!.Errors.Count > 0)
                {
                    foreach (var site in group) site.Failed = true;
                    results[index].Error = $"0x{group.Key:x}: {string.Join(';', lifted.Errors.Concat(rewritten?.Errors ?? []))}";
                    return;
                }
                results[index] = (rewritten.Guards, rewritten.MetadataGuardBranches, null);
                var statements = lifted.Function.Blocks.SelectMany(b => b.Statements).ToArray();
                var definitions = statements.OfType<Define>().Concat(lifted.Function.Dead.Select(d => d.Define))
                    .GroupBy(d => d.Target).ToDictionary(g => g.Key, g => g.First().Value);
                var phis = statements.OfType<Phi>().ToDictionary(p => p.Target);
                var calls = statements.OfType<Call>().ToLookup(c => c.Address);
                foreach (var site in group)
                {
                    var matches = calls[site.Reference.Site]
                        .Where(c => c.Target is Const target && target.Value == site.Reference.Target)
                        .ToArray();
                    if (matches.Length == 0) continue;
                    ObserveSite(matches, definitions, phis, method => Signature(method)?.MethodInfo?.Register, site.Symbols, site.Positive);
                }
            });
            foreach (var (group, result) in groups.Zip(results))
                if (result.Error is { } error) analysisErrors.Add(error);
                else (guards[group.Key], guardBranches[group.Key]) = (result.Guards, result.Branches);
            log?.Invoke($"未注册定义 A 普查完成：{groups.Length} 调用者");
        }
    }

    /// <summary>
    /// 路径复制、闭包展开与尾块复制会让同一调用点出现多条 Call 副本。
    /// Symbols 取全部副本的并集（保留否决权）；Positive 仅在每一份副本都包含同一寄存器且展开为同一方法符号时才成立。
    /// </summary>
    internal static void ObserveSite(
        IReadOnlyList<Call> matches,
        Dictionary<Variable, Expr> definitions,
        Dictionary<Variable, Phi> phis,
        Func<MethodRef, Storage?> methodInfoRegister,
        Dictionary<Storage, MethodRef[]> siteSymbols,
        List<MethodRef> sitePositive)
    {
        if (matches.Count == 0) return;
        var union = new Dictionary<Storage, HashSet<MethodRef>>();
        var unionOrder = new Dictionary<Storage, List<MethodRef>>();
        var positive = new Dictionary<Storage, (bool Valid, MethodRef? Method)>();
        var first = true;
        foreach (var call in matches)
        {
            var seen = new HashSet<Storage>();
            var offset = call.Arguments.Length - call.Sources.Length;
            for (var i = 0; i < call.Sources.Length; i++)
            {
                var argIndex = offset + i;
                if (argIndex < 0) continue;
                var storage = call.Sources[i];
                seen.Add(storage);
                var arg = call.Arguments[argIndex];
                var symbols = Methods(arg, definitions, phis, []);
                if (symbols.Length > 0)
                {
                    if (!union.TryGetValue(storage, out var set))
                    {
                        union[storage] = set = [];
                        unionOrder[storage] = [];
                    }
                    foreach (var m in symbols)
                        if (set.Add(m)) unionOrder[storage].Add(m);
                }
                var expanded = Expand(arg, definitions, []) is Symbol { Kind: SymbolKind.Method, Value: MethodRef method }
                    && methodInfoRegister(method) == storage ? method : null;
                if (first)
                {
                    if (expanded is not null) positive[storage] = (true, expanded);
                }
                else if (positive.TryGetValue(storage, out var prev) && prev.Valid
                    && (expanded is null || !Equals(prev.Method, expanded)))
                {
                    positive[storage] = (false, null);
                }
            }
            if (!first)
            {
                foreach (var storage in positive.Keys.ToArray())
                    if (!seen.Contains(storage)) positive[storage] = (false, null);
            }
            first = false;
        }
        foreach (var (storage, list) in unionOrder)
            siteSymbols[storage] = list.ToArray();
        foreach (var entry in positive.Values)
            if (entry.Valid && entry.Method is not null) sitePositive.Add(entry.Method);
    }

    private static Expr Expand(Expr value, Dictionary<Variable, Expr> definitions, HashSet<Variable> path) =>
        value is Use { Width: 64 } use && definitions.TryGetValue(use.Variable, out var next) && path.Add(use.Variable) ? Expand(next, definitions, path) : value;

    private static MethodRef[] Methods(Expr value, Dictionary<Variable, Expr> definitions, Dictionary<Variable, Phi> phis, HashSet<Variable> path)
    {
        if (value is Symbol { Kind: SymbolKind.Method, Value: MethodRef method }) return [method];
        if (value is Select select) return Methods(select.True, definitions, phis, new(path)).Concat(Methods(select.False, definitions, phis, new(path))).Distinct().ToArray();
        if (value is not Use { Width: 64 } use || !path.Add(use.Variable)) return [];
        if (definitions.TryGetValue(use.Variable, out var next)) return Methods(next, definitions, phis, path);
        return phis.TryGetValue(use.Variable, out var phi) ? phi.Sources.SelectMany(v => Methods(new Use(v, 64), definitions, phis, new(path))).Distinct().ToArray() : [];
    }
}

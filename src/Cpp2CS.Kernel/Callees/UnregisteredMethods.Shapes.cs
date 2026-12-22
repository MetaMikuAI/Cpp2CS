using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Machine.Lifting;
using static Cpp2CS.Facts.UnregisteredMethods;

namespace Cpp2CS.Kernel.Callees;

public static partial class UnregisteredInference
{
    internal static string ShapeDescription(BaseFacts facts, ulong entry) => new Builder(facts, null).Describe(entry);

    private sealed partial class Builder
    {
        public string Describe(ulong entry)
        {
            var key = facts.ShapeEvidence.TryBuildKey(facts.Code.At(entry)!, out var text);
            if (key is not null) facts.ShapeEvidence.Verify(entry, key, message => text += ";proof:" + message);
            return text;
        }

        private bool ValidateGuards(ulong entry, NativeShapeKey key, FunctionLifter lifter, IdiomRewriter rewriter)
        {
            var candidates = key.GuardCandidates;
            if (candidates.Count == 0) return true;
            if (!guards.TryGetValue(entry, out var known))
            {
                var lifted = lifter.Lift(entry);
                if (!lifted.Succeeded) return false;
                var result = rewriter.Run(lifted.Function);
                if (result.Errors.Count > 0) return false;
                guards[entry] = known = result.Guards;
                guardBranches[entry] = result.MetadataGuardBranches;
            }
            return candidates.IsSubsetOf(known) && key.GuardBranches.IsSubsetOf(guardBranches[entry]);
        }

        private sealed record RegisteredShape(ulong Address, MethodRef Method, NativeShapeKey Key);

        private Dictionary<string, List<RegisteredShape>> RegisteredShapes()
        {
            var registered = new Dictionary<string, List<RegisteredShape>>();
            foreach (var function in facts.Code.Functions.Where(f => f.Region == CodeRegion.Managed))
            {
                var methods = facts.EntriesAt(function.Start).Where(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod)
                    .Select(e => e.Method).OfType<MethodRef>().Distinct().ToArray();
                if (methods.Length == 0) continue;
                if (facts.ShapeEvidence.TryBuildKey(function, out _) is not { } key) continue;
                if (!registered.TryGetValue(key.Hash, out var bucket)) registered[key.Hash] = bucket = [];
                foreach (var method in methods) bucket.Add(new(function.Start, method, key));
            }
            facts.Checks.Info("unregistered.shape-calibration", registered.Values.Sum(v => v.Count),
                $"指纹组 {registered.Count}，跨定义组 {registered.Values.Count(ms => ms.Select(m => m.Method.Method).Distinct().Count() > 1)}；同形不是身份真值");
            return registered;
        }

        private Dictionary<string, List<ulong>>? registeredByCalls;
        private Dictionary<ulong, string>? callKeys;
        private NormalizedShapes? normalizedShapes;

        /// <summary>
        /// 归一后与函数形状相同的唯一登记方法及其入口。形状里含全部托管调用目标，因此只需与直接调用的托管方法集合相同的登记方法比较；
        /// 没有托管调用的小函数同形者太多，不作判断。同形的有两个以上定义时不认。
        /// </summary>
        private (MethodRef Method, ulong Entry)? NormalizedCopy(CodeFunction function)
        {
            if (registeredByCalls is null)
            {
                callKeys = facts.Scan.All.Where(r => r.Kind is RefKind.Call or RefKind.TailCall && facts.Code.RegionOf(r.Target) == CodeRegion.Managed && facts.Code.At(r.Target)?.Start == r.Target)
                    .GroupBy(r => facts.Code.At(r.Site)?.Start ?? 0).Where(g => g.Key != 0)
                    .ToDictionary(g => g.Key, g => string.Join(',', g.Select(r => r.Target).Where(t => t != g.Key).Distinct().Order()));
                registeredByCalls = facts.Code.Functions.Where(f => f.Region == CodeRegion.Managed && callKeys.GetValueOrDefault(f.Start) is { Length: > 0 }
                        && facts.EntriesAt(f.Start).Any(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod))
                    .GroupBy(f => callKeys[f.Start]).ToDictionary(g => g.Key, g => g.Select(f => f.Start).ToList());
                normalizedShapes = new(facts, new FunctionLifter(facts), new IdiomRewriter(facts) { RecordFilter = _ => false });
            }
            if (callKeys!.GetValueOrDefault(function.Start) is not { Length: > 0 } key || !registeredByCalls.TryGetValue(key, out var candidates)
                || normalizedShapes!.Of(function.Start) is not { } shape) return null;
            var same = candidates.Where(entry => normalizedShapes.Of(entry) == shape).ToArray();
            var methods = same.SelectMany(facts.EntriesAt).Where(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod).Select(e => e.Method).OfType<MethodRef>().Distinct().ToArray();
            return methods is [var only] && only.TypeArguments.Count + only.MethodArguments.Count == 0 && IsComplete(only) && Signature(only) is { MethodInfo: not null }
                ? (only, same[0]) : null;
        }

        private string Compare(CodeFunction function, MethodDef definition, AbiSignature signature,
            Dictionary<string, List<RegisteredShape>> registered, out ulong[] matches)
        {
            matches = [];
            if (facts.ShapeEvidence.TryBuildKey(function, out _) is not { } key) return "B/无同形";
            if (!registered.TryGetValue(key.Hash, out var bucket)) return "B/无同形";
            if (bucket.Any(m => m.Method.Method != definition)) return "B/其他定义或歧义";
            var lifter = new FunctionLifter(facts);
            var rewriter = new IdiomRewriter(facts) { RecordFilter = _ => false };
            if (!ValidateGuards(function.Start, key, lifter, rewriter)) return "B/守卫未证明";
            var guarded = bucket.Where(m => ValidateGuards(m.Address, m.Key, lifter, rewriter)).ToArray();
            if (guarded.Length == 0) return "B/守卫未证明";
            var compatible = guarded.Where(m => Signature(m.Method) is { } sig && Shape(sig) == Shape(signature)).ToArray();
            if (compatible.Length == 0) return "ABI/注册同形体不吻合";
            if (!facts.ShapeEvidence.Verify(function.Start, key)) return "B/地址用途未证明";
            matches = compatible.Where(m => facts.ShapeEvidence.Verify(m.Address, m.Key)).Select(m => m.Address).Order().ToArray();
            return matches.Length == 0 ? "B/地址用途未证明" : "接受";
        }
    }
}

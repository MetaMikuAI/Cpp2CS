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

        private readonly RuntimeCallees callees = new(facts);
        private Dictionary<string, List<ulong>>? registeredByReferences;
        private Dictionary<string, List<(ulong Entry, HashSet<ulong> Expandable)>>? registeredByReach;
        private NormalizedShapes? normalizedShapes;

        /// <summary>函数的直接调用目标与引用的元数据槽。它们都出现在归一后的形状里，形状相同的函数这个集合必然相同；都没有时为空。</summary>
        private string References(ulong entry)
        {
            var (calls, slots) = callees.Direct(entry);
            return calls.Count + slots.Count == 0 ? "" : $"{string.Join(',', calls)};{string.Join(',', slots)}";
        }

        private void IndexRegistered()
        {
            if (normalizedShapes is not null) return;
            normalizedShapes = new(facts);
            callees.IndexReferrers();
            registeredByReferences = [];
            registeredByReach = [];
            foreach (var candidate in facts.Code.Functions)
            {
                if (candidate.Region != CodeRegion.Managed || !facts.EntriesAt(candidate.Start).Any(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod)) continue;
                Add(registeredByReferences, References(candidate.Start), candidate.Start);
                var (expandable, references) = callees.Reach(candidate.Start);
                Add(registeredByReach, references, (candidate.Start, expandable));
            }

            static void Add<T>(Dictionary<string, List<T>> index, string key, T entry)
            {
                if (key.Length == 0) return;
                if (!index.TryGetValue(key, out var bucket)) index[key] = bucket = [];
                bucket.Add(entry);
            }
        }

        /// <summary>
        /// 归一后与函数形状相同的唯一登记方法及其入口，只需与引用集合相同的登记方法比较；没有形状相同的，再看展开后相同的。
        /// 没有任何调用与元数据引用的小函数同形者太多，不作判断。同形的有两个以上定义时不认。
        /// </summary>
        private (MethodRef Method, ulong Entry)? NormalizedCopy(CodeFunction function)
        {
            IndexRegistered();
            // 返回位置按候选的签名取：两边都按它求形状。
            var same = (registeredByReferences!.GetValueOrDefault(References(function.Start)) ?? []).Where(entry => Returned(entry) is { } returned
                && normalizedShapes!.Of(function.Start, returned) is { } shape && normalizedShapes.Of(entry, returned) == shape).ToArray();
            if (same.Length == 0) same = ExpandedCopies(function.Start);
            if (same.Length == 0) same = InlinedCopies(function.Start);
            var methods = same.SelectMany(facts.EntriesAt).Where(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod).Select(e => e.Method).OfType<MethodRef>().Distinct().ToArray();
            return methods is [var only] && only.TypeArguments.Count + only.MethodArguments.Count == 0 && IsComplete(only) && Signature(only) is { MethodInfo: not null }
                ? (only, same[0]) : null;
        }

        /// <summary>
        /// 把没有身份的运行时小函数展开之后，与函数逐路径做同样事情的登记入口。小函数定义在头文件里时，编译器可以在一个翻译单元里展开它、
        /// 在另一个翻译单元里留作调用。两边都能到达的函数留作同一个调用，只有一边到达的才展开。没有要展开的也比较：尾部复制也会让形状不同，
        /// 而且真正的原方法若不参与，只差返回宽度的另一个方法会成为唯一的一个。整数返回值按整个寄存器比较，
        /// 签名只说明低位有定义，高位不同说明返回类型可能更宽。
        /// </summary>
        private ulong[] ExpandedCopies(ulong copy)
        {
            var (reached, references) = callees.Reach(copy);
            return [.. (registeredByReach!.GetValueOrDefault(references) ?? []).Where(candidate => SamePaths((copy, reached), (candidate.Entry, candidate.Expandable))).Select(candidate => candidate.Entry)];
        }

        /// <summary>
        /// 两份编译结果里展开的托管方法不同时，直接引用的集合对不上，归一后的形状也不同。从引用者最少的目标反查可能的原方法，
        /// 只有一边到达的小方法在那一边展开，再逐路径比较。
        /// </summary>
        private ulong[] InlinedCopies(ulong copy)
        {
            if (callees.Relatives(copy) is not { Count: > 0 } relatives) return [];
            var reached = callees.Inlined(copy);
            return [.. relatives.Where(entry => SamePaths((copy, reached), (entry, callees.Inlined(entry))))];
        }

        private bool SamePaths((ulong Entry, HashSet<ulong> Expandable) copy, (ulong Entry, HashSet<ulong> Expandable) original) => Returned(original.Entry) is { } returned
            && normalizedShapes!.SamePaths((copy.Entry, [.. copy.Expandable.Except(original.Expandable)]), (original.Entry, [.. original.Expandable.Except(copy.Expandable)]),
                [.. returned.Select(r => r.Register.Bank == Bank.Gpr ? r with { Width = r.Register.Width } : r)]);

        /// <summary>登记入口的返回值所在的寄存器；没有返回值或写入结果缓冲区时为空集合，签名未知或同一入口的方法返回位置不同时为 null。</summary>
        private (Storage Register, int Width, int Offset)[]? Returned(ulong entry)
        {
            (Storage, int, int)[]? found = null;
            foreach (var method in facts.EntriesAt(entry).Where(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod).Select(e => e.Method).OfType<MethodRef>())
            {
                if (facts.Abi.Machine(method, out _) is not { } signature) return null;
                (Storage, int, int)[] pieces = signature.Return is { Transfer: Transfer.Value } value ? [.. value.Pieces.Select(p => (p.Register, p.Width, p.Offset))] : [];
                if (found is not null && !found.SequenceEqual(pieces)) return null;
                found = pieces;
            }
            return found;
        }

        private string Compare(CodeFunction function, MethodDef definition, AbiSignature signature,
            Dictionary<string, List<RegisteredShape>> registered, out ulong[] matches)
        {
            matches = [];
            if (facts.ShapeEvidence.TryBuildKey(function, out _) is not { } key) return "B/无同形";
            if (!registered.TryGetValue(key.Hash, out var bucket)) return "B/无同形";
            if (bucket.Any(m => m.Method.Method != definition)) return "B/其他定义或歧义";
            var lifter = new FunctionLifter(facts);
            var rewriter = new IdiomRewriter(facts);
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

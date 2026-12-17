using Cpp2CS.Facts;

namespace Cpp2CS.Kernel.Callees;

public sealed class AdjustorTargets : IAdjustorFacts
{
    public static AdjustorTargets Empty { get; } = new([]);
    private readonly Dictionary<ulong, AdjustorTarget> targets;
    private AdjustorTargets(IEnumerable<AdjustorTarget> entries) => targets = entries.ToDictionary(e => e.Address);
    public AdjustorTarget? At(ulong address) => targets.GetValueOrDefault(address);
    public IReadOnlyCollection<AdjustorTarget> All => targets.Values;

    public static AdjustorTargets Build(BaseFacts facts)
    {
        var abi = facts.Abi;
        var candidates = new List<(ulong Address, CodeEntry Thunk)>();
        foreach (var entry in facts.Registrations.Entries.Where(e => e.Kind == EntryKind.AdjustorThunk && e.Method is not null))
        {
            var method = entry.Method!;
            if (method.Method.IsStatic || !method.Method.Owner.IsValueType || method.Method.Owner.GenericParameters.Count != 0
                || method.Method.GenericParameters.Count != 0 || !UnregisteredMethods.IsClosed(method)
                || abi.Classify(method, out _)?.This?.Pieces is not [{ Width: 64, Offset: 0, Register: var receiver }]
                || receiver != abi.Convention.IntegerArguments[0]) continue;
            if (facts.Patterns.AdjustorThunkTarget(entry.Address) is not { } target) continue;
            if (facts.Code.At(target) is not { Region: CodeRegion.Managed } body || body.Start != target || facts.EntriesAt(target).Length != 0) continue;
            candidates.Add((target, entry));
        }
        var proven = candidates.GroupBy(c => c.Address).Where(g => g.Select(c => c.Thunk.Method).Distinct().Count() == 1)
            .Select(g => new AdjustorTarget(g.Key, g.First().Thunk.Method!, g.Select(c => c.Thunk).ToArray()));
        return new(proven);
    }
}

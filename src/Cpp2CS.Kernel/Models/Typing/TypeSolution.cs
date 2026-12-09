using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

internal enum TypeSolveState { Changed, Stable, Cycle, BudgetExceeded }

/// <summary>记录完整类型解；重复的非稳定状态和耗尽预算都不能当成收敛。</summary>
internal sealed class TypeSolution
{
    /// <summary>候选必须承接每个输入并满足全部用途。优先保留已知的输入汇合类型，否则从实际用途取候选。</summary>
    internal static TypeRef? ForUses(TypeRef? preferred, IReadOnlyCollection<TypeRef> inputs, IReadOnlyCollection<TypeRef> uses,
        Func<TypeRef, TypeRef, bool> fits)
    {
        bool Accepts(TypeRef t) => inputs.All(input => fits(input, t)) && uses.All(use => fits(t, use));
        return preferred is not null && Accepts(preferred) ? preferred : uses.FirstOrDefault(Accepts);
    }

    /// <summary>引用赋值的下界来自实际输入。若共同基类太宽，也可选所有输入实际实现的用途接口。</summary>
    internal static TypeRef? Reference(ManagedTypes types, IEnumerable<TypeRef> sources, IEnumerable<TypeRef> required)
    {
        var inputs = sources.ToHashSet(TypeRefs.Representations);
        var uses = required.ToHashSet(TypeRefs.Representations);
        TypeRef? lower = null;
        foreach (var input in inputs) lower = lower is null ? input : types.CommonReference(lower, input);
        return ForUses(lower, inputs, uses, types.CanAssignRepresentation);
    }

    private const int MaxRounds = 64;
    private readonly List<IReadOnlyDictionary<PhiSym, TypeRef?>> history = [];
    public int Revision => history.Count;
    public IReadOnlyDictionary<PhiSym, TypeRef?> Types { get; private set; } = new Dictionary<PhiSym, TypeRef?>();

    public TypeSolveState Accept(Dictionary<PhiSym, TypeRef?> next)
    {
        if (Same(Types, next)) return TypeSolveState.Stable;
        if (history.Any(previous => Same(previous, next))) return TypeSolveState.Cycle;
        if (history.Count >= MaxRounds) return TypeSolveState.BudgetExceeded;
        history.Add(Types);
        Types = new Dictionary<PhiSym, TypeRef?>(next);
        return TypeSolveState.Changed;
    }

    private static bool Same(IReadOnlyDictionary<PhiSym, TypeRef?> a, IReadOnlyDictionary<PhiSym, TypeRef?> b) =>
        a.Count == b.Count && a.All(p => b.TryGetValue(p.Key, out var type) && TypeRefs.Representations.Equals(p.Value, type));
}

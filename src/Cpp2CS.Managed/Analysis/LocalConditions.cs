namespace Cpp2CS.Managed.Analysis;

/// <summary>沿边传播未取址的 Int32 局部的闭区间。只排除已证矛盾的边，未知写入使条件失效。</summary>
internal sealed class LocalConditions
{
    private readonly record struct Bounds(long Min, long Max)
    {
        internal static Bounds Any => new(int.MinValue, int.MaxValue);
        internal Bounds Test(Cond op, long k, bool taken) => (op, taken) switch
        {
            (Cond.Slt, true) or (Cond.Sge, false) => new(Min, Math.Min(Max, k - 1)),
            (Cond.Sle, true) or (Cond.Sgt, false) => new(Min, Math.Min(Max, k)),
            (Cond.Sgt, true) or (Cond.Sle, false) => new(Math.Max(Min, k + 1), Max),
            (Cond.Sge, true) or (Cond.Slt, false) => new(Math.Max(Min, k), Max),
            (Cond.Eq, true) or (Cond.Ne, false) => new(Math.Max(Min, k), Math.Min(Max, k)),
            (Cond.Ne, true) or (Cond.Eq, false) => new(Min == k ? Min + 1 : Min, Max == k ? Max - 1 : Max),
            _ => this,
        };
    }

    private readonly Dictionary<Variable, Bounds> limits;
    private LocalConditions(Dictionary<Variable, Bounds> limits) => this.limits = limits;
    internal static LocalConditions Unknown { get; } = new([]);

    internal static IEnumerable<LocalConditions> For(ManagedBody body)
    {
        var tests = new HashSet<Variable>();
        var selectors = new HashSet<Variable>();
        var escaped = new HashSet<Variable>();
        foreach (var statement in body.Blocks.SelectMany(b => b.Statements))
        {
            var tested = statement switch
            {
                ManagedSwitch { Index: LocalValue index } => index,
                ManagedBranch { Condition: ComparisonValue { Left: LocalValue left, Right: ConstantValue } } => left,
                _ => null,
            };
            if (tested is { Width: 32 } && ManagedTypes.PrimitiveName(tested.Type) == "Int32")
                (statement is ManagedSwitch ? selectors : tests).Add(tested.Variable);
            foreach (var value in ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk))
                if (value is AddressValue { Target: LocalValue cell }) escaped.Add(cell.Variable);
        }
        // 先按分派号区分入口，避免把与入口无关的各个条件做笛卡尔积。
        selectors.ExceptWith(escaped);
        if (selectors.Count != 0) yield return Initial(selectors);
        tests.ExceptWith(escaped);
        if (!tests.IsSubsetOf(selectors)) yield return Initial(tests.Union(selectors));

        LocalConditions Initial(IEnumerable<Variable> tracked) =>
            new(tracked.ToDictionary(v => v, v => body.EntryDefaults.Contains(v) ? new Bounds(0, 0) : Bounds.Any));
    }

    internal bool Same(LocalConditions other) =>
        ReferenceEquals(this, other) || limits.All(p => p.Value == other.limits[p.Key]);

    private LocalConditions Set(Variable variable, Bounds bounds) =>
        limits[variable] == bounds ? this : new(new Dictionary<Variable, Bounds>(limits) { [variable] = bounds });

    internal LocalConditions Write(LocalValue target, ManagedValue? value)
    {
        if (!limits.ContainsKey(target.Variable)) return this;
        var bounds = value is ConstantValue { Width: 32 } c ? new Bounds(unchecked((int)c.Bits), unchecked((int)c.Bits)) : Bounds.Any;
        return Set(target.Variable, bounds);
    }

    internal LocalConditions? Along(ManagedStatement statement, int edge)
    {
        if (limits.Count == 0) return this;
        if (statement is ManagedSwitch { Index: LocalValue index } table)
        {
            // CIL 的越界落空也会走第零项。
            if (edge == 0 && limits.TryGetValue(index.Variable, out var current)
                && (current.Min < 0 || current.Max >= table.Cases.Count)) return this;
            return Test(index, Cond.Eq, edge, true);
        }
        if (statement is ManagedBranch { Condition: ComparisonValue { Left: LocalValue left, Right: ConstantValue { Width: 32 } c } comparison })
            return Test(left, comparison.Condition, unchecked((int)c.Bits), edge == 0);
        return this;

        LocalConditions? Test(LocalValue local, Cond op, int k, bool taken)
        {
            if (!limits.TryGetValue(local.Variable, out var range)) return this;
            var next = range.Test(op, k, taken);
            return next.Min > next.Max ? null : Set(local.Variable, next);
        }
    }
}

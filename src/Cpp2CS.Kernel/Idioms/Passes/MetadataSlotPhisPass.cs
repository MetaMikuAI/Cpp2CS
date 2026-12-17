using Cpp2CS.Facts;
using Cpp2CS.Ir;
using static Cpp2CS.Idioms.IdiomRewriter;

namespace Cpp2CS.Idioms;

internal static class MetadataSlotPhisPass
{
    internal static bool MetadataSlotPhis(this IdiomState state)
    {
        var definitions = new Defs(state.function, state.facts.RuntimeLayout);
        var phiInfo = state.function.Blocks.SelectMany(b => b.Statements.OfType<Phi>().Select(p => (Phi: p, Block: b)))
            .ToDictionary(p => p.Phi.Target);
        var replacements = new Dictionary<Variable, Variable>();
        var materialized = new List<Variable>();
        var active = new HashSet<Variable>();

        Expr? MapAddress(Expr value, List<UsageSlot> collected)
        {
            if (value is Const constant && state.facts.Usages.At(constant.Value) is { } slot)
            {
                collected.Add(slot);
                return new Symbol(SymbolOfPass.SymbolOf(slot.Usage.Kind), slot.Usage.Value);
            }
            if (value is Select choice)
            {
                var branches = new List<UsageSlot>();
                if (MapAddress(choice.True, branches) is { } yes && MapAddress(choice.False, branches) is { } no)
                {
                    collected.AddRange(branches);
                    return choice with { True = yes, False = no };
                }
            }
            if (value is Use use && state.slotValuePhis.TryGetValue(use.Variable, out var known))
            {
                collected.AddRange(known);
                return use;
            }
            if (value is Use reference && phiInfo.ContainsKey(reference.Variable) && Ensure(reference.Variable) is { } target)
            {
                collected.AddRange(state.slotValuePhis[target]);
                return new Use(target, reference.Width);
            }
            return null;
        }

        Variable? Ensure(Variable original)
        {
            if (replacements.TryGetValue(original, out var existing)) return existing;
            if (!phiInfo.TryGetValue(original, out var info)) return null;
            var (phi, block) = info;
            if (phi.Sources.Length != block.Predecessors.Count || block.Predecessors.Any(p => !p.NormalSuccessors.Contains(block) || p.Handler == block))
                return null;
            if (!active.Add(original)) return null;
            try
            {
                var choices = new List<(Expr Value, UsageSlot[] Slots)>();
                foreach (var source in phi.Sources)
                {
                    var expression = definitions.Expand(new Use(source, source.Width));
                    var collected = new List<UsageSlot>();
                    if (MapAddress(expression, collected) is not { } value) return null;
                    choices.Add((value, collected.ToArray()));
                }
                var target = state.Fresh();
                var sources = new Variable[choices.Count];
                var slots = new List<UsageSlot>();
                for (var i = 0; i < choices.Count; i++)
                {
                    var parent = block.Predecessors[i];
                    var last = parent.Statements.LastOrDefault();
                    var position = parent.Statements.Count - (last is Jump or Branch or IndirectJump or Return ? 1 : 0);
                    sources[i] = state.Fresh();
                    parent.Statements.Insert(position, new Define(last?.Address ?? parent.Start, sources[i], choices[i].Value));
                    slots.AddRange(choices[i].Slots);
                }
                block.Statements.Insert(block.Statements.IndexOf(phi) + 1, new Phi(phi.Address, target, sources));
                state.slotValuePhis[target] = slots.ToArray();
                replacements[original] = target;
                materialized.Add(original);
                return target;
            }
            finally { active.Remove(original); }
        }

        foreach (var statement in state.All.ToArray())
        {
            foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>())
                if (load.Width == 64)
                    foreach (var operand in ExprMap.Walk(definitions.Expand(load.Address)).OfType<Use>())
                        if (phiInfo.ContainsKey(operand.Variable)) Ensure(operand.Variable);
            if (statement is Call call && call.Kind == CallKind.Direct && state.owner.HelperOf(call)?.Kind == HelperKind.InitMetadata
                && call.Defines.Length <= 1 && call.Arguments.Length > 0)
                foreach (var operand in ExprMap.Walk(definitions.Expand(call.Arguments[0])).OfType<Use>())
                    if (phiInfo.ContainsKey(operand.Variable)) Ensure(operand.Variable);
        }
        if (materialized.Count == 0) return false;

        foreach (var target in replacements.Values)
            foreach (var slot in state.slotValuePhis[target])
                state.symbolSlots.TryAdd(new Symbol(SymbolOfPass.SymbolOf(slot.Usage.Kind), slot.Usage.Value), slot.Address);
        var loads = state.All.SelectMany(statement => ExprMap.Operands(statement)).SelectMany(ExprMap.Walk).OfType<Load>()
            .Where(l => l is { Width: 64, Address: Use use } && replacements.ContainsKey(use.Variable)).ToHashSet();

        Expr Replace(Expr value, HashSet<Variable>? used)
        {
            if (value is Use use && replacements.TryGetValue(use.Variable, out var target))
            {
                used?.Add(target);
                return new Use(target, use.Width);
            }
            if (value is Select select)
            {
                var yes = Replace(select.True, used);
                var no = Replace(select.False, used);
                return ReferenceEquals(yes, select.True) && ReferenceEquals(no, select.False) ? select : select with { True = yes, False = no };
            }
            return value;
        }

        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                if (loads.Count > 0)
                {
                    var mapped = ExprMap.MapOperands(statement, e => ExprMap.Map(e, part =>
                        part is Load load && loads.Contains(load) ? new Use(replacements[((Use)load.Address).Variable], 64) : null));
                    if (!ReferenceEquals(mapped, statement))
                    {
                        block.Statements[i] = mapped;
                        statement = mapped;
                    }
                }
                if (statement is not Call call || call.Kind != CallKind.Direct || state.owner.HelperOf(call)?.Kind != HelperKind.InitMetadata
                    || call.Defines.Length > 1 || call.Arguments.Length == 0) continue;
                var expanded = definitions.Expand(call.Arguments[0]);
                var usedTargets = new HashSet<Variable>();
                var mappedArgument = Replace(expanded, usedTargets);
                if (usedTargets.Count == 0 || ReferenceEquals(mappedArgument, expanded)) continue;
                if (state.SlotValue(mappedArgument, out var slots) is not { } value || slots.Length == 0) continue;
                block.Statements[i] = call.Defines is [var result]
                    ? new Define(call.Address, result, value)
                    : new Nop(call.Address, "InitMetadata");
                foreach (var slot in slots)
                {
                    state.Result.ReadSlots.Add(slot.Address);
                    state.Result.InitializedSlots.Add(slot.Address);
                }
                state.Result.Hit(Template.LazyMetadataInit);
            }

        foreach (var load in loads)
            foreach (var slot in state.slotValuePhis[replacements[((Use)load.Address).Variable]])
                state.Result.ReadSlots.Add(slot.Address);
        state.Result.Hit(Template.MetadataSlot);
        return true;
    }
}

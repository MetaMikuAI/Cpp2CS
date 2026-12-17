using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class SlotValuePass
{
    /// <summary>把只由已登记元数据槽地址及其条件选择组成的表达式改写为对应槽符号；有非槽叶节点时为 null。</summary>
    internal static Expr? SlotValue(this IdiomState state, Expr address, out UsageSlot[] slots)
    {
        var found = new List<UsageSlot>();
        Expr? Read(Expr value, List<UsageSlot> collected)
        {
            if (value is Const constant && state.facts.Usages.At(constant.Value) is { } slot)
            {
                collected.Add(slot);
                return new Symbol(SymbolOfPass.SymbolOf(slot.Usage.Kind), slot.Usage.Value);
            }
            if (value is Select choice)
            {
                var branches = new List<UsageSlot>();
                if (Read(choice.True, branches) is { } yes && Read(choice.False, branches) is { } no)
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
            return null;
        }

        var result = Read(address, found);
        slots = result is null ? [] : found.ToArray();
        return result;
    }
}

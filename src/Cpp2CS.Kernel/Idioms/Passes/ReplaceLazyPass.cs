using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;
using static Cpp2CS.Idioms.IdiomRewriter;

namespace Cpp2CS.Idioms;

internal static class ReplaceLazyPass
{
    internal static void ReplaceLazy(this IdiomState state)
    {
        var calls = new Dictionary<Call, (Expr Value, ulong[] Slots)>(ReferenceEqualityComparer.Instance);
        foreach (var (call, value, slots) in state.lazyValues)
            calls[call] = (value, slots);
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call call || !calls.TryGetValue(call, out var lazy))
                    continue;
                // 守卫可能还没认出来：留下标记，说明这一臂初始化过这些槽。
                block.Statements[i] = new Nop(call.Address, "InitMetadata") { Slots = lazy.Slots };
                if (call.Defines.FirstOrDefault() is { } result)
                    block.Statements.Insert(++i, new Define(call.Address, result, lazy.Value));
            }

        state.Result.Errors.AddRange(Lowering.Cleanup(state.function));
        state.defs = new Defs(state.function, state.facts.RuntimeLayout);
    }
}

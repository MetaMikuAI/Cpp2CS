using static Cpp2CS.Idioms.IdiomRewriter;

namespace Cpp2CS.Idioms;

internal static class NormalizePass
{
    internal static void Normalize(this IdiomState state)
    {
        state.Passes.Fixpoint("idioms.normalize", 32, () =>
        {
            state.defs = new Defs(state.function, state.facts.RuntimeLayout);
            if (state.owner.RecoverUnusedInputs)
                state.Rule("inputs.unused", () => state.DiscardUnusedInputs());
            // 类型检查先于抛异常检查：castclass / as 后判空的失败一侧是只抛异常的块
            var changed = state.Rule("arms", () => state.CompleteArms());
            changed |= state.Rule("types.hierarchy", () => state.TypeChecks());
            changed |= state.Rule("checks", () => state.Checks());
            changed |= state.Rule("types.chains", () => state.CheckedTypeChains());
            return changed;
        }, state.Cleanup);
    }
}

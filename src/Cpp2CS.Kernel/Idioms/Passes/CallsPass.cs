using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class CallsPass
{
    internal static void Calls(this IdiomState state, bool indirectOnly = false)
    {
        foreach (var block in state.function.Blocks)
        {
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op: null } call)
                    continue;
                if (indirectOnly && call.Kind is not (CallKind.Indirect or CallKind.TailIndirect))
                    continue;
                var rewritten = call.Kind is CallKind.Indirect or CallKind.TailIndirect ? state.Indirect(call) : state.Direct(block, i, call);
                if (rewritten is null)
                    continue;
                block.Statements[i] = rewritten;
            }
        }
    }
}

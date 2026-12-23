using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class ThreadStaticBlocksPass
{
    internal static bool ThreadStaticBlocks(this IdiomState state)
    {
        var changed = false;
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op: null, Target: Const target, Arguments: [Symbol { Kind: SymbolKind.Class, Value: DefinitionRef type }, ..] } call
                    || call.Defines.FirstOrDefault() is not { } result
                    || state.facts.Layouts.Of(type)?.ThreadStatics.Count is not > 0
                    || (state.owner.HelperOf(call)?.Kind != HelperKind.ThreadStaticData && !state.facts.Patterns.IsThreadStaticLookup(target.Value)))
                    continue;
                block.Statements[i] = new Define(call.Address, result, new Symbol(SymbolKind.ThreadStaticFields, type));
                var clobbered = call.Defines.Where(v => v is not null && v != result).ToHashSet();
                foreach (var affected in state.function.Blocks)
                    for (var j = 0; j < affected.Statements.Count; j++)
                        affected.Statements[j] = affected.Statements[j] is Phi phi ? phi with
                        {
                            Sources = phi.Sources.Select(v => clobbered.Contains(v) ? new Variable(v.Storage, -1) : v).ToArray()
                        }

                        : ExprMap.MapOperands(affected.Statements[j], e => ExprMap.Map(e, p => p is Use use && clobbered.Contains(use.Variable) ? new Unknown($"{use.Variable.Storage} 被调用破坏", use.Width, UnknownKind.Clobbered) : null));
                changed = true;
            }

        return changed;
    }
}

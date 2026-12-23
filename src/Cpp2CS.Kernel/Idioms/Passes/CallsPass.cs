using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class CallsPass
{
    /// <summary>
    /// il2cpp_codegen_assert_field_size(FieldInfo*, size)：发布版里是空函数，调用却留着。相同代码折叠之后，它的地址上还登记着别的空方法，
    /// 那些方法都不会收到 FieldInfo*。
    /// </summary>
    private static bool ChecksFieldSize(this IdiomState state, Call call) =>
        call is { Kind: CallKind.Direct, Target: Const target, Arguments: [var field, ..] } && state.defs.Expand(field) is Symbol { Kind: SymbolKind.Field }
            && state.owner.NativeCallees.DoesNothing(target.Value) && call.Defines.All(d => d is null || !state.Used(d));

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
                if (state.ChecksFieldSize(call))
                {
                    block.Statements[i] = new Nop(call.Address, "字段大小核对");
                    continue;
                }
                var rewritten = call.Kind is CallKind.Indirect or CallKind.TailIndirect ? state.Indirect(call) : state.Direct(block, i, call);
                if (rewritten is null)
                    continue;
                block.Statements[i] = rewritten;
            }
        }
    }
}

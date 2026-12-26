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
                // 认成“经 MethodInfo 调用”而不知道是哪个方法的，接口或虚表读取认出来之后还会更确切。
                if (block.Statements[i] is not Call call || call.Op is not (null or { Kind: OpKind.CallMethodPointer, Operand: null }))
                    continue;
                var known = call.Op;
                if (known is not null) call = call with { Op = null };
                if (indirectOnly && call.Kind is not (CallKind.Indirect or CallKind.TailIndirect))
                    continue;
                if (state.ChecksFieldSize(call))
                {
                    block.Statements[i] = new Nop(call.Address, "字段大小核对");
                    continue;
                }
                var rewritten = call.Kind is CallKind.Indirect or CallKind.TailIndirect ? state.Indirect(call) : state.Direct(block, i, call);
                if (rewritten is null || known is not null && rewritten.Op == known)
                    continue;
                block.Statements[i] = rewritten;
                if (rewritten.Op?.Kind == OpKind.ResolveGenericVirtual) block.Statements.InsertRange(i + 1, state.InvokeData(call, rewritten.Defines[0]));
            }
        }
    }

    /// <summary>
    /// 较新的运行时把泛型虚方法的解析结果写进第三个实参所指的 VirtualInvokeData（方法指针在前，MethodInfo 在后），不再返回 MethodInfo。
    /// 没有人用返回值、第三个实参是帧上的缓冲区，而且从缓冲区里读过东西时就是这一种：补上这两次写入。
    /// </summary>
    private static IEnumerable<Stmt> InvokeData(this IdiomState state, Call resolver, Variable resolved)
    {
        if (resolver.Integer(2, state.facts.Abi.Convention) is not { } place || state.defs.Full(place) is not FrameAddress buffer || state.Used(resolved)
            || !state.All.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).Any(e => e is Load { Width: 64 } load && state.defs.Full(load.Address) == buffer)) return [];
        var layout = state.facts.RuntimeLayout;
        return
        [
            new Store(resolver.Address, buffer, new Load(new Binary(BinOp.Add, new Use(resolved, 64), Expr.C((ulong)layout.MethodVirtualPointer, 64), 64), 64)),
            new Store(resolver.Address, buffer with { Offset = buffer.Offset + layout.VirtualInvokeDataMethod }, new Use(resolved, 64)),
        ];
    }
}

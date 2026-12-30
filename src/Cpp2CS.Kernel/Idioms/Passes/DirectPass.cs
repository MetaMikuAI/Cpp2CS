using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class DirectPass
{
    internal static Call? Direct(this IdiomState state, Block block, int index, Call call)
    {
        var args = call.Arguments;
        // Math.ModF 的实现体就是静态链接的 modf，内联的取整直接调用它：和动态导入的 modf 一样归一。Math 自己的方法里才可能是源码写的 ModF。
        if (call is { Kind: CallKind.Direct, Target: Const implementation } && args.Length >= 2
            && state.facts.InternalCallImplementationsAt(implementation.Value) is [{ Name: "ModF", Owner.FullName: "System.Math", Parameters.Count: 2 } modf] && state.subject?.Method.Owner != modf.Owner)
            return call with { Op = new RuntimeOp(OpKind.Import, "modf"), Arguments = [args[0], args[1]], Sources = [.. call.Sources.Take(2)] };
        if (state.owner.HelperOf(call) is not { } helper)
            return null;
        // 泛型虚方法：helper(vtable/接口槽的 method, m)，m 为封闭泛型方法；接口槽须匹配声明类型和槽号。
        if (args.Length >= 2 && state.defs.Expand(args[1]) is Symbol { Kind: SymbolKind.Method, Value: MethodRef generic } && generic.MethodArguments.Count > 0 && state.GenericVirtualSlot(state.defs.Expand(args[0]), generic) && call.Defines.FirstOrDefault() is { } resolved)
        {
            state.genericVirtual[resolved] = generic;
            state.Result.Hit(Template.GenericVirtualCall);
            return call with
            {
                Op = new RuntimeOp(OpKind.ResolveGenericVirtual, generic),
                Arguments = [args[0], args[1]],
                Sources = []
            };
        }

        if (helper.Kind == HelperKind.InitMetadata && args.Length > 0
            && state.SlotValue(state.defs.Choices(args[0]), out var initializedSlots) is { } initializedValue && initializedSlots.Length > 0)
        {
            state.Result.InitializedSlots.UnionWith(initializedSlots.Select(s => s.Address));
            state.Result.Hit(Template.LazyMetadataInit);
            state.lazyValues.Add((call, initializedValue, [.. initializedSlots.Select(s => s.Address)]));
            return null;
        }

        Expr Arg(int i) => i < args.Length ? args[i] : Expr.C(0, 64);
        (OpKind Kind, object? Operand, Expr[] Arguments)? op = helper.Kind switch
        {
            HelperKind.ObjectNew => (OpKind.NewObject, state.ClassOperand([Arg(0)]), [Arg(0)]),
            HelperKind.NewArray or HelperKind.NewArrayFull => (OpKind.NewArray, state.ClassOperand([Arg(0)]), [Arg(0), Arg(1)]),
            HelperKind.Box => (OpKind.Box, state.ClassOperand([Arg(0)]), [Arg(0), Arg(1)]),
            HelperKind.GenericHasValue => (OpKind.GenericHasValue, state.ClassOperand([Arg(0)]), [Arg(0), Arg(1)]),
            HelperKind.UnboxAny => (OpKind.UnboxGenericValue, state.ClassOperand([Arg(1)]), [Arg(0), Arg(1)]),
            HelperKind.Unbox => (OpKind.Unbox, state.ClassOperand([Arg(0), Arg(1)]), [Arg(0), Arg(1)]),
            HelperKind.IsInst => (OpKind.IsInst, state.ClassOperand([Arg(0), Arg(1)]), [Arg(0), Arg(1)]),
            HelperKind.IsAssignableFrom => (OpKind.IsAssignableFrom, null, [Arg(0), Arg(1)]),
            HelperKind.ClassInit => (OpKind.RunClassConstructor, state.ClassOperand([Arg(0)]), [Arg(0)]),
            HelperKind.InitializedTypeInfo => (OpKind.InitClass, state.ClassOperand([Arg(0)]), [Arg(0)]),
            HelperKind.InitMethodRgctx => (OpKind.InitMethodRgctx, null, [Arg(0)]),
            HelperKind.Raise => (OpKind.Throw, null, [Arg(0)]),
            HelperKind.Throw => (OpKind.ThrowNew, helper.Detail, []),
            HelperKind.NullCheck => (OpKind.NullCheck, null, [Arg(0)]),
            HelperKind.GetException => (OpKind.NewException, helper.Detail, []),
            HelperKind.Rethrow => (OpKind.Rethrow, null, [Arg(0)]),
            HelperKind.MemoryBarrier => (OpKind.MemoryBarrier, null, []),
            HelperKind.CompareExchangeReference => (OpKind.CompareExchangeReference, null, [Arg(0), Arg(1), Arg(2)]),
            HelperKind.ExchangeReference => (OpKind.ExchangeReference, null, [Arg(0), Arg(1)]),
            HelperKind.Terminate => (OpKind.Terminate, null, []),
            HelperKind.UnwindResume => (OpKind.ResumeUnwind, null, [Arg(0)]),
            HelperKind.FieldAddress => (OpKind.FieldAddress, null, [Arg(0), Arg(1)]),
            HelperKind.ReadByteArray when ArrayIndex32(state.defs.Expand(Arg(1))) is { } arrayIndex
                => (OpKind.ReadByteArray, null, [Arg(0), arrayIndex]),
            HelperKind.Export => (OpKind.Export, helper.Detail, args),
            // 参数是执行中方法的 MethodInfo：自身（符号或入口传入的隐藏参数），或同一程序集里的方法，结果都是当前程序集。
            HelperKind.ExecutingAssembly when state.self is { } self && (state.defs.Expand(Arg(0)) is Symbol { Kind: SymbolKind.Method, Value: MethodRef executing }
                    && executing.Method.Owner.Assembly == self.Method.Owner.Assembly
                || state.defs.Expand(Arg(0)) is Use { Variable: { Version: 0 } entry } && entry.Storage == state.selfMethodInfo)
                => (OpKind.ExecutingAssembly, null, []),
            HelperKind.Import when state.facts.Exceptions.ClassifyCall(helper) == ExceptionCallRole.BeginCatch => (OpKind.BeginCatch, null, [Arg(0)]),
            HelperKind.Import when state.facts.Exceptions.ClassifyCall(helper) == ExceptionCallRole.EndCatch => (OpKind.EndCatch, null, []),
            HelperKind.Import when helper.Detail == "bzero" => (OpKind.Import, "memset", [Arg(0), Expr.C(0, 32), Arg(1)]),
            HelperKind.Import => (OpKind.Import, helper.Detail, args),
            HelperKind.WriteBarrier when state.facts.Helpers.IsNotificationOnlyBarrier(helper.Address)
                || state.PrecedingStore(block, index, Arg(0), Arg(1))
                || state.UnchangedReference(block, index, Arg(0), Arg(1)) => (OpKind.WriteBarrier, null, [Arg(0), Arg(1)]),
            _ => null,
        };
        if (op is not { } found)
            return null;
        state.Result.Hit(helper.Kind switch
        {
            HelperKind.WriteBarrier => Template.WriteBarrier,
            HelperKind.Import => Template.ImportCall,
            _ => Template.HelperCall,
        });
        return call with
        {
            Op = new RuntimeOp(found.Kind, found.Operand),
            Arguments = found.Arguments,
            Sources = found.Kind == OpKind.Import && ReferenceEquals(found.Arguments, args) ? call.Sources : [],
        };
    }

    // 原生地址相加使用 x1，边界比较使用 w1；仅在高位来自 32 位扩展时共享托管下标。
    internal static Expr? ArrayIndex32(Expr value) => value switch
    {
        Ir.Convert { Kind: ConvKind.SignExtend or ConvKind.ZeroExtend, Width: 64, Operand.Width: 32 } converted => converted.Operand,
        Const constant when constant.Value <= uint.MaxValue || constant.Signed is >= int.MinValue and < 0 => Expr.C(constant.Value, 32),
        _ => null,
    };

    private static bool GenericVirtualSlot(this IdiomState state, Expr value, MethodRef method)
    {
        if (value is not Load { Width: 64 } load) return false;
        var (basis, offset) = SplitPass.Split(load.Address);
        if (basis is Load { Width: 64 } && offset == (ulong)state.facts.RuntimeLayout.VtableMethodInfo(method.Method.Slot))
            return true;
        return offset == 8 && basis is Use data && state.interfaceData.TryGetValue(data.Variable, out var operand)
            && operand is ValueTuple<object?, int> slot && Equals(slot.Item1, method.DeclaringType) && slot.Item2 == method.Method.Slot;
    }
}

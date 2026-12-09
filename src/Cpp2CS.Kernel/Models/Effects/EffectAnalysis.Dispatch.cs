using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Algebra;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Effects;

internal sealed partial class EffectAnalysis
{
    private Dictionary<CallSite, (Sym? Receiver, string? Problem)>? dispatchLookups;

    private readonly Dictionary<CallSite, (Call Lookup, Sym Receiver)> delegateLookups = [];

    private (Call Lookup, Sym Receiver)? DelegateLookup(Call constructor)
    {
        dispatchLookups ??= ProveDispatchLookups();
        return delegateLookups.TryGetValue(constructor.Site, out var source) ? source : null;
    }

    internal static bool IsDispatchLookup(Call call) => call.Op?.Kind is OpKind.InterfaceInvokeData or OpKind.ResolveGenericVirtual;

    internal (Sym? Receiver, string? Problem) DispatchLookup(Call lookup)
    {
        dispatchLookups ??= ProveDispatchLookups();
        return dispatchLookups.TryGetValue(lookup.Site, out var proof) ? proof
            : (null, $"分派 {lookup.Op!.Kind} 的接收者、目标和 MethodInfo 未绑定到同一次 callvirt 或 ldvirtftn");
    }

    private Dictionary<CallSite, (Sym?, string?)> ProveDispatchLookups()
    {
        var statements = values.Function.Blocks.SelectMany(b => b.Statements).ToArray();
        var calls = statements.OfType<Call>().ToArray();
        if (!calls.Any(IsDispatchLookup)) return [];
        var uses = Uses;
        var result = new Dictionary<CallSite, (Sym?, string?)>();
        foreach (var dispatch in calls)
        {
            if (DispatchLookupSource.Of(dispatch, analysis, oracle) is not { } source) continue;
            var problem = Segment(source.Lookup, dispatch, source.Receiver, source.DelegatePointer);
            if (source.DelegatePointer.HasValue && problem is null) delegateLookups.Add(dispatch.Site, (source.Lookup, source.Receiver));
            if (source.InterfaceLookup is { } itf)
            {
                problem ??= Segment(itf, source.Lookup, source.Receiver);
                result[itf.Site] = (problem is null ? source.Receiver : null, problem);
            }
            result[source.Lookup.Site] = (problem is null ? source.Receiver : null, problem);
        }
        return result;

        string? Segment(Call lookup, Call end, Sym receiver, int? delegatePointer = null)
        {
            var block = values.BlockOf(lookup);
            var index = block.Statements.IndexOf(lookup);
            var known = nonNullFacts.At(block, index);
            if (!OnlyDispatchUse(lookup, end, uses, known, delegatePointer))
                return $"分派 {lookup.Op!.Kind} 的结果流入了已绑定的分派操作数以外的用途";
            if (!SameDispatchUnwind(block, lookup, values.BlockOf(end), end))
                return $"分派 查找与 0x{end.Address:x} 的异常去向或处理入口值不同";
            // 两端的槽读取属于这次分派。对象头的读取由同一接收者的 callvirt 或 ldvirtftn 判空；
            // 其他实参上的有异常读取不可提前到原查找之前。
            if (!SafeInputs(lookup) || !SafeInputs(end))
                return $"分派 查找或 0x{end.Address:x} 的实参可能观察可变内存或引发另一异常";
            foreach (var (_, step) in StraightLine.Following(block, index))
            {
                if (ReferenceEquals(step, end)) return null;
                if (step is Nop or Phi) continue;
                if (step is Define && SafeInputs(step) && Transparent(step, known)) continue;
                return $"分派 0x{step.Address:x} 的 {step.GetType().Name} 阻止将查找并入 0x{end.Address:x}";
            }
            return $"分派 0x{end.Address:x} 不是查找之后唯一路径上的调用";

            bool SafeInputs(Stmt statement) =>
                !ExprMap.Operands(statement).SelectMany(ExprMap.Walk).Any(e => e is Intrinsic or StackAllocation or ClassProperty
                    or Binary { Op: BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem })
                && values.ReadsAt(statement).All(read =>
                    semantics.Read(read, known).Effects.CanDiscard && semantics.StableAcrossMetadataEffects(read, known)
                    || read.Width == 64 && ReferenceEquals(SymTable.Resolve(read.Address), receiver) && semantics.Read(read, known).Immutable);
        }
    }

    // 从查找结果向前看所有用途，包括存储、返回、条件和普通 helper。目标和隐藏 MethodInfo
    // 已由 DispatchLookupSource 核实；即使调用相同，也不能把作为业务参数传出的指针一起消去。
    private bool OnlyDispatchUse(Call lookup, Call end, UseIndex uses, IReadOnlySet<Sym> known, int? delegatePointer)
    {
        if (lookup.Defines.FirstOrDefault() is not { } result) return false;
        IEnumerable<Expr> managedInputs;
        if (delegatePointer is { } slot)
            managedInputs = end.Arguments.Where((_, i) => i != slot).Append(end.Target);
        else if (end.Op?.Kind == OpKind.ResolveGenericVirtual) managedInputs = end.Arguments.Skip(1);
        else if (analysis.Environment.Shape(end).Signature is { } signature)
        {
            var registers = signature.InputPieces().Where(input => input.Value is not null).Select(input => input.Piece.Register)
                .Concat(end.Memory.Where(m => m.Value != MachineSignature.MethodInfoIndex).Select(m => m.Cell));
            var prefix = end.Arguments.Length - end.Sources.Length;
            if (prefix < 0) return false;
            managedInputs = end.Arguments.Take(prefix).Concat(registers.Distinct().Select(end.ArgumentIndex)
                .Where(i => i >= 0).Select(i => end.Arguments[i]));
        }
        else return false;
        var forbidden = managedInputs.Concat(new[] { end.DelegateReceiver, end.StackPointer }.OfType<Expr>())
            .SelectMany(ExprMap.Walk).OfType<Use>().Select(u => u.Variable).ToHashSet();
        var reached = false;
        var escaped = uses.AnyUse(result, (consumer, variable) =>
        {
            if (ReferenceEquals(consumer, end))
            {
                reached = true;
                return forbidden.Contains(variable);
            }
            return consumer switch
            {
                Phi => false,
                Define copy => !Transparent(copy, known)
                    || values.ReadsAt(copy).Any(read => !semantics.StableAcrossMetadataEffects(read, known)),
                Call other => analysis.Environment.ObservedOperands(other).SelectMany(ExprMap.Walk).OfType<Use>().Any(u => u.Variable == variable),
                _ => true,
            };
        }, throughDefinitions: true);
        return reached && !escaped;
    }

    private bool SameDispatchUnwind(Block source, Stmt first, Block destination, Call last)
    {
        var range = values.Function.Range;
        var from = (first as Call)?.NativeExceptionSite ?? first.Address;
        var to = last.NativeExceptionSite ?? last.Address;
        if (!NativePaths.SameExceptionContext(range, from, to)) return false;
        // 已删除的慢路径可能携带异常 φ；若只剩原地址，无法从正常块补出该异常边的状态。
        return source.Handler == destination.Handler && (range.ExceptionTargetAt(from).LandingPad == 0 || source.Handler is not null)
            && regions.All(r => r.Try.Contains(source) == r.Try.Contains(destination) && r.Handler.Contains(source) == r.Handler.Contains(destination))
            && (source == destination || SameUnwind(source, destination));
    }
}

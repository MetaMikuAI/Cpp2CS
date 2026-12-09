using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Lifting;

public enum DelegateRole { Invoke, Context, Method }

public static class DelegateDispatch
{
    public static DelegateRole? At(RuntimeStructLayout layout, long offset)
    {
        if (offset == layout.DelegateInvokeImpl) return DelegateRole.Invoke;
        if (offset == layout.DelegateMethodCode) return DelegateRole.Context;
        if (offset == layout.DelegateMethod) return DelegateRole.Method;
        return null;
    }

    public static T? Receiver<T>(RuntimeStructLayout layout, (T Root, long Offset)? target) where T : class =>
        target is { } invoke && At(layout, invoke.Offset) == DelegateRole.Invoke ? invoke.Root : null;

    // 两个输入均从已确定的 Invoke 签名定位。后端只提交真实捕获的整指针字段。
    public static bool Inputs<T>(RuntimeStructLayout layout, MachineSignature abi, T receiver, Func<AbiPiece, (T Root, long Offset)?> field, Func<T, T, bool> sameSource) where T : class
        => abi.This?.Transfer == Transfer.Value && abi.InstanceInputPointers(64) is { } inputs
        && Is(layout, field(inputs.Receiver), receiver, DelegateRole.Context, sameSource)
        && Is(layout, field(inputs.MethodInfo), receiver, DelegateRole.Method, sameSource);

    public static bool Is<T>(RuntimeStructLayout layout, (T Root, long Offset)? field, T receiver, DelegateRole role, Func<T, T, bool> sameSource) where T : class =>
        field is { } read && At(layout, read.Offset) == role && sameSource(read.Root, receiver);
}

/// <summary>委托调用的机器见证。字段取自原来的 64 位读取；同一 SSA 根及有效字节范围一直保留到使用点。</summary>
public sealed class DelegateFields
{
    private readonly MachineFunction function;
    private readonly RuntimeStructLayout layout;
    private readonly Dictionary<Variable, (Stmt Producer, StatementPoint? Point)> sources;

    public DelegateFields(MachineFunction function, RuntimeStructLayout layout)
    {
        this.function = function;
        this.layout = layout;
        sources = function.IndexDefinitions(includeArchived: true);
    }

    internal static IEnumerable<(Call Call, StatementPoint Site)> Calls(MachineFunction function)
    {
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call call) yield return (call, new(block, i));
    }

    internal Stmt? Producer(Variable variable) => sources.GetValueOrDefault(variable).Producer;
    private Expr? Definition(Variable variable) => (Producer(variable) as Define)?.Value;

    // 只跟随等宽拷贝；phi、调用结果、内存读取仍然各有自己的定义点。
    internal Expr Top(Expr expression) => Origin(expression, null).Value;
    private (Expr Value, StatementPoint? Site) Origin(Expr value, StatementPoint? at)
    {
        if (value is not Use input) return (value, at);
        if (ExprMap.CopySource(input, u => Definition(u.Variable)) is not (var source, var definition)) return (value, null);
        return definition is null ? (source, null) : (definition, sources[source.Variable].Point);
    }

    internal AddressForm Address(Expr address, Func<Expr, bool>? root = null) => AddressForm.Decompose(address, 64, root, Top);

    private (Expr Root, long Offset)? LoadAt(Expr expression, StatementPoint end, StatementPoint invoke)
    {
        if (Origin(expression, end) is not (Load { Width: 64, Address.Width: 64 } load, { } at)
            || Address(load.Address) is not { Root: { Width: 64 } root, Terms.Count: 0 } field
            || !IncomingValues.Pure(root) || !SameExceptionSite(at, invoke) || !Fresh(root, field.Offset, at, end)) return null;
        return (root, field.Offset);
    }

    private bool SameExceptionSite(StatementPoint at, StatementPoint invoke)
    {
        if (function.Range.ExceptionRegions.Length == 0) return true;
        var call = (Call)invoke.Block.Statements[invoke.Index];
        return NativePaths.SameExceptionContext(function.Range, at.Block.Statements[at.Index].Address, call.NativeExceptionSite ?? call.Address)
            && NativePaths.SameExceptionInputs(at.Block, invoke.Block, (left, right) => left == right);
    }

    private bool Fresh(Expr root, long offset, StatementPoint observation, StatementPoint end)
    {
        if (observation == end) return true;
        var address = Fold.AddOffset(root, offset);
        var range = MemoryRange.At(address, 64, Definition);
        var inputs = ExprMap.Walk(root).OfType<Use>().Select(u => u.Variable).ToHashSet();
        bool? nonNull = null;
        bool PriorCheck() => nonNull ??= NativePaths.BeforeOnSinglePath(observation)
            .TakeWhile(s => !s.Definitions().Any(inputs.Contains)).Any(s => s is Call { Op.Kind: OpKind.NullCheck, Arguments: [var tested] } && ExprMap.SameSource(tested, root));
        bool Preserves(Stmt statement)
        {
            if (statement is OrderedAccess or Branch or IndirectJump || statement.Definitions().Any(inputs.Contains)
                || !range.PreservedBy(statement, written: MemoryRange.WrittenBy(statement, Definition))) return false;
            // 字段内容未变仍不足以跨过可观察的写入或另一个异常。先前已查明非空，或途中只有同一委托的读取。
            if (statement is Store or Call && !PriorCheck()) return false;
            return ExprMap.Operands(statement).SelectMany(ExprMap.Walk).All(node => node is Load load
                ? load.Width == 64 && load.Address.Width == 64 && Address(load.Address) is
                    { Root: { } other, Terms.Count: 0 } member && DelegateDispatch.At(layout, member.Offset) is not null && ExprMap.SameSource(other, root) || PriorCheck()
                : IncomingValues.PureNode(node));
        }
        return NativePaths.AllBetween(function, observation with { Index = observation.Index + 1 }, end, Preserves);
    }

    internal (Expr Root, long Offset)? Field(Expr value, StatementPoint call)
    {
        if (value.Width != 64) return null;
        if (Top(value) is not Use { Width: 64, Variable.Width: 64 } use || !sources.TryGetValue(use.Variable, out var source) || source is not (Phi phi, { } at))
            return LoadAt(value, call, call);
        var join = at.Block;
        var edges = NativePaths.EffectPlacements(join);
        if (edges.Length == 0) return null;
        var fields = new (Expr Root, long Offset)[edges.Length];
        for (var i = 0; i < edges.Length; i++)
        {
            // 每个来源只在对应物理入边检查；其他入边可能观察不同的委托实例。
            var edge = edges[i];
            if (!edge.Sources.TryGetValue(phi.Target, out var input) || input.Width != 64
                || LoadAt(new Use(input, 64), new(edge.Predecessor, edge.Index), call) is not { } field
                || i != 0 && field.Offset != fields[0].Offset) return null;
            fields[i] = field;
        }
        var (root, offset) = fields[0];
        if (fields.Any(f => !ExprMap.SameSource(f.Root, root)))
        {
            var receiver = join.Statements.OfType<Phi>().FirstOrDefault(p => p.Target.Width == 64 &&
                edges.Select((e, i) => fields[i].Root is Use { Width: 64 } u && e.Sources.TryGetValue(p.Target, out var v) && v == u.Variable).All(proven => proven));
            if (receiver is null) return null;
            root = new Use(receiver.Target, 64);
        }
        // phi 是纯边选择；从汇合开始到调用之间仍须核对已选字段的读幅。
        var entry = new StatementPoint(join, join.Statements.TakeWhile(s => s is Phi).Count() - 1);
        return entry.Index >= 0 && Fresh(root, offset, entry, call) ? (root, offset) : null;
    }
}

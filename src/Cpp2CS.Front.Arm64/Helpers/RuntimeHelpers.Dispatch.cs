using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Front.Arm64;

public sealed partial class RuntimeHelpers
{
    // Object::GetVirtualMethod 的 obj 和请求 MethodInfo 是已知来源。沿同一正常入边追踪空表/耗尽的回退调用、
    // 精确命中的 vtable 项、项中的 MethodInfo 以及它作为普通返回或泛型解析器实参的用途。
    private (ulong? Interface, ulong? Generic) DispatchTargets()
    {
        if (!map.Image.Exports.TryGetValue("il2cpp_object_get_virtual_method", out var export)
            || DirectBody(export) is not { } entry || NativeBody(entry) is not { } body) return default;
        return DispatchTargets(body, layout, Arm64Machine.CreateConvention(), DirectBody,
            a => map.At(a) is { Region: CodeRegion.Runtime } r && r.Start == a, GenericMethodKey);
    }

    internal static (ulong? Interface, ulong? Generic) DispatchTargets(MachineFunction body, RuntimeStructLayout layout,
        CallingConvention convention, Func<ulong, ulong?> directBody, Func<ulong, bool> isRuntimeEntry, Func<ulong, bool> genericMethodKey)
    {
        var definitions = body.Blocks.SelectMany(b => b.Statements.OfType<Define>()).ToDictionary(d => d.Target, d => d.Value);
        var requested = new Use(new Variable(Cpp2CS.Ir.Storage.Gpr(1), 0), 64);
        var contract = new Load(Fold.Binary(BinOp.Add, requested, Expr.C((ulong)layout.MethodKlass, 64), 64), 64);
        var slot = Fold.Convert(ConvKind.ZeroExtend, new Load(Fold.Binary(BinOp.Add, requested, Expr.C((ulong)layout.MethodSlot, 64), 64), 16), 64);
        Expr Expand(Expr e) => ExprMap.Expand(e, definitions, 32);
        var targets = new HashSet<(ulong? Interface, ulong? Generic)>();
        foreach (var slow in body.Blocks)
        {
            if (BodyOf(slow) is not [Call { Kind: CallKind.Direct, Target: Const target } call, Jump]
                || InterfaceLookupOperands.Bind(call, convention, conservative: true) is not { } inputs
                || inputs.Receiver != InputX0 || Expand(inputs.Contract) != contract || Expand(inputs.Slot) != slot
                || slow.NormalSuccessors.ToArray() is not [var join] || join.Predecessors.Count != 2
                || NativePaths.Incoming(join, slow) is not { } fallback || directBody(target.Value) is not { } helper
                || !isRuntimeEntry(helper)) continue;
            var hit = join.Predecessors.SingleOrDefault(p => p != slow);
            if (hit is null || NativePaths.Incoming(join, hit) is not { } fast) continue;
            foreach (var (data, source) in fallback)
            {
                if (source != inputs.Data || data.Width != 64
                    || InterfaceOffsetSearch.Comparison(layout, hit, slow, new Use(fast[data], 64), InputX0, inputs.Contract, slot, definitions) is null
                    || join.NormalSuccessors.ToArray() is not [var use] || NativePaths.Incoming(use, join) is not { } incoming) continue;
                var methodField = Fold.Binary(BinOp.Add, new Use(data, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64), 64);
                foreach (var load in use.Statements.OfType<Define>())
                {
                    if (load.Value is not Load { Width: 64 } read || Expand(Project(read.Address, incoming)) != methodField) continue;
                    var method = new Use(load.Target, 64);
                    var returnsMethod = false;
                    ulong? generic = null;
                    for (var side = 0; side < use.NormalSuccessorCount; side++)
                    {
                        var from = use;
                        var exit = use.Successors[side];
                        // SSA 复制可能留下只含物理寄存器写记录的顺序块。只读取其后继的实际 φ 行，保留机器写。
                        if (exit.Statements.Count == 0 && exit.Successors is [var next]) { from = exit; exit = next; }
                        if (NativePaths.Incoming(exit, from) is not { } row) continue;
                        if (exit.Statements.LastOrDefault() is Return { Value: { } value } && Project(value, row) == method) returnsMethod = true;
                        if (exit.Statements.LastOrDefault() is Call { Kind: CallKind.Tail, Target: Const callee } tail
                            && Argument(tail, 0) == method && Argument(tail, 1) == requested
                            && directBody(callee.Value) is { } implementation && genericMethodKey(implementation)) generic = implementation;
                    }
                    if (returnsMethod) targets.Add((helper, generic));
                }
            }
        }
        return targets.Count == 1 ? targets.Single() : default;
    }

    private static Expr Project(Expr value, IReadOnlyDictionary<Variable, Variable> row) => ExprMap.Map(value, node =>
        node is Use u && row.TryGetValue(u.Variable, out var source) ? new Use(source, u.Width) : null);
}

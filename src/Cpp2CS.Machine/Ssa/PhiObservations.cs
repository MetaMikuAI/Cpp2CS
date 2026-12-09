using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

/// <summary>从语句观察的位宽沿全部 φ 入边反向传播，包括循环及异常边。</summary>
internal static class PhiObservations
{
    internal readonly record struct Observation(int Width, Stmt Site, Expr? Operand)
    {
        internal (CallSite Consumer, Ir.Storage Register)? UnboundCapture
        {
            get
            {
                // 仅识别虚表槽时仍缺少接收者和机器签名，和原始间接调用一样保留捕获，供目标绑定后重核。
                if (Operand is not { } operand || Site is not Call { Resolved: null, Kind: CallKind.Indirect or CallKind.TailIndirect } call
                    || call.Op is not (null or { Kind: OpKind.CallVirtual, Operand: int })) return null;
                var at = Array.IndexOf(call.Arguments, operand);
                return at >= 0 && at == Array.LastIndexOf(call.Arguments, operand) && call.Target != operand
                    && call.DelegateReceiver != operand && call.StackPointer != operand && call.CapturedRegister(at) is { } register
                    ? (call.Site, register) : null;
            }
        }

        internal string Clobbered(Variable target)
        {
            var source = Site is Opaque ? "未解释的指令" : UnboundCapture is { } capture
                ? $"未绑定间接调用捕获的 {capture.Register}" : $"{Site.GetType().Name} 的操作数";
            return $"合流值 {target} 的来源已被调用破坏；0x{Site.Address:x} {source} 观察 {Width} 位";
        }
    }

    internal static Dictionary<Variable, Observation> Find(IEnumerable<Stmt> statements,
        Func<Stmt, IReadOnlyDictionary<Variable, Phi>, IEnumerable<Expr>> operands, Func<Call, Call>? bind = null, bool requirePhi = false)
    {
        var observed = new Dictionary<Variable, Observation>();
        var phis = statements.OfType<Phi>().ToDictionary(p => p.Target);
        if (requirePhi && phis.Count == 0) return observed;
        var pending = new Queue<Variable>();
        Opaque? opaque = null;
        foreach (var original in statements)
        {
            if (original is Opaque unknown) { opaque ??= unknown; continue; }
            if (original is Phi) continue;
            var statement = original is Call call && bind is not null ? bind(call) : original;
            foreach (var operand in operands(statement, phis)) Observe(operand, statement, operand);
        }
        if (opaque is not null)
            foreach (var target in phis.Keys) Demand(target, new(target.Width, opaque, null));
        while (pending.TryDequeue(out var variable))
            if (phis.TryGetValue(variable, out var phi))
                foreach (var source in phi.Sources) Demand(source, observed[variable]);
        return observed;

        void Demand(Variable variable, Observation use)
        {
            if (observed.TryGetValue(variable, out var known) && use.Width <= known.Width) return;
            observed[variable] = use;
            pending.Enqueue(variable);
        }

        void Observe(Expr expression, Stmt site, Expr operand)
        {
            if (expression is Binary { Op: BinOp.And, Left: Use masked, Right: Const mask })
                Demand(masked.Variable, new(Math.Min(masked.Width, System.Numerics.BitOperations.Log2(mask.Value | 1) + 1), site, operand));
            else if (expression is Use use) Demand(use.Variable, new(use.Width, site, operand));
            else foreach (var child in ExprMap.Children(expression)) Observe(child, site, operand);
        }
    }
}

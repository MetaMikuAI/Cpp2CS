using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Lifting;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>未化简 SSA 的入口读取；未知指令或不完整控制流不能证明参数未用。</summary>
public static class NativeInputs
{
    public readonly record struct Observation(IReadOnlySet<Storage>? Reads, IReadOnlySet<Storage>? Unobserved)
    {
        public bool? MayRead(Storage input) => Reads is not null ? Reads.Contains(input)
            : Unobserved?.Contains(input) == true ? false : null;
    }

    public static Observation Observe(LiftedFunction lifted, RuntimeStructLayout layout, Func<Call, Storage, bool>? unused = null, Func<Call, bool>? knownTail = null)
    {
        if (Reads(lifted, layout, unused, knownTail) is { } reads) return new(reads, null);
        var function = lifted.Function;
        if (!lifted.Succeeded || function.Problems.Count != 0 || function.EntryBlock.Start != function.Entry
            || function.EntryBlock.IsLandingPad || function.EntryBlock.Predecessors.Count != 0) return default;

        // 函数后段可能有无法分类的跳转。入口直线段若已无条件覆写寄存器的原值，
        // 后段不能再观察该输入。原值被复制、参与地址计算或保留部分位均算已读。
        var used = new HashSet<Storage>();
        var overwritten = new HashSet<Storage>();
        foreach (var statement in function.EntryBlock.Statements)
        {
            if (statement is not (Define or Store or Nop) || function.Range.ExceptionTargetAt(statement.Address) != default) break;
            var operands = ExprMap.Operands(statement).SelectMany(ExprMap.Walk);
            foreach (var operand in operands)
            {
                if (operand is Unknown or Intrinsic or Read or Entry) return new(null, overwritten);
                if (operand is Use { Variable.Version: 0 } input) used.Add(input.Variable.Storage);
            }
            if (statement is Define { Target.Storage: var register } && register.Bank is Bank.Gpr or Bank.Vec && !used.Contains(register))
                overwritten.Add(register);
        }
        return new(null, overwritten);
    }

    // 未分类的间接出口也能观察其他寄存器。原输入进入任何其他位置即拒绝，只在本路径的完整覆写处停止追踪。
    internal static bool UnreadBeforeIndirectExit(LiftedFunction lifted, Storage input)
    {
        var function = lifted.Function;
        if (!lifted.Succeeded || function.Problems.Count != 0 || function.Dead.Count != 0 || function.UnresolvedIndirectJumps == 0
            || function.EntryBlock.Start != function.Entry || function.EntryBlock.Predecessors.Count != 0) return false;
        var pending = new Queue<Block>([function.EntryBlock]);
        var seen = new HashSet<Block>();
        while (pending.TryDequeue(out var block))
        {
            if (!seen.Add(block)) continue;
            if (block.Handler != null || block.IsLandingPad) return false;
            var killed = false;
            foreach (var statement in block.Statements)
            {
                if (statement is Phi) continue;
                if (statement is not (Define or Store or Nop or Branch or Jump or Return or IndirectJump { Targets.Length: > 0 }
                        or Call { Kind: CallKind.Direct or CallKind.Tail })
                    || function.Range.ExceptionTargetAt(statement.Address) != default) return false;
                if (statement is IndirectJump table && !table.Targets.ToHashSet().SetEquals(block.NormalSuccessors.Select(b => b.Start))) return false;
                if (ExprMap.Operands(statement).SelectMany(ExprMap.Walk).Any(e => e is Unknown or Intrinsic or Read or Entry
                        || e is Use use && use.Variable.Storage == input)) return false;
                if (statement is Define d && d.Target.Storage == input)
                {
                    killed = true;
                    break;
                }
            }
            if (killed) continue;
            if (block.Successors.Count == 0 && block.Statements.LastOrDefault() is not (Return or Call { EndsNormalFlow: true })) return false;
            foreach (var successor in block.Successors) pending.Enqueue(successor);
        }
        return true;
    }

    public static HashSet<Storage>? Reads(LiftedFunction lifted, RuntimeStructLayout layout, Func<Call, Storage, bool>? unused = null, Func<Call, bool>? knownTail = null)
    {
        var statements = lifted.Function.Blocks.SelectMany(b => b.Statements).ToArray();
        var tails = DelegateFields.Calls(lifted.Function).Where(t => t.Call.Kind == CallKind.TailIndirect).ToArray();
        DelegateFields? delegates = null;
        Dictionary<Variable, Expr>? values = null;
        var unboundDelegates = new HashSet<Call>(ReferenceEqualityComparer.Instance);
        bool Known((Call Call, StatementPoint Site) tail)
        {
            var (call, site) = tail;
            if (knownTail?.Invoke(call) == true || call.Resolved is null && DispatchLookup.VirtualSlot(layout, call,
                values ??= statements.OfType<Define>().ToDictionary(d => d.Target, d => d.Value), lifted.Function.UnboundReceiver) is not null) return true;
            // 无签名时只认间接尾转交。上下文位置由后端保证，Method 必须在另一处唯一的原生输入；
            // 这不决定 Invoke 的参数和返回约定，此调用的全部输入都保留。
            if (DispatchLookup.ReceiverPiece(call, lifted.Function.UnboundReceiver, null) is not { } self
                || self.CapturedPointerIndex(call) is not (>= 0 and var context)
                || (delegates ??= new(lifted.Function, layout)).Field(call.Target, site) is not { } target
                || DelegateDispatch.Receiver<Expr>(layout, target) is not { } root
                || !DelegateDispatch.Is(layout, delegates.Field(call.Arguments[context], site), root, DelegateRole.Context, ExprMap.SameSource)) return false;
            var candidates = call.Arguments.Where((arg, i) => call.CapturedRegister(i) is { Bank: Bank.Gpr } reg && reg != self.Register
                && call.CapturedIndex(reg, 64) == i && DelegateDispatch.Is(layout, delegates.Field(arg, site), root, DelegateRole.Method, ExprMap.SameSource));
            if (candidates.Take(2).Count() != 1) return false;
            unboundDelegates.Add(call);
            return true;
        }
        if (!lifted.Succeeded || lifted.Function.Problems.Count != 0
            || lifted.Function.UnresolvedIndirectJumps != 0 && (lifted.Function.UnresolvedIndirectJumps != tails.Length
                || !tails.All(Known))
            || statements.Any(s => s is Opaque or IndirectJump { Targets.Length: 0 })) return null;
        if (unused is null)
            return statements.SelectMany(s => s.Inputs())
                .Where(v => v.Version == 0).Select(v => v.Storage).ToHashSet();
        var definitions = new Dictionary<Variable, Variable[]>();
        var roots = new HashSet<Variable>();
        Variable[] Uses(IEnumerable<Expr> expressions) => expressions.SelectMany(ExprMap.Walk).OfType<Use>().Select(u => u.Variable).ToArray();
        foreach (var statement in statements)
        {
            if (statement is Phi phi) definitions[phi.Target] = phi.Sources;
            else if (statement is Define define) definitions[define.Target] = Uses([define.Value]);
        }
        bool CarriesEntry(Expr value)
        {
            var pending = new Stack<Variable>(Uses([value]));
            var seen = new HashSet<Variable>();
            while (pending.TryPop(out var variable))
            {
                if (variable.Version == 0) return true;
                if (seen.Add(variable) && definitions.TryGetValue(variable, out var inputs))
                    foreach (var input in inputs) pending.Push(input);
            }
            return false;
        }
        foreach (var statement in statements)
        {
            if (statement is Phi) continue;
            else if (statement is Define define)
            {
                var inputs = Uses([define.Value]);
                // 访存及未知运算仍是读取证据，不能因调用不消费结果而抹掉潜在异常。
                if (ExprMap.Walk(define.Value).Any(e => e is Load or Intrinsic)) roots.UnionWith(inputs);
            }
            else if (statement is Call call && !unboundDelegates.Contains(call))
                roots.UnionWith(Uses(call.Operands((register, value) => CarriesEntry(value) && unused(call, register))));
            else roots.UnionWith(Uses(ExprMap.Operands(statement)));
        }
        var pending = new Stack<Variable>(roots);
        while (pending.TryPop(out var variable))
            if (definitions.TryGetValue(variable, out var inputs))
                foreach (var input in inputs) if (roots.Add(input)) pending.Push(input);
        return roots.Where(v => v.Version == 0).Select(v => v.Storage).ToHashSet();
    }
}

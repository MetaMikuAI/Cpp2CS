using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Machine.Lifting;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>未化简 SSA 的入口读取；未知指令或不完整控制流不能证明参数未用。</summary>
internal static class NativeInputs
{
    /// <summary>
    /// 被调方有未解析的间接出口时证明输入寄存器未读：入口到每条路径上第一次被整体覆写之前都没有被读、
    /// 也没有流进任何调用或间接出口。
    /// </summary>
    public static bool UnreadBeforeIndirectExit(LiftedFunction lifted, Storage input)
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
            if (block.Successors.Count == 0 && block.Statements.LastOrDefault() is not (Return or Call { DoesNotReturn: true })) return false;
            foreach (var successor in block.Successors) pending.Enqueue(successor);
        }
        return true;
    }

    /// <summary>有未解析的间接出口时，传递实参的寄存器里不能证明 <see cref="UnreadBeforeIndirectExit"/> 的那些。</summary>
    public static HashSet<Storage> ReadsBeforeIndirectExit(LiftedFunction lifted, CallingConvention convention) =>
        [.. convention.IntegerArguments.Concat(convention.FloatArguments).Concat(convention.IndirectResult is { } buffer ? [buffer] : []).Where(r => !UnreadBeforeIndirectExit(lifted, r))];

    /// <summary>
    /// 入口处的机器码读了栈实参区的哪些字节，偏移从入口的栈指针算起。提升不成时一律按读过。
    /// lifter 须把外提的处理体展开回来：Windows 的 catch 与 cleanup 是另外的函数，经建立者的帧直接读父函数的栈实参，父函数自己可以一次也不读。
    /// </summary>
    public static IReadOnlyList<(long Start, long End)> StackReads(FunctionLifter lifter, ulong entry, TargetDataLayout layout)
    {
        var convention = lifter.Machine.Convention;
        // 读出来只为返回的也是读：出口处的结果寄存器都算用到，不然那次读取会当成没用的删掉。
        var returned = new Intrinsic("return", [.. convention.IntegerResults.Concat(convention.FloatResults).Select(r => (Expr)new Read(r, r.Width))], 64);
        // 归位区不是实参，从第一个栈实参槽算起。
        return lifter.Lift(entry, returned, null, simplify: true, promoteFrameSlots: false) is { Succeeded: true, Function: { Problems.Count: 0 } function }
            ? StackReads(function, (long)convention.IncomingStackArgumentOffset(layout) + convention.ShadowSpaceSize) : [(0, long.MaxValue)];
    }

    public static IReadOnlyList<(long Start, long End)> StackReads(MachineFunction function, long first)
    {
        var reads = new List<(long, long)>();
        // 转交给下一个函数的实参按签名补出来，地址还没有化简成一个偏移。
        static long? Frame(Expr address) => address switch
        {
            FrameAddress direct => direct.Offset,
            Binary { Op: BinOp.Add, Left: var root, Right: Const by } when Frame(root) is { } at => at + (long)by.Value,
            Binary { Op: BinOp.Sub, Left: var root, Right: Const by } when Frame(root) is { } at => at - (long)by.Value,
            _ => null,
        };
        void Visit(Expr expression)
        {
            if (expression is Load load && Frame(load.Address) is { } direct)
            {
                if (direct + load.Width / 8 > first) reads.Add((direct, direct + load.Width / 8));
            }
            else if (Frame(expression) is { } taken)
            {
                if (taken >= first) reads.Add((taken, long.MaxValue));
            }
            else foreach (var child in ExprMap.Children(expression)) Visit(child);
        }
        foreach (var statement in function.Blocks.SelectMany(b => b.Statements))
        {
            // 不认识的指令读了什么、去向不明的跳转之后读了什么，都看不见。
            if (statement is Opaque or IndirectJump { Targets.Length: 0 }) return [(0, long.MaxValue)];
            foreach (var operand in ExprMap.Operands(statement))
                if (statement is not Store { Target: FrameAddress target } || !ReferenceEquals(operand, target)) Visit(operand);
            // 目标未知的尾调用可能把全部实参转交出去；SP 已列在操作数里，加上归位区才到第一个实参。
            if (statement is Call { Kind: CallKind.Tail or CallKind.TailIndirect, StackPointer: not null }) reads.Add((first, long.MaxValue));
        }
        return reads;
    }

    /// <param name="convention">给出时，经虚表项的调用不算用到排在 MethodInfo 之后的寄存器（<see cref="Beyond"/>）。</param>
    public static HashSet<Storage>? Reads(LiftedFunction lifted, RuntimeStructLayout layout, Func<Call, Storage, bool>? unused = null, Func<Call, bool>? knownTail = null, CallingConvention? convention = null)
    {
        var statements = lifted.Function.Blocks.SelectMany(b => b.Statements).ToArray();
        var tails = statements.OfType<Call>().Where(c => c.Kind == CallKind.TailIndirect).ToArray();
        if (!lifted.Succeeded || lifted.Function.Problems.Count != 0
            || lifted.Function.UnresolvedIndirectJumps != 0 && (lifted.Function.UnresolvedIndirectJumps != tails.Length
                || !tails.All(c => VirtualTail(c, statements, layout) || DelegateTail(c, statements) || knownTail?.Invoke(c) == true))
            || statements.Any(s => s is Opaque or IndirectJump { Targets.Length: 0 })) return null;
        if (unused is null)
            return statements.SelectMany(s => ExprMap.Operands(s).SelectMany(ExprMap.Walk).OfType<Use>().Select(u => u.Variable)
                    .Concat(s is Phi phi ? phi.Sources : []))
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
            else if (statement is Call call)
            {
                var beyond = convention is null ? [] : Beyond(call, statements, layout, convention);
                roots.UnionWith(Uses([call.Target, .. call.Arguments.Where((value, i) => i >= call.Sources.Length
                    || !CarriesEntry(value) || !beyond.Contains(call.Sources[i]) && !unused(call, call.Sources[i]))]));
            }
            else roots.UnionWith(Uses(ExprMap.Operands(statement)));
        }
        var pending = new Stack<Variable>(roots);
        while (pending.TryPop(out var variable))
            if (definitions.TryGetValue(variable, out var inputs))
                foreach (var input in inputs) if (roots.Add(input)) pending.Push(input);
        return roots.Where(v => v.Version == 0).Select(v => v.Storage).ToHashSet();
    }

    private static bool DelegateTail(Call call, Stmt[] statements)
    {
        var definitions = statements.OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        Expr Top(Expr value, int depth = 32) => depth > 0 && value is Use use && definitions.TryGetValue(use.Variable, out var source) ? Top(source, depth - 1) : value;
        (Expr? Root, long Offset) Field(Expr value)
        {
            if (Top(value) is not Load { Width: 64 } load) return (null, 0);
            var form = AddressForm.Decompose(load.Address, new() { Expansion = AddressExpansion.BeforeSplit, Expand = e => Top(e), PreserveLeaf = true });
            return (form.Root, form.Offset);
        }
        // invoke_impl、method_code 和 method 来自同一委托；这里只证明尾调用，不裁剪未知 Invoke 的实参。
        return Field(call.Target) is { Root: { } root, Offset: 0x18 }
            && call.Arguments.Length > 1 && Field(call.Arguments[0]) == (root, 0x40)
            && call.Arguments.Skip(1).Any(a => Field(a) == (root, 0x28));
    }

    // 已知 vtable 取址及同一对象作为 this，足以证明该跳转是尾调用；所有实参仍参与入口读取分析。
    private static bool VirtualTail(Call call, Stmt[] statements, RuntimeStructLayout layout) => VirtualEntry(call, Expanding(statements, 32), layout) is not null;

    private static Func<Expr, Expr> Expanding(Stmt[] statements, int limit)
    {
        var definitions = statements.OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        Expr Expand(Expr value, int depth) => depth == 0 ? value : Fold.Simplify(ExprMap.Map(value,
            e => e is Use use && definitions.TryGetValue(use.Variable, out var source) ? Expand(source, depth - 1) : null));
        return value => Expand(value, limit);
    }

    /// <summary>目标取自第一个实参的虚表项时，那个对象的类与这一项的偏移；不是时为 null。</summary>
    private static (Expr Class, ulong Offset)? VirtualEntry(Call call, Func<Expr, Expr> expand, RuntimeStructLayout layout) =>
        expand(call.Target) is Load { Width: 64, Address: Binary { Op: BinOp.Add, Left: Load { Width: 64 } klass, Right: Const { Value: var offset } } }
            && offset >= (ulong)layout.ClassVtable && (offset - (ulong)layout.ClassVtable) % (ulong)layout.VirtualInvokeDataSize == 0
            && call.Arguments.Length > 0 && expand(call.Arguments[0]) == klass.Address ? (klass, offset) : null;

    /// <summary>
    /// 虚调用没有传东西的整数寄存器。虚表项里方法指针在前、MethodInfo 在后，MethodInfo 总是最后一个整数实参：
    /// 目标与某个寄存器里的 MethodInfo 取自同一项时，排在这个寄存器后面的都是残值。被调方要到运行时才知道，按约定列出的全部寄存器里只有这些能排除。
    /// </summary>
    private static HashSet<Storage> Beyond(Call call, Stmt[] statements, RuntimeStructLayout layout, CallingConvention convention)
    {
        if (call is not { Kind: CallKind.Indirect or CallKind.TailIndirect, Op: null }) return [];
        // 从调用往回只有几次搬运、一次取类、一次取项。
        const int Depth = 8;
        var expand = Expanding(statements, Depth);
        if (VirtualEntry(call, expand, layout) is not var (klass, offset)) return [];
        var info = new Load(new Binary(BinOp.Add, klass, Expr.C(offset + (ulong)convention.StackPointer.Width / 8, 64), 64), 64);
        var last = Array.FindIndex(convention.IntegerArguments, register => Array.IndexOf(call.Sources, register) is >= 0 and var at && expand(call.Arguments[at]) == info);
        // 存进内存或栈槽的，那个寄存器可能只是把 MethodInfo 搬到栈实参区时经过的：整数与浮点实参共用位置时，浮点那一位的整数寄存器空着，后面的却是实参。
        if (last < 0 || statements.Any(s => (s is Store store ? store.Value : s is Define { Target.Storage.Bank: not (Bank.Gpr or Bank.Temp), Value: var kept } ? kept : null) is { } value && expand(value) == info)) return [];
        return [.. convention.IntegerArguments.Skip(last + 1)];
    }
}

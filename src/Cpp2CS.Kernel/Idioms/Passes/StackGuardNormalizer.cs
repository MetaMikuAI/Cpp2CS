using Cpp2CS.Contracts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

/// <summary>
/// 线程局部存储栈保护配对；保护值的读取形式与失败符号由栈保护合同判定。保存值所在的帧槽可能没有提升：有栈上缓冲区的函数才带栈保护，
/// 缓冲区的地址传给别处之后，帧里的槽都不能证明未被改写。这时看函数自己写过什么——别处改写它就是缓冲区溢出，那条路只会终止进程。
/// </summary>
internal static class StackGuardNormalizer
{
    internal static bool Run(MachineFunction function, RuntimeStructLayout layout, IStackGuardContract stackGuard)
    {
        var definitions = new IdiomRewriter.Defs(function, layout);
        var changed = false;
        var saved = SavedValues(function, definitions, stackGuard);
        bool Guards(Expr value) => stackGuard.IsGuardLoad(Restore(definitions.Expand(value)));
        Expr Restore(Expr value) => ExprMap.Map(value, e => e is Load { Width: 64, Address: FrameAddress slot } && saved.TryGetValue(slot, out var kept) ? kept : null);
        foreach (var block in function.Blocks)
        {
            if (block.Statements.LastOrDefault() is not Branch
                { Condition: Compare { Cond: Cond.Eq or Cond.Ne } comparison } branch
                || !Guards(comparison.Left) || !Guards(comparison.Right)) continue;
            var failureAddress = comparison.Cond == Cond.Ne ? branch.Target : branch.Fallthrough;
            var failure = block.NormalSuccessors.FirstOrDefault(b => b.Start == failureAddress);
            // 失败一侧可能先经只有跳转的块（尾部合并后的落地块）。
            for (var hops = 0; hops < 4 && failure is { Statements: [Jump], NormalSuccessors: var next } && next.Count() == 1; hops++)
                failure = next.First();
            if (failure is null || failure.Statements.OfType<Call>().ToArray() is not
                [{ Op: { Kind: OpKind.Import, Operand: string import } }]
                || !stackGuard.IsFailureImport(import)
                || failure.Statements.Any(s => s is not (Define or Nop or Call))) continue;
            var successors = block.NormalSuccessors.ToArray();
            if (successors.Length != 2 || successors[0].Start != branch.Target || successors[1].Start != branch.Fallthrough) continue;
            block.Statements[^1] = new Jump(branch.Address, comparison.Cond == Cond.Ne ? branch.Fallthrough : branch.Target);
            MachineFunction.RemoveEdgeAt(block, comparison.Cond == Cond.Ne ? 0 : 1);
            changed = true;
        }
        if (changed) DropUnread(function, saved);
        return changed;
    }

    /// <summary>函数只往里写过线程指针或保护值的帧槽。</summary>
    private static Dictionary<FrameAddress, Expr> SavedValues(MachineFunction function, IdiomRewriter.Defs definitions, IStackGuardContract stackGuard)
    {
        var saved = new Dictionary<FrameAddress, Expr>();
        var mixed = new HashSet<FrameAddress>();
        foreach (var store in function.Blocks.SelectMany(b => b.Statements).OfType<Store>())
            if (store.Target is FrameAddress slot)
            {
                var value = definitions.Expand(store.Value);
                if (value.Width != 64 || !stackGuard.IsThreadPointer(value) && !stackGuard.IsGuardLoad(value) || !saved.TryAdd(slot, value) && !saved[slot].Equals(value)) mixed.Add(slot);
            }
        // 宽度不同或错开的写入盖住了保存值的一部分。
        foreach (var store in function.Blocks.SelectMany(b => b.Statements).OfType<Store>())
            if (store.Target is FrameAddress { Offset: var low })
                mixed.UnionWith(saved.Keys.Where(s => s.Offset != low && s.Offset < low + store.Value.Width / 8 && low < s.Offset + 8));
        foreach (var slot in mixed) saved.Remove(slot);
        return saved;
    }

    /// <summary>比较去掉之后，没有再读的保存值也去掉。</summary>
    private static void DropUnread(MachineFunction function, Dictionary<FrameAddress, Expr> saved)
    {
        // 比较所用的读取先在各块里定义成变量；变量没有别的用处时，那次读取也不算。
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        var used = new HashSet<Variable>();
        for (var size = -1; size != used.Count;)
        {
            size = used.Count;
            foreach (var statement in statements)
                if (statement is Phi phi) { if (used.Contains(phi.Target)) used.UnionWith(phi.Sources); }
                else if (statement is not Define define || used.Contains(define.Target))
                    foreach (var use in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Use>()) used.Add(use.Variable);
        }
        var read = statements.Where(s => s is not Define define || used.Contains(define.Target)).SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk)
            .OfType<Load>().Select(l => l.Address).OfType<FrameAddress>().ToHashSet();
        foreach (var block in function.Blocks)
            block.Statements.RemoveAll(s => s is Store { Target: FrameAddress slot } && saved.ContainsKey(slot) && !read.Contains(slot));
    }
}

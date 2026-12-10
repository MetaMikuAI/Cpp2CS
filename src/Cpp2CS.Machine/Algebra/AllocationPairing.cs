using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Algebra;

/// <summary>把原生分配及其后的构造合为 newobj 时，两步之间的执行与异常去向必须相容。</summary>
public static class AllocationPairing
{
    /// <summary>从分配出发，每条正常路径都必须恰好到达一个已核实的构造点。互斥分支可以各自调用同一托管构造函数。</summary>
    public static ConstructionBlocker? PathProblem(Block source, Call allocation, Call constructor, Func<Block, Block, bool> forward,
        Func<Stmt, bool> transparent, Func<Call, bool> isConstructor, Func<Block, Call, ConstructionBlocker?> unwind)
    {
        if (allocation.Defines.FirstOrDefault() is not { } created)
            return new(ConstructionBlockerKind.Path, allocation.Address, Operation(allocation), "分配结果没有 SSA 定义");
        var visited = new HashSet<Block> { source };
        var pending = new Queue<Block>();
        var endpoints = new HashSet<Block>();
        var reached = false;
        pending.Enqueue(source);
        while (pending.TryDequeue(out var block))
        {
            var index = block == source ? source.Statements.IndexOf(allocation) + 1 : 0;
            for (; index < block.Statements.Count; index++)
            {
                var statement = block.Statements[index];
                if (statement is Call call && isConstructor(call))
                {
                    if (unwind(block, call) is { } problem) return problem;
                    reached |= ReferenceEquals(call, constructor);
                    endpoints.Add(block);
                    break;
                }
                if (statement is Call { EndsNormalFlow: true })
                    return new(ConstructionBlockerKind.Path, statement.Address, Operation(statement), "有路径在构造之前离开方法");
                if (Intervening(allocation, statement, created, transparent) is { } blocker) return blocker;
            }
            if (endpoints.Contains(block)) continue;
            var successors = block.NormalSuccessors.ToArray();
            if (successors.Length == 0)
                return new(ConstructionBlockerKind.Path, block.Start, null, "有路径未执行构造");
            foreach (var next in successors)
            {
                if (next.IsLandingPad || !forward(block, next))
                    return new(ConstructionBlockerKind.Path, next.Start, null, "有路径在构造之前进入异常入口或回边");
                if (visited.Add(next)) pending.Enqueue(next);
            }
        }
        if (!reached) return new(ConstructionBlockerKind.Path, constructor.Address, Operation(constructor), "从分配出发未到达该构造");
        // 禁止从区间外或另一个已完成的构造进入后半段，否则会漏掉分配或重复执行构造。
        var bypassed = visited.FirstOrDefault(b => b != source && b.Predecessors.Any(p => !visited.Contains(p) || endpoints.Contains(p) || p.Handler == b));
        return bypassed is null ? null : new(ConstructionBlockerKind.Path, bypassed.Start, null, "有入边绕过分配或重复进入构造");
    }

    public static ConstructionBlocker? MotionProblem(CodeFunction range, IncomingPlacement arm, Call allocation, Block destination,
        Call constructor, IReadOnlySet<Variable> aliases, IReadOnlyList<Stmt> prefix)
    {
        var block = arm.Predecessor;
        var start = block.Statements.IndexOf(allocation);
        if (start < 0 || start >= arm.Index)
            return new(ConstructionBlockerKind.Path, allocation.Address, null, "分配不在所选入边之前");
        for (var i = start + 1; i < arm.Index; i++)
            if (Intervening(allocation, block.Statements[i], allocation.Defines[0], null) is { } problem) return problem;
        foreach (var statement in prefix)
        {
            if (statement.Inputs().Any(aliases.Contains))
                return new(ConstructionBlockerKind.EarlyUse, statement.Address, Operation(statement), "合流处在构造前读取了分配结果");
            if (Intervening(allocation, statement, allocation.Defines[0], null) is { } problem) return problem;
        }
        return UnwindProblem(range, block, allocation, destination, constructor);
    }

    /// <summary>从合流点移回前驱末尾时，匹配实际插入位置与两条可抛出指令的 LSDA 动作和异常 φ 输入。</summary>
    public static bool CanPlacePair(CodeFunction range, IncomingPlacement arm, Block join, Call allocation, Call constructor)
    {
        var parent = arm.Predecessor;
        if (parent.End <= parent.Start || !range.Contains(parent.Start)) return false;
        var site = arm.Index < parent.Statements.Count ? parent.Statements[arm.Index].Address : parent.End - 1;
        return NativePaths.SameExceptionContext(range, site, allocation.NativeExceptionSite ?? allocation.Address)
            && NativePaths.SameExceptionContext(range, site, constructor.NativeExceptionSite ?? constructor.Address)
            && NativePaths.SameExceptionInputs(parent, join, (left, right) => left == right);
    }

    private static string Operation(Stmt statement) => statement is Call { Op: { } op } ? op.Kind.ToString() : statement.GetType().Name;

    private static ConstructionBlocker? Intervening(Call allocation, Stmt statement, Variable created, Func<Stmt, bool>? transparent)
    {
        if (statement.Inputs().Contains(created))
            return new(ConstructionBlockerKind.EarlyUse, statement.Address, Operation(statement), $"0x{statement.Address:x} 在构造之前使用了分配结果");
        if (statement is Nop) return null;
        // Object::NewAllocSpecific 已完成这个具体实例的布局初始化，只在其正常返回后接受同一类型的重复布局检查。
        if (statement is Call { Op: { Kind: OpKind.InitClass, Operand: TypeRef layout } } init
            && allocation.Op is { Kind: OpKind.NewObject, Operand: TypeRef allocated } && TypeRefs.Representations.Equals(layout, allocated)
            && init.Arguments.All(a => ExprMap.Walk(a).All(RegisterComputation))) return null;
        if (statement is Define d && ExprMap.Walk(d.Value).All(RegisterComputation) || transparent?.Invoke(statement) == true) return null;
        var operation = Operation(statement);
        return new(ConstructionBlockerKind.Operation, statement.Address, operation, $"0x{statement.Address:x} 的 {operation} 阻止移动分配");
    }

    // SSA use 只是先前已取得的位。寄存器间的复制与无异常算术本身没有重新读取来源内存。
    private static bool RegisterComputation(Expr value) => value is Const or Use or Entry or FrameAddress or Symbol
        or Unary or Compare or Ir.Convert or Select or Logical or Not or Extract or Insert or Flags or TestFlags or ConditionalFlags or MergeFlags or ExplicitFlags
        or Binary { Op: not (BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem) };

    public static ConstructionBlocker? UnwindProblem(CodeFunction range, Block source, Call allocation, Block destination, Call constructor,
        Func<Variable, Variable, bool>? equal = null)
    {
        // newobj 同时承载分配（含 OOM / 类初始化）和构造的异常。两端必须有同一异常去向，
        // 相同落地点但不同 LSDA action 也不能合并；中间没有可观察操作才允许移动分配时点。
        if (!NativePaths.SameExceptionContext(range, allocation.NativeExceptionSite ?? allocation.Address, constructor.NativeExceptionSite ?? constructor.Address)
            || !NativePaths.SameExceptionInputs(source, destination, equal ?? ((left, right) => left == right)))
            return new(ConstructionBlockerKind.ExceptionContext, constructor.Address, null, "分配与构造的异常去向不同，不能合并为 newobj");
        return null;
    }
}

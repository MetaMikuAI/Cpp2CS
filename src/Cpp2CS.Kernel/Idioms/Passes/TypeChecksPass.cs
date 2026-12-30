using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

internal static class TypeChecksPass
{
    internal static bool TypeChecks(this IdiomState state)
    {
        var changed = false;
        var reuseChecks = new List<Action>();
        foreach (var head in state.function.Blocks.ToArray())
        {
            if (state.removed.Contains(head) || head.Statements.LastOrDefault() is not Branch branch)
                continue;
            var normal = head.NormalSuccessors.ToArray();
            if (normal.Length != 2 || normal[0] == normal[1])
                continue;
            // 深度比较：Ult(objDepth, typeDepth) 跳到失败一侧（或 Uge 跳到继续一侧）
            if (StripConversionsPass.StripConversions(Fold.Simplify(branch.Condition)) is not Compare { Cond: Cond.Ult or Cond.Uge } depth)
                continue;
            if (Depth(state, depth.Left) is not Load { Width: 8, Address: Binary { Op: BinOp.Add, Right: Const { Value: var objectDepthOffset } } objectDepth } || objectDepthOffset != (ulong)state.facts.RuntimeLayout.ClassTypeHierarchyDepth)
                continue;
            if (DepthOf(state, depth.Right) is not { } type)
                continue;
            var klass = objectDepth.Left;
            var (fail, next) = depth.Cond == Cond.Ult ? (normal[0], normal[1]) : (normal[1], normal[0]);
            if (next.Predecessors.Count != 1 || next.IsLandingPad)
                continue;
            // 继承链比较：*(klass->typeHierarchy + depth*8 - 8) == T
            var pointer = state.defs.Full(klass);
            var hierarchy = Fold.Simplify(new Load(Fold.Simplify(new Binary(BinOp.Add, pointer, Expr.C((ulong)state.facts.RuntimeLayout.ClassTypeHierarchy, 64), 64)), 64));
            bool IsHierarchyTest(Expr e, out bool equal)
            {
                equal = false;
                if (state.defs.Full(e) is not Compare { Cond: Cond.Eq or Cond.Ne } c)
                    return false;
                var (entry, symbol) = c.Right is Symbol ? (c.Left, c.Right) : (c.Right, c.Left);
                equal = c.Cond == Cond.Eq;
                return symbol == type && entry is Load { Width: 64 } entryLoad && TermsPass.Terms(entryLoad.Address).Contains(hierarchy);
            }

            var result = state.Fresh();
            var op = new Call(branch.Address, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new RuntimeOp(OpKind.TypeCheck, type.Value),
                Arguments = [klass],
                Results = [result.Storage],
                Defines = [result],
            };
            var isType = new Compare(Cond.Ne, new Use(result, 64), Expr.C(0, 64));
            var replaced = false;
            Expr? Substitute(Expr e)
            {
                if (e is not Compare || !IsHierarchyTest(e, out var equal))
                    return null;
                replaced = true;
                return equal ? isType : new Not(isType);
            }
            // 形态一：next 以继承链比较分支到成功/失败 → 两块合成一个分支
            if (next.Statements.LastOrDefault() is Branch compare && IsHierarchyTest(compare.Condition, out var equalTaken) && next.Statements.Take(next.Statements.Count - 1).All(s => s is Define or Nop) && next.NormalSuccessors.ToArray() is [var a0, var a1] && a0 != a1 && (a0 == fail || a1 == fail) && (a0 == fail ? a1 : a0).Predecessors.Count == 1)
            {
                var success = a0 == fail ? a1 : a0;
                if ((compare.Target == success.Start) != equalTaken || success.Predecessors.Count != 1)
                    continue;
                // 定义随成功边迁移，同一继承链条件也改用已恢复的类型检查结果。
                var moved = next.Statements.OfType<Define>().Select(s => ExprMap.MapOperands(s, e => ExprMap.Map(e, Substitute))).ToList();
                if (!state.Rewire(head, [op], new Branch(branch.Address, new Compare(Cond.Eq, new Use(result, 64), Expr.C(0, 64)), fail.Start, success.Start), [(fail, head), (success, next)], [next]))
                    continue;
                success.Statements.InsertRange(success.Statements.TakeWhile(s => s is Phi).Count(), moved);
                state.Remove([next]);
            }
            // 形态二：next 中以继承链比较作条件（如 as 的 Select）→ 原位替换为 TypeCheck 的结果（next 中深度检查已通过，两者等价）
            // 形态三：clang 可把无副作用的判断排到两次比较之间；这些判断的另一侧都是失败一侧时，失败提前到深度检查处不改变行为。
            else
            {
                var testing = next.Statements.Any(s => ExprMap.Operands(s).Any(e => ExprMap.Walk(e).Any(x => x is Compare && IsHierarchyTest(x, out _))))
                    ? next : HierarchyBlockAfterPureTests(state, next, fail, head, e => IsHierarchyTest(e, out _));
                if (testing is null)
                    continue;
                for (var i = 0; i < testing.Statements.Count; i++)
                    testing.Statements[i] = ExprMap.MapOperands(testing.Statements[i], e => ExprMap.Map(e, Substitute));
                if (!replaced)
                    continue;
                head.Statements.Insert(head.Statements.Count - 1, op);
                head.Statements[^1] = branch with
                {
                    Condition = depth.Cond == Cond.Ult ? new Not(isType) : isType
                };
            }

            // 同一类继承表不会因字段写入改变；支配区域中的重复比较复用此次检查。比较的要是同一个对象：
            // 同一字段隔着写入再读一次可以是另一个对象，展开之后看不出来，所以沿定义找回去，类指针要从同一个变量读出。
            bool Another(Expr part) => part != klass && (part is Load load && state.defs.Full(load) == pointer
                ? load.Address != (state.RawDefinition(klass) as Load)?.Address
                : part is Use use ? state.RawDefinition(use) is { } value && Another(value) : ExprMap.Children(part).Any(Another));
            // 先识别其余完整检查，避免提前改掉它们的继承链条件而留下孤立深度检查。
            reuseChecks.Add(() =>
            {
                var bypassed = new HashSet<Block>();
                var pending = new Stack<Block>();
                pending.Push(state.function.EntryBlock);
                while (pending.TryPop(out var reachable))
                {
                    if (reachable == head || !bypassed.Add(reachable)) continue;
                    foreach (var successor in reachable.Successors) pending.Push(successor);
                }
                foreach (var block in state.function.Blocks.Where(b => b != head && !state.removed.Contains(b) && !bypassed.Contains(b) && !DepthTested(state, b, type)))
                    for (var i = 0; i < block.Statements.Count; i++)
                        block.Statements[i] = ExprMap.MapOperands(block.Statements[i], e => ExprMap.Map(e, part => part is Compare && Another(part) ? null : Substitute(part)));
            });

            state.Result.Hit(Template.InlineTypeCheck);
            changed = true;
        }

        foreach (var reuse in reuseChecks) reuse();
        return changed;
    }

    /// <summary>对象的层级深度是怎么读出来的。只往寄存器的低字节里写的，读的也只是低字节，旧值不相干。</summary>
    internal static Expr Depth(IdiomState state, Expr depth)
    {
        var value = StripConversionsPass.StripConversions(depth);
        if (state.RawDefinition(value) is not { } defined) return value;
        return StripConversionsPass.StripConversions(defined is Insert { Low: 0, Value: var low } && value.Width <= low.Width ? low : defined);
    }

    /// <summary>读的是哪个类的层级深度。</summary>
    internal static Symbol? DepthOf(IdiomState state, Expr depth) => StripConversionsPass.StripConversions(state.defs.Full(depth)) is Load { Width: 8, Address: Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class } type, Right: Const { Value: var offset } } }
        && offset == (ulong)state.facts.RuntimeLayout.ClassTypeHierarchyDepth ? type : null;

    /// <summary>
    /// 到达 block 之前刚比过这个类的层级深度：这里的继承链比较是一次还没有认出来的检查的后一半（两半各自抛出，要等抛出归一之后才认）。
    /// 先把它换掉，前一半就再也认不出来。
    /// </summary>
    private static bool DepthTested(IdiomState state, Block block, Symbol type)
    {
        bool Tests(Stmt? statement) => statement switch { Branch branch => branch.Condition, Call { Op.Kind: OpKind.ThrowIf, Arguments: [var condition] } => condition, _ => null } is { } tested
            && StripConversionsPass.StripConversions(Fold.Simplify(tested)) is Compare { Cond: Cond.Ult or Cond.Uge } depth && DepthOf(state, depth.Right) == type;
        if (block.Statements.Any(Tests)) return true;
        for (var steps = 0; steps < 4 && block.Predecessors is [var previous] && previous != block; steps++, block = previous)
            if (previous.Statements.Any(Tests)) return true;
        return false;
    }

    /// <summary>
    /// 从 start 起沿单前驱的后继找到以继承链比较分支的块。途中的块只有不读内存的定义和不读内存的条件，另一侧都进入 fail；
    /// fail 的 φ 在这些边与深度检查的边上取相同的值，否则提前失败会改变合流值。
    /// </summary>
    private static Block? HierarchyBlockAfterPureTests(IdiomState state, Block start, Block fail, Block head, Func<Expr, bool> isHierarchyTest)
    {
        const int MaxTests = 4;
        static bool Pure(Expr e) => !ExprMap.Walk(e).Any(x => x is Load);
        var edges = new List<Block>();
        var current = start;
        for (var step = 0; step <= MaxTests; step++)
        {
            if (current.Statements.LastOrDefault() is not Branch test || current.NormalSuccessors.ToArray() is not [var a, var b] || a == b || a != fail && b != fail)
                return null;
            edges.Add(current);
            if (isHierarchyTest(test.Condition)) return SameFailureValues(state, fail, head, edges) ? current : null;
            if (!Pure(test.Condition) || !current.Statements.SkipLast(1).All(s => s is Nop || s is Define define && Pure(define.Value))) return null;
            current = a == fail ? b : a;
            if (current.Predecessors.Count != 1 || current.IsLandingPad || current.Handler != start.Handler) return null;
        }
        return null;
    }

    private static bool SameFailureValues(IdiomState state, Block fail, Block head, IReadOnlyList<Block> edges)
    {
        // 相等判断成立的一侧，clang 会把值换成比较的常量（GVN）；沿这条边两者相同，换回被比较的值。
        Expr Value(Phi phi, Block edge)
        {
            var value = state.defs.Expand(new Use(phi.Sources[fail.Predecessors.IndexOf(edge)], phi.Target.Width));
            return edge.Statements.LastOrDefault() is Branch { Condition: var condition } test
                && Fold.Simplify(condition) is Compare { Cond: Cond.Eq or Cond.Ne, Left: Use compared, Right: Const constant } comparison
                && (comparison.Cond == Cond.Eq ? test.Target : test.Fallthrough) == fail.Start && value == constant
                ? state.defs.Expand(compared) : value;
        }
        foreach (var phi in fail.Statements.TakeWhile(s => s is Phi).Cast<Phi>())
            if (edges.Any(edge => Value(phi, edge) != Value(phi, head))) return false;
        return true;
    }
}

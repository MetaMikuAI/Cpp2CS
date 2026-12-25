using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Idioms;

/// <summary>
/// 完整臂：生成代码写的是 if (!就绪) 准备(); 其余。clang 会把“其余”的一部分复制到两臂，或让快路径复用守卫之前读到的值，
/// 但没就绪的一臂总是从头做完整件事。准备操作幂等，也不看标志的旧值，已经就绪时走这一臂结果相同，
/// 所以删去快路径那条边就是还原，不必证明两臂相同。
/// 要证明的只有两条：条件代入“就绪”与“没就绪”时走向相反；从完整臂入口到准备操作之间没有可观察的效果，也没有别的出口。
/// </summary>
internal static class CompleteArm
{
    internal enum Operation { Metadata, ClassConstructor, ClassLayout, MethodRgctx, NativeResolve }

    /// <summary>标志的写法：就绪时的取值、标志属于谁（元数据是标志字节的地址，其余是类或方法的表达式）。没就绪时的取值不写就是 0。</summary>
    private sealed record Shape(Operation Kind, ulong Ready, Func<IdiomState, Expr, Load, Expr?> Subject, Func<RuntimeStructLayout, ulong>? Pending = null);

    private static readonly Shape[] Shapes =
    [
        // s_Il2CppMethodInitialized
        new(Operation.Metadata, 1, (state, _, flag) => flag is { Width: 8, Address: Const at } && state.owner.guardSections.Any(s => s.Contains(at.Value)) ? at : null),
        // il2cpp_codegen_runtime_class_init_inline 的 cctor_finished_or_no_cctor
        new(Operation.ClassConstructor, 1, (state, _, flag) => flag.Width == 32 ? Owner(flag, state.facts.RuntimeLayout.ClassCctorFinishedOrNoCctor) : null),
        // 较早的版本先看 has_cctor，再看 cctor_finished。没有静态构造函数也算就绪；里面一层换成初始化之后，外面这一层直接到达它。
        new(Operation.ClassConstructor, 0, (state, _, flag) => state.facts.RuntimeLayout is { ClassInitTestsHasCctor: 1 } layout && flag.Width == 8 ? Owner(flag, layout.ClassHasCctor) : null,
            layout => (ulong)layout.ClassHasCctorMask),
        // InitializedTypeInfo 的 initialized_and_no_error 位
        new(Operation.ClassLayout, 1, (state, condition, flag) => IsBitTest(condition, flag) ? Owner(flag, state.facts.RuntimeLayout.ClassBitflags1) : null),
        // il2cpp_rgctx_is_initialized：指针不为空
        new(Operation.MethodRgctx, 0x1000, (state, _, flag) => flag.Width == 64 ? Owner(flag, state.facts.RuntimeLayout.MethodRgctxData) : null),
        // 内部调用与 P/Invoke 的函数指针缓存槽：指针不为空
        new(Operation.NativeResolve, 0x1000, (state, _, flag) => flag is { Width: 64, Address: Const at } && state.owner.guardSections.Any(s => s.Contains(at.Value)) ? at : null),
    ];

    private static Expr? Owner(Load flag, int field) => SplitPass.Split(flag.Address) is var (root, offset) && offset == (ulong)field && root is not Const ? root : null;

    /// <param name="Reached">准备操作：初始化调用，元数据守卫是最后写标志的语句。</param>
    /// <param name="Metadata">到达之前经过的元数据初始化；方法 RGCTX 的守卫里也会有。调用已换成标记时为 null。</param>
    internal sealed record Arm(Operation Kind, Expr Subject, Block Head, Block Complete, Block Fast, Block Block, Stmt Reached, IReadOnlyList<(Block Block, Call? Call, ulong Slot)> Metadata);

    /// <summary>条件只测 8 或 16 位读取的最低位；其他位仍属于原生布局。</summary>
    private static bool IsBitTest(Expr condition, Load load)
    {
        static Expr Low(Expr value) => value switch
        {
            Ir.Convert c => Low(c.Operand),
            Extract { Low: 0 } e => Low(e.Operand),
            _ => value,
        };
        return load.Width is 8 or 16 && condition is Compare { Cond: Cond.Eq or Cond.Ne, Right: Const { Value: 0 }, Left: Binary { Op: BinOp.And } mask }
            && (mask.Right is Const { Value: 1 } && Low(mask.Left) == load || mask.Left is Const { Value: 1 } && Low(mask.Right) == load);
    }

    /// <summary>前面的守卫已经初始化之后，标志位的条件是常量：去掉走不到的一侧。</summary>
    private static bool Settled(IdiomState state, Block head)
    {
        if (head.Statements.LastOrDefault() is not Branch branch || head.NormalSuccessors.ToArray() is not [var taken, var fallthrough] || taken == fallthrough
            || state.defs.Pure(branch.Condition) is not Const condition) return false;
        var (kept, unreachable) = condition.Value != 0 ? (taken, fallthrough) : (fallthrough, taken);
        head.Statements[^1] = new Jump(branch.Address, kept.Start);
        MachineFunction.RemoveEdge(head, unreachable);
        return true;
    }

    /// <summary>找出全部守卫并只留完整臂。</summary>
    internal static bool CompleteArms(this IdiomState state)
    {
        DominatingEqualities? known = null;
        var computed = false;
        DominatingEqualities? Equalities()
        {
            if (!computed) (computed, known) = (true, state.removed.Count == 0 ? DominatingEqualities.TryCreate(state.function) : null);
            return known;
        }
        var changed = false;
        foreach (var head in state.function.Blocks)
        {
            if (state.removed.Contains(head)) continue;
            if (Settled(state, head))
            {
                (computed, changed) = (false, true);
                continue;
            }
            var arm = Find(state, head, Equalities, out var reason);
            if (reason is not null) state.Reject("complete-arm", head.Statements[^1].Address, reason);
            if (arm is null) continue;
            Commit(state, arm);
            // 删边之后支配关系变了。
            (computed, changed) = (false, true);
        }
        return changed;
    }

    private static void Commit(IdiomState state, Arm arm)
    {
        var branch = (Branch)arm.Head.Statements[^1];
        arm.Head.Statements[^1] = new Jump(branch.Address, arm.Complete.Start);
        MachineFunction.RemoveEdge(arm.Head, arm.Fast);
        foreach (var (block, call, slot) in arm.Metadata)
        {
            state.Result.InitializedSlots.Add(slot);
            if (call is null) continue;
            // 返回值就是槽的内容，有人用时留给 Calls 换成槽符号；只是残留在寄存器里时换成未定义值，带着它的调用仍有定义可引用。
            if (call.Defines.Any(result => state.Used(result))) continue;
            var position = block.Statements.IndexOf(call);
            block.Statements[position] = new Nop(call.Address, "InitMetadata") { Slots = [slot] };
            block.Statements.InsertRange(position + 1, call.Defines.Where(result => result is not null).Select(result => new Define(call.Address, result, new Unknown("初始化的返回值没有定义", result.Width, UnknownKind.Clobbered))));
        }
        var at = arm.Block.Statements.IndexOf(arm.Reached);
        if (arm.Reached is Call prepare)
        {
            if (prepare.Op is null)
            {
                arm.Block.Statements[at] = new Call(prepare.Address, prepare.Kind, prepare.Target)
                {
                    Op = new RuntimeOp(Preparation(arm.Kind).Op, arm.Subject is Symbol { Kind: SymbolKind.Class } type ? type.Value : null), Arguments = [prepare.Arguments[0]],
                };
                // 类布局与方法 RGCTX 的初始化返回它的实参。
                if (prepare.Defines is [{ } result, ..]) arm.Block.Statements.Insert(at + 1, new Define(prepare.Address, result, prepare.Arguments[0]));
            }
        }
        else if (arm.Kind == Operation.Metadata)
        {
            var flag = ((Const)arm.Subject).Value;
            arm.Block.Statements[at] = new Nop(arm.Reached.Address, "MetadataInitGuard") { Guard = flag };
            state.Result.GuardSlots[flag] = [.. state.Result.GuardSlots.GetValueOrDefault(flag, []).Union(arm.Metadata.Select(m => m.Slot)).Order()];
            state.Result.MetadataGuardBranches.Add(branch.Address);
        }
        Straighten(state, arm.Head, arm.Fast);
        // 解析缓存留给 ExternCalls 折成对方法的直接调用时再算命中。
        if (arm.Kind != Operation.NativeResolve) state.Result.Hit(arm.Kind switch
        {
            Operation.Metadata => Template.MetadataInitGuard,
            Operation.ClassConstructor => Template.ClassConstructorGuard,
            Operation.ClassLayout => Template.InitClassGuard,
            _ => Template.MethodRgctxGuard,
        });
    }

    /// <summary>初始化只从守卫进入、做完就回到快路径所在的块时，并回守卫所在的块。两臂各有一份其余代码时不并：那里是其余代码的开头。</summary>
    private static void Straighten(IdiomState state, Block head, Block fast)
    {
        var last = head;
        while (last.Successors is [var next] && next != fast)
        {
            if (next.Predecessors.Count != 1 || next == head) return;
            last = next;
        }
        if (last.Successors.Count != 1) return;
        while (head.Successors is [var next] && next != fast && next.Predecessors.Count == 1 && !next.IsLandingPad && next.Handler is null && head.Handler is null)
        {
            // 顺次落入下一块的块末尾没有跳转语句。
            if (head.Statements.LastOrDefault() is Jump) head.Statements.RemoveAt(head.Statements.Count - 1);
            head.Statements.AddRange(next.Statements.Select(s => s is Phi phi ? new Define(phi.Address, phi.Target, new Use(phi.Sources[0], phi.Target.Width)) : s));
            head.Successors.Clear();
            foreach (var onward in next.Successors)
            {
                onward.Predecessors[onward.Predecessors.IndexOf(next)] = head;
                head.Successors.Add(onward);
            }
            head.End = next.End;
            next.Statements.Clear();
            next.Predecessors.Clear();
            next.Successors.Clear();
            state.removed.Add(next);
        }
    }

    /// <summary>块末分支是守卫时给出完整臂；条件是守卫而证明不成立时给出原因。</summary>
    internal static Arm? Find(IdiomState state, Block head, Func<DominatingEqualities?> equalities, out string? reason)
    {
        reason = null;
        if (head.Statements.LastOrDefault() is not Branch branch || head.NormalSuccessors.ToArray() is not [var taken, var fallthrough] || taken == fallthrough) return null;
        var known = new List<(Block From, bool Taken)>();
        if (Recognize(state, head, branch, equalities, known) is not var (shape, subject, side)) return null;
        var (complete, fast) = side == 0 ? (taken, fallthrough) : (fallthrough, taken);
        var arm = Reach(state, shape.Kind, subject, head, complete, fast, equalities, out reason);
        // 类、MethodInfo 与指针的判空只按位置认，普通字段也会落在同一位置：函数里没有对应的准备操作就不是守卫，不记拒绝。
        if (arm is null && shape.Kind != Operation.Metadata && !state.All.OfType<Call>().Any(c => shape.Kind == Operation.NativeResolve
            ? c is { Op: null, Kind: CallKind.Direct } && ExternCallsPass.Resolves(state, c, ((Const)subject).Value) : Prepares(state, shape.Kind, subject, c))) reason = null;
        if (arm is null) return null;
        // 类构造运行静态构造函数：标志已知、直接跳过的入边，之前必须确实做过同一个类的初始化，否则会多触发一次。
        if (arm.Kind == Operation.ClassConstructor && known.Any(edge => (edge.Taken ? taken : fallthrough) == fast && !Prepared(state, arm, edge.From))) reason = "有一条入边跳过初始化，之前却没有做过";
        else if (Contradicts(state, arm.Head, arm.Fast, arm.Block, arm.Block.Statements.IndexOf(arm.Reached) + 1)) reason = "两臂到汇合处的写入、调用或常量不同";
        return reason is null ? arm : null;
    }

    /// <summary>从入口到这里的每条路都正常做完过同一个初始化；守卫自己删去快路径之后，经过它的路也算。抛出时没有做完。</summary>
    private static bool Prepared(IdiomState state, Arm arm, Block at)
    {
        bool Done(Block block) => block == arm.Block || block.Statements.OfType<Call>().Any(c => Prepares(state, arm.Kind, arm.Subject, c));
        var without = new HashSet<Block>();
        for (var pending = new Stack<Block>([state.function.EntryBlock]); pending.TryPop(out var block);)
            if (without.Add(block))
                foreach (var next in block.Successors)
                    if (next == block.Handler || !Done(block) && !(block == arm.Head && next == arm.Fast)) pending.Push(next);
        return !without.Contains(at) || Done(at);
    }

    /// <summary>
    /// 两臂是同一段其余代码的两份。都直线走到同一处或都走到函数结束时，这之间的效果一样多，对应的调用、返回和合流的值也相同；
    /// 对不上说明这不是生成代码的守卫。遇到分支就不再往下比：那里只是还没走到汇合处，不是矛盾。
    /// </summary>
    /// <param name="block">完整臂从这个块的第 index 条语句起是其余代码。</param>
    internal static bool Contradicts(IdiomState state, Block head, Block fast, Block block, int index)
    {
        var (skipped, complete) = (Line(state, head, fast, 0), Line(state, head, block, index));
        var join = skipped.Passed.Keys.FirstOrDefault(complete.Passed.ContainsKey);
        if (join is null && !(skipped.Ends && complete.Ends)) return false;
        var (a, b) = join is null ? (skipped.Effects, complete.Effects) : (skipped.Effects[..skipped.Passed[join].Effects], complete.Effects[..complete.Passed[join].Effects]);
        bool Unlike(Expr x, Expr y) => Differs(state, state.defs.Full(x), state.defs.Full(y));
        // 初始化本身是尾调用时，那一臂没有单独的返回语句。
        if (a.Count(s => s is not Return) != b.Count(s => s is not Return) || a.OfType<Call>().Zip(b.OfType<Call>()).Any(p => Unlike(p.First.Target, p.Second.Target) || Passed(p.First).Any(x => Passed(p.Second).Any(y => x.Register == y.Register && Unlike(x.Value, y.Value))))
            || a.OfType<Return>().Zip(b.OfType<Return>()).Any(p => p.First.Pieces.Zip(p.Second.Pieces).Any(v => v.First.Offset == v.Second.Offset && Unlike(v.First.Value, v.Second.Value)))) return true;
        if (join is null) return false;
        var (from, to) = (join.Predecessors.IndexOf(skipped.Passed[join].From), join.Predecessors.IndexOf(complete.Passed[join].From));
        return from >= 0 && to >= 0 && join.Statements.OfType<Phi>().Any(p => Unlike(new Use(p.Sources[from], p.Target.Width), new Use(p.Sources[to], p.Target.Width)) && state.Used(p.Target));

        // 传实参的整数寄存器；没有写过的只是残值，展开后不会给出确定的值。
        IEnumerable<(Storage Register, Expr Value)> Passed(Call call) => call.Sources.Zip(call.Arguments.Skip(call.Arguments.Length - call.Sources.Length))
            .Where(p => state.facts.Abi.Convention.IntegerArguments.Contains(p.First) && !call.Residual.Contains(p.First));
    }

    /// <summary>
    /// 两个展开到底的式子一定不是同一个值：只差一个常量，或者只有一处不同，那里用的是函数的两个入参。
    /// 函数往其中一个读取的地址写过时说不准：this.b = this.a 之后，一边直接用写入的值，另一边重新读 this.b，是同一个值。
    /// </summary>
    internal static bool Differs(IdiomState state, Expr x, Expr y)
    {
        if (x.Width != y.Width) return false;
        if (x is Load a && y is Load b) return Differs(state, a.Address, b.Address) && !state.All.OfType<Store>().Any(s => state.defs.Full(s.Target) is var written && (written == a.Address || written == b.Address));
        if (x is Use u && y is Use v) return u != v && u.Variable is { Version: 0, Storage.Bank: Bank.Gpr or Bank.Vec } && v.Variable is { Version: 0, Storage.Bank: Bank.Gpr or Bank.Vec };
        var (left, right) = (InterfaceLookups.Linear(x), InterfaceLookups.Linear(y));
        return (left.Terms.Except(right.Terms).ToArray(), right.Terms.Except(left.Terms).ToArray()) switch
        {
            ([], []) => left.Constant != right.Constant,
            ([var one], [var other]) => one.Value == other.Value && (one.Key, other.Key) is (Load, Load) or (Use, Use) && Differs(state, one.Key, other.Key),
            _ => false,
        };
    }

    /// <summary>直线走过的各块（到它之前经过几次效果，从哪一块进入）、经过的效果，以及是否一直走到函数结束。</summary>
    private static (Dictionary<Block, (int Effects, Block From)> Passed, List<Stmt> Effects, bool Ends) Line(IdiomState state, Block from, Block start, int index)
    {
        // 只放过认识的无效果语句：带内存序的访问、屏障、陷阱和不认识的指令都算效果。
        bool Silent(Stmt statement) => statement is Phi or Nop or Jump or Branch or Store { Target: FrameAddress { Offset: < 0 } }
            || statement is Define define && !ExprMap.Walk(define.Value).Any(e => e is Intrinsic)
            || statement is Call { Op: null } call && state.owner.HelperOf(call)?.Kind is HelperKind.InitMetadata;
        var passed = new Dictionary<Block, (int, Block)>();
        var effects = new List<Stmt>();
        for (var current = start; passed.TryAdd(current, (effects.Count, from));)
        {
            effects.AddRange(current.Statements.Skip(index).Where(s => !Silent(s)));
            if (current.NormalSuccessors.ToArray() is not [var next]) return (passed, effects, !current.NormalSuccessors.Any());
            (from, current, index) = (current, next, 0);
        }
        return (passed, effects, false);
    }

    /// <summary>
    /// 条件只由一个标志决定，而且就绪与没就绪走向相反。标志可以在各前驱分别读取：每条入边都要认出同一个标志，
    /// 或者已经是常量（循环的回边上标志已知为 1），记在 known 里——准备操作没有可观察的效果时，走哪一侧完整臂都成立。
    /// 合流与分支之间可以隔着别的块，也可以隔着别的合流：合流的值到分支处没有变。
    /// </summary>
    private static (Shape Shape, Expr Subject, int Incomplete)? Recognize(IdiomState state, Block head, Branch branch, Func<DominatingEqualities?> equalities, List<(Block From, bool Taken)> known)
    {
        var condition = state.defs.Expand(branch.Condition);
        if (Match(state, branch.Condition) is { } direct) return direct;
        // 编译器常用已知为 0 或 1 的寄存器代替立即数：代入支配边上已知的常量再认一次。
        if (TopLoadsPass.TopLoads(condition).Any(flag => Shapes.Any(s => s.Kind != Operation.ClassLayout && s.Subject(state, condition, flag) is not null))
            && equalities() is { } facts && Match(state, facts.Substitute(branch.Condition, head)) is { } substituted) return substituted;
        if (!state.defs.Intact(branch.Condition, condition)) return null;
        var used = ExprMap.Walk(condition).OfType<Use>().Select(u => u.Variable).ToHashSet();
        // 只用到一处合流的值时直接去那里，到分支的每条路都要经过它；用到几处时，沿唯一的来路往回找最近的一处，其余的在它之前。
        var joins = used.Select(state.defs.Join).OfType<Block>().Distinct().ToArray();
        if (joins.Length == 0) return null;
        var merge = joins is [var only] && Through(only, head) ? only : head;
        for (var passed = new HashSet<Block>(); !joins.Contains(merge); merge = merge.Predecessors[0])
            if (!passed.Add(merge) || merge.Predecessors.Count != 1 || merge.IsLandingPad) return null;
        var phis = merge.Statements.OfType<Phi>().Where(p => p.Sources.Length == merge.Predecessors.Count).ToDictionary(p => p.Target);
        if (!used.Any(phis.ContainsKey)) return null;
        (Shape, Expr, int)? common = null;
        for (var edge = 0; edge < merge.Predecessors.Count; edge++)
        {
            var arriving = ExprMap.Map(condition, part => part is Use use && phis.TryGetValue(use.Variable, out var phi) ? new Use(phi.Sources[edge], use.Width) : null);
            if (state.defs.Pure(arriving) is Const settled)
            {
                known.Add((merge.Predecessors[edge], settled.Value != 0));
                continue;
            }
            var incoming = Match(state, arriving);
            if (incoming is null || common is not null && incoming != common) return null;
            common = incoming;
        }
        return common;
    }

    /// <summary>从入口到 to 的每条路都经过 by。</summary>
    private static bool Through(Block by, Block to)
    {
        var seen = new HashSet<Block> { by };
        for (var pending = new Stack<Block>([to]); pending.TryPop(out var block);)
            if (seen.Add(block))
            {
                if (block.Predecessors.Count == 0) return false;
                foreach (var previous in block.Predecessors) pending.Push(previous);
            }
        return true;
    }

    private static (Shape Shape, Expr Subject, int Incomplete)? Match(IdiomState state, Expr tested)
    {
        var condition = state.defs.Expand(tested);
        // 除标志之外还读了别的内存，展开后互相抵消，条件就不只由标志决定。
        if (TopLoadsPass.TopLoads(condition).Distinct().ToArray() is not [var flag] || !state.defs.Intact(tested, condition)) return null;
        foreach (var shape in Shapes)
            if (shape.Subject(state, condition, flag) is { } subject
                && DirectionPass.Direction(condition, ReplacePass.Replace(flag, shape.Pending?.Invoke(state.facts.RuntimeLayout) ?? 0)) is { } incomplete
                && DirectionPass.Direction(condition, ReplacePass.Replace(flag, shape.Ready)) == 1 - incomplete)
                return (shape, subject, incomplete);
        return null;
    }

    private static Arm? Reach(IdiomState state, Operation kind, Expr subject, Block head, Block complete, Block fast, Func<DominatingEqualities?> equalities, out string? reason)
    {
        reason = null;
        if (kind == Operation.Metadata && !OnlySetToOne(state, ((Const)subject).Value, equalities)) { reason = "标志还写过 1 以外的值"; return null; }
        var metadata = new List<(Block, Call?, ulong)>();
        var assigned = new Dictionary<Variable, Expr>();
        Call? resolver = null;
        var visited = new HashSet<Block> { head };
        for (var block = complete; ;)
        {
            if (block == fast) { reason = "到汇合处还没有准备操作"; return null; }
            // 没有异常边只说明块里没有抛出点，不说明它在 try 外：两处都有异常边且去向不同才算跨区域。
            if (!visited.Add(block) || block.IsLandingPad || block.Handler is not null && head.Handler is not null && block.Handler != head.Handler)
            { reason = "路径含异常边或环"; return null; }
            foreach (var statement in block.Statements)
            {
                switch (statement)
                {
                    // 几个守卫共用一段初始化时，前一个已经把写标志换成了标记。
                    case Nop { Guard: { } marked } when kind == Operation.Metadata && marked == ((Const)subject).Value:
                        return new(kind, subject, head, complete, fast, block, statement, metadata);
                    // 守卫认出来之前，初始化调用已按槽符号处理过。
                    case Nop { Slots: [_, ..] slots }:
                        metadata.AddRange(slots.Select(slot => (block, (Call?)null, slot)));
                        continue;
                    case Phi or Nop or Jump:
                        continue;
                    case Define define when !ExprMap.Walk(define.Value).Any(e => e is Intrinsic):
                        assigned[define.Target] = define.Value;
                        continue;
                    case Store { Target: FrameAddress { Offset: < 0 } }:
                        continue;
                    case Call { Op: null, Kind: CallKind.Direct, Defines: [{ }, ..] } resolve when kind == Operation.NativeResolve && resolver is null
                        && ExternCallsPass.Resolves(state, resolve, ((Const)subject).Value):
                        resolver = resolve;
                        continue;
                    case Store { Target: Const target, Value.Width: 64 } fill when resolver is not null && target == subject && state.defs.Expand(fill.Value) == new Use(resolver.Defines[0], 64):
                        return new(kind, subject, head, complete, fast, block, fill, metadata);
                    case Store { Target: Const target } set when kind == Operation.Metadata && target == subject && IsOne(state, set, block, assigned, equalities):
                        // 同一标志的前一个守卫已经处理过时，这里的初始化调用可能已被清理；两者都没有就只是一个普通字节。
                        if (metadata.Count == 0 && !state.Result.GuardSlots.ContainsKey(((Const)subject).Value)) { reason = "写标志之前没有元数据初始化"; return null; }
                        return new(kind, subject, head, complete, fast, block, set, metadata);
                    case Call call when state.owner.HelperOf(call)?.Kind == HelperKind.InitMetadata && call.Arguments.FirstOrDefault() is { } slot
                        && state.defs.Expand(slot) is Const address && state.facts.Usages.At(address.Value) is not null:
                        metadata.Add((block, call, address.Value));
                        continue;
                    case Call call when Prepares(state, kind, subject, call):
                        return new(kind, subject, head, complete, fast, block, call, metadata);
                    default:
                        reason = $"到准备操作之前有其他语句 0x{statement.Address:x}";
                        return null;
                }
            }
            if (block.NormalSuccessors.ToArray() is not [var next]) { reason = "到准备操作之前有别的出口"; return null; }
            block = next;
        }
    }

    /// <summary>对标志所属的那个类或方法做准备；已经认出类型的操作按类型比。</summary>
    private static bool Prepares(IdiomState state, Operation kind, Expr subject, Call call) => kind is not (Operation.Metadata or Operation.NativeResolve)
        && (call.Op is { } known ? known.Kind == Preparation(kind).Op : state.owner.HelperOf(call)?.Kind == Preparation(kind).Helper)
        && (call.Op?.Operand is TypeRef type && subject is Symbol { Kind: SymbolKind.Class, Value: TypeRef owner } ? type.Equals(owner)
            : call.Arguments.FirstOrDefault() is { } argument && state.defs.Expand(argument) == subject);

    private static (HelperKind Helper, OpKind Op) Preparation(Operation kind) => kind switch
    {
        Operation.ClassConstructor => (HelperKind.ClassInit, OpKind.RunClassConstructor),
        Operation.ClassLayout => (HelperKind.InitializedTypeInfo, OpKind.InitClass),
        _ => (HelperKind.InitMethodRgctx, OpKind.InitMethodRgctx),
    };

    /// <summary>写入标志的是 1；寄存器分配可能复用路径条件下已知为 1 的寄存器，它在这一臂上没有另外赋值才算。</summary>
    private static bool IsOne(IdiomState state, Store set, Block block, Dictionary<Variable, Expr> assigned, Func<DominatingEqualities?> equalities) => set.Value.Width == 8
        && (state.defs.Pure(set.Value) is Const { Value: 1 }
            || equalities() is { } known && !known.TouchesOverwritten(set.Value, assigned) && known.Substitute(set.Value, block) is Const { Value: 1 });

    /// <summary>生成代码只把初始化标志写成 1。写过别的值的是普通字节。</summary>
    private static bool OnlySetToOne(IdiomState state, ulong flag, Func<DominatingEqualities?> equalities) => state.function.Blocks.Where(b => !state.removed.Contains(b))
        .All(b => b.Statements.OfType<Store>().All(s => s.Target is not Const target || target.Value != flag || IsOne(state, s, b, [], equalities)));
}

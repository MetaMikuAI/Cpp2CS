using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Runtime;

namespace Cpp2CS.Idioms;

/// <summary>
/// 幂等初始化守卫：if (!flag) init(); 之后 clang 可把后续计算复制到两臂，并让快路径复用守卫之前读到的值。
/// 快路径上初始化已经完成，在其开头补上 init 也不改变行为，所以两臂的差别只在写法：
/// 把两臂的写入、合流值或出口分支归一到“守卫处的内存内容”后逐项比较，相同时只保留初始化一臂。
/// 类构造、类布局与方法元数据的守卫共用这一证明；证明不成立时保留原分支并记录原因。
/// </summary>
internal static class OnceGuardsPass
{
    private enum Kind { Metadata, ClassConstructor, ClassLayout }
    private sealed record Guard(Kind Kind, Block Initialize, Block Skip, TypeRef? Type, ulong Flag);

    /// <summary>
    /// il2cpp-codegen-il2cpp.h 的 il2cpp_codegen_runtime_class_init_inline。
    /// 栈提升后私有溢出变成 SSA 传值，才能比较守卫两臂。每次成功都消去一个条件分支。
    /// </summary>
    internal static bool AfterPromotion(MachineFunction function, MethodRef method, IdiomRewriter rewriter)
    {
        if (method.Method.Name == ".cctor" || !function.Blocks.Any(b =>
            b.Statements.Any(s => s is Call { Op.Kind: OpKind.RunClassConstructor }))) return false;
        return new IdiomState(rewriter, function) { self = method }.OnceGuards(promoted: true);
    }

    /// <summary>折叠一个守卫；调用方在清理后继续寻找下一个。</summary>
    internal static bool OnceGuards(this IdiomState state, bool promoted = false)
    {
        DominatingEqualities? equalities = null;
        var equalitiesComputed = false;
        DominatingEqualities? GetEqualities()
        {
            if (!equalitiesComputed)
            {
                equalitiesComputed = true;
                equalities = state.removed.Count == 0 ? DominatingEqualities.TryCreate(state.function) : null;
            }
            return equalities;
        }

        foreach (var head in state.function.Blocks)
        {
            if (state.removed.Contains(head) || head.Statements.LastOrDefault() is not Branch branch) continue;
            var condition = state.defs.Expand(branch.Condition);
            var guard = promoted ? ConstructorGuard(state, head, condition, GetEqualities) : Recognize(state, head, condition, branch.Condition, GetEqualities);
            if (guard is null) continue;
            var proof = new Proof(state, head, guard, GetEqualities);
            if (!proof.Holds(out var reason))
            {
                state.Reject($"once.{guard.Kind}", branch.Address, reason);
                continue;
            }
            if (guard.Kind == Kind.Metadata) proof.CommitMetadata(branch);
            head.Statements[^1] = new Jump(branch.Address, guard.Initialize.Start);
            MachineFunction.RemoveEdge(head, guard.Skip);
            return true;
        }
        return false;
    }

    // 标志可能在各前驱分别读取。只对守卫条件逐边代入，不能把可变标志登记为不可变元数据。
    private static Guard? ConstructorGuard(IdiomState state, Block head, Expr condition, Func<DominatingEqualities?> getEqualities)
    {
        var phis = head.Statements.OfType<Phi>().ToDictionary(p => p.Target);
        Guard? common = null;
        for (var edge = 0; edge < Math.Max(1, head.Predecessors.Count); edge++)
        {
            var incoming = ExprMap.Map(condition, part => part is Use use && phis.TryGetValue(use.Variable, out var phi)
                && phi.Sources.Length == head.Predecessors.Count && edge < phi.Sources.Length
                ? new Use(phi.Sources[edge], use.Width) : null);
            if (Recognize(state, head, state.defs.Expand(incoming), null, getEqualities) is not { Kind: Kind.ClassConstructor } guard
                || common is not null && guard != common) return null;
            common = guard;
        }
        return common;
    }

    private static Guard? Recognize(IdiomState state, Block head, Expr condition, Expr? rawCondition, Func<DominatingEqualities?> getEqualities)
    {
        if (head.NormalSuccessors.ToArray() is not [var first, var second]) return null;
        if (TopLoadsPass.TopLoads(condition).Distinct().ToArray() is not [var flag]) return null;
        var effective = SubstituteKnownZeroOperand(state, head, condition, rawCondition, flag, getEqualities);
        var side = DirectionPass.Direction(effective, ReplacePass.Replace(flag, 0));
        if (side is not (0 or 1) || DirectionPass.Direction(effective, ReplacePass.Replace(flag, 1)) != 1 - side) return null;
        var (initialize, skip) = side == 0 ? (first, second) : (second, first);
        switch (flag)
        {
            case { Width: 8, Address: Const address } when state.owner.guardSections.Any(s => s.Contains(address.Value)):
                return new(Kind.Metadata, initialize, skip, null, address.Value);
            case { Width: 32, Address: Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class, Value: TypeRef type }, Right: Const { Value: var cctorFinishedOffset } } }
                when cctorFinishedOffset == (ulong)state.facts.RuntimeLayout.ClassCctorFinishedOrNoCctor:
                // 类自身的静态构造中，标志位的含义不同。
                return state.self?.Method.Name == ".cctor" ? null : new(Kind.ClassConstructor, initialize, skip, type, 0);
            case { Width: 8 or 16, Address: Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class, Value: TypeRef type }, Right: Const { Value: var bitflagsOffset } } }
                when bitflagsOffset == (ulong)state.facts.RuntimeLayout.ClassBitflags1 && ClassInitializationFlags.IsBitTest(condition, flag):
                return new(Kind.ClassLayout, initialize, skip, type, 0);
            default:
                return null;
        }
    }

    private static Expr SubstituteKnownZeroOperand(IdiomState state, Block head, Expr condition, Expr? rawCondition, Load flag, Func<DominatingEqualities?> getEqualities)
    {
        var isCandidateFlag = flag is { Width: 8, Address: Const address } && state.owner.guardSections.Any(s => s.Contains(address.Value))
            || flag is { Width: 32, Address: Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class }, Right: Const { Value: var offset } } }
                && offset == (ulong)state.facts.RuntimeLayout.ClassCctorFinishedOrNoCctor;
        if (!isCandidateFlag) return condition;
        var directSide = DirectionPass.Direction(condition, ReplacePass.Replace(flag, 0));
        if (directSide is 0 or 1 && DirectionPass.Direction(condition, ReplacePass.Replace(flag, 1)) == 1 - directSide) return condition;

        static (int Nots, Compare? Compare) PeelCompare(Expr expr)
        {
            var nots = 0;
            while (expr is Not not) { expr = not.Operand; nots++; }
            return (nots, expr as Compare);
        }
        static Expr WrapNots(Expr expr, int nots)
        {
            for (var i = 0; i < nots; i++) expr = new Not(expr);
            return expr;
        }

        var (nots, compare) = PeelCompare(condition);
        if (compare is not { Cond: Cond.Eq or Cond.Ne }) return condition;
        var leftHasFlag = TopLoadsPass.TopLoads(compare.Left).Contains(flag);
        var rightHasFlag = TopLoadsPass.TopLoads(compare.Right).Contains(flag);
        if (leftHasFlag == rightHasFlag) return condition;
        var other = leftHasFlag ? compare.Right : compare.Left;
        if (other is Const || other.Width is <= 0 or > 64) return condition;

        var knownZero = getEqualities()?.TryConstant(other, head, out var value) == true && value == 0;
        if (!knownZero && rawCondition is not null)
        {
            var (rawNots, rawCompare) = PeelCompare(rawCondition);
            if (rawNots == nots && rawCompare is not null && rawCompare.Cond == compare.Cond)
            {
                var rawLeftHasFlag = TopLoadsPass.TopLoads(state.defs.Expand(rawCompare.Left)).Contains(flag);
                var rawRightHasFlag = TopLoadsPass.TopLoads(state.defs.Expand(rawCompare.Right)).Contains(flag);
                if (rawLeftHasFlag == leftHasFlag && rawRightHasFlag == rightHasFlag)
                {
                    var rawOther = leftHasFlag ? rawCompare.Right : rawCompare.Left;
                    if (rawOther.Width == other.Width && !TopLoadsPass.TopLoads(state.defs.Expand(rawOther)).Contains(flag))
                        knownZero = getEqualities()?.TryConstant(rawOther, head, out var rawValue) == true && rawValue == 0;
                }
            }
        }
        if (!knownZero) return condition;
        var zero = Expr.C(0, other.Width);
        return WrapNots(leftHasFlag ? compare with { Right = zero } : compare with { Left = zero }, nots);
    }

    /// <summary>一臂的走法：环境、写入与终点。</summary>
    private sealed class Line
    {
        public Dictionary<Variable, Expr> Values { get; } = [];
        /// <summary>守卫之前的定义归一后的结果。</summary>
        public Dictionary<Variable, Expr> Expanded { get; } = [];
        public List<(Expr Target, Expr Value)> Stores { get; } = [];
        public Block Previous { get; set; } = null!;
        public Block? Merge { get; set; }
        public Branch? Exit { get; set; }
        public Return? Returned { get; set; }
        public bool Initialized { get; set; }
        public List<ulong> Slots { get; } = [];
        public Store? FlagStore { get; set; }
        public Block? FlagBlock { get; set; }
    }

    private sealed class Proof(IdiomState state, Block head, Guard guard, Func<DominatingEqualities?> getEqualities)
    {
        private const int Depth = 32;
        private readonly Dictionary<Variable, Expr> definitions = state.function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        private readonly Dictionary<Variable, Block> owners = state.function.Blocks.SelectMany(b => b.Statements.OfType<Define>().Select(d => (d.Target, Block: b))).ToDictionary(p => p.Target, p => p.Block);
        private readonly Dictionary<Variable, bool> unchanged = [];
        private Dictionary<Variable, UInt128>? observedMasks;
        private HashSet<Variable>? wideObserved;
        private Func<Expr, TypeRef?>? types;
        private bool loadAfterStore;
        private Line? slow;

        public bool Holds(out string reason)
        {
            var fast = new Line();
            if (!Walk(fast, guard.Skip, false, null, out reason)) return false;
            var taken = new Line();
            slow = taken;
            var merge = fast.Merge;
            if (merge is null && fast.Exit is null && fast.Returned is null) { reason = "快路径没有终点"; return false; }
            if (!Walk(taken, guard.Initialize, true, merge, out reason)) return false;
            // 同一标志的前一个守卫已经初始化时，这一臂的调用被清理掉，只剩写标志。
            if (!taken.Initialized && taken.FlagStore is null) { reason = "慢路径没有初始化"; return false; }
            if (loadAfterStore) { reason = "写入之后还有读取"; return false; }
            if (fast.Stores.Count != taken.Stores.Count || !fast.Stores.SequenceEqual(taken.Stores)) { reason = "两臂的写入不同"; return false; }
            if (merge is not null)
            {
                if (taken.Merge != merge) { reason = "两臂的汇合点不同"; return false; }
                var (a, b) = (merge.Predecessors.IndexOf(fast.Previous), merge.Predecessors.IndexOf(taken.Previous));
                if (a < 0 || b < 0) { reason = "两臂的汇合边不明"; return false; }
                foreach (var phi in merge.Statements.OfType<Phi>())
                {
                    var width = Observed(phi.Target);
                    if (width == 0 || phi.Sources.Length != merge.Predecessors.Count) continue;
                    var (skipped, initialized) = (Normal(new Use(phi.Sources[a], width), fast, 0), Normal(new Use(phi.Sources[b], width), taken, 0));
                    if (guard.Kind == Kind.Metadata && OnlySetToOne(guard.Flag))
                        skipped = Fold.Simplify(ExprMap.Map(skipped, part => part is Load { Width: 8, Address: Const addr } && addr.Value == guard.Flag ? Expr.C(1, 8) : null));
                    // 生成代码在守卫里只做初始化，不给局部赋值：这种 φ 只能来自 clang 的部分冗余消除，
                    // 快路径复用已有的值（不是读取），初始化可能改写内存的一臂重新读取。保留的正是重新读取的一臂。
                    // 两臂都是读取而位置不同时不成立。初始化调用破坏的寄存器不会再被真正读取，这一臂的值没有意义。
                    static bool Reads(Expr value) => ExprMap.Walk(value).Any(e => e is Load);
                    if (Plain(skipped) != Plain(initialized) && (Reads(skipped) || !Reads(initialized)) && initialized is not Use { Variable.Version: -1 })
                    { reason = "两臂的合流值不同"; return false; }
                }
                reason = "";
                return true;
            }
            if (fast.Returned is { } finished)
            {
                if (taken.Returned is not { } returned) { reason = "两臂的终点不同"; return false; }
                var (expected, actual) = (ExprMap.Operands(finished).ToArray(), ExprMap.Operands(returned).ToArray());
                if (expected.Length != actual.Length || !expected.Zip(actual).All(p => Plain(Normal(p.First, fast, 0)) == Plain(Normal(p.Second, taken, 0))))
                { reason = "两臂的返回值不同"; return false; }
                reason = "";
                return true;
            }
            if (taken.Exit is not { } after || fast.Exit is not { } normal) { reason = "两臂的终点不同"; return false; }
            var left = Normal(after.Condition, taken, 0);
            var right = Normal(normal.Condition, fast, 0);
            bool Same(Variable x, Variable y) => Normal(new Use(x, x.Width), taken, 0) == Normal(new Use(y, y.Width), fast, 0);
            bool Exit(ulong x, ulong y) => ClassGuardExits.Same(taken.Previous, x, fast.Previous, y, Same);
            if (left == right && Exit(after.Target, normal.Target) && Exit(after.Fallthrough, normal.Fallthrough)
                || left == Fold.Simplify(new Not(right)) && Exit(after.Target, normal.Fallthrough) && Exit(after.Fallthrough, normal.Target))
            {
                reason = "";
                return true;
            }
            reason = "两臂的出口分支不同";
            return false;
        }

        public void CommitMetadata(Branch branch)
        {
            var line = slow!;
            if (line.FlagStore is { } set && line.FlagBlock is { } block)
            {
                block.Statements[block.Statements.IndexOf(set)] = new Nop(set.Address, "MetadataInitGuard");
                state.initializedGuards.Add((block, guard.Flag));
            }
            state.Result.GuardSlots[guard.Flag] = [.. state.Result.GuardSlots.GetValueOrDefault(guard.Flag, []).Union(line.Slots).Order()];
            state.Result.InitializedSlots.UnionWith(line.Slots);
            state.Result.MetadataGuardBranches.Add(branch.Address);
            state.Result.Hit(Template.MetadataInitGuard);
        }

        private bool Walk(Line line, Block start, bool initializing, Block? stop, out string reason)
        {
            reason = "";
            var visited = new HashSet<Block>();
            var (previous, current) = (head, start);
            while (true)
            {
                // 快路径止于第一个其他路径也进入的块，慢路径走到同一点。
                if (current == stop || !initializing && current.Predecessors.Count > 1)
                {
                    line.Previous = previous;
                    line.Merge = current;
                    return true;
                }
                // 没有异常边只说明块里没有原生抛出点，不说明它在 try 外：只有两处都有异常边且去向不同才算跨区域。
                if (!visited.Add(current) || current.IsLandingPad || current.Handler is not null && head.Handler is not null && current.Handler != head.Handler)
                { reason = "路径含异常边或环"; return false; }
                line.Previous = previous;
                var incoming = current.Predecessors.IndexOf(previous);
                var shared = current.Predecessors.Count > 1;
                Block? onward = null;
                foreach (var statement in current.Statements)
                {
                    switch (statement)
                    {
                        case Nop or Jump:
                            break;
                        case Phi phi:
                            if (incoming < 0 || phi.Sources.Length != current.Predecessors.Count) { reason = "路径上的 φ 不明"; return false; }
                            line.Values[phi.Target] = Normal(new Use(phi.Sources[incoming], phi.Target.Width), line, 0);
                            break;
                        // 快路径直接到达汇合点，初始化一臂重新读取之后多一次抛出判断（判空、越界）：
                        // 快路径的值已经判过，保留这一臂时判断照常执行，结果相同。
                        case Branch when initializing && stop is not null && !shared && Survivor(current) is { } continuing:
                            onward = continuing;
                            break;
                        case Branch exit when !shared:
                            line.Previous = current;
                            line.Exit = exit;
                            return true;
                        case Return finished when !shared:
                            line.Previous = current;
                            line.Returned = finished;
                            return true;
                        case Define define when !shared && IsSafeGuardDefine(define.Value):
                            line.Values[define.Target] = Normal(define.Value, line, 0);
                            break;
                        case Store { Target: Const target } set when initializing && guard.Kind == Kind.Metadata && target.Value == guard.Flag
                            && IsGuardOne(set.Value, current, line):
                            line.FlagStore = set;
                            line.FlagBlock = current;
                            break;
                        case Store store when !shared && !ExprMap.Walk(store.Value).Concat(ExprMap.Walk(store.Target)).Any(e => e is Intrinsic or Unknown):
                            line.Stores.Add((Normal(store.Target, line, 0), Normal(store.Value, line, 0)));
                            break;
                        case Call call when initializing && Initializes(call, line):
                            line.Initialized = true;
                            // 方法末尾的初始化是尾调用：它返回之后就是方法返回。
                            if (call.Kind != CallKind.Tail) break;
                            line.Previous = current;
                            line.Returned = new Return(call.Address);
                            return true;
                        case Call { Op.Kind: OpKind.NullCheck, Arguments: [var subject] } when !shared && (initializing || Checked(Normal(subject, line, 0), line)):
                            // 初始化一臂重新读取之后再判空，快路径复用已判过的值：保留这一臂时判空照常执行，结果相同。
                            break;
                        default:
                            reason = $"路径上有其他语句 0x{statement.Address:x}";
                            return false;
                    }
                }
                if (onward is not null) { (previous, current) = (current, onward); continue; }
                if (current.NormalSuccessors.ToArray() is not [var next]) { reason = "路径没有唯一后继"; return false; }
                (previous, current) = (current, next);
            }
        }

        /// <summary>分支的一侧只抛出（以不返回的调用结束）时，另一侧是继续执行的路径。</summary>
        private static Block? Survivor(Block block)
        {
            static bool Throws(Block target) => !target.NormalSuccessors.Any() && target.Statements.LastOrDefault() is Call { DoesNotReturn: true };
            return block.NormalSuccessors.ToArray() is [var first, var second] && first != second
                ? Throws(first) && !Throws(second) ? second : Throws(second) && !Throws(first) ? first : null
                : null;
        }

        private bool Initializes(Call call, Line line)
        {
            var helper = state.owner.HelperOf(call)?.Kind;
            switch (guard.Kind)
            {
                case Kind.Metadata:
                    if (helper != HelperKind.InitMetadata || call.Arguments.FirstOrDefault() is not { } slot || Normal(slot, line, 0) is not Const address
                        || state.facts.Usages.At(address.Value) is null) return false;
                    line.Slots.Add(address.Value);
                    return true;
                case Kind.ClassConstructor:
                    return call.Op is { Kind: OpKind.RunClassConstructor } op ? Equals(op.Operand, guard.Type) : helper == HelperKind.ClassInit && Class(call, line);
                default:
                    if (call.Op is { Kind: OpKind.InitClass } init ? !Equals(init.Operand, guard.Type) : !(helper == HelperKind.InitializedTypeInfo && Class(call, line))) return false;
                    // 初始化返回类本身。
                    if (call.Defines is [{ } result, ..]) line.Values[result] = new Symbol(SymbolKind.Class, guard.Type!);
                    return true;
            }
        }

        private bool Class(Call call, Line line) => call.Arguments.FirstOrDefault() is { } argument
            && Normal(argument, line, 0) is Symbol { Kind: SymbolKind.Class, Value: var type } && Equals(type, guard.Type);

        /// <summary>归一为守卫处的内容：路径上的定义代入，读取经守卫之前的写入转发；被改写过的旧读取保持为变量。</summary>
        private Expr Normal(Expr expression, Line line, int depth)
        {
            if (depth > Depth) return expression;
            return Fold.Simplify(ExprMap.Map(expression, part =>
            {
                switch (part)
                {
                    case Use use:
                        {
                            Expr value;
                            if (line.Values.TryGetValue(use.Variable, out var known)) value = known;
                            else if (line.Expanded.TryGetValue(use.Variable, out var expanded)) value = expanded;
                            else if (definitions.TryGetValue(use.Variable, out var source)
                                && (!ExprMap.Walk(source).Any(e => e is Load) || Unchanged(use.Variable, source)))
                                value = line.Expanded[use.Variable] = Normal(source, line, depth + 1);
                            else return null;
                            return value.Width == use.Width ? value : Fold.Convert(ConvKind.Truncate, value, use.Width);
                        }
                    case Load load:
                        if (line.Stores.Count > 0) loadAfterStore = true;
                        return Content(new Load(Normal(load.Address, line, depth + 1), load.Width), line, depth + 1);
                    default:
                        return null;
                }
            }));
        }

        /// <summary>守卫之前覆盖这段内存的写入给出它的值；遇到可能改写的语句就停止转发。</summary>
        private Expr Content(Load load, Line line, int depth)
        {
            var (root, offset) = SplitPass.Split(load.Address);
            var bytes = (ulong)load.Width / 8;
            foreach (var statement in Before())
            {
                if (statement is Store store)
                {
                    var (written, at) = SplitPass.Split(Normal(store.Target, line, depth + 1));
                    var size = (ulong)store.Value.Width / 8;
                    if (written == root && offset >= at && offset - at + bytes <= size)
                        return Fold.Extract(Normal(store.Value, line, depth + 1), checked((int)(offset - at) * 8), load.Width);
                    if (!Disjoint(written, at, size, root, offset, bytes)) return load;
                }
                else if (statement is Call call && !KeepsMemory(call)) return load;
            }
            return load;
        }

        /// <summary>变量读取的内存从读取处到守卫，每条路径上都没有被改写。</summary>
        private bool Unchanged(Variable variable, Expr source)
        {
            if (unchanged.TryGetValue(variable, out var known)) return known;
            return unchanged[variable] = Prove(variable, source);
        }

        private bool Prove(Variable variable, Expr source)
        {
            if (!owners.TryGetValue(variable, out var owner)) return false;
            var reads = ExprMap.Walk(source).OfType<Load>().Select(l => SplitPass.Split(state.defs.Expand(l.Address)) is var (root, offset) ? (Root: root, Offset: offset, Bytes: (ulong)l.Width / 8) : default).ToArray();
            bool Keeps(Stmt statement) => statement switch
            {
                Store store => SplitPass.Split(state.defs.Expand(store.Target)) is var (written, at)
                    && reads.All(r => Disjoint(written, at, (ulong)store.Value.Width / 8, r.Root, r.Offset, r.Bytes)),
                Call call => KeepsMemory(call),
                _ => true,
            };
            var visited = new HashSet<Block>();
            var pending = new Stack<Block>();
            pending.Push(head);
            while (pending.TryPop(out var block))
            {
                if (!visited.Add(block)) continue;
                if (block == owner)
                {
                    var from = block.Statements.FindIndex(s => s is Define define && define.Target == variable);
                    if (!block.Statements.Skip(from + 1).All(Keeps)) return false;
                    continue;
                }
                if (block.IsLandingPad || block == state.function.EntryBlock || !block.Statements.All(Keeps)) return false;
                foreach (var predecessor in block.Predecessors) pending.Push(predecessor);
            }
            return true;
        }

        private bool Checked(Expr subject, Line line)
        {
            foreach (var statement in Before())
                if (statement is Call { Op.Kind: OpKind.NullCheck, Arguments: [var value] } && Normal(value, line, Depth / 2) == subject) return true;
            return false;
        }

        /// <summary>从守卫沿唯一前驱向前的语句。</summary>
        private IEnumerable<Stmt> Before()
        {
            var visited = new HashSet<Block>();
            var block = head;
            while (visited.Add(block))
            {
                for (var i = block.Statements.Count - 1; i >= 0; i--) yield return block.Statements[i];
                if (block.IsLandingPad || block.Predecessors is not [var previous]) yield break;
                block = previous;
            }
        }

        private bool KeepsMemory(Call call) => call.Op is { } op ? RuntimeOps.Of(op.Kind)?.Behavior.InvalidatesMemory == false
            : state.owner.HelperOf(call)?.Kind is HelperKind.InitMetadata or HelperKind.InitializedTypeInfo;

        private bool Disjoint(Expr written, ulong at, ulong size, Expr root, ulong offset, ulong bytes)
        {
            var separate = offset + bytes <= at || at + size <= offset;
            if (written == root) return separate;
            // 栈与元数据不是对象字段；托管引用只指向对象起点，不同偏移的字段不重叠。
            if (written is FrameAddress != root is FrameAddress) return true;
            if (written is Symbol || root is Symbol) return false;
            types ??= DelegateCallNormalizer.TypeQuery(state.facts, state.function);
            return separate && at >= (ulong)state.facts.RuntimeLayout.ObjectHeaderSize && offset >= (ulong)state.facts.RuntimeLayout.ObjectHeaderSize
                && types(written) is { } a && ManagedTypes.IsReferenceType(a) && types(root) is { } b && ManagedTypes.IsReferenceType(b);
        }

        private static bool IsSafeGuardDefine(Expr value) => value switch
        {
            Insert { Base: Unknown, Value: var low, Low: 0 } => !ExprMap.Walk(low).Any(e => e is Intrinsic or Unknown),
            _ => !ExprMap.Walk(value).Any(e => e is Intrinsic or Unknown),
        };

        private bool IsGuardOne(Expr value, Block block, Line line)
        {
            if (Normal(value, line, 0) is Const { Value: 1, Width: 8 }) return true;
            if (value.Width != 8) return false;
            return getEqualities() is { } equalities
                && !equalities.TouchesOverwritten(value, line.Values)
                && equalities.TryConstant(value, block, out var constant)
                && constant == 1;
        }

        private bool OnlySetToOne(ulong flag) => !state.function.Blocks.Where(b => !state.removed.Contains(b)).Any(b =>
            b.Statements.OfType<Store>().Any(s =>
                s.Target is Const target && target.Value == flag
                && state.defs.Expand(s.Value) is not Const { Value: 1, Width: 8 }
                && !(s.Value.Width == 8 && getEqualities()?.TryConstant(s.Value, b, out var constant) == true && constant == 1)));

        /// <summary>同一个值的不同写法归一：走 fmov 还是直接读内存只差一层位重解释；取高位可以写成移位后截断，也可以写成取位段。</summary>
        private static Expr Plain(Expr value) => Fold.Simplify(ExprMap.Map(value, part => part switch
        {
            Ir.Convert { Kind: ConvKind.Bitcast } cast => Plain(cast.Operand),
            Ir.Convert { Kind: ConvKind.Truncate, Width: var width, Operand: Binary { Op: BinOp.LShr, Left: var whole, Right: Const shift } } => Fold.Extract(Plain(whole), (int)shift.Value, width),
            _ => null,
        }));

        private static UInt128 FullMask(int width) => width <= 0 ? UInt128.Zero : width >= 128 ? UInt128.MaxValue : (UInt128.One << width) - 1;

        /// <summary>宽度不明（0 或超出 128 位）时保守视为全宽活跃，避免 0 宽度表达式被当成无人读取。</summary>
        private static UInt128 AllBits(int width) => width <= 0 || width > 128 ? UInt128.MaxValue : FullMask(width);

        /// <summary>沿正常与异常全部块的反向按位活性分析：追踪 Insert 覆盖的位段，拿不准的表达式保守视为全宽活跃。</summary>
        private int Observed(Variable variable)
        {
            if (observedMasks is null || wideObserved is null)
                (observedMasks, wideObserved) = ComputeObservedMasks();
            if (wideObserved.Contains(variable)) return variable.Width;
            if (!observedMasks.TryGetValue(variable, out var mask) || mask == 0) return 0;
            var hi = (ulong)(mask >> 64);
            var bits = hi != 0
                ? 128 - System.Numerics.BitOperations.LeadingZeroCount(hi)
                : 64 - System.Numerics.BitOperations.LeadingZeroCount((ulong)mask);
            return Math.Min(variable.Width, bits);
        }

        private (Dictionary<Variable, UInt128> Masks, HashSet<Variable> Wide) ComputeObservedMasks()
        {
            var defs = new Dictionary<Variable, Stmt>();
            var duplicate = new HashSet<Variable>();
            var masks = new Dictionary<Variable, UInt128>();
            var wide = new HashSet<Variable>();
            var work = new Stack<Variable>();
            var queued = new HashSet<Variable>();

            void Enqueue(Variable v)
            {
                if (defs.ContainsKey(v) && queued.Add(v)) work.Push(v);
            }

            void DemandVar(Variable v, UInt128 mask)
            {
                if (mask == 0) return;
                if (v.Width <= 0 || v.Width > 128 || duplicate.Contains(v))
                {
                    if (wide.Add(v)) Enqueue(v);
                    return;
                }
                var clamped = mask & FullMask(v.Width);
                if (clamped == 0) return;
                var prev = masks.GetValueOrDefault(v);
                var next = prev | clamped;
                if (next == prev) return;
                masks[v] = next;
                Enqueue(v);
            }

            void DemandAll(Expr expr)
            {
                foreach (var use in ExprMap.Walk(expr).OfType<Use>())
                    DemandVar(use.Variable, AllBits(use.Width));
            }

            void DemandExpr(Expr expr, UInt128 mask)
            {
                if (expr.Width <= 0 || expr.Width > 128)
                {
                    DemandAll(expr);
                    return;
                }
                if (mask == 0) return;
                switch (expr)
                {
                    case Use use:
                        DemandVar(use.Variable, mask & AllBits(use.Width));
                        break;
                    case Insert ins:
                        if (ins.Low < 0 || ins.Low >= 128 || ins.Width > 128 || ins.Value.Width <= 0 || ins.Value.Width > 128 || ins.Low + ins.Value.Width > 128)
                        {
                            DemandAll(ins);
                            break;
                        }
                        var valueMask = FullMask(ins.Value.Width);
                        DemandExpr(ins.Value, (mask >> ins.Low) & valueMask);
                        DemandExpr(ins.Base, mask & ~(valueMask << ins.Low));
                        break;
                    case Extract ext:
                        if (ext.Low < 0 || ext.Low >= 128 || ext.Width <= 0 || ext.Width > 128 || ext.Operand.Width > 128 || ext.Low + ext.Width > 128)
                        {
                            DemandAll(ext);
                            break;
                        }
                        DemandExpr(ext.Operand, (mask & FullMask(ext.Width)) << ext.Low);
                        break;
                    case Ir.Convert { Kind: ConvKind.Truncate } trunc:
                        DemandExpr(trunc.Operand, mask & FullMask(trunc.Width));
                        break;
                    case Ir.Convert { Kind: ConvKind.ZeroExtend } zext:
                        if (zext.Operand.Width <= 0 || zext.Operand.Width > 128)
                        {
                            DemandAll(zext);
                            break;
                        }
                        DemandExpr(zext.Operand, mask & FullMask(zext.Operand.Width));
                        break;
                    case Binary { Op: BinOp.And, Left: var left, Right: Const rightConst }:
                        DemandExpr(left, mask & rightConst.Value);
                        break;
                    case Binary { Op: BinOp.And, Left: Const leftConst, Right: var right }:
                        DemandExpr(right, mask & leftConst.Value);
                        break;
                    case Binary { Op: BinOp.Or, Left: var left, Right: Const rightConst }:
                        DemandExpr(left, mask & ~(UInt128)rightConst.Value);
                        break;
                    case Binary { Op: BinOp.Or, Left: Const leftConst, Right: var right }:
                        DemandExpr(right, mask & ~(UInt128)leftConst.Value);
                        break;
                    case Compare cmp:
                        DemandExpr(cmp.Left, AllBits(cmp.Left.Width));
                        DemandExpr(cmp.Right, AllBits(cmp.Right.Width));
                        break;
                    case Load load:
                        DemandExpr(load.Address, AllBits(load.Address.Width));
                        break;
                    default:
                        foreach (var child in ExprMap.Children(expr))
                            DemandExpr(child, AllBits(child.Width));
                        break;
                }
            }

            foreach (var block in state.function.Blocks)
                foreach (var stmt in block.Statements)
                {
                    if (stmt is Define def)
                    {
                        if (!defs.TryAdd(def.Target, def)) duplicate.Add(def.Target);
                    }
                    else if (stmt is Phi phi)
                    {
                        if (!defs.TryAdd(phi.Target, phi)) duplicate.Add(phi.Target);
                    }
                    else if (stmt is not (Nop or Jump))
                    {
                        foreach (var operand in ExprMap.Operands(stmt))
                            DemandExpr(operand, AllBits(operand.Width));
                    }
                }

            foreach (var dup in duplicate)
                if (wide.Add(dup)) Enqueue(dup);

            while (work.TryPop(out var v))
            {
                queued.Remove(v);
                var stmt = defs[v];
                var mask = wide.Contains(v) ? UInt128.MaxValue : masks.GetValueOrDefault(v);
                if (stmt is Define d)
                    DemandExpr(d.Value, mask);
                else if (stmt is Phi p)
                    foreach (var src in p.Sources)
                        DemandVar(src, mask);
            }
            return (masks, wide);
        }
    }
}

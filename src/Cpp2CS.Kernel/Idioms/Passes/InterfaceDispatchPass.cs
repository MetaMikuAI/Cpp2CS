using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

internal static class InterfaceDispatchPass
{
    internal static bool InterfaceDispatch(this IdiomState state)
    {
        var dominators = Dominators.Compute(state.function);
        var convention = state.facts.Abi.Convention;
        var changed = false;
        foreach (var slow in state.function.Blocks.ToArray())
        {
            if (state.removed.Contains(slow))
                continue;
            var call = slow.Statements.OfType<Call>().FirstOrDefault(c => c.Op is null && state.owner.HelperOf(c)?.Kind == HelperKind.InterfaceLookup);
            if (call is null || call.Arguments.Length < 3 || call.Results.Length == 0 || call.Results[0] != convention.IntegerResults[0] || call.Defines.FirstOrDefault() is not { } result)
                continue;
            // 慢路径块处于 try 区间时，调用之后另有一个只含跳转的块
            var slowExit = slow;
            while (slowExit.NormalSuccessors.ToArray() is [var only] && only.Predecessors.Count == 1 && only.Statements.All(s => s is Jump or Nop) && only != slow)
                slowExit = only;
            if (slowExit.NormalSuccessors.ToArray() is not [var merge])
                continue;
            if (Head(state, dominators, slowExit, merge) is not { } head)
                continue;
            var region = new HashSet<Block>();
            var work = new Stack<Block>(head.NormalSuccessors);
            var valid = true;
            while (work.Count > 0 && valid)
            {
                var b = work.Pop();
                if (b == merge || b == head || !region.Add(b))
                    continue;
                if (!dominators.Dominates(head.Index, b.Index) || region.Count > 32 || b.IsLandingPad)
                    valid = false;
                foreach (var n in b.NormalSuccessors)
                    work.Push(n);
            }

            if (!valid || !region.Contains(slow) || merge.Predecessors.Contains(head))
                continue;
            if (!region.SelectMany(b => b.Statements).All(s => s is Define or Phi or Branch or Jump or Nop || ReferenceEquals(s, call)))
                continue;
            var fromRegion = merge.Predecessors.Where(region.Contains).Distinct().ToArray();
            if (fromRegion.Length != 2 || merge.Predecessors.Count(region.Contains) != 2 || !fromRegion.Contains(slowExit))
                continue;
            var hit = fromRegion.Single(p => p != slowExit);
            int slowIndex = merge.Predecessors.IndexOf(slowExit), hitIndex = merge.Predecessors.IndexOf(hit);
            var phis = merge.Statements.OfType<Phi>().ToList();
            var selected = phis.Where(p => p.Sources[slowIndex] == result).ToList();
            if (selected.Count != 1)
                continue;
            var regionDefined = DefinedPass.Defined(region);
            var overrides = new Dictionary<Variable, Variable>();
            var hoisted = new List<Stmt>();
            if (!phis.Where(p => p != selected[0]).All(p => Reconciles(state, p, slowIndex, hitIndex, regionDefined, call.Address, overrides, hoisted)))
                continue;
            if (call.Arguments.Take(3).SelectMany(ExprMap.Walk).OfType<Use>().Any(u => regionDefined.Contains(u.Variable)))
                continue;
            if (state.defs.Full(call.Arguments[2]) is not Const slot)
                continue;
            var target = state.defs.Full(call.Arguments[0]);
            var fast = state.defs.Full(new Use(selected[0].Sources[hitIndex], 64));
            var iface = state.defs.Full(call.Arguments[1]);
            if (!MatchesFastPath(state, fast, target, slot.Value) || !FromScan(state, hit, region, iface, target, fast))
                continue;
            var operand = (iface is Symbol { Kind: SymbolKind.Class } c ? c.Value : null, (int)slot.Value);
            var data = state.Fresh();
            var op = new Call(call.Address, CallKind.Direct, call.Target)
            {
                Op = new RuntimeOp(OpKind.InterfaceInvokeData, operand),
                Arguments = [call.Arguments[0], call.Arguments[1], slot],
                Results = [data.Storage],
                Defines = [data],
            };
            var at = state.recording ? state.Start(head, call.Arguments[0], call.Arguments[1]) : default;
            if (state.recording && state.Location(target, head, at) is { } objectAt && state.Location(iface, head, at) is { } ifaceAt && selected[0].Target.Storage.Bank == Bank.Gpr)
                state.Record(Template.InterfaceDispatch, head, at, new() { ["merge"] = merge.Start }, new() { ["object"] = objectAt, ["interface"] = ifaceAt, ["slot"] = slot.Value, ["result"] = $"x{selected[0].Target.Storage.Index}", ["helper"] = ((Const)call.Target).Value, });
            overrides[selected[0].Target] = data;
            CollapsePass.Collapse(head, merge, hit, [.. hoisted, op], overrides, call.Address);
            state.Remove(region);
            state.interfaceData[data] = operand;
            state.Result.Hit(Template.InterfaceDispatch);
            changed = true;
        }

        if (SplitArmInterfaceDispatch(state, dominators)) changed = true;
        return changed;
    }

    /// <summary>
    /// 分派头：两臂的共同支配者，即从慢臂的出口沿支配链往上，第一个支配合流块两个前驱的块。合流块可以另有入边（别的返回路径共用收尾代码），
    /// 那时它的直接支配者远在分派之前，不是分派头；折叠只换掉两臂的入边，其余入边上的 φ 操作数不变。
    /// 合流块也由异常边进入时不折叠。
    /// </summary>
    private static Block? Head(IdiomState state, Dominators dominators, Block slowExit, Block merge)
    {
        if (merge.Predecessors.Any(p => p.Handler == merge)) return null;
        for (var at = slowExit; ; at = state.function.Blocks[dominators.Idom[at.Index]])
        {
            if (merge.Predecessors.Distinct().Count(p => dominators.Dominates(at.Index, p.Index)) > 1)
                return !state.removed.Contains(at) && at.Statements.LastOrDefault() is Branch ? at : null;
            if (at == state.function.EntryBlock) return null;
        }
    }

    private static bool MatchesFastPath(IdiomState state, Expr fastData, Expr target, ulong slotValue)
    {
        // 命中一侧的值 = klass + offset * 16 + vtable + slot * 16，klass = *obj
        // 槽位或者加在常量里（vtable + slot*16），或者先加到 offset 上再乘（(offset + slot) * 16）
        var layout = state.facts.RuntimeLayout;
        var (constant, terms) = Linear(fastData);
        var klass = new Load(target, 64);
        if (terms.Count != 2 || terms.GetValueOrDefault(klass) != 1) return false;
        var (offset, scale) = terms.Single(t => t.Key != klass);
        if (scale != (ulong)layout.VirtualInvokeDataSize) return false;
        while (offset is Ir.Convert conversion) offset = conversion.Operand;
        var added = offset is Binary { Op: BinOp.Add, Right: Const slot } ? slot.Value : 0;
        return constant + added * scale == (ulong)layout.VtableMethodPointer((int)slotValue);
    }

    /// <summary>
    /// 64 位地址写成 常量 + Σ 系数·原子（模 2^64）。左移、乘常量、与自身相加只是同一个系数的不同写法；
    /// 扩展与更窄的加法在溢出时不能拆开，整体当作原子。
    /// </summary>
    internal static (ulong Constant, Dictionary<Expr, ulong> Terms) Linear(Expr address)
    {
        var constant = 0UL;
        var terms = new Dictionary<Expr, ulong>();
        void Collect(Expr value, ulong factor)
        {
            switch (value)
            {
                case Const c: constant += c.Value * factor; break;
                case Binary { Op: BinOp.Add, Width: 64 } add: Collect(add.Left, factor); Collect(add.Right, factor); break;
                case Binary { Op: BinOp.Mul, Width: 64, Right: Const by } product: Collect(product.Left, factor * by.Value); break;
                case Binary { Op: BinOp.Shl, Width: 64, Right: Const { Value: < 64 } by } shifted: Collect(shifted.Left, factor << (int)by.Value); break;
                default: terms[value] = terms.GetValueOrDefault(value) + factor; break;
            }
        }
        Collect(address, 1);
        return (constant, terms);
    }

    /// <summary>块末跳转之前的最后一条语句：臂单独成块时，调用之后还有回到合流点的跳转。</summary>
    private static Stmt? LastBeforeJump(Block block) => block.Statements.LastOrDefault(s => s is not (Jump or Nop));

    /// <summary>
    /// 命中臂的偏移来自这次查找的快路径：进入命中臂的每条边都以“接口表的这一项就是要找的接口”为条件，偏移取自同一项，
    /// 接口表是接收者的类的那一张。
    /// </summary>
    private static bool FromScan(IdiomState state, Block hit, HashSet<Block> region, Expr iface, Expr target, Expr fast)
    {
        var offset = Linear(fast).Terms.Keys.Single(t => t != new Load(target, 64));
        while (offset is Ir.Convert or Binary { Op: BinOp.Add, Right: Const }) offset = offset is Ir.Convert conversion ? conversion.Operand : ((Binary)offset).Left;
        if (offset is not Load { Width: 32 } read) return false;
        var (at, terms) = Linear(read.Address);
        if (!OwnTable(state, new Load(target, 64), terms)) return false;
        var entered = hit;
        while (entered.Predecessors is [var previous] && region.Contains(previous) && previous.Statements.LastOrDefault() is not Branch) entered = previous;
        return entered.Predecessors.All(p => p.Statements.LastOrDefault() is Branch branch
            && state.defs.Full(branch.Condition) is Compare { Cond: Cond.Eq or Cond.Ne } compare
            && (compare.Cond == Cond.Eq ? branch.Target : branch.Fallthrough) == entered.Start
            && (compare.Right == iface ? compare.Left : compare.Left == iface ? compare.Right : null) is Load { Width: 64 } listed
            && Linear(listed.Address) is var (start, from) && at - start == InterfaceOffset
            && from.Count == terms.Count && from.All(t => terms.GetValueOrDefault(t.Key) == t.Value));
    }

    /// <summary>地址里恰有一项是这个类的接口表：表的地址本身，或从它出发、在循环里只加常量的指针。</summary>
    private static bool OwnTable(IdiomState state, Expr klass, Dictionary<Expr, ulong> terms)
    {
        var table = new Load(Fold.Simplify(new Binary(BinOp.Add, klass, Expr.C((ulong)state.facts.RuntimeLayout.ClassInterfaceOffsets, 64), 64)), 64);
        bool Rooted(Expr term, HashSet<Variable> seen)
        {
            if (term == table) return true;
            if (term is not Use { Width: 64, Variable: var pointer }
                || state.function.Blocks.SelectMany(b => b.Statements).OfType<Phi>().FirstOrDefault(p => p.Target == pointer) is not { } phi) return false;
            return !seen.Add(pointer) || phi.Sources.All(source =>
                Linear(state.defs.Full(new Use(source, 64))).Terms.ToArray() is [{ Value: 1, Key: var from }] && Rooted(from, seen));
        }
        return terms.Count(t => t.Value == 1 && Rooted(t.Key, [])) == 1;
    }

    /// <summary>接口表每一项是接口的类指针与 32 位偏移。</summary>
    private const ulong InterfaceOffset = 8;

    /// <summary>
    /// 合流处与分派结果无关的 φ：合并后取命中一侧的来源，要求慢臂上是同一个值，或是查找破坏过、没有含义的值。
    /// 两臂各自算出同一个纯表达式时提到分派之前定义一次；没有使用的 φ 改为未定义值。对不上时为 false。
    /// </summary>
    private static bool Reconciles(IdiomState state, Phi p, int slowIndex, int hitIndex, HashSet<Variable> regionDefined, ulong address,
        Dictionary<Variable, Variable> overrides, List<Stmt> hoisted)
    {
        var (fromSlow, fromHit) = (p.Sources[slowIndex], p.Sources[hitIndex]);
        if (!regionDefined.Contains(fromHit) && (fromSlow == fromHit || fromSlow.Version < 0)) return true;
        if (SameInBothArms(state, p, slowIndex, hitIndex, regionDefined) is { } same)
        {
            var value = state.Fresh(p.Target.Width);
            hoisted.Add(new Define(address, value, same));
            overrides[p.Target] = value;
            return true;
        }
        if (fromSlow.Version >= 0 && state.Used(p.Target, passed: true)) return false;
        overrides[p.Target] = new Variable(p.Target.Storage, -1);
        return true;
    }

    /// <summary>快慢两臂各自内联尾派发（未先合流 VirtualInvokeData*）时，还原为一次接口查找与一次接口调用。</summary>
    private static bool SplitArmInterfaceDispatch(IdiomState state, Dominators dominators)
    {
        var changed = false;
        foreach (var slow in state.function.Blocks.ToArray())
        {
            if (state.removed.Contains(slow)) continue;
            var call = slow.Statements.OfType<Call>().FirstOrDefault(c => c.Op is null && state.owner.HelperOf(c)?.Kind == HelperKind.InterfaceLookup);
            if (call is null || call.Arguments.Length < 3 || call.Defines.FirstOrDefault() is not { } result) continue;
            var slowCallBlock = slow;
            while (slowCallBlock.NormalSuccessors.ToArray() is [var only] && only.Predecessors.Count == 1
                && only != slow && !only.Statements.Any(s => ReferenceEquals(s, call))
                && slowCallBlock.Statements.All(s => s is Define or Phi or Jump or Nop || ReferenceEquals(s, call)))
                slowCallBlock = only;
            if (LastBeforeJump(slowCallBlock) is not Call { Op: null, Kind: CallKind.Indirect or CallKind.TailIndirect } indirectSlow
                || ReferenceEquals(indirectSlow, call)) continue;
            if (state.defs.Full(indirectSlow.Target) is not Load { Width: 64 } slowLoad
                || slowLoad.Address is not Use slowPtr || slowPtr.Variable != result) continue;

            // 非尾调用内联在尾派发调用后接一个空白/纯跳转续接块（尤其在 try 内有异常边时）
            var slowExit = slowCallBlock;
            while (slowExit.NormalSuccessors.ToArray() is [var only] && only.Predecessors.Count == 1
                && only.Statements.All(s => s is Jump or Nop) && only != slowCallBlock)
                slowExit = only;

            Block? merge = null;
            if (indirectSlow.Kind == CallKind.Indirect)
            {
                if (slowExit.NormalSuccessors.ToArray() is not [var m] || m == slowExit) continue;
                merge = m;
            }
            else if (slowExit.NormalSuccessors.Any()) continue;

            Block? head = null;
            if (merge is not null)
            {
                head = Head(state, dominators, slowExit, merge);
                if (head is null) continue;
            }
            else
            {
                var cursor = slow;
                for (var step = 0; step < 16 && cursor != state.function.EntryBlock; step++)
                {
                    var parent = state.function.Blocks[dominators.Idom[cursor.Index]];
                    if (parent == cursor) break;
                    if (parent.Statements.LastOrDefault() is Branch && !state.removed.Contains(parent))
                    {
                        head = parent;
                        break;
                    }
                    cursor = parent;
                }
                if (head is null) continue;
            }

            var region = new HashSet<Block>();
            var work = new Stack<Block>(head.NormalSuccessors);
            var valid = true;
            while (work.Count > 0 && valid)
            {
                var b = work.Pop();
                if (b == merge || b == head || !region.Add(b)) continue;
                if (!dominators.Dominates(head.Index, b.Index) || region.Count > 32 || b.IsLandingPad) valid = false;
                foreach (var n in b.NormalSuccessors) work.Push(n);
            }
            if (!valid || !region.Contains(slow) || !region.Contains(slowCallBlock) || !region.Contains(slowExit)) continue;
            if (merge is not null && (merge.Predecessors.Contains(head) || merge.Predecessors.Count(region.Contains) != 2)) continue;
            var exits = region.Where(b => merge is not null ? b.NormalSuccessors.Contains(merge) : !b.NormalSuccessors.Any()).Distinct().ToArray();
            if (exits.Length != 2 || !exits.Contains(slowExit)) continue;
            var hit = exits.Single(b => b != slowExit);
            var hitCallBlock = hit;
            while (hitCallBlock.Statements.All(s => s is Jump or Nop) && hitCallBlock.Predecessors is [var prev] && region.Contains(prev))
                hitCallBlock = prev;
            if (LastBeforeJump(hitCallBlock) is not Call { Op: null } indirectHit || indirectHit.Kind != indirectSlow.Kind) continue;
            if (!region.SelectMany(b => b.Statements).All(s => s is Define or Phi or Branch or Jump or Nop
                || ReferenceEquals(s, call) || ReferenceEquals(s, indirectSlow) || ReferenceEquals(s, indirectHit))) continue;
            if (indirectSlow.Defines.Length != indirectHit.Defines.Length
                || Enumerable.Range(0, indirectSlow.Defines.Length).Any(i => indirectSlow.Defines[i]?.Storage != indirectHit.Defines[i]?.Storage)) continue;

            var regionDefined = DefinedPass.Defined(region);
            // 折成一次之后调用仍须在原来的保护区里：查找与两臂的调用由同一个落地块保护，区域内没有别的异常边。
            var handler = slowCallBlock.Handler;
            Block[] calling = [slow, slowCallBlock, hitCallBlock];
            if (calling.Any(b => b.Handler != handler) || region.Any(b => b.Handler is not null && !calling.Contains(b))) continue;
            if (handler is not null && merge is null) continue;
            if (LandingSources(state, handler, calling, regionDefined) is not { } landing) continue;
            if (call.Arguments.Take(3).SelectMany(ExprMap.Walk).OfType<Use>().Any(u => regionDefined.Contains(u.Variable))) continue;
            if (state.defs.Full(call.Arguments[2]) is not Const slot) continue;
            var target = state.defs.Full(call.Arguments[0]);
            if (state.defs.Full(indirectHit.Target) is not Load { Width: 64 } hitLoad
                || !MatchesFastPath(state, hitLoad.Address, target, slot.Value)) continue;

            var iface = state.defs.Full(call.Arguments[1]);
            if (!FromScan(state, hitCallBlock, region, iface, target, hitLoad.Address)) continue;
            var operand = (iface is Symbol { Kind: SymbolKind.Class } cls ? cls.Value : null, (int)slot.Value);
            var data = state.Fresh();
            var op = new Call(call.Address, CallKind.Direct, call.Target)
            {
                Op = new RuntimeOp(OpKind.InterfaceInvokeData, operand),
                Arguments = [call.Arguments[0], call.Arguments[1], slot],
                Results = [data.Storage],
                Defines = [data],
            };
            var methodOffset = (ulong)state.facts.RuntimeLayout.VirtualInvokeDataMethod;
            // 只展开区域内的定义：区域内没有写入，读取搬到分派处仍是同一个值；区域外读出的值之后可能已被改写，保留变量。
            var inner = new Expansion(v => regionDefined.Contains(v) ? state.defs.Raw(v) : null);
            // 慢臂从查找结果的这个偏移处读取时给出偏移。
            ulong? DataField(Expr expr) => expr is Load { Width: 64 } load && Linear(load.Address) is var (at, from)
                && from.Count == 1 && from.GetValueOrDefault(new Use(result, 64)) == 1 && (at == 0 || at == methodOffset) ? at : null;
            Expr RewriteData(Expr expr) => inner.Of(expr) is var value && DataField(value) is { } at
                ? new Load(at == 0 ? new Use(data, 64) : new Binary(BinOp.Add, new Use(data, 64), Expr.C(at, 64), 64), 64) : value;
            // 两臂的实参逐一相同才是同一次分派：慢臂读查找结果的字段，快臂读虚表项里同一偏移的字段。
            // 查找破坏过的寄存器不可能是分派的实参，快臂在那里只是留着别的残值。
            var (fastBase, fastTerms) = Linear(hitLoad.Address);
            bool SameArgument(Expr slowArgument, Expr hitArgument)
            {
                var (expected, actual) = (inner.Of(slowArgument), inner.Of(hitArgument));
                if (expected is Unknown or Use { Variable.Version: < 0 } || expected == actual) return true;
                // 查找结果里的方法指针只作调用目标：寄存器里留着它时不是实参。
                if (DataField(expected) == 0) return true;
                return DataField(expected) is { } at && state.defs.Full(actual) is Load { Width: 64 } read && Linear(read.Address) is var (start, from)
                    && start == fastBase + at && from.Count == fastTerms.Count && from.All(t => fastTerms.GetValueOrDefault(t.Key) == t.Value);
            }
            if (!indirectSlow.Sources.SequenceEqual(indirectHit.Sources) || indirectSlow.Arguments.Length != indirectHit.Arguments.Length
                || !indirectSlow.Arguments.Zip(indirectHit.Arguments).All(p => SameArgument(p.First, p.Second))) continue;
            // 栈上的实参相对调用时的 SP 定位，两臂的 SP 不同就不是同一组实参。
            var (stackPointer, hitStackPointer) = (indirectSlow.StackPointer is { } slowSp ? state.defs.Full(slowSp) : null, indirectHit.StackPointer is { } hitSp ? state.defs.Full(hitSp) : null);
            if (stackPointer != hitStackPointer) continue;
            var newDefines = indirectSlow.Defines.Select(d => state.Fresh(d.Width)).ToArray();
            var dispatched = indirectSlow with
            {
                Target = new Load(new Use(data, 64), 64),
                Arguments = indirectSlow.Arguments.Select(RewriteData).ToArray(),
                StackPointer = stackPointer,
                Defines = newDefines,
            };
            if (dispatched.Arguments.Concat([dispatched.StackPointer]).OfType<Expr>().SelectMany(ExprMap.Walk).OfType<Use>().Any(u => regionDefined.Contains(u.Variable)))
                continue;

            if (merge is not null)
            {
                int slowIndex = merge.Predecessors.IndexOf(slowExit), hitIndex = merge.Predecessors.IndexOf(hit);
                var overrides = new Dictionary<Variable, Variable>();
                var hoisted = new List<Stmt>();
                var consistent = true;
                foreach (var p in merge.Statements.OfType<Phi>())
                {
                    var defIndex = Array.FindIndex(indirectSlow.Defines, d => d == p.Sources[slowIndex]);
                    if (defIndex >= 0 && indirectHit.Defines[defIndex] == p.Sources[hitIndex] && newDefines[defIndex] is { } defined)
                    {
                        overrides[p.Target] = defined;
                        continue;
                    }
                    if (Reconciles(state, p, slowIndex, hitIndex, regionDefined, call.Address, overrides, hoisted)) continue;
                    consistent = false;
                    break;
                }
                if (!consistent) continue;
                if (handler is null && head.Handler is null) CollapsePass.Collapse(head, merge, hit, [.. hoisted, op, dispatched], overrides, call.Address);
                else
                {
                    // 头块与两臂不在同一个保护区：留用慢臂的调用块，它的异常边原样保留。
                    slowCallBlock.Statements = [indirectSlow];
                    CollapsePass.Collapse(slowCallBlock, merge, hit, [.. hoisted, op, dispatched], overrides, call.Address);
                    for (var k = head.NormalSuccessors.Count() - 1; k >= 0; k--)
                        MachineFunction.RemoveEdgeAt(head, k);
                    head.Statements[^1] = new Jump(head.Statements[^1].Address, slowCallBlock.Start);
                    MachineFunction.AddEdge(head, slowCallBlock);
                    for (var i = 0; i < landing.Length; i++)
                    {
                        var phi = (Phi)handler!.Statements[i];
                        handler.Statements[i] = phi with { Sources = [.. phi.Sources.Select((source, k) => handler.Predecessors[k] == slowCallBlock ? landing[i] : source)] };
                    }
                    region.Remove(slowCallBlock);
                }
            }
            else if (head.Handler is not null) continue;
            else
            {
                for (var k = head.NormalSuccessors.Count() - 1; k >= 0; k--)
                    MachineFunction.RemoveEdgeAt(head, k);
                head.Statements.RemoveAt(head.Statements.Count - 1);
                head.Statements.Add(op);
                head.Statements.Add(dispatched);
            }
            state.Remove(region);
            state.interfaceData[data] = operand;
            state.Result.Hit(Template.InterfaceDispatch);
            changed = true;
        }
        return changed;
    }

    /// <summary>
    /// 落地块各 φ 在合并后的调用处的来源：几条异常边上须是同一个区域之外的值。查找破坏过的寄存器没有含义，不参与比较；
    /// 没有使用的 φ 取未定义值。对不上时为 null。
    /// </summary>
    private static Variable[]? LandingSources(IdiomState state, Block? handler, Block[] calling, HashSet<Variable> regionDefined)
    {
        if (handler is null) return [];
        var landing = new List<Variable>();
        foreach (var phi in handler.Statements.TakeWhile(s => s is Phi).Cast<Phi>())
        {
            var sources = phi.Sources.Where((source, k) => source.Version >= 0 && calling.Contains(handler.Predecessors[k])).Distinct().ToArray();
            if (sources is [var same] && !regionDefined.Contains(same)) landing.Add(same);
            else if (sources.Length == 0 || !state.Used(phi.Target, passed: true)) landing.Add(new(phi.Target.Storage, -1));
            else return null;
        }
        return [.. landing];
    }

    /// <summary>φ 的两侧展开后是同一个不读内存、只依赖区域之外的值的表达式时返回它；查找本身不改变这样的值，所以与走哪一臂无关。</summary>
    private static Expr? SameInBothArms(IdiomState state, Phi phi, int slowIndex, int hitIndex, HashSet<Variable> regionDefined)
    {
        var value = state.defs.Full(new Use(phi.Sources[hitIndex], phi.Target.Width));
        if (state.defs.Full(new Use(phi.Sources[slowIndex], phi.Target.Width)) != value) return null;
        foreach (var part in ExprMap.Walk(value))
            if (part is Load || part is Use use && regionDefined.Contains(use.Variable)) return null;
        return value;
    }
}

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
            var head = state.function.Blocks[dominators.Idom[merge.Index]];
            if (head == merge || state.removed.Contains(head) || head.Statements.LastOrDefault() is not Branch)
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
            // 其他 φ 在命中一侧取区域内部的值时：clang 把与查找无关的纯计算下沉进两臂时，两臂的值相同，提到头块定义一次；
            // 否则慢路径一侧必须是未定义值（或该 φ 没有实际使用），合并后改为未定义值
            var overrides = new Dictionary<Variable, Variable>();
            var hoisted = new List<Stmt>();
            var consistent = true;
            foreach (var p in phis.Where(p => p != selected[0] && regionDefined.Contains(p.Sources[hitIndex])))
            {
                if (SameInBothArms(state, p, slowIndex, hitIndex, regionDefined) is { } same)
                {
                    var value = state.Fresh(p.Target.Width);
                    hoisted.Add(new Define(call.Address, value, same));
                    overrides[p.Target] = value;
                    continue;
                }

                if (p.Sources[slowIndex].Version >= 0 && state.Used(p.Target))
                {
                    consistent = false;
                    break;
                }

                overrides[p.Target] = new Variable(p.Target.Storage, -1);
            }

            if (!consistent)
                continue;
            if (call.Arguments.Take(3).SelectMany(ExprMap.Walk).OfType<Use>().Any(u => regionDefined.Contains(u.Variable)))
                continue;
            if (state.defs.Expand(call.Arguments[2]) is not Const slot)
                continue;
            var target = state.defs.Expand(call.Arguments[0]);
            if (!MatchesFastPath(state, state.defs.Expand(new Use(selected[0].Sources[hitIndex], 64)), target, slot.Value))
                continue;
            var iface = state.defs.Expand(call.Arguments[1]);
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

    private static bool MatchesFastPath(IdiomState state, Expr fastData, Expr target, ulong slotValue)
    {
        // 命中一侧的值 = klass + (offset << 4) + vtable + slot * 16，klass = *obj
        // 槽位或者加在常量里（vtable + slot*16），或者先加到 offset 上再移位（(offset + slot) << 4）
        var terms = TermsPass.Terms(fastData);
        var constant = terms.OfType<Const>().Aggregate(0UL, (sum, c) => sum + c.Value);
        var scaled = terms.Where(t => t is not Const && t != new Load(target, 64)).ToList();
        if (!terms.Contains(new Load(target, 64)) || scaled is not [Binary { Op: BinOp.Shl, Right: Const { Value: 4 } } shifted])
            return false;
        return constant == (ulong)state.facts.RuntimeLayout.VtableMethodPointer((int)slotValue)
            || constant == (ulong)state.facts.RuntimeLayout.ClassVtable && (slotValue == 0 || ExprMap.Walk(shifted.Left).Contains(Expr.C(slotValue, 32)));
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
            if (slowCallBlock.Statements.LastOrDefault() is not Call { Op: null, Kind: CallKind.Indirect or CallKind.TailIndirect } indirectSlow
                || ReferenceEquals(indirectSlow, call)) continue;
            if (state.defs.Expand(indirectSlow.Target) is not Load { Width: 64 } slowLoad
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
                head = state.function.Blocks[dominators.Idom[merge.Index]];
                if (head == merge || state.removed.Contains(head) || head.Statements.LastOrDefault() is not Branch) continue;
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
            if (hitCallBlock.Statements.LastOrDefault() is not Call { Op: null } indirectHit || indirectHit.Kind != indirectSlow.Kind) continue;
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
            if (state.defs.Expand(call.Arguments[2]) is not Const slot) continue;
            var target = state.defs.Expand(call.Arguments[0]);
            if (state.defs.Expand(indirectHit.Target) is not Load { Width: 64 } hitLoad
                || !MatchesFastPath(state, hitLoad.Address, target, slot.Value)) continue;

            var iface = state.defs.Expand(call.Arguments[1]);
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
            Expr RewriteData(Expr expr)
            {
                var expanded = state.defs.Expand(expr);
                if (expanded is Load { Width: 64 } load)
                {
                    if (load.Address is Use ptr && ptr.Variable == result)
                        return new Load(new Use(data, 64), 64);
                    if (TermsPass.Terms(load.Address).OrderBy(t => t is not Const).ToArray() is [Const c, Use mPtr]
                        && mPtr.Variable == result && c.Value == methodOffset)
                        return new Load(new Binary(BinOp.Add, new Use(data, 64), Expr.C(methodOffset, 64), 64), 64);
                }
                return expanded;
            }
            var newDefines = indirectSlow.Defines.Select(d => state.Fresh(d.Width)).ToArray();
            var expandedSp = indirectSlow.StackPointer is { } sp ? state.defs.Expand(sp) : null;
            var dispatched = indirectSlow with
            {
                Target = new Load(new Use(data, 64), 64),
                Arguments = indirectSlow.Arguments.Select(RewriteData).ToArray(),
                StackPointer = expandedSp,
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
                    if (!regionDefined.Contains(p.Sources[hitIndex])) continue;
                    if (SameInBothArms(state, p, slowIndex, hitIndex, regionDefined) is { } same)
                    {
                        var value = state.Fresh(p.Target.Width);
                        hoisted.Add(new Define(call.Address, value, same));
                        overrides[p.Target] = value;
                        continue;
                    }
                    if (p.Sources[slowIndex].Version >= 0 && state.Used(p.Target)) { consistent = false; break; }
                    overrides[p.Target] = new Variable(p.Target.Storage, -1);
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
            else if (sources.Length == 0 || !state.Used(phi.Target)) landing.Add(new(phi.Target.Storage, -1));
            else return null;
        }
        return [.. landing];
    }

    /// <summary>φ 的两侧展开后是同一个不读内存、只依赖区域之外的值的表达式时返回它；查找本身不改变这样的值，所以与走哪一臂无关。</summary>
    private static Expr? SameInBothArms(IdiomState state, Phi phi, int slowIndex, int hitIndex, HashSet<Variable> regionDefined)
    {
        var value = state.defs.Expand(new Use(phi.Sources[hitIndex], phi.Target.Width));
        if (state.defs.Expand(new Use(phi.Sources[slowIndex], phi.Target.Width)) != value) return null;
        foreach (var part in ExprMap.Walk(value))
            if (part is Load || part is Use use && regionDefined.Contains(use.Variable)) return null;
        return value;
    }
}

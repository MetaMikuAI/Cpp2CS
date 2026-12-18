using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

internal static class GuardPass
{
    internal static bool Guard(this IdiomState state, Block head, Branch branch, int side, List<Block> chain, Block merge)
    {
        var statements = chain.SelectMany(b => b.Statements).ToList();
        var calls = statements.OfType<Call>().ToList();
        if (calls.Count == 0)
            return false;
        var helpers = calls.Select(c => state.owner.HelperOf(c)?.Kind).ToList();
        var condition = state.defs.Expand(branch.Condition);
        var loads = TopLoadsPass.TopLoads(condition).Distinct().ToList();
        if (loads.Count != 1)
            return false;
        var load = loads[0];
        bool Decides(ulong enter, ulong skip) => DirectionPass.Direction(condition, ReplacePass.Replace(load, enter)) == side && DirectionPass.Direction(condition, ReplacePass.Replace(load, skip)) == 1 - side;
        var spills = new SpillTracker(state, chain);

        // s_Il2CppMethodInitialized：读 1 字节守卫，区域内只有 InitMetadata(槽位)、置位写入、纯定义及私有溢出保存/重载。
        if (helpers.All(k => k == HelperKind.InitMetadata))
        {
            if (load is not { Width: 8, Address: Const guard } || !state.owner.guardSections.Any(s => s.Contains(guard.Value)))
                return false;
            var slots = new List<ulong>();
            var sets = 0;
            foreach (var stmt in statements)
            {
                switch (stmt)
                {
                    case Call call when state.defs.Expand(call.Arguments.FirstOrDefault() ?? Expr.C(0, 64)) is Const slot && state.facts.Usages.At(slot.Value) is not null:
                        slots.Add(slot.Value);
                        break;
                    case Store { Target: Const target } store when target.Value == guard.Value && state.defs.Expand(store.Value) is Const { Value: 1, Width: 8 }:
                        sets++;
                        break;
                    case Store store when spills.TryRecordStore(store):
                        break;
                    case Define { Value: Const or Symbol or Insert { Base: Unknown, Value: Const, Low: 0 } } or Nop or Jump:
                        break;
                    case Define define when spills.TryAcceptDefine(define):
                        break;
                    default:
                        return false;
                }
            }

            if (sets == 0 || !Decides(0, 1) || state.Merge(head, chain, merge, null, null, spills.ResolveInside) is not { } overrides)
                return false;
            if (state.recording)
                state.Record(Template.MetadataInitGuard, head, state.Start(head), new() { ["merge"] = merge.Start }, new() { ["guard"] = guard.Value, ["slots"] = slots.ToArray(), ["helpers"] = calls.Select(c => ((Const)c.Target).Value).Distinct().ToArray(), });
            CollapsePass.Collapse(head, merge, head, [], overrides, branch.Address);
            state.Remove(chain);
            state.initializedGuards.Add((head, guard.Value));
            state.Result.GuardSlots[guard.Value] = [.. state.Result.GuardSlots.GetValueOrDefault(guard.Value, []).Union(slots).Order()];
            state.Result.MetadataGuardBranches.Add(branch.Address);
            state.Result.InitializedSlots.UnionWith(slots);
            state.Result.Hit(Template.MetadataInitGuard);
            return true;
        }

        if (calls.Count != 1 || calls[0].Arguments.Length == 0)
            return false;
        var helperCall = calls[0];
        var argument = helperCall.Arguments[0];
        var regionDefined = DefinedPass.Defined(chain);
        if (ExprMap.Walk(argument).OfType<Use>().Any(u => regionDefined.Contains(u.Variable)))
            return false;
        var subject = state.defs.Expand(argument);
        Expr Field(int offset) => Fold.Simplify(new Binary(BinOp.Add, subject, Expr.C((ulong)offset, 64), 64));
        var (kind, template, enter, skip, offset, width, returnsArgument) = helpers[0] switch
        {
            HelperKind.ClassInit => (OpKind.RunClassConstructor, Template.ClassConstructorGuard, 0UL, 1UL, state.facts.RuntimeLayout.ClassCctorFinishedOrNoCctor, 32, false),
            HelperKind.InitializedTypeInfo => (OpKind.InitClass, Template.InitClassGuard, 0UL, 1UL, state.facts.RuntimeLayout.ClassBitflags1, 8, true),
            HelperKind.InitMethodRgctx => (OpKind.InitMethodRgctx, Template.MethodRgctxGuard, 0UL, 0x1000UL, state.facts.RuntimeLayout.MethodRgctxData, 64, true),
            _ => default,
        };
        if (width == 0 || load.Address != Field(offset) || !Decides(enter, skip))
            return false;
        if (kind == OpKind.InitClass)
        {
            if (!ClassInitializationFlags.IsBitTest(condition, load))
                return false;
        }
        else if (load.Width != width)
            return false;
        // 区域内除 helper 调用外只允许纯定义、私有未逃逸栈槽保存/重载，及对守卫字段的重新读取
        foreach (var stmt in statements)
        {
            if (stmt is Nop or Jump || ReferenceEquals(stmt, helperCall)) continue;
            if (stmt is Store store && spills.TryRecordStore(store)) continue;
            if (stmt is Define { Value: Const or Symbol }) continue;
            if (stmt is Define d && (ClassInitializationFlags.IsReload(state.defs.Expand(d.Value), load) || spills.TryAcceptDefine(d))) continue;
            return false;
        }
        var result = returnsArgument && helperCall.Defines.Length > 0 ? helperCall.Defines[0] : null;
        if (result is not null && statements.Any(s => ExprMap.Operands(s).SelectMany(ExprMap.Walk).OfType<Use>().Any(u => u.Variable == result)))
            return false;
        var reload = new List<Stmt>();
        var reloaded = new Dictionary<Expr, Variable>();
        Variable Reload(Expr value)
        {
            if (reloaded.TryGetValue(value, out var previous))
                return previous;
            var variable = state.Fresh();
            var source = ExprMap.Map(value, e => e == load ? new Load(Fold.Simplify(new Binary(BinOp.Add, argument, Expr.C((ulong)offset, 64), 64)), load.Width) : null);
            reload.Add(new Define(helperCall.Address, variable, source));
            reloaded[value] = variable;
            return variable;
        }

        if (state.Merge(head, chain, merge, result is null ? null : subject, v => state.defs.Expand(new Use(v, 64)) is var value && ClassInitializationFlags.IsReload(value, load) ? Reload(value) : null, spills.ResolveInside) is not { } merged)
            return false;
        var op = new Call(helperCall.Address, CallKind.Direct, helperCall.Target)
        {
            Op = new RuntimeOp(kind, subject is Symbol { Kind: SymbolKind.Class } c ? c.Value : null),
            Arguments = [argument],
        };
        var at = state.recording ? state.Start(head, argument) : default;
        if (state.recording && state.Location(subject, head, at) is { } where)
            state.Record(template, head, at, new() { ["merge"] = merge.Start }, new() { ["subject"] = where, ["helper"] = ((Const)helperCall.Target).Value });
        CollapsePass.Collapse(head, merge, head, [op, .. reload], merged, branch.Address);
        state.Remove(chain);
        state.Result.Hit(template);
        return true;
    }

    /// <summary>跟踪守卫体内私有未逃逸栈槽的一写一读溢出保存与重载，并把重载还原为纯表达式供合流比较。</summary>
    private sealed class SpillTracker(IdiomState state, List<Block> chain)
    {
        private readonly Dictionary<long, (int Width, Expr Value)> slots = [];
        private readonly Dictionary<Variable, Expr> localValues = [];
        private FrameModel? frameModel;

        public bool TryRecordStore(Store store)
        {
            if (store.Target is not FrameAddress { Offset: < 0 } slot) return false;
            var value = ResolveLocal(store.Value);
            if (ExprMap.Walk(value).Any(e => e is Load or Intrinsic or Unknown)) return false;
            frameModel ??= new FrameModel(state.function, state.owner.CallEffects);
            var bytes = store.Value.Width / 8;
            if (bytes <= 0 || !frameModel.UnobservedOutside(chain, slot.Offset, bytes)) return false;
            foreach (var existing in slots.Where(p => slot.Offset < p.Key + p.Value.Width / 8 && p.Key < slot.Offset + bytes).Select(p => p.Key).ToArray())
                slots.Remove(existing);
            slots[slot.Offset] = (store.Value.Width, value);
            return true;
        }

        public bool TryAcceptDefine(Define define)
        {
            var resolved = ResolveLocal(define.Value);
            if (ExprMap.Walk(resolved).Any(e => e is Load or Intrinsic or Unknown)) return false;
            localValues[define.Target] = resolved;
            return true;
        }

        public Expr ResolveInside(Variable variable) => ResolveLocal(new Use(variable, variable.Width));

        private Expr ResolveLocal(Expr expr, int depth = 16)
        {
            if (depth == 0) return expr;
            return Fold.Simplify(ExprMap.Map(expr, part =>
            {
                if (part is Use use)
                {
                    if (localValues.TryGetValue(use.Variable, out var local))
                        return Fold.Convert(ConvKind.Truncate, ResolveLocal(local, depth - 1), use.Width);
                    if (state.defs.Raw(use.Variable) is { } raw && !ExprMap.Walk(raw).Any(e => e is Load or Intrinsic or Unknown))
                        return Fold.Convert(ConvKind.Truncate, ResolveLocal(raw, depth - 1), use.Width);
                    return null;
                }
                if (part is Load { Address: FrameAddress { Offset: < 0 } slot } load
                    && slots.TryGetValue(slot.Offset, out var saved) && load.Width <= saved.Width)
                    return load.Width == saved.Width ? saved.Value : Fold.Extract(saved.Value, 0, load.Width);
                return null;
            }));
        }
    }
}

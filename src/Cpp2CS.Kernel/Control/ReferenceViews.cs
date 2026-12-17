using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Recovery.Control;

/// <summary>
/// 按类型检查的路径精化引用的静态类型：条件或检查（isinst/继承判断、与 null 比较）成功的一侧把对象看作检查类型，
/// 合并处保留 null 与已检查类型的并；只用局部变量和实参上的结果把后续读取写成 CheckedCast（castclass）。
/// </summary>
internal static class ReferenceViews
{
    public static ManagedBody Run(ManagedBody body, ManagedTypes types) => new Pass(body, types).Run();

    private enum RefKind : byte { None, Null, Typed }
    private readonly record struct Ref(RefKind Kind, TypeRef? Type)
    {
        public static readonly Ref None = new(RefKind.None, null);
        public static readonly Ref Null = new(RefKind.Null, null);
        public static Ref Typed(TypeRef type) => new(RefKind.Typed, type);
    }

    private readonly record struct RefKey(bool IsArgument, int Index, Variable? Variable);

    private sealed class Pass
    {
        private readonly ManagedBody body;
        private readonly ManagedTypes types;
        private readonly Dictionary<ulong, int> blockIndex;
        private readonly Dictionary<Variable, ManagedValue> flagDefinitions = new();
        private readonly Dictionary<Variable, List<ManagedValue?>> definitions = new();
        private readonly Dictionary<Variable, (RefKey Source, TypeRef Target)> aliases = new();
        private readonly Dictionary<int, Dictionary<RefKey, Ref>> states = new();

        public Pass(ManagedBody body, ManagedTypes types)
        {
            this.body = body;
            this.types = types;
            blockIndex = body.Blocks.Select((b, i) => (b, i)).ToDictionary(p => p.b.Address, p => p.i);
            foreach (var statement in body.Blocks.SelectMany(b => b.Statements))
            {
                if (statement is ManagedAssignment assignment)
                {
                    Define(assignment.Target.Variable, assignment.Value);
                    if (types.Kind(assignment.Target.Type) == TypeKind.Bool
                        && (assignment.Value is ComparisonValue or NegatedValue
                            || assignment.Value is LocalValue { Type: var boolType } && types.Kind(boolType) == TypeKind.Bool))
                        flagDefinitions.TryAdd(assignment.Target.Variable, assignment.Value);
                }
                if (statement is ManagedCall { Result: { } result }) Define(result.Variable, null);
                foreach (var edge in ManagedValues.Edges(statement))
                    foreach (var copy in edge.Copies) Define(copy.Target.Variable, copy.Value);
            }
            foreach (var (variable, list) in definitions)
                if (list.Count == 1 && list[0] is IsInstValue cast && KeyOf(cast.Operand) is { } source)
                    aliases[variable] = (source, cast.Target);
        }

        private void Define(Variable variable, ManagedValue? value)
        {
            if (!definitions.TryGetValue(variable, out var list)) definitions[variable] = list = [];
            list.Add(value);
        }

        public ManagedBody Run()
        {
            var blocks = body.Blocks;
            if (blocks.Count == 0) return body;
            var work = new Queue<int>();
            states[0] = new Dictionary<RefKey, Ref>();
            work.Enqueue(0);
            foreach (var region in body.Regions)
                if (blockIndex.TryGetValue(region.HandlerEntry, out var handler) && !states.ContainsKey(handler))
                {
                    states[handler] = new Dictionary<RefKey, Ref>();
                    work.Enqueue(handler);
                }
            var queued = new HashSet<int>(work);
            var rounds = 0;
            while (work.Count > 0 && rounds++ < 4096)
            {
                var index = work.Dequeue();
                queued.Remove(index);
                if (states[index] is not { } input) continue;
                var state = new Dictionary<RefKey, Ref>(input);
                foreach (var statement in blocks[index].Statements)
                {
                    if (Propagate(statement, state, work, queued)) break;
                }
            }
            return Rewrite();
        }

        private void Enqueue(int target, Dictionary<RefKey, Ref> incoming, Queue<int> work, HashSet<int> queued)
        {
            if (!states.TryGetValue(target, out var existing))
            {
                states[target] = new Dictionary<RefKey, Ref>(incoming);
                if (queued.Add(target)) work.Enqueue(target);
                return;
            }
            var merged = MergeStates(existing, incoming);
            if (Same(merged, existing)) return;
            states[target] = merged;
            if (queued.Add(target)) work.Enqueue(target);
        }

        private Dictionary<RefKey, Ref> MergeStates(Dictionary<RefKey, Ref> a, Dictionary<RefKey, Ref> b)
        {
            var result = new Dictionary<RefKey, Ref>();
            foreach (var key in a.Keys.Concat(b.Keys).Distinct())
            {
                var joined = Combine(a.GetValueOrDefault(key), b.GetValueOrDefault(key));
                if (joined.Kind != RefKind.None) result[key] = joined;
            }
            return result;
        }

        private static bool Same(Dictionary<RefKey, Ref> a, Dictionary<RefKey, Ref> b) =>
            a.Count == b.Count && a.All(p => b.TryGetValue(p.Key, out var other) && other == p.Value);

        private Ref Combine(Ref a, Ref b)
        {
            if (a.Kind == RefKind.None || b.Kind == RefKind.None) return Ref.None;
            if (a.Kind == RefKind.Null && b.Kind == RefKind.Null) return Ref.Null;
            if (a.Kind == RefKind.Null) return b;
            if (b.Kind == RefKind.Null) return a;
            if (a.Type is null || b.Type is null) return Ref.None;
            if (a.Type.Equals(b.Type)) return a;
            if (types.IsAssignable(a.Type, b.Type)) return b;
            if (types.IsAssignable(b.Type, a.Type)) return a;
            return Ref.None;
        }

        /// <summary>按语句更新块内状态；遇到终结语句时把出边状态并入目标块并返回 true。</summary>
        private bool Propagate(ManagedStatement statement, Dictionary<RefKey, Ref> state, Queue<int> work, HashSet<int> queued)
        {
            switch (statement)
            {
                case ManagedCheck check:
                    RefineCondition(check.Condition, false, state);
                    return false;
                case ManagedAssignment assignment:
                    TransferAssignment(assignment.Target, assignment.Value, state);
                    return false;
                case ManagedCall call:
                    if (call.Result is { } result && KeyOf(result) is { } resultKey) state.Remove(resultKey);
                    return false;
                case ManagedAwait await:
                    if (await.Result is { } awaited && KeyOf(awaited) is { } awaitKey) state.Remove(awaitKey);
                    return false;
                case ManagedBranch branch:
                    {
                        var taken = new Dictionary<RefKey, Ref>(state);
                        RefineCondition(branch.Condition, true, taken);
                        ApplyCopies(taken, branch.Taken.Copies);
                        if (blockIndex.TryGetValue(branch.Taken.Target, out var takenIndex)) Enqueue(takenIndex, taken, work, queued);
                        var fallthrough = new Dictionary<RefKey, Ref>(state);
                        RefineCondition(branch.Condition, false, fallthrough);
                        ApplyCopies(fallthrough, branch.Fallthrough.Copies);
                        if (blockIndex.TryGetValue(branch.Fallthrough.Target, out var fallthroughIndex)) Enqueue(fallthroughIndex, fallthrough, work, queued);
                        return true;
                    }
                case ManagedJump jump:
                    ApplyCopies(state, jump.Edge.Copies);
                    if (blockIndex.TryGetValue(jump.Edge.Target, out var jumpIndex)) Enqueue(jumpIndex, state, work, queued);
                    return true;
                case ManagedSwitch table:
                    foreach (var edge in table.Cases)
                    {
                        var branchState = new Dictionary<RefKey, Ref>(state);
                        ApplyCopies(branchState, edge.Copies);
                        if (blockIndex.TryGetValue(edge.Target, out var target)) Enqueue(target, branchState, work, queued);
                    }
                    return true;
                case ManagedReturn or ManagedThrow or ManagedRethrow or ManagedEndFault or ManagedHole { Terminal: true }:
                    return true;
                default:
                    return false;
            }
        }

        private void TransferAssignment(LocalValue target, ManagedValue value, Dictionary<RefKey, Ref> state)
        {
            if (KeyOf(target) is not { } key) return;
            state.Remove(key);
            if (!ManagedTypes.IsReferenceType(target.Type)) return;
            var refined = RefOfValue(value, state);
            if (refined.Kind == RefKind.None) return;
            if (refined.Kind == RefKind.Typed && (refined.Type is null or GenericParameterRef || !types.IsAssignable(refined.Type, target.Type))) return;
            state[key] = refined;
        }

        private void ApplyCopies(Dictionary<RefKey, Ref> state, IReadOnlyList<ManagedCopy> copies)
        {
            if (copies.Count == 0) return;
            var snapshot = new Dictionary<RefKey, Ref>(state);
            var updates = new List<(RefKey Key, Ref Value)>();
            foreach (var copy in copies)
            {
                if (KeyOf(copy.Target) is not { } key) continue;
                if (!ManagedTypes.IsReferenceType(copy.Target.Type)) { updates.Add((key, Ref.None)); continue; }
                var refined = RefOfValue(copy.Value, snapshot);
                if (refined.Kind == RefKind.Typed && (refined.Type is null or GenericParameterRef || !types.IsAssignable(refined.Type, copy.Target.Type)))
                    refined = Ref.None;
                updates.Add((key, refined));
            }
            foreach (var (key, value) in updates)
            {
                state.Remove(key);
                if (value.Kind != RefKind.None) state[key] = value;
            }
        }

        private Ref RefOfValue(ManagedValue value, Dictionary<RefKey, Ref> state)
        {
            switch (value)
            {
                case ConstantValue { Bits: 0 } constant when ManagedTypes.IsReferenceType(constant.Type) || constant.Type is GenericParameterRef:
                    return Ref.Null;
                case LocalValue local:
                    return KeyOf(local) is { } localKey ? LookupKey(localKey, state, []) : Ref.None;
                case ArgumentValue argument:
                    return KeyOf(argument) is { } argumentKey ? LookupKey(argumentKey, state, []) : Ref.None;
                case IsInstValue cast when ManagedTypes.IsReferenceType(cast.Target):
                    if (LookupValue(cast.Operand, state) is { Kind: RefKind.Typed, Type: { } sourceType }
                        && (sourceType.Equals(cast.Target) || types.IsAssignable(sourceType, cast.Target)))
                        return Ref.Typed(sourceType);
                    return Ref.Typed(cast.Target);
                case CheckedCastValue cast when ManagedTypes.IsReferenceType(cast.Target):
                    return Ref.Typed(cast.Target);
                case HoleValue:
                    return Ref.None;
                default:
                    return ManagedTypes.IsReferenceType(value.Type) && value.Type is not GenericParameterRef
                        ? Ref.Typed(value.Type) : Ref.None;
            }
        }

        private Ref LookupValue(ManagedValue value, Dictionary<RefKey, Ref> state) =>
            KeyOf(value) is { } key ? LookupKey(key, state, []) : RefOfValue(value, state);

        private Ref LookupKey(RefKey key, Dictionary<RefKey, Ref> state, HashSet<Variable> active)
        {
            var best = state.GetValueOrDefault(key);
            if (key.Variable is { } variable && aliases.TryGetValue(variable, out var alias) && active.Add(variable))
            {
                var source = LookupKey(alias.Source, state, active);
                active.Remove(variable);
                if (source.Kind == RefKind.Typed && source.Type is { } type
                    && (type.Equals(alias.Target) || types.IsAssignable(type, alias.Target))
                    && (best.Kind != RefKind.Typed || best.Type is { } bestType && types.IsAssignable(type, bestType) && !type.Equals(bestType)))
                    best = Ref.Typed(type);
            }
            return best;
        }

        private void RefineCondition(ManagedValue condition, bool truth, Dictionary<RefKey, Ref> state, int depth = 0)
        {
            if (depth > 8) return;
            switch (condition)
            {
                case NegatedValue negated:
                    RefineCondition(negated.Operand, !truth, state, depth + 1);
                    return;
                case LocalValue { Variable: var variable } when types.Kind(condition.Type) == TypeKind.Bool
                    && flagDefinitions.TryGetValue(variable, out var definition):
                    RefineCondition(definition, truth, state, depth + 1);
                    return;
                case BooleanValue boolean:
                    if (boolean.IsAnd ? truth : !truth)
                    {
                        RefineCondition(boolean.Left, truth, state, depth + 1);
                        RefineCondition(boolean.Right, truth, state, depth + 1);
                    }
                    return;
                case ComparisonValue { Condition: Cond.Eq or Cond.Ne } comparison:
                    {
                        ManagedValue other;
                        if (comparison.Right is ConstantValue { Bits: 0 }) other = comparison.Left;
                        else if (comparison.Left is ConstantValue { Bits: 0 }) other = comparison.Right;
                        else return;
                        if (types.Kind(other.Type) == TypeKind.Bool && other is LocalValue or ArgumentValue)
                        {
                            RefineCondition(other, comparison.Condition == Cond.Eq ? !truth : truth, state, depth + 1);
                            return;
                        }
                        var equality = (comparison.Condition == Cond.Eq) == truth;
                        if (other is IsInstValue { Target: var target } test)
                        {
                            if (!equality && ManagedTypes.IsReferenceType(target) && KeyOf(test.Operand) is { } key
                                && (ManagedTypes.IsReferenceType(test.Operand.Type) || test.Operand.Type is GenericParameterRef))
                                RefineKeyType(state, key, target);
                            return;
                        }
                        if (ManagedTypes.IsReferenceType(other.Type) && KeyOf(other) is { } compared)
                        {
                            if (equality) state[compared] = Ref.Null;
                            return;
                        }
                        return;
                    }
            }
        }

        private void RefineKeyType(Dictionary<RefKey, Ref> state, RefKey key, TypeRef type)
        {
            var old = state.GetValueOrDefault(key);
            if (old.Kind == RefKind.Typed && old.Type is { } existing && !existing.Equals(type)
                && types.IsAssignable(existing, type))
                return;
            state[key] = Ref.Typed(type);
        }

        private ManagedBody Rewrite()
        {
            var rewritten = new List<ManagedBlock>(body.Blocks.Count);
            for (var i = 0; i < body.Blocks.Count; i++)
            {
                var block = body.Blocks[i];
                if (!states.TryGetValue(i, out var input))
                {
                    rewritten.Add(block);
                    continue;
                }
                var state = new Dictionary<RefKey, Ref>(input);
                var statements = new List<ManagedStatement>(block.Statements.Count);
                foreach (var statement in block.Statements)
                {
                    if (statement is ManagedBranch branch)
                    {
                        var takenState = new Dictionary<RefKey, Ref>(state);
                        RefineCondition(branch.Condition, true, takenState);
                        var fallthroughState = new Dictionary<RefKey, Ref>(state);
                        RefineCondition(branch.Condition, false, fallthroughState);
                        statements.Add(branch with
                        {
                            Condition = RewriteValue(branch.Condition, state),
                            Taken = RewriteEdge(branch.Taken, takenState),
                            Fallthrough = RewriteEdge(branch.Fallthrough, fallthroughState),
                        });
                        break;
                    }
                    if (statement is ManagedJump jump)
                    {
                        statements.Add(jump with { Edge = RewriteEdge(jump.Edge, state) });
                        break;
                    }
                    if (statement is ManagedSwitch table)
                    {
                        var rewrittenTable = table with
                        {
                            Index = RewriteValue(table.Index, state),
                            Cases = table.Cases.Select(edge => RewriteEdge(edge, state)).ToArray(),
                        };
                        statements.Add(rewrittenTable);
                        break;
                    }
                    var current = RewriteStatement(statement, state);
                    statements.Add(current);
                    if (statement is ManagedCheck check) RefineCondition(check.Condition, false, state);
                    else if (statement is ManagedAssignment assignment) TransferAssignment(assignment.Target, assignment.Value, state);
                    else if (statement is ManagedCall { Result: { } result } && KeyOf(result) is { } resultKey) state.Remove(resultKey);
                    else if (statement is ManagedAwait { Result: { } awaited } && KeyOf(awaited) is { } awaitKey) state.Remove(awaitKey);
                    if (statement is ManagedReturn or ManagedThrow or ManagedRethrow or ManagedEndFault or ManagedHole { Terminal: true })
                        break;
                }
                rewritten.Add(block with { Statements = statements });
            }
            return body with { Blocks = rewritten };
        }

        private ManagedStatement RewriteStatement(ManagedStatement statement, Dictionary<RefKey, Ref> state) =>
            ManagedValues.Map(statement, value => RewriteValue(value, state));

        private ManagedEdge RewriteEdge(ManagedEdge edge, Dictionary<RefKey, Ref> state) =>
            edge with { Copies = edge.Copies.Select(c => c with { Value = RewriteValue(c.Value, state) }).ToArray() };

        private ManagedValue RewriteValue(ManagedValue value, Dictionary<RefKey, Ref> state)
        {
            switch (value)
            {
                case AddressValue or IsInstValue or CheckedCastValue:
                    return value;
                case LocalValue local:
                    if (ManagedTypes.IsReferenceType(local.Type) && KeyOf(local) is { } localKey && LookupKey(localKey, state, []) is { Kind: RefKind.Typed, Type: { } localType }
                        && !localType.Equals(local.Type) && localType is not GenericParameterRef && types.IsAssignable(localType, local.Type))
                        return new CheckedCastValue(local, localType);
                    return local;
                case ArgumentValue argument:
                    if (ManagedTypes.IsReferenceType(argument.Type) && KeyOf(argument) is { } argumentKey && LookupKey(argumentKey, state, []) is { Kind: RefKind.Typed, Type: { } argumentType }
                        && !argumentType.Equals(argument.Type) && argumentType is not GenericParameterRef && types.IsAssignable(argumentType, argument.Type))
                        return new CheckedCastValue(argument, argumentType);
                    return argument;
                default:
                    return ManagedValues.Map(value, child => RewriteValue(child, state));
            }
        }

        private static RefKey? KeyOf(ManagedValue value) => value switch
        {
            LocalValue local => new RefKey(false, 0, local.Variable),
            ArgumentValue argument => new RefKey(true, argument.Index, null),
            _ => null,
        };
    }
}

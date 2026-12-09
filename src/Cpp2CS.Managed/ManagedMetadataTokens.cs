using Cpp2CS.Ir;

namespace Cpp2CS.Managed;

/// <summary>将已核实的槽消费点与托管普通控制流上的显式 ldstr/ldtoken 核对。守卫的编译器归属及原生用途另证。</summary>
internal static class ManagedMetadataTokens
{
    internal static Symbol? Token(ManagedValue? value) => value switch
    {
        StringValue s => new(SymbolKind.String, s.Text),
        TypeHandleValue t => new(SymbolKind.Type, t.Target),
        FieldHandleValue f => new(SymbolKind.Field, f.Field),
        MethodHandleValue m => new(SymbolKind.Method, m.Method),
        _ => null,
    };

    internal static bool Match(ManagedBody body, ulong start, ProgramModel model, IReadOnlyCollection<ulong> slots,
        IEnumerable<(ulong Slot, Symbol Token, ManagedStatement Statement)> consumers)
    {
        if (body.Regions.Count != 0 || body.Blocks.Count == 0 || slots.Count == 0) return false;
        var byToken = new Dictionary<Symbol, ulong>();
        foreach (var slot in slots)
        {
            if (model.WritableUsageAt(slot) is not { Kind: UsageKind.StringLiteral or UsageKind.Il2CppType or UsageKind.FieldInfo
                    or UsageKind.MethodDef or UsageKind.MethodRef } usage || !model.PreservesLiteralIdentity(usage)
                || !byToken.TryAdd(Symbol.FromUsage(usage), slot)) return false;
        }
        var missing = new Dictionary<(Symbol Token, ulong Site), ManagedStatement>();
        foreach (var site in consumers.GroupBy(c => c.Statement.Address))
        {
            var statement = site.First().Statement;
            foreach (var row in site)
                if (!ReferenceEquals(row.Statement, statement) || !byToken.TryGetValue(row.Token, out var slot) || slot != row.Slot
                    || !missing.TryAdd((row.Token, site.Key), statement)) return false;
        }
        if (!byToken.Keys.ToHashSet().SetEquals(missing.Keys.Select(c => c.Token))) return false;
        var blocks = new Dictionary<ulong, ManagedBlock>();
        foreach (var block in body.Blocks)
            if (!blocks.TryAdd(block.Address, block)) return false;

        // 合流后的区域须可以从方法入口到达，且没有绕开合流点的外部来路。只认普通无环控制流。
        var visited = new Dictionary<ulong, bool>();
        var active = new HashSet<ulong>();
        var pending = new Stack<(ulong Address, bool Inside, bool Exit)>();
        pending.Push((body.Blocks[0].Address, false, false));
        while (pending.TryPop(out var point))
        {
            if (point.Exit) { active.Remove(point.Address); continue; }
            var inside = point.Inside || point.Address == start;
            if (visited.TryGetValue(point.Address, out var prior))
            {
                if (prior != inside || active.Contains(point.Address)) return false;
                continue;
            }
            if (!blocks.TryGetValue(point.Address, out var block) || block.Statements.Count == 0) return false;
            visited.Add(point.Address, inside);
            active.Add(point.Address);
            pending.Push((point.Address, inside, true));
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                var terminal = statement is ManagedJump or ManagedBranch or ManagedSwitch or ManagedReturn or ManagedThrow or ManagedHole { Terminal: true };
                if (terminal != (i == block.Statements.Count - 1) || inside && !Observe(statement)) return false;
            }
            var end = block.Statements[^1];
            if (end is ManagedSwitch { Cases.Count: 0 }) return false;
            if (end is ManagedBranch { Condition: ConstantValue predicate } branch)
                pending.Push((predicate.Bits != 0 ? branch.Taken.Target : branch.Fallthrough.Target, inside, false));
            else if (end is ManagedSwitch { Index: ConstantValue index } table)
            {
                if (index.Width > 32 || index.Bits >= (ulong)table.Cases.Count) return false;
                pending.Push((table.Cases[(int)index.Bits].Target, inside, false));
            }
            else
                foreach (var edge in ManagedValues.Edges(end)) pending.Push((edge.Target, inside, false));
        }
        return visited.ContainsKey(start) && missing.Count == 0;

        bool Observe(ManagedStatement statement)
        {
            if (statement is ManagedHole or ManagedAwait or ManagedEndFault or ManagedRethrow) return false;
            foreach (var value in ManagedValues.Walk(statement))
            {
                if (value is HoleValue || PendingAccess.Of(value) is not null || value.Type is PointerRef) return false;
                // 位置、实参序号或选择臂已经绑定。核对原语句实例，并计入包括条件和边复制在内的全部出现次数。
                if (Token(value) is { } token && (!missing.Remove((token, statement.Address), out var bound) || !ReferenceEquals(bound, statement))) return false;
            }
            return true;
        }
    }
}

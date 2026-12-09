using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

using Storage = Cpp2CS.Ir.Storage;

public sealed partial class MachineFunction
{
    /// <summary>原生代码之外的合成块地址下界。</summary>
    internal const ulong SyntheticBlockBase = 1UL << 62;
    // 一次图变换内已分配的标签递增；下次变换从当前图重新排除已占用的地址。
    internal static Func<ulong> SyntheticLabels(IEnumerable<Block> blocks)
    {
        HashSet<ulong>? occupied = null;
        var next = SyntheticBlockBase;
        return () =>
        {
            occupied ??= blocks.Select(b => b.Start).ToHashSet();
            while (occupied.Contains(next)) next++;
            return next++;
        };
    }

    // 一次路径复制内，各物理存储独立递增。历史寄存器写也占用原来的 SSA 编号。
    internal Func<Variable, Variable> PathVersions()
    {
        Dictionary<Storage, int>? versions = null;
        return variable =>
        {
            versions ??= Blocks.SelectMany(b => b.Statements).SelectMany(s => s.Definitions())
                .Concat(Dead.Select(d => d.Define.Target)).GroupBy(v => v.Storage)
                .ToDictionary(g => g.Key, g => g.Max(v => v.Version) + 1);
            return variable with { Version = versions[variable.Storage]++ };
        };
    }

    /// <summary>当前语句及 SSA 定义位置的快照；修改语句后重新建立。归档定义没有活动程序点。</summary>
    internal Dictionary<Variable, (Stmt Producer, StatementPoint? Point)> IndexDefinitions(bool includeArchived = false)
    {
        var sources = new Dictionary<Variable, (Stmt Producer, StatementPoint? Point)>();
        foreach (var block in Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                foreach (var variable in statement.Definitions()) sources.Add(variable, (statement, new(block, i)));
            }
        if (includeArchived)
            foreach (var (_, dead) in Dead) sources.TryAdd(dead.Target, (dead, null));
        return sources;
    }

    private int? nextTemporary;

    internal Variable FreshTemporary() => FreshTemporary(64);

    internal static HashSet<Variable> DefinedIn(IEnumerable<Block> region) =>
        region.SelectMany(b => b.Statements).SelectMany(s => s.Definitions()).ToHashSet();

    // 替换 SSA 使用时保留汇合边的顺序，并同步替换寄存器历史里仍可查询的使用。
    internal void ReplaceUses(IReadOnlyDictionary<Variable, Variable> replacements)
    {
        if (replacements.Count == 0) return;
        Expr Rewrite(Expr expression) => PathCopy.Rewrite(expression, replacements);
        foreach (var block in Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                block.Statements[i] = block.Statements[i] is Phi phi && phi.Sources.Any(v => v is not null && replacements.ContainsKey(v))
                    ? phi with { Sources = phi.Sources.Select(v => v is null ? null! : PathCopy.Project(v, replacements)).ToArray() }
                    : ExprMap.MapOperands(block.Statements[i], Rewrite);
        for (var i = 0; i < Dead.Count; i++)
        {
            var (owner, definition) = Dead[i];
            Dead[i] = (owner, (Define)ExprMap.MapOperands(definition, Rewrite));
        }
    }

    /// <summary>同一图的规则与嵌套清理共用编号。已删除的定义仍用于回溯机器状态，其编号也须保留。</summary>
    internal Variable FreshTemporary(int width)
    {
        nextTemporary ??= checked(Blocks.SelectMany(b => b.Statements).Concat(Dead.Select(d => d.Define))
            .SelectMany(ReferencedStorage).Where(s => s.Bank == Bank.Temp).Select(s => s.Index).DefaultIfEmpty(-1).Max() + 1);
        var index = nextTemporary.Value;
        nextTemporary = checked(index + 1);
        return new(new Storage(Bank.Temp, index, width), 1);
    }

    private static IEnumerable<Storage> ReferencedStorage(Stmt statement)
    {
        foreach (var target in statement.Definitions()) yield return target.Storage;
        switch (statement)
        {
            case { RegisterWrite: { } storage }: yield return storage; break;
            case Phi p:
                foreach (var source in p.Sources.OfType<Variable>()) yield return source.Storage;
                break;
            case Call c:
                foreach (var source in c.Sources) yield return source;
                foreach (var result in c.Results) yield return result;
                foreach (var access in c.Memory) yield return access.Cell;
                break;
        }
        foreach (var part in ExprMap.Operands(statement).SelectMany(ExprMap.Walk))
            switch (part)
            {
                case Use u: yield return u.Variable.Storage; break;
                case Read r: yield return r.Storage; break;
                case Entry e: yield return e.Storage; break;
            }
    }
}

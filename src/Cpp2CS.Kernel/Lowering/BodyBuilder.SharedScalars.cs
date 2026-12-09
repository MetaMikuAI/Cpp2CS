using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Models.Effects;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Lowering;

internal sealed partial class BodyBuilder
{
    private sealed record ScalarOrigin(Define Definition, Block Block, int Index, List<ManagedStatement> Output,
        int Position, IReadOnlySet<Stmt> Users)
    {
        internal ManagedAssignment? Assignment { get; set; }
        internal int Count { get; set; }
        internal bool Placed { get; set; }
    }

    private readonly Dictionary<OpSym, ScalarOrigin> scalarOrigins = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<ManagedValue, (ScalarOrigin Origin, ulong Block, ulong Address)> scalarUses =
        new(ReferenceEqualityComparer.Instance);
    private (Block Block, int Index)? scalarUse;

    private void NoteScalar(Define definition, Block block, int index, List<ManagedStatement> output)
    {
        // 通用寄存器或向量低位上的同一个标量；宽寄存器的其它位必须已证为零。
        var op = SymTable.Resolve(values.Of(definition.Target)) switch
        {
            OpSym scalar => scalar,
            ConcatSym { Parts: [OpSym scalar, ..] } concat when concat.Parts.Skip(1).All(SymTable.IsZero) => scalar,
            _ => null,
        };
        if (op is null || scalarOrigins.ContainsKey(op) || effects.Uses.Count(definition.Target) < 2) return;
        // 传送已有值没有再次计算。符号驻留可能合并多处定义，使用点还须读取本次 SSA 版本。
        if (ExprMap.Walk(definition.Value).OfType<Use>().Any(u => SymTable.Segments(values.Of(u.Variable)).Contains(op))) return;
        var users = effects.Uses[definition.Target].ToHashSet<Stmt>(ReferenceEqualityComparer.Instance);
        scalarOrigins.Add(op, new(definition, block, index, output, output.Count, users));
    }

    private ManagedValue SharedScalar(OpSym op, ManagedValue value)
    {
        if (!scalarOrigins.TryGetValue(op, out var origin) || scalarUse is not { } use
            || !origin.Users.Contains(use.Block.Statements[use.Index])
            || !oracle.After(origin.Block, origin.Index).Contains(use.Block, use.Index)) return value;
        // 这里只登记使用处已生成的表达式。完整方法中的取址和写入在最后确定。
        if (origin.Assignment is null)
        {
            if (value is ArgumentValue or LocalValue or ConstantValue || value.Width != op.Width
                || value.Width != types.StorageBits(value.Type) || !ManagedEffects.CanRepeat(value)
                || ManagedValues.Walk(value).Any(v => v is LocalValue || v.Type.ContainsGenericParameter()
                    || types.Kind(v.Type) is not (TypeKind.Bool or TypeKind.Int or TypeKind.Float or TypeKind.Double))) return value;
            origin.Assignment = new(origin.Definition.Address, NewLocal(value.Type), value);
        }
        if (origin.Assignment.Value == value)
            scalarUses.TryAdd(value, (origin, use.Block.Start, use.Block.Statements[use.Index].Address));
        return value;
    }

    private void ShareScalars(List<ManagedBlock> blocks)
    {
        if (scalarUses.Count == 0) return;
        var assigned = new Dictionary<ManagedStatement, ScalarOrigin>(ReferenceEqualityComparer.Instance);
        foreach (var origin in scalarOrigins.Values)
            if (origin.Assignment is { } assignment) assigned.Add(assignment, origin);
        var mutable = blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.ExposedStorage)
            .SelectMany(ManagedValues.Walk).OfType<ArgumentValue>().Select(a => a.Index).ToHashSet();
        ScalarOrigin? Origin(ManagedValue v, ManagedBlock block, ManagedStatement statement) =>
            scalarUses.TryGetValue(v, out var use) && use.Block == block.Address && use.Address == statement.Address ? use.Origin : null;
        foreach (var block in blocks)
            foreach (var statement in block.Statements)
            {
                if (assigned.TryGetValue(statement, out var placed)) { placed.Placed = true; continue; }
                foreach (var value in ManagedValues.InputsAndCopies(statement).SelectMany(ManagedValues.Walk))
                    if (Origin(value, block, statement) is { } origin) origin.Count++;
            }
        foreach (var origin in assigned.Values)
            if (!origin.Placed || ManagedValues.Walk(origin.Assignment!.Value).OfType<ArgumentValue>().Any(a => mutable.Contains(a.Index))) origin.Count = 0;
        var sites = scalarUses.Values.Where(u => u.Origin.Count >= 2).Select(u => (u.Block, u.Address)).ToHashSet();
        foreach (var block in blocks)
        {
            var statements = (List<ManagedStatement>)block.Statements;
            statements.RemoveAll(s => assigned.TryGetValue(s, out var origin) && origin.Count < 2);
            for (var i = 0; i < statements.Count; i++)
            {
                var statement = statements[i];
                if (assigned.ContainsKey(statement) || !sites.Contains((block.Address, statement.Address))) continue;
                ManagedValue Replace(ManagedValue v) => Origin(v, block, statement) is { Count: >= 2 } origin
                    ? origin.Assignment!.Target : ManagedValues.Map(v, Replace);
                statements[i] = ManagedValues.Map(statement, Replace);
            }
        }
    }
}

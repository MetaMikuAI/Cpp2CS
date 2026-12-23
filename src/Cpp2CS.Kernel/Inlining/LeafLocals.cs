using Cpp2CS.Ir;

namespace Cpp2CS.Recovery.Inlining;

/// <summary>
/// 只按字段使用的结构体局部拆成各字段的局部。区域的出口处局部活跃时要写出它的整个值，而调用后往往只取得到其中用到的字段
/// （内联的方法把 Vector3 转成 Vector2 返回，z 就没有了）；拆开之后只要求用到的字段。拆开只为证明，用完由 <see cref="Join"/> 合回去。
/// </summary>
internal static class LeafLocals
{
    /// <summary>拆开后的方法体与新局部；没有可拆的局部时为 null。</summary>
    public static (ManagedBody Body, IReadOnlySet<Variable> Leaves)? Split(ManagedBody body, ManagedTypes types, Func<TypeRef, LocalValue> newLocal)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        // 由调用或赋值一次写成的结构体局部；边上的复制、逐字段写入和取地址的都不拆。
        var whole = statements.Select(s => s switch { ManagedAssignment a => a.Target, ManagedCall { Result: { } result } => result, _ => null }).OfType<LocalValue>()
            .Where(l => types.Kind(l.Type) == TypeKind.Struct).Select(l => l.Variable).ToHashSet();
        whole.ExceptWith(statements.SelectMany(ManagedValues.Edges).SelectMany(e => e.Copies).Select(c => c.Target.Variable));
        whole.ExceptWith(body.Regions.Select(r => r.Exception?.Variable).OfType<Variable>());
        var paths = new Dictionary<Variable, List<FieldValue>>();
        void Visit(ManagedValue value)
        {
            if (value is FieldValue field && Root(field) is { } root)
            {
                if (!paths.TryGetValue(root.Variable, out var read)) paths[root.Variable] = read = [];
                if (!read.Contains(field)) read.Add(field);
                return;
            }
            if (value is LocalValue local) whole.Remove(local.Variable);
            // 取了某个字段的地址：经它改过之后，外面一层的读取也要看得到，拆开的各个局部却互不相干。
            if (value is AddressValue taken) foreach (var held in ManagedValues.Walk(taken).OfType<LocalValue>()) whole.Remove(held.Variable);
            foreach (var child in ManagedValues.Children(value)) Visit(child);
        }
        foreach (var statement in statements)
        {
            foreach (var value in Read(statement).Concat(ManagedValues.CopiedValues(statement))) Visit(value);
            // 写它的字段。
            if (statement is ManagedStore { Target: var target })
                foreach (var written in ManagedValues.Walk(target).OfType<LocalValue>()) whole.Remove(written.Variable);
        }
        whole.IntersectWith(paths.Keys);
        if (whole.Count == 0) return null;
        var leaves = whole.ToDictionary(v => v, v => paths[v].ToDictionary(p => (ManagedValue)p, p => newLocal(p.Type)));
        ManagedValue Replace(ManagedValue value) => value is FieldValue field && Root(field) is { } root && leaves.TryGetValue(root.Variable, out var held) ? held[field] : ManagedValues.Map(value, Replace);
        return (body with
        {
            Blocks = body.Blocks.Select(b => b with
            {
                Statements = b.Statements.SelectMany(s =>
                {
                    var mapped = ManagedValues.Map(s, Replace);
                    var defined = s switch { ManagedAssignment a => a.Target.Variable, ManagedCall { Result: { } result } => result.Variable, _ => null };
                    return defined is not null && leaves.TryGetValue(defined, out var held)
                        ? held.Select(p => (ManagedStatement)new ManagedAssignment(s.Address, p.Value, p.Key)).Prepend(mapped) : [mapped];
                }).ToArray(),
            }).ToArray(),
        }, leaves.Values.SelectMany(l => l.Values).Select(l => l.Variable).ToHashSet());

        static IEnumerable<ManagedValue> Read(ManagedStatement statement) => statement switch
        {
            ManagedAssignment assignment => [assignment.Value],
            _ => ManagedValues.Of(statement),
        };

        // 从结构体局部里逐层取字段，每一层都直接可读。
        LocalValue? Root(FieldValue field)
        {
            while (field is { Pending: null, Accessor: null } && types.Kind(field.Receiver.Type) == TypeKind.Struct)
                switch (field.Receiver)
                {
                    case LocalValue local: return local;
                    case FieldValue outer: field = outer; continue;
                    default: return null;
                }
            return null;
        }
    }

    /// <summary>拆出来的局部只赋值一次、取自只赋值一次的局部的字段时，使用处改回读那个字段。两次赋值相邻，中间没有使用。</summary>
    public static ManagedBody Join(ManagedBody body, IReadOnlySet<Variable> leaves)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var definitions = statements.SelectMany(s => Program.Definitions(s).Concat(ManagedValues.Edges(s).SelectMany(e => e.Copies).Select(c => c.Target.Variable))).GroupBy(v => v).ToDictionary(g => g.Key, g => g.Count());
        var taken = statements.SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk).OfType<AddressValue>()
            .SelectMany(ManagedValues.Walk).OfType<LocalValue>().Select(l => l.Variable).ToHashSet();
        var fields = new Dictionary<Variable, ManagedValue>();
        foreach (var assignment in statements.OfType<ManagedAssignment>())
            if (leaves.Contains(assignment.Target.Variable) && definitions[assignment.Target.Variable] == 1 && assignment.Value is FieldValue field
                && ManagedValues.Walk(field).OfType<LocalValue>().ToArray() is [var source] && definitions.GetValueOrDefault(source.Variable) == 1 && !taken.Contains(source.Variable))
                fields[assignment.Target.Variable] = field;
        if (fields.Count == 0) return body;
        ManagedValue Replace(ManagedValue value) => value is LocalValue local && fields.TryGetValue(local.Variable, out var field) ? field : ManagedValues.Map(value, Replace);
        return body with
        {
            Blocks = body.Blocks.Select(b => b with
            {
                Statements = b.Statements.Where(s => s is not ManagedAssignment { Target.Variable: var target } || !fields.ContainsKey(target)).Select(s => ManagedValues.Map(s, Replace)).ToArray(),
            }).ToArray(),
        };
    }
}

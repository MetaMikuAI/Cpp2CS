using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Managed.Analysis;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>
/// 局部结构体的逐字段复制：原生代码把一个结构体值逐个字段（叶子或内层结构体）复制进栈上的局部。路径经过只读字段时，这样的写入在 IL 中不能写出
/// （只读字段只能在构造函数中取得可写地址），C# 也不能表达。连续的写入互不重叠、各自取自同一个按值来源的同一路径，中间没有其他语句时，
/// 就是整体赋值 L = S：来源与局部是不同的存储，逐个读和一次读到的是同一组值。
/// 写入没有盖满全部叶子时，逐路径证明目的局部的其余叶子从未被观察；地址逃逸也算观察。
/// </summary>
internal static class LeafCopies
{
    public static ManagedBody Run(ManagedBody body, ManagedTypes types)
    {
        var proven = new Dictionary<Variable, bool>();
        Dictionary<Variable, int>? writes = null;
        IEnumerable<Variable> Writes(ManagedStatement statement)
        {
            if (ManagedValues.Definition(statement) is { } defined) yield return defined.Variable;
            if (statement is ManagedStore store && Path(store.Target) is (LocalValue root, _)) yield return root.Variable;
            foreach (var edge in ManagedValues.Edges(statement))
                foreach (var copy in edge.Copies) yield return copy.Target.Variable;
        }
        bool Initialized(LocalValue local, int stores, IReadOnlySet<ValueProjection> leaves)
        {
            writes ??= body.Blocks.SelectMany(b => b.Statements).SelectMany(Writes).CountBy(v => v).ToDictionary();
            if (writes.GetValueOrDefault(local.Variable) != stores) return false;
            if (proven.TryGetValue(local.Variable, out var result)) return result;
            IEnumerable<ValueProjection> Under(ManagedValue value)
            {
                // 地址作为数据传给别处时，消费者可经指针访问存储；实际写字段的定位由分析单独处理。
                bool Tracked(ManagedValue root) => root is LocalValue l && l.Variable == local.Variable;
                if (value is AddressValue address && (Tracked(address.Target) || Path(address.Target) is { } addressed && Tracked(addressed.Root))) return leaves;
                if (Tracked(value)) return leaves;
                if (Path(value) is not { } field || !Tracked(field.Root)) return [];
                return field.Root.Type.Equals(local.Type) ? leaves.Where(l => Covers(field.Path, l.Path)) : [];
            }
            return proven[local.Variable] = !DefiniteInitialization.Uninitialized(body, leaves, Under).Any();
        }
        var changed = false;
        var blocks = body.Blocks.Select(block =>
        {
            if (Merge(block.Statements, types, Initialized) is not { } statements) return block;
            changed = true;
            return block with { Statements = statements };
        }).ToArray();
        return changed ? body with { Blocks = blocks } : body;
    }

    private static List<ManagedStatement>? Merge(IReadOnlyList<ManagedStatement> statements, ManagedTypes types, Func<LocalValue, int, IReadOnlySet<ValueProjection>, bool> initialized)
    {
        List<ManagedStatement>? output = null;
        for (var i = 0; i < statements.Count; i++)
        {
            if (Copy(statements, i, types, initialized) is var (count, assignment))
            {
                output ??= statements.Take(i).ToList();
                output.Add(assignment);
                i += count - 1;
                continue;
            }
            output?.Add(statements[i]);
        }
        return output;
    }

    private static (int Count, ManagedAssignment Assignment)? Copy(IReadOnlyList<ManagedStatement> statements, int start, ManagedTypes types, Func<LocalValue, int, IReadOnlySet<ValueProjection>, bool> initialized)
    {
        if (statements[start] is not ManagedStore { Target: var first } || Path(first) is not (LocalValue local, _)
            || local.Type is not DefinitionRef structure || types.Kind(structure) != TypeKind.Struct) return null;
        var leaves = types.Projections(structure).ToHashSet();
        var seen = new List<IReadOnlyList<FieldRef>>();
        ManagedValue? source = null;
        var end = start;
        for (; end < statements.Count && !leaves.All(l => seen.Any(p => Covers(p, l.Path))); end++)
        {
            if (statements[end] is not ManagedStore store || Path(store.Target) is not (LocalValue target, var path) || !target.Equals(local)
                || Path(store.Value) is not (var root and (LocalValue or ArgumentValue), var read) || !read.SequenceEqual(path)
                || !root.Type.Equals(structure) || root.Equals(local) || source is not null && !source.Equals(root)
                || !leaves.Any(l => Covers(path, l.Path)) || seen.Any(p => Covers(p, path) || Covers(path, p))) break;
            source = root;
            seen.Add(path);
        }
        if (source is null || !seen.Any(p => p.SkipLast(1).Any(f => (f.Field.Attributes & FieldAttributes.InitOnly) != 0))) return null;
        if (!leaves.All(l => seen.Any(p => Covers(p, l.Path))))
        {
            // 即使目的局部在复制前已初始化，扩写也会覆盖原本保留的叶子。只接受全方法中没有其他写入的目的局部。
            var ordered = leaves.OrderBy(l => l.Bit).ToArray();
            if (ordered.Any(l => !l.Fits(types.StorageBits(structure)))
                || ordered.Zip(ordered.Skip(1)).Any(p => p.First.Overlaps(p.Second))
                || !initialized(local, seen.Count, leaves)) return null;
        }
        return (end - start, new ManagedAssignment(statements[start].Address, local, source));
    }

    private static bool Covers(IReadOnlyList<FieldRef> path, IReadOnlyList<FieldRef> leaf) =>
        leaf.Count >= path.Count && leaf.Take(path.Count).SequenceEqual(path);

    /// <summary>字段访问链的根与路径；接收者可以经过取址。</summary>
    private static (ManagedValue Root, List<FieldRef> Path)? Path(ManagedValue value)
    {
        var path = new List<FieldRef>();
        while (true)
        {
            if (value is AddressValue address) value = address.Target;
            if (value is not FieldValue { Accessor: null } field) break;
            path.Insert(0, field.Field);
            value = field.Receiver;
        }
        return path.Count > 0 ? (value, path) : null;
    }
}

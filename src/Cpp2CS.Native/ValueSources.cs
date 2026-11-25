using System.Collections.Immutable;

namespace Cpp2CS.Native;

// 同一块的两个参数分别追源时，Edge.Id 仍能指出它们是否来自同一次控制转移。
public abstract record SourceAlternative(ValueId Source)
{
    public sealed record FromEdge(ValueId Source, IncomingEdge Edge) : SourceAlternative(Source);
    public sealed record FromSelect(ValueId Source, ValueId Condition, bool WhenTrue) : SourceAlternative(Source);
}

public readonly record struct SourceNode(ValueId Value, ImmutableArray<SourceAlternative> Alternatives);

public static class ValueSources
{
    // 只沿传值关系追溯。地址、谓词和内存是求值依赖，不是被选中的值来源。
    public static IEnumerable<SourceNode> Sources(this FlowGraph graph, ValueId root)
    {
        var pending = new Stack<ValueId>();
        var discovered = new HashSet<ValueId> { root };
        pending.Push(root);
        while (pending.TryPop(out var current))
        {
            var alternatives = Alternatives(graph, current);
            foreach (var alternative in alternatives)
                if (discovered.Add(alternative.Source))
                    pending.Push(alternative.Source);

            // 即使目标节点已展开，回边和并行边也完整保留在当前节点的出边中。
            yield return new(current, alternatives);
        }
    }

    private static ImmutableArray<SourceAlternative> Alternatives(FlowGraph graph, ValueId value)
    {
        var definition = graph.Definition(value);
        if (definition.Site is not { } site)
        {
            var incoming = graph.Incoming(value.Block);
            var sources = ImmutableArray.CreateBuilder<SourceAlternative>(incoming.Length);
            foreach (var edge in incoming)
                sources.Add(new SourceAlternative.FromEdge(edge.Argument(value.Slot), edge));
            return sources.MoveToImmutable();
        }

        if (graph.Blocks[site.Block].Instructions[site.Index] is Instruction.Select select)
        {
            var condition = new ValueId(site.Block, select.Condition);
            return [
                new SourceAlternative.FromSelect(new(site.Block, select.WhenTrue), condition, true),
                new SourceAlternative.FromSelect(new(site.Block, select.WhenFalse), condition, false)
            ];
        }
        return [];
    }
}

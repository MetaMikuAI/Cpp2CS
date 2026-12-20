using System.Text;

namespace Cpp2CS.Managed;

/// <summary>按入口导出各阶段的出边。块序号区分尚未映射到标签的同址块。</summary>
internal sealed class EdgeTrace(DiagnosticOptions diagnostics, ulong entry)
{
    internal void Write(string stage, Action<Action<string>> rows)
    {
        var text = new StringBuilder();
        rows(row => text.Append("edge\t").Append($"{entry:x}\t{stage}\t").AppendLine(row));
        diagnostics.Write("edges", entry, text.ToString());
    }

    internal void Managed(string stage, ManagedBody body)
    {
        Write(stage, row =>
        {
            row("block\tkind\ttarget\tscope\tsites\tlocals\tcopies");
            foreach (var block in body.Blocks)
            {
                var scope = string.Join(',', body.Regions.Select((r, i) =>
                    r.Try.Contains(block.Address) ? $"try{i}" : r.Handler.Contains(block.Address) ? $"handler{i}" : null).OfType<string>());
                var sites = string.Join(',', block.Statements.Select(s => $"{s.Address:x}"));
                var locals = string.Join(',', block.Statements.SelectMany(Accesses));
                void Emit(string kind, ulong? target = null, string copies = "") =>
                    row($"{block.Address:x}\t{kind}\t{target:x}\t{scope}\t{sites}\t{locals}\t{copies}");
                foreach (var s in block.Statements)
                {
                    var edges = ManagedValues.Edges(s);
                    for (var i = 0; i < edges.Count; i++)
                    {
                        var edge = edges[i];
                        var kind = s switch { ManagedBranch => i == 0 ? "taken" : "fallthrough", ManagedSwitch => $"case{i}", _ => "jump" };
                        Emit(kind, edge.Target, string.Join(',', edge.Copies.Select(c => $"{c.Target.Variable}={string.Join('+', Reads(c.Value))}")));
                    }
                }
                if (block.Statements.LastOrDefault() is not (ManagedJump or ManagedBranch or ManagedSwitch)) Emit("end");
                if (block.Statements.Any(LocalDefinitions.Transfers))
                    foreach (var r in body.Regions.Where(r => r.Try.Contains(block.Address))) Emit("handler", r.HandlerEntry);
            }
        });
    }

    private static IEnumerable<Variable> Reads(ManagedValue value) =>
        ManagedValues.Walk(value).OfType<LocalValue>().Select(l => l.Variable);

    private static IEnumerable<string> Accesses(ManagedStatement s)
    {
        var values = s is ManagedAssignment a ? [a.Value] : ManagedValues.Of(s);
        foreach (var read in values.SelectMany(Reads)) yield return $"r:{read}";
        var def = LocalDefinitions.Definition(s);
        if (def is not null) yield return $"w:{def.Variable}";
    }
}

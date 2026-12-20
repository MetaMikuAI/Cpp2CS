namespace Cpp2CS.Recovery.Control;

internal static class MachineEdges
{
    internal static void Machine(this EdgeTrace trace, string stage, MachineFunction function, IReadOnlyList<ExceptionRegionPlan>? regions = null)
    {
        trace.Write(stage, row =>
        {
            row("block\tkind\ttarget\tindex\ttargetIndex\toperand\tscope\tsites");
            foreach (var block in function.Blocks)
            {
                var scope = string.Join(',', (regions ?? []).Select((r, i) =>
                    r.Try.Contains(block) ? $"try{i}" : r.Handler.Contains(block) ? $"handler{i}" : null).OfType<string>());
                var sites = string.Join(',', block.Statements.Select(s => s.Address).Distinct().Select(a => $"{a:x}"));
                void Emit(string kind, Block? target = null, ulong? operand = null) =>
                    row($"{block.Start:x}\t{kind}\t{target?.Start:x}\t{block.Index}\t{target?.Index}\t{operand:x}\t{scope}\t{sites}");
                var last = block.Statements.LastOrDefault();
                if (last is IndirectJump { Targets.Length: > 0 } table)
                {
                    for (var i = 0; i < table.Targets.Length; i++)
                        Emit($"case{i}", block.NormalSuccessors.FirstOrDefault(t => t.Start == table.Targets[i]), table.Targets[i]);
                }
                else
                {
                    var i = 0;
                    foreach (var next in block.NormalSuccessors)
                    {
                        if (last is Branch b) Emit(i == 0 ? "taken" : "fallthrough", next, i == 0 ? b.Target : b.Fallthrough);
                        else if (last is Jump j) Emit("jump", next, j.Target);
                        else Emit("next", next);
                        i++;
                    }
                }
                if (!block.NormalSuccessors.Any()) Emit("end");
                if (block.Handler is { } handler) Emit("handler", handler);
            }
        });
    }
}

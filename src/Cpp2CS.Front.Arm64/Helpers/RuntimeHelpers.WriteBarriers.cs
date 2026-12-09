using System.Collections.Concurrent;
using Cpp2CS.Ir;

namespace Cpp2CS.Front.Arm64;

public sealed partial class RuntimeHelpers
{
    public ulong? CardMark { get; private set; }
    private readonly ConcurrentDictionary<ulong, WriteBarrierContract?> barriers = new();

    private ulong? FindCardMark()
    {
        if (map.Image.Machine != ImageMachine.Arm64 || !map.Image.Exports.TryGetValue("il2cpp_gc_wbarrier_set_field", out var api)) return null;
        return TraceBarrier(api, null) is ({ Destination: 1, StoredValue: 2 }, var terminal) ? terminal : null;
    }

    public WriteBarrierContract? BarrierAt(ulong entry) => CardMark is { } terminal
        ? barriers.GetOrAdd(entry, address => TraceBarrier(address, terminal)?.Contract) : null;

    private (WriteBarrierContract Contract, ulong Terminal)? TraceBarrier(ulong entry, ulong? terminal) =>
        TraceArmBarrier(entry, terminal, map.Word, map.IsEntry);

    internal static (WriteBarrierContract Contract, ulong Terminal)? TraceArmBarrier(ulong entry, ulong? terminal,
        Func<ulong, uint?> wordAt, Func<ulong, bool> isEntry)
    {
        var regs = Enumerable.Range(0, 8).ToArray();
        int? destination = null, value = null;
        var operations = new List<Stmt>();
        var pc = entry;
        for (var count = 0; count < 24 && wordAt(pc) is { } word; count++)
        {
            if (terminal == pc || terminal is null && A64.IsAdrp(word)
                && CardMarkingBody(Enumerable.Range(0, 18).Select(i => wordAt(pc + (uint)i * 4) ?? 0).ToArray()))
                return destination is null || destination == regs[0] ? (new(regs[0], value), pc) : null;
            operations.Clear();
            Arm64Lifter.Lift(pc, word, operations);
            switch (operations)
            {
                case [Jump jump] when A64.IsB(word):
                    pc = jump.Target;
                    continue;
                case [Assign { Target: { Bank: Bank.Gpr, Index: >= 0 and < 8 } target, Value: var copied }]
                    when Input(copied) is { } source:
                    regs[target.Index] = source;
                    break;
                case [Store store] when destination is null && Input(store.Target) is { } address && Input(store.Value) is { } reference:
                    destination = address;
                    value = reference;
                    break;
                default: return null;
            }
            pc += 4;
            if (isEntry(pc)) return null;
        }
        return null;

        int? Input(Expr expression) => Fold.Simplify(expression) is Read { Width: 64, Storage: { Bank: Bank.Gpr, Index: >= 0 and < 8 } source }
            ? regs[source.Index] : null;
    }

    internal static bool CardMarkingBody(IReadOnlyList<uint> w) => w.Count == 18
        && (w[0] & 0x9f00001f) == 0x90000008
        && (w[1] & 0xffc003ff) == 0xb9400108
        && w[2] == 0x340001e8
        && (w[3] & 0x9f00001f) == 0x9000000a
        && w[4] == 0xd3528008
        && (w[5] & 0xffc003ff) == 0x9100014a
        && (w[6] & 0xffe0001f) == 0x5280000b
        && w[7] == 0xd34cfc09
        && (w[8] & 0xffe0001f) == 0x72a0000b
        && w[9] == 0x5280002c
        && w[10] == 0x8b080d48
        && w[11] == 0x8b0b0108
        && w[12] == 0x9ac92189
        && w[13] == 0xc85f7d0a
        && w[14] == 0xaa09014a
        && w[15] == 0xc80b7d0a
        && w[16] == 0x35ffffab
        && w[17] == 0xd65f03c0;
}

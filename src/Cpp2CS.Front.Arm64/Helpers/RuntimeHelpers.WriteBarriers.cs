using System.Collections.Concurrent;

namespace Cpp2CS.Facts;

public sealed partial class RuntimeHelpers
{
    private readonly ConcurrentDictionary<ulong, bool> notificationBarriers = new();
    public ulong? CardMark { get; private set; }
    private readonly ConcurrentDictionary<ulong, WriteBarrierContract?> barriers = new();

    /// <summary>从有名的三参 API 核实 *x1 = x2，且随后标记同一地址所在的页。</summary>
    private ulong? FindCardMark()
    {
        if (map.Image.Architecture != Cpp2CS.Model.Architecture.Arm64 || !map.Image.Exports.TryGetValue("il2cpp_gc_wbarrier_set_field", out var api)) return null;
        return TraceBarrier(api, null) is ({ Destination: 1, StoredValue: 2 }, var terminal) ? terminal : null;
    }

    public WriteBarrierContract? BarrierAt(ulong entry) => CardMark is { } terminal
        ? barriers.GetOrAdd(entry, address => TraceBarrier(address, terminal)?.Contract) : null;

    // 只接受寄存器搬运、至多一次完整引用写入与无条件跳转。身份与 ABI 均从当前入口计算。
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
            if (terminal == pc || terminal is null && A64.IsAdrp(word) && CardMarkingBody(pc, wordAt))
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

    /// <summary>GC 位图通知只标记地址所在页，不读取或写入该地址中的引用。</summary>
    public bool IsNotificationOnlyBarrier(ulong address) => notificationBarriers.GetOrAdd(address, entry =>
    {
        if (InternalCall(entry)?.Kind != HelperKind.WriteBarrier) return false;
        // il2cpp_codegen_write_barrier_for_class(klass, ptr)：丢弃 klass，把位置移到 x0 后进入同一个实现。
        if (map.Word(entry) == 0xaa0103e0 && map.Word(entry + 4) is { } forward && A64.IsB(forward)) entry = A64.Imm26Target(forward, entry + 4);
        // 只穿过不改变参数、无其他操作的直接跳板。
        for (var hop = 0; hop < 6; hop++)
        {
            if (map.Word(entry) is not { } first) return false;
            if (!A64.IsB(first)) return CardMarkingBody(entry, map.Word);
            entry = A64.Imm26Target(first, entry);
        }
        return false;
    });

    /// <summary>
    /// 开关关闭则返回；否则对全局位图执行原子的 OR，把入口地址所在页的那一位置为 1，此外没有别的效果。
    /// 逐条代入算一遍：结果只由移位、掩码和常量加法得出，所以每个地址位单独取 1、全取 1 和全取 0 都相符就够了。
    /// </summary>
    internal static bool CardMarkingBody(ulong entry, Func<ulong, uint?> wordAt)
    {
        if (MarkedBit(entry, wordAt, 0) is not { Bit: 1 } origin) return false;
        for (var i = 0; i <= 64; i++)
        {
            var location = i == 64 ? ulong.MaxValue : 1UL << i;
            if (MarkedBit(entry, wordAt, location) != (origin.Word + ((location >> PageShift + 6) & CardWords) * 8, 1UL << (int)((location >> PageShift) & 63))) return false;
        }
        return true;
    }

    /// <summary>页大小的位数，以及位图的字数减一。</summary>
    private const int PageShift = 12, CardWords = 0x7fff;

    /// <summary>按 x0 = location 走一遍：置位的字地址与位；有别的效果或形状不认识时为 null。</summary>
    private static (ulong Word, ulong Bit)? MarkedBit(ulong entry, Func<ulong, uint?> wordAt, ulong location)
    {
        const int limit = 32, stackPointer = 31;
        var registers = new Dictionary<int, ulong> { [0] = location };
        var operations = new List<Stmt>();
        (ulong Word, ulong Bit)? marked = null;
        ulong? leave = null;
        var tested = -1;
        var pc = entry;
        for (var count = 0; count < limit && wordAt(pc) is { } word; count++)
        {
            if (A64.IsRet(word)) return leave is null || leave == pc ? marked : null;
            if (leave == pc)
            {
                if (marked is null) return null;
                leave = null;
            }
            // 开关：从固定地址读出的 32 位，为 0 时直接离开；离开的地方须在置位之后。
            if (A64.IsUnsignedOffsetAccess(word) && !A64.IsStore(word) && A64.AccessSize(word) == 4 && tested < 0 && marked is null && registers.ContainsKey(A64.Rn(word)))
            {
                tested = A64.Rd(word);
                registers.Remove(tested);
                if (wordAt(pc + 4) is not { } test || (test & 0xFF00001F) != (0x34000000u | (uint)tested)) return null;
                leave = A64.Imm19Target(test, pc + 4);
                if (leave <= pc) return null;
                pc += 8;
            }
            else if ((word & 0xFFFF7C00) == 0xC85F7C00)
            {
                // ldxr 旧值, [字]; orr 新值, 旧值, 位; stxr 状态, 新值, [字]; cbnz 状态, 重试
                if (marked is not null || wordAt(pc + 4) is not { } or || wordAt(pc + 8) is not { } store || wordAt(pc + 12) is not { } retry
                    || (or & 0xFFE0FC00) != 0xAA000000 || (store & 0xFFE07C00) != 0xC8007C00 || (retry & 0xFF000000) != 0x35000000) return null;
                var (old, bit, updated) = (A64.Rd(word), (int)(or >> 16) & 31, A64.Rd(or));
                if (A64.Rn(or) != old) (old, bit) = (bit, A64.Rn(or));
                if (old != A64.Rd(word) || A64.Rd(store) != updated || A64.Rn(store) != A64.Rn(word) || A64.Rd(retry) != ((store >> 16) & 31) || A64.Imm19Target(retry, pc + 12) != pc
                    || !registers.TryGetValue(A64.Rn(word), out var at) || !registers.TryGetValue(bit, out var value)) return null;
                marked = (at, value);
                pc += 16;
            }
            else if (A64.IsBl(word))
            {
                if (marked is not null || !OutlinedAtomicOr(A64.Imm26Target(word, pc), wordAt) || !registers.TryGetValue(1, out var at) || !registers.TryGetValue(0, out var value)) return null;
                marked = (at, value);
                registers.Clear();
                pc += 4;
            }
            else
            {
                operations.Clear();
                Arm64Lifter.Lift(pc, word, operations);
                foreach (var operation in operations)
                    switch (operation)
                    {
                        // 保存和恢复返回地址、帧指针，调整栈指针。
                        case Store store when OnStack(store.Target): break;
                        case Assign { Target: { Bank: Bank.Gpr, Index: 29 or 30 or stackPointer } }: break;
                        case Assign { Target: { Bank: Bank.Gpr } target } assign:
                            if (Fold.Simplify(ExprMap.Map(assign.Value, e => e is Read { Storage: { Bank: Bank.Gpr } source } read && registers.TryGetValue(source.Index, out var known)
                                    ? Expr.C(read.Width == 64 ? known : known & ((1UL << read.Width) - 1), read.Width) : null)) is Const result) registers[target.Index] = result.Value;
                            else registers.Remove(target.Index);
                            break;
                        case Nop: break;
                        default: return null;
                    }
                pc += 4;
            }
        }
        return null;

        static bool OnStack(Expr address) => ExprMap.Walk(address).OfType<Read>().ToArray() is [{ Storage: { Bank: Bank.Gpr, Index: stackPointer } }];
    }

    /// <summary>编译器运行库的外置原子或（x0 或进 [x1]）：按处理器能力选单条指令或独占访问的循环，两条路做同一件事。</summary>
    private static bool OutlinedAtomicOr(ulong entry, Func<ulong, uint?> wordAt)
    {
        var w = Enumerable.Range(0, 12).Select(i => wordAt(entry + (uint)i * 4) ?? 0).ToArray();
        if (w[0] == 0xD503245F) w = w[1..]; // bti c
        return A64.IsAdrp(w[0]) && A64.Rd(w[0]) == 16
            && (w[1] & 0xFFC003FF) == 0x39400210 // ldrb w16, [x16, 处理器能力]
            && w[2] == 0x34000070 // cbz w16, 独占访问的循环
            && (w[3] & 0xFF3FFFFF) == 0xF8203020 // ldset x0, x0, [x1]
            && w[4] == 0xD65F03C0
            && w[5] == 0xAA0003F0 // mov x16, x0
            && (w[6] & 0xFFFF7FFF) == 0xC85F7C20 // ldxr x0, [x1]
            && w[7] == 0xAA100011 // orr x17, x0, x16
            && (w[8] & 0xFFFF7FFF) == 0xC80F7C31 // stxr w15, x17, [x1]
            && w[9] == 0x35FFFFAF // cbnz w15, 重试
            && (w[10] == 0xD65F03C0 || w[10] == 0xD5033BBF);
    }
}

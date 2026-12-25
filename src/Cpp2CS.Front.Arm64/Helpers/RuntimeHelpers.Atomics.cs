namespace Cpp2CS.Facts;

public sealed partial class RuntimeHelpers
{
    /// <summary>编译器运行库的外置原子操作（64 位）：Or 把 x0 或进 [x1]；Swap 把 x0 写进 [x1]；CompareSwap 在 [x2] 等于 x0 时写入 x1。都返回旧值。</summary>
    internal enum AtomicOperation { None, Or, Swap, CompareSwap }

    /// <summary>
    /// 外置原子操作是运行库里固定的汇编：按处理器能力选单条指令，或独占访问的循环，两条路做同一件事。
    /// 两处的内存序位随变体不同，不影响做的是什么。
    /// </summary>
    internal static AtomicOperation OutlinedAtomic(ulong entry, Func<ulong, uint?> wordAt)
    {
        const uint landingPad = 0xD503245F, ret = 0xD65F03C0, barrier = 0xD5033BBF; // bti c；ret；dmb ish
        var w = Enumerable.Range(0, 14).Select(i => wordAt(entry + (uint)i * 4) ?? 0).ToArray();
        if (w[0] == landingPad) w = w[1..];
        if (!A64.IsAdrp(w[0]) || A64.Rd(w[0]) != 16
            || (w[1] & 0xFFC003FF) != 0x39400210 // ldrb w16, [x16, 处理器能力]
            || w[2] != 0x34000070 // cbz w16, 独占访问的循环
            || w[4] != ret || w[5] != 0xAA0003F0) return AtomicOperation.None; // mov x16, x0
        bool Ends(int at) => w[at] == ret || w[at] == barrier && w[at + 1] == ret;
        // ldset x0, x0, [x1]；ldxr x0, [x1]；orr x17, x0, x16；stxr w15, x17, [x1]；cbnz w15, 重试
        if ((w[3] & 0xFF3FFFFF) == 0xF8203020 && (w[6] & 0xFFFF7FFF) == 0xC85F7C20 && w[7] == 0xAA100011 && (w[8] & 0xFFFF7FFF) == 0xC80F7C31 && w[9] == 0x35FFFFAF && Ends(10)) return AtomicOperation.Or;
        // swp x0, x0, [x1]；ldxr x0, [x1]；stxr w17, x16, [x1]；cbnz w17, 重试
        if ((w[3] & 0xFF3FFFFF) == 0xF8208020 && (w[6] & 0xFFFF7FFF) == 0xC85F7C20 && (w[7] & 0xFFFF7FFF) == 0xC8117C30 && w[8] == 0x35FFFFD1 && Ends(9)) return AtomicOperation.Swap;
        // cas x0, x1, [x2]；ldxr x0, [x2]；cmp x0, x16；b.ne 返回；stxr w17, x1, [x2]；cbnz w17, 重试
        if ((w[3] & 0xFFBF7FFF) == 0xC8A07C41 && (w[6] & 0xFFFF7FFF) == 0xC85F7C40 && w[7] == 0xEB10001F && w[8] == 0x54000061 && (w[9] & 0xFFFF7FFF) == 0xC8117C41 && w[10] == 0x35FFFF91 && Ends(11))
            return AtomicOperation.CompareSwap;
        return AtomicOperation.None;
    }

    /// <summary>
    /// 引用的原子交换与比较交换：对 x0 指向的位置做一次原子操作（外置的，或就地写成独占访问的循环），通知写屏障，返回旧引用。
    /// 沿直线代码追踪各寄存器里是第几个实参还是旧值，不限寄存器怎样分配、几条搬运怎样排列。
    /// </summary>
    internal static HelperKind ReferenceExchange(ulong entry, Func<ulong, uint?> wordAt, Func<ulong, bool> isWriteBarrier)
    {
        const int old = -1, limit = 32, preserved = 19;
        // 寄存器 → 第几个实参，或旧值。
        var registers = new Dictionary<int, int> { [0] = 0, [1] = 1, [2] = 2 };
        var operation = AtomicOperation.None;
        var notified = false;
        (int Left, int Right)? compared = null;
        for (var pc = entry; pc < entry + limit * 4 && wordAt(pc) is { } word; pc += 4)
        {
            if (A64.IsRet(word))
                return !notified || registers.GetValueOrDefault(0, limit) != old ? HelperKind.Unknown
                    : operation == AtomicOperation.CompareSwap ? HelperKind.CompareExchangeReference : HelperKind.ExchangeReference;
            if (A64.IsBl(word))
            {
                var target = A64.Imm26Target(word, pc);
                if (operation == AtomicOperation.None)
                {
                    operation = OutlinedAtomic(target, wordAt);
                    // 比较交换的实参是（位置，新值，期望值），交换的是（位置，新值）。
                    if (operation switch { AtomicOperation.CompareSwap => !Holds(0, 2) || !Holds(1, 1) || !Holds(2, 0), AtomicOperation.Swap => !Holds(0, 1) || !Holds(1, 0), _ => true }) return HelperKind.Unknown;
                }
                else if (notified || !isWriteBarrier(target) || !Holds(0, 0)) return HelperKind.Unknown;
                else notified = true;
                foreach (var lost in registers.Keys.Where(r => r < preserved).ToArray()) registers.Remove(lost);
                if (!notified) registers[0] = old;
                compared = null;
            }
            else if (operation == AtomicOperation.None && InlineAtomic(pc, wordAt) is var (inline, location, stored, expected, loaded, status, next))
            {
                if (!Holds(location, 0) || !Holds(stored, 1) || inline == AtomicOperation.CompareSwap && !Holds(expected, 2)) return HelperKind.Unknown;
                operation = inline;
                registers.Remove(status);
                Set(loaded, old);
                pc = next - 4;
            }
            else if ((word & 0xFFE0FFE0) == 0xAA0003E0) Set(A64.Rd(word), Value((int)(word >> 16) & 31)); // mov xd, xm
            else if ((word & 0xFFE0FC1F) == 0xEB00001F) // cmp xn, xm
                compared = (Value(A64.Rn(word)) ?? limit, Value((int)(word >> 16) & 31) ?? limit);
            else if ((word & 0xFFE0FC00) == 0x9A800000) // csel xd, xn, xm, eq
            {
                // 两边相等时取哪一个都是同一个值，所以结果总是另一个。
                var (whenEqual, otherwise) = (Value(A64.Rn(word)) ?? limit, Value((int)(word >> 16) & 31) ?? limit);
                Set(A64.Rd(word), compared is { } pair && pair.Left < limit && pair.Right < limit && ((whenEqual, otherwise) == pair || (otherwise, whenEqual) == pair) ? otherwise : null);
            }
            else if (SavesFrame(word))
            {
                const uint loads = 1 << 22;
                if ((word & loads) != 0) foreach (var restored in new[] { A64.Rd(word), (int)(word >> 10) & 31 }) if (restored >= preserved) registers.Remove(restored);
            }
            else if (word is not (0xD5033BBF or 0xD503201F)) return HelperKind.Unknown; // dmb ish；nop
        }
        return HelperKind.Unknown;

        int? Value(int register) => registers.TryGetValue(register, out var known) ? known : null;
        bool Holds(int register, int argument) => Value(register) == argument;
        void Set(int register, int? value) { if (value is { } known) registers[register] = known; else registers.Remove(register); }
    }

    /// <summary>就地写成的独占访问循环：做的是什么、位置、新值、期望值、旧值与状态所在的寄存器，以及循环之后的地址。</summary>
    private static (AtomicOperation Operation, int Location, int Stored, int Expected, int Loaded, int Status, ulong Next)? InlineAtomic(ulong pc, Func<ulong, uint?> wordAt)
    {
        const uint clearExclusive = 0xD5033F5F;
        uint At(int index) => wordAt(pc + (uint)index * 4) ?? 0;
        var load = At(0);
        if ((load & 0xFFFF7C00) != 0xC85F7C00) return null; // ldxr/ldaxr 旧值, [位置]
        var (loaded, location) = (A64.Rd(load), A64.Rn(load));
        // stxr/stlxr 状态, 新值, [位置]；cbnz 状态, 重试
        (int Stored, int Status)? Store(int index) => At(index) is var store && (store & 0xFFE07C00) == 0xC8007C00 && A64.Rn(store) == location && At(index + 1) is var retry
            && (retry & 0xFF000000) == 0x35000000 && A64.Rd(retry) == ((store >> 16) & 31) && A64.Imm19Target(retry, pc + (uint)(index + 1) * 4) == pc ? (A64.Rd(store), A64.Rd(retry)) : null;
        if (Store(1) is var (value, flag)) return (AtomicOperation.Swap, location, value, -1, loaded, flag, pc + 12);
        // cmp 旧值, 期望值；b.ne 不等
        var (compare, differ) = (At(1), At(2));
        if ((compare & 0xFFE0FFFF) != (0xEB00001Fu | (uint)loaded << 5) || (differ & 0xFF00001F) != 0x54000001 || Store(3) is not var (replacement, state)) return null;
        // 不等的一侧可以多一条撤销独占，两侧随后走到同一处。
        var (unequal, after) = (A64.Imm19Target(differ, pc + 8), pc + 20);
        if (unequal != after)
        {
            if (!A64.IsB(At(5)) || unequal != pc + 24 || At(6) != clearExclusive || A64.Imm26Target(At(5), pc + 20) != pc + 28) return null;
            after = pc + 28;
        }
        return (AtomicOperation.CompareSwap, location, replacement, (int)(compare >> 16) & 31, loaded, state, after);
    }

    /// <summary>建立和撤销栈帧：保存、恢复被调用者保存的寄存器，设置帧指针。</summary>
    private static bool SavesFrame(uint word)
    {
        const int stackPointer = 31, firstPreserved = 19;
        if (word == 0x910003FD || (word & 0xFFC003FF) == 0x910003FD) return true; // add x29, sp, #n
        // stp/ldp xt, xt2, [sp…]；str/ldr xt, [sp…]
        var pair = (word & 0xFE000000) == 0xA8000000;
        var single = (word & 0xFFA00400) == 0xF8000400 || (word & 0xFF800000) == 0xF9000000;
        return (pair || single) && A64.Rn(word) == stackPointer && A64.Rd(word) >= firstPreserved && (!pair || ((word >> 10) & 31) >= firstPreserved);
    }
}

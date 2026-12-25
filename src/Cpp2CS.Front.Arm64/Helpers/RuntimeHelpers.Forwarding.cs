namespace Cpp2CS.Facts;

public sealed partial class RuntimeHelpers
{
    /// <summary>
    /// 包装函数一定会走到它的第一次调用，在那之前没有写过栈以外的内存，首个实参也还是自己的首个实参，之后不再改返回值。
    /// conditional：允许先看条件再决定调不调用，这时也不问返回值。writes：调用不返回，允许先写内存。
    /// 后面的实参可以补上常量（多传一个空的帧信息），也可以换宽度。只有一条跳转的函数总是满足。
    /// </summary>
    internal static bool Forwards(ulong entry, Func<ulong, uint?> wordAt, bool conditional = false, bool writes = false)
    {
        const int limit = 40, first = 0;
        var holders = new HashSet<int> { first }; // 哪些寄存器里是首个实参
        var called = false;
        for (var pc = entry; pc < entry + limit * 4 && wordAt(pc) is { } word; pc += 4)
        {
            if (A64.IsRet(word))
            {
                if (called || !conditional) return called;
                continue; // 条件不成立时直接返回，调用排在后面
            }
            // 尾调用跳出函数；函数内的无条件跳转在这么短的包装里不出现。
            if (A64.IsB(word)) return called || holders.Contains(first);
            if (A64.IsBl(word))
            {
                if (called) return true; // 不返回的调用之后是下一个函数或异常处理
                if (!holders.Contains(first)) return false;
                if (conditional || writes) return true; // 抛出不返回，后面是别的函数
                called = true;
            }
            else if (!writes && WritesMemory(word) || !conditional && !called && (A64.IsCbz(word) || A64.IsTbz(word) || A64.IsBCond(word))) return false;
            else if (called) { if (Written(word).Contains(first)) return false; }
            else if ((word & 0x7FE0FFE0) == 0x2A0003E0) // mov
            {
                if (holders.Contains((int)(word >> 16) & 31)) holders.Add(A64.Rd(word)); else holders.Remove(A64.Rd(word));
            }
            else if ((word & 0xFFFFFC00) == 0x93407C00 && A64.Rd(word) == A64.Rn(word)) { } // sxtw xd, wd
            else holders.ExceptWith(Written(word));
        }
        return false;
    }

    /// <summary>只读这个函数自己的指令；没有单独登记的跳板只有一条。</summary>
    private Func<ulong, uint?> Own(ulong entry)
    {
        var end = map.At(entry) is { } function && function.Start == entry ? function.End : entry + 4;
        return pc => pc < end ? map.Word(pc) : null;
    }

    private static int[] Written(uint word) => SavesFrame(word) || !A64.MayWriteRd(word) ? [] : (word & 0x3A000000) == 0x28000000 ? [A64.Rd(word), (int)(word >> 10) & 31] : [A64.Rd(word)];

    /// <summary>访存类指令里不是单纯读取的都算写；以 sp 为基址的是自己的栈帧。</summary>
    private static bool WritesMemory(uint word)
    {
        const int stackPointer = 31;
        if ((word & 0x0A000000) != 0x08000000 || A64.Rn(word) == stackPointer) return false; // 访存类
        if (A64.IsUnsignedOffsetAccess(word)) return A64.IsStore(word);
        if ((word & 0x3B000000) == 0x18000000) return false; // 按 pc 取的字面量
        if ((word & 0x3A000000) == 0x28000000) return ((word >> 22) & 1) == 0; // 成对访存
        if ((word & 0x3B200000) == 0x38000000 || A64.IsRegisterOffsetAccess(word)) return A64.IsStore(word); // 前后变址、非对齐、寄存器偏移
        return (word & 0x3FFFFC00) != 0x08DFFC00; // 获取语义的读取；其余是独占、有序与原子访问
    }
}

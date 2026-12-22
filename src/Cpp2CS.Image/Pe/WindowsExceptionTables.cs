using System.Buffers.Binary;
using System.Text;

namespace Cpp2CS.Image;

public enum WindowsHandlerKind : byte
{
    None,
    Fh4,
    Seh,
    Fh3,
    GsCheckOnly,
    Unknown,
}

public sealed record WindowsUnwindOp(byte PrologOffset, byte Op, byte Info, ulong Value);

public sealed record WindowsUnwindInfo(
    ulong Address,
    byte Version,
    byte Flags,
    byte PrologSize,
    byte FrameRegister,
    byte FrameOffset,
    WindowsUnwindOp[] Ops,
    bool HasUnknownOp,
    ulong? HandlerVa,
    ulong? HandlerDataVa,
    (ulong BeginVa, ulong EndVa, ulong UnwindInfoVa)? Chained)
{
    public bool IsChained => (Flags & 0x04) != 0;
    public bool HasHandler => !IsChained && (Flags & 0x03) != 0;
    public ulong FrameOffsetBytes => (ulong)FrameOffset * 16UL;

    /// <summary>
    /// 证明序言静态栈分配总量（字节）与建立者帧基址约定：
    /// 仅接受已知 UNWIND_OP 且 FrameRegister 为 0（RSP）或 5（RBP）。
    /// </summary>
    public bool TryComputePrologAlloc(out long prologAlloc, out string? error)
    {
        prologAlloc = 0;
        error = null;
        if (HasUnknownOp)
        {
            error = $"存在未支持的 UNWIND_OP @0x{Address:x}";
            return false;
        }
        if (FrameRegister is not (0 or 5))
        {
            error = $"未支持的帧寄存器编号 {FrameRegister} @0x{Address:x}";
            return false;
        }
        long alloc = 0;
        foreach (var op in Ops)
        {
            switch (op.Op)
            {
                case 0: // UWOP_PUSH_NONVOL
                    alloc = checked(alloc + 8L);
                    break;
                case 1: // UWOP_ALLOC_LARGE
                case 2: // UWOP_ALLOC_SMALL
                    if (op.Value > long.MaxValue)
                    {
                        error = $"序言栈分配量溢出 @0x{Address:x}";
                        return false;
                    }
                    alloc = checked(alloc + (long)op.Value);
                    break;
                case 3: // UWOP_SET_FPREG
                case 4: // UWOP_SAVE_NONVOL
                case 5: // UWOP_SAVE_NONVOL_FAR
                case 6: // UWOP_EPILOG
                case 8: // UWOP_SAVE_XMM128
                case 9: // UWOP_SAVE_XMM128_FAR
                    break;
                default:
                    error = $"未支持的 UNWIND_OP {op.Op} @0x{Address:x}";
                    return false;
            }
        }
        prologAlloc = alloc;
        return true;
    }
}

public sealed record WindowsRuntimeFunction(ulong Start, ulong End, ulong RootStart, WindowsUnwindInfo Unwind)
{
    public bool Contains(ulong pc) => Start <= pc && pc < End;
}

public sealed record WindowsFh4UnwindAction(int State, int NextState, byte Kind, ulong? ActionVa, uint? ObjectOffset);

public sealed record WindowsFh4IpState(ulong Address, int State, ulong SegmentStart);

public sealed record WindowsFh4Handler(
    byte Flags,
    uint Adjectives,
    ulong? TypeDescriptorVa,
    string? TypeName,
    uint? ObjectOffset,
    ulong EntryVa,
    ulong[] Continuations)
{
    public bool IsConst => (Adjectives & 0x01) != 0;
    public bool IsReference => (Adjectives & 0x08) != 0;
    public bool IsCatchAll => TypeDescriptorVa is null || string.IsNullOrEmpty(TypeName);
}

public sealed record WindowsFh4TryBlock(int Low, int High, int CatchHigh, WindowsFh4Handler[] Handlers);

public sealed record WindowsFh4FuncInfo(
    ulong InfoVa,
    byte Header,
    uint? BbtFlags,
    uint? CatchFrameOffset,
    WindowsFh4UnwindAction[] Actions,
    WindowsFh4IpState[] IpStates,
    WindowsFh4TryBlock[] Tries,
    ulong[] Segments)
{
    public bool IsCatchFunclet => (Header & 0x01) != 0;
    public bool IsSeparated => (Header & 0x02) != 0;
    public bool IsNoExcept => (Header & 0x40) != 0;

    /// <summary>按 MSVC __FrameHandler4::StateFromIp 语义查找 ip 所处抽象状态；首项之前或空表返回 -1。</summary>
    public int StateFromIp(ulong ip, ulong segmentStart)
    {
        var state = -1;
        var matchedAny = false;
        for (var i = 0; i < IpStates.Length; i++)
        {
            var entry = IpStates[i];
            if (IsSeparated && entry.SegmentStart != segmentStart) continue;
            if (ip < entry.Address) return matchedAny ? state : -1;
            state = entry.State;
            matchedAny = true;
        }
        return matchedAny ? state : -1;
    }
}

public sealed record WindowsRootFunction(
    WindowsRuntimeFunction Root,
    WindowsRuntimeFunction[] Fragments,
    WindowsHandlerKind HandlerKind,
    string? HandlerDetail,
    WindowsFh4FuncInfo? Fh4)
{
    public bool Contains(ulong pc)
    {
        if (Root.Contains(pc)) return true;
        for (var i = 0; i < Fragments.Length; i++)
            if (Fragments[i].Contains(pc)) return true;
        return false;
    }
}

public sealed record WindowsCatchableType(
    uint Properties,
    ulong TypeDescriptorVa,
    string TypeName,
    int Mdisp,
    int Pdisp,
    int Vdisp,
    uint SizeOrOffset,
    ulong? CopyFunctionVa);

public sealed record WindowsThrowInfo(
    ulong Address,
    uint Attributes,
    ulong? UnwindVa,
    ulong? ForwardCompatVa,
    WindowsCatchableType[] CatchableTypes);

/// <summary>
/// PE32+ 异常目录（.pdata）、UNWIND_INFO、结构化处理器分类、MSVC FH4（__CxxFrameHandler4）表与 ThrowInfo 读取器。
/// </summary>
public sealed class WindowsExceptionTable
{
    public const string WrapperTypeName = ".?AUIl2CppExceptionWrapper@@";

    public ulong ImageBase { get; }
    public WindowsRuntimeFunction[] AllRuntimeFunctions { get; }
    public IReadOnlyDictionary<ulong, WindowsRootFunction> RootsByStart { get; }

    private WindowsExceptionTable(
        ulong imageBase,
        WindowsRuntimeFunction[] allRuntimeFunctions,
        Dictionary<ulong, WindowsRootFunction> rootsByStart)
    {
        ImageBase = imageBase;
        AllRuntimeFunctions = allRuntimeFunctions;
        RootsByStart = rootsByStart;
    }

    public WindowsRuntimeFunction? RuntimeFunctionAt(ulong pc)
    {
        var lo = 0;
        var hi = AllRuntimeFunctions.Length - 1;
        while (lo <= hi)
        {
            var mid = lo + ((hi - lo) >> 1);
            var rf = AllRuntimeFunctions[mid];
            if (pc < rf.Start) hi = mid - 1;
            else if (pc >= rf.End) lo = mid + 1;
            else return rf;
        }
        return null;
    }

    public WindowsRootFunction? RootOf(ulong pc) =>
        RuntimeFunctionAt(pc) is { } rf && RootsByStart.TryGetValue(rf.RootStart, out var root) ? root : null;

    private sealed class ByteCursor(ImageDocument image, ulong startVa)
    {
        public ulong Va { get; private set; } = startVa;

        public byte ReadByte()
        {
            var span = image.ReadUpTo(Va, 1);
            if (span.Length < 1) throw new InvalidDataException($"越界读取字节 @0x{Va:x}");
            Va += 1;
            return span[0];
        }

        public uint ReadU32()
        {
            var span = image.ReadUpTo(Va, 4);
            if (span.Length < 4) throw new InvalidDataException($"越界读取 uint32 @0x{Va:x}");
            Va += 4;
            return BinaryPrimitives.ReadUInt32LittleEndian(span);
        }

        public uint ReadCompressedUInt32()
        {
            var first = ReadByte();
            var length = 1;
            while (length <= 4 && (first & (1 << (length - 1))) != 0) length++;
            if (length == 5)
            {
                if (first != 0x0F) throw new InvalidDataException($"非法 FH4 5 字节整数首字节 0x{first:x2}");
                return ReadU32();
            }
            uint encoded = first;
            for (var i = 1; i < length; i++)
                encoded |= (uint)ReadByte() << (i * 8);
            return encoded >> length;
        }

        public int ReadCount()
        {
            var count = ReadCompressedUInt32();
            if (count > 100_000) throw new InvalidDataException($"FH4 计数异常过大：{count}");
            return (int)count;
        }
    }

    public static WindowsExceptionTable Read(ImageDocument image)
    {
        if (image.Format != BinaryFormat.Pe64)
            throw new InvalidDataException($"WindowsExceptionTable 需要 PE32+ 映像，实际为 {image.Format}");
        if (image.ExceptionDirectory is not { } dir || dir.Size == 0 || dir.Size % 12 != 0)
            return new WindowsExceptionTable(image.PreferredBase, [], new Dictionary<ulong, WindowsRootFunction>());

        var imageBase = image.PreferredBase;
        var pdataBytes = image.Read(dir.Address, checked((int)dir.Size));
        var count = pdataBytes.Length / 12;
        var rawEntries = new List<(ulong Start, ulong End, ulong UnwindVa, WindowsUnwindInfo Unwind)>(count);
        var byStart = new Dictionary<ulong, int>(count);
        var unwindCache = new Dictionary<ulong, WindowsUnwindInfo>();

        for (var i = 0; i < count; i++)
        {
            var beginRva = BinaryPrimitives.ReadUInt32LittleEndian(pdataBytes.Slice(i * 12, 4));
            var endRva = BinaryPrimitives.ReadUInt32LittleEndian(pdataBytes.Slice(i * 12 + 4, 4));
            var unwindRva = BinaryPrimitives.ReadUInt32LittleEndian(pdataBytes.Slice(i * 12 + 8, 4));
            if (beginRva == 0 && endRva == 0 && unwindRva == 0) continue;
            if (endRva <= beginRva || (unwindRva & 1) != 0) continue;
            var startVa = checked(imageBase + beginRva);
            var endVa = checked(imageBase + endRva);
            var unwindVa = checked(imageBase + unwindRva);
            if (!image.IsExecutable(startVa) || image.Resolve(unwindVa).Kind != AddressKind.FileBacked) continue;
            if (!unwindCache.TryGetValue(unwindVa, out var unwind))
            {
                unwind = ParseUnwindInfo(image, imageBase, unwindVa);
                unwindCache[unwindVa] = unwind;
            }
            byStart[startVa] = rawEntries.Count;
            rawEntries.Add((startVa, endVa, unwindVa, unwind));
        }

        var runtimeFunctions = new WindowsRuntimeFunction[rawEntries.Count];
        var fragmentsByRoot = new Dictionary<ulong, List<WindowsRuntimeFunction>>();
        var roots = new List<WindowsRuntimeFunction>();

        for (var i = 0; i < rawEntries.Count; i++)
        {
            var entry = rawEntries[i];
            var cur = entry;
            var seen = new HashSet<ulong>();
            while (cur.Unwind.Chained is { } chain)
            {
                if (!seen.Add(cur.Start)) throw new InvalidDataException($"UNWIND_INFO 链式环路 @0x{cur.Start:x}");
                if (!byStart.TryGetValue(chain.BeginVa, out var nextIndex))
                    throw new InvalidDataException($"UNWIND_INFO 链式目标不存在 @0x{chain.BeginVa:x}");
                var next = rawEntries[nextIndex];
                if (next.End != chain.EndVa || next.UnwindVa != chain.UnwindInfoVa)
                    throw new InvalidDataException($"UNWIND_INFO 链式元组不匹配 @0x{cur.Start:x} -> 0x{chain.BeginVa:x}");
                cur = next;
            }
            var rf = new WindowsRuntimeFunction(entry.Start, entry.End, cur.Start, entry.Unwind);
            runtimeFunctions[i] = rf;
            if (rf.Start == rf.RootStart)
            {
                roots.Add(rf);
            }
            else
            {
                if (!fragmentsByRoot.TryGetValue(rf.RootStart, out var list))
                    fragmentsByRoot[rf.RootStart] = list = [];
                list.Add(rf);
            }
        }

        Array.Sort(runtimeFunctions, static (a, b) => a.Start.CompareTo(b.Start));
        var rootsByStart = new Dictionary<ulong, WindowsRootFunction>(roots.Count);

        foreach (var root in roots)
        {
            var fragments = fragmentsByRoot.TryGetValue(root.Start, out var fragList)
                ? fragList.OrderBy(f => f.Start).ToArray()
                : [];
            var (kind, detail, fh4) = ClassifyAndDecodeHandler(image, imageBase, root, fragments);
            rootsByStart[root.Start] = new WindowsRootFunction(root, fragments, kind, detail, fh4);
        }

        return new WindowsExceptionTable(imageBase, runtimeFunctions, rootsByStart);
    }

    private static WindowsUnwindInfo ParseUnwindInfo(ImageDocument image, ulong imageBase, ulong unwindVa)
    {
        var hdr = image.Read(unwindVa, 4);
        var version = (byte)(hdr[0] & 0x07);
        var flags = (byte)(hdr[0] >> 3);
        if (version is not (1 or 2))
            throw new InvalidDataException($"不支持的 UNWIND_INFO 版本 {version} @0x{unwindVa:x}");
        var prologSize = hdr[1];
        var slots = hdr[2];
        var frameReg = (byte)(hdr[3] & 0x0F);
        var frameOff = (byte)(hdr[3] >> 4);

        var codeBytes = slots > 0 ? image.Read(unwindVa + 4, slots * 2) : ReadOnlySpan<byte>.Empty;
        var ops = new List<WindowsUnwindOp>();
        var hasUnknownOp = false;
        for (var i = 0; i < slots;)
        {
            var prologOff = codeBytes[i * 2];
            var opInfo = codeBytes[i * 2 + 1];
            var op = (byte)(opInfo & 0x0F);
            var info = (byte)(opInfo >> 4);
            switch (op)
            {
                case 0: // UWOP_PUSH_NONVOL
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, 0));
                    i += 1;
                    break;
                case 1: // UWOP_ALLOC_LARGE
                    if (info == 0)
                    {
                        if (i + 1 >= slots) throw new InvalidDataException($"UNWIND_OP ALLOC_LARGE 截断 @0x{unwindVa:x}");
                        var size = (ulong)BinaryPrimitives.ReadUInt16LittleEndian(codeBytes.Slice((i + 1) * 2, 2)) * 8UL;
                        ops.Add(new WindowsUnwindOp(prologOff, op, info, size));
                        i += 2;
                    }
                    else if (info == 1)
                    {
                        if (i + 2 >= slots) throw new InvalidDataException($"UNWIND_OP ALLOC_LARGE(32) 截断 @0x{unwindVa:x}");
                        var size = (ulong)BinaryPrimitives.ReadUInt32LittleEndian(codeBytes.Slice((i + 1) * 2, 4));
                        ops.Add(new WindowsUnwindOp(prologOff, op, info, size));
                        i += 3;
                    }
                    else
                    {
                        hasUnknownOp = true;
                        ops.Add(new WindowsUnwindOp(prologOff, op, info, 0));
                        i += 1;
                    }
                    break;
                case 2: // UWOP_ALLOC_SMALL
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, ((ulong)info + 1UL) * 8UL));
                    i += 1;
                    break;
                case 3: // UWOP_SET_FPREG
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, 0));
                    i += 1;
                    break;
                case 4: // UWOP_SAVE_NONVOL
                    if (i + 1 >= slots) throw new InvalidDataException($"UNWIND_OP SAVE_NONVOL 截断 @0x{unwindVa:x}");
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, (ulong)BinaryPrimitives.ReadUInt16LittleEndian(codeBytes.Slice((i + 1) * 2, 2)) * 8UL));
                    i += 2;
                    break;
                case 5: // UWOP_SAVE_NONVOL_FAR
                    if (i + 2 >= slots) throw new InvalidDataException($"UNWIND_OP SAVE_NONVOL_FAR 截断 @0x{unwindVa:x}");
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, BinaryPrimitives.ReadUInt32LittleEndian(codeBytes.Slice((i + 1) * 2, 4))));
                    i += 3;
                    break;
                case 6: // UWOP_EPILOG
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, 0));
                    i += 1;
                    break;
                case 8: // UWOP_SAVE_XMM128
                    if (i + 1 >= slots) throw new InvalidDataException($"UNWIND_OP SAVE_XMM128 截断 @0x{unwindVa:x}");
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, (ulong)BinaryPrimitives.ReadUInt16LittleEndian(codeBytes.Slice((i + 1) * 2, 2)) * 16UL));
                    i += 2;
                    break;
                case 9: // UWOP_SAVE_XMM128_FAR
                    if (i + 2 >= slots) throw new InvalidDataException($"UNWIND_OP SAVE_XMM128_FAR 截断 @0x{unwindVa:x}");
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, BinaryPrimitives.ReadUInt32LittleEndian(codeBytes.Slice((i + 1) * 2, 4))));
                    i += 3;
                    break;
                default:
                    hasUnknownOp = true;
                    ops.Add(new WindowsUnwindOp(prologOff, op, info, 0));
                    i += 1;
                    break;
            }
        }

        var trailerVa = checked(unwindVa + 4UL + (ulong)((slots + 1) & ~1) * 2UL);
        ulong? handlerVa = null;
        ulong? handlerDataVa = null;
        (ulong, ulong, ulong)? chained = null;

        if ((flags & 0x04) != 0)
        {
            var chainBytes = image.Read(trailerVa, 12);
            var cb = checked(imageBase + BinaryPrimitives.ReadUInt32LittleEndian(chainBytes.Slice(0, 4)));
            var ce = checked(imageBase + BinaryPrimitives.ReadUInt32LittleEndian(chainBytes.Slice(4, 4)));
            var cu = checked(imageBase + BinaryPrimitives.ReadUInt32LittleEndian(chainBytes.Slice(8, 4)));
            chained = (cb, ce, cu);
        }
        else if ((flags & 0x03) != 0)
        {
            handlerVa = checked(imageBase + image.ReadU32(trailerVa));
            handlerDataVa = checked(trailerVa + 4UL);
        }

        return new WindowsUnwindInfo(unwindVa, version, flags, prologSize, frameReg, frameOff, ops.ToArray(), hasUnknownOp, handlerVa, handlerDataVa, chained);
    }

    private static (WindowsHandlerKind Kind, string? Detail, WindowsFh4FuncInfo? Fh4) ClassifyAndDecodeHandler(
        ImageDocument image, ulong imageBase, WindowsRuntimeFunction root, WindowsRuntimeFunction[] fragments)
    {
        if (root.Unwind.HandlerVa is not { } handlerVa || root.Unwind.HandlerDataVa is not { } hdataVa)
            return (WindowsHandlerKind.None, null, null);

        if (!image.IsExecutable(handlerVa))
            return (WindowsHandlerKind.Unknown, $"异常处理器 0x{handlerVa:x} 不在可执行节内", null);

        var d0Bytes = image.ReadUpTo(hdataVa, 4);
        if (d0Bytes.Length < 4)
            return (WindowsHandlerKind.Unknown, "语言处理器数据截断", null);
        var d0 = BinaryPrimitives.ReadUInt32LittleEndian(d0Bytes);

        // 1. FH3：首字指向非可执行只读节内 FuncInfo3，魔数低 29 位为 0x19930520..0x19930522。
        if (IsNonExecMappedRva(image, imageBase, d0, 4))
        {
            var magic = image.ReadU32(checked(imageBase + d0)) & 0x1FFFFFFFu;
            if (magic is 0x19930520u or 0x19930521u or 0x19930522u)
                return (WindowsHandlerKind.Fh3, "Win64 FH3 异常尚未接入", null);
        }

        // 2. SEH：SCOPE_TABLE 首字为条目数，每条 16 字节 (BeginRva, EndRva, HandlerRva, TargetRva)，范围落在本函数内。
        if (IsValidSehScopeTable(image, imageBase, hdataVa, d0, root, fragments))
            return (WindowsHandlerKind.Seh, "Win64 SEH 异常尚未接入", null);

        // 3. FH4：首字指向非可执行只读节内的 FuncInfo4。
        if (IsNonExecMappedRva(image, imageBase, d0, 1))
        {
            if (TryDecodeFuncInfo4(image, imageBase, root, checked(imageBase + d0), out var fh4, out var fh4Error))
                return (WindowsHandlerKind.Fh4, null, fh4);
            if (IsGsCookieData(image, imageBase, d0))
                return (WindowsHandlerKind.GsCheckOnly, null, null);
            return (WindowsHandlerKind.Unknown, $"Win64 未知语言处理器（FH4 解码失败：{fh4Error}）", null);
        }

        // 4. 纯 GS 检查（__GSHandlerCheck）：d0 为栈 cookie 偏移与标志位，不是数据节 RVA。
        if (IsGsCookieData(image, imageBase, d0))
            return (WindowsHandlerKind.GsCheckOnly, null, null);

        return (WindowsHandlerKind.Unknown, $"Win64 未知语言处理器（data0=0x{d0:x}）", null);
    }

    private static bool IsNonExecMappedRva(ImageDocument image, ulong imageBase, uint rva, int minBytes)
    {
        if (rva == 0) return false;
        var va = unchecked(imageBase + rva);
        if (va < imageBase) return false;
        return image.SectionAt(va) is { Executable: false }
            && image.ReadUpTo(va, minBytes).Length == minBytes;
    }

    private static bool IsValidSehScopeTable(
        ImageDocument image, ulong imageBase, ulong hdataVa, uint count, WindowsRuntimeFunction root, WindowsRuntimeFunction[] fragments)
    {
        if (count is 0 or > 256) return false;
        var tableBytes = image.ReadUpTo(checked(hdataVa + 4UL), checked((int)count * 16));
        if (tableBytes.Length < (int)count * 16) return false;
        for (var i = 0; i < count; i++)
        {
            var beginVa = checked(imageBase + BinaryPrimitives.ReadUInt32LittleEndian(tableBytes.Slice(i * 16, 4)));
            var endVa = checked(imageBase + BinaryPrimitives.ReadUInt32LittleEndian(tableBytes.Slice(i * 16 + 4, 4)));
            if (beginVa >= endVa) return false;
            var inside = (root.Start <= beginVa && endVa <= root.End)
                || fragments.Any(f => f.Start <= beginVa && endVa <= f.End);
            if (!inside) return false;
        }
        return true;
    }

    private static bool IsGsCookieData(ImageDocument image, ulong imageBase, uint d0)
    {
        var offset = d0 & ~7u;
        return offset > 0 && offset <= 0x100_000u && !IsNonExecMappedRva(image, imageBase, d0, 4);
    }

    private static bool TryDecodeFuncInfo4(
        ImageDocument image, ulong imageBase, WindowsRuntimeFunction root, ulong infoVa, out WindowsFh4FuncInfo? result, out string? error)
    {
        result = null;
        error = null;
        try
        {
            var cur = new ByteCursor(image, infoVa);
            var header = cur.ReadByte();
            if ((header & 0x80) != 0) throw new InvalidDataException($"FuncInfo4 保留位非零 0x{header:x2}");

            uint? bbtFlags = (header & 0x04) != 0 ? cur.ReadCompressedUInt32() : null;
            var unwindRva = (header & 0x08) != 0 ? cur.ReadU32() : 0u;
            var tryRva = (header & 0x10) != 0 ? cur.ReadU32() : 0u;
            var ipRva = cur.ReadU32();
            uint? catchFrameOffset = (header & 0x01) != 0 ? cur.ReadCompressedUInt32() : null;

            // 1. UnwindMap4
            var actions = new List<WindowsFh4UnwindAction>();
            if (unwindRva != 0)
            {
                if (!IsNonExecMappedRva(image, imageBase, unwindRva, 1))
                    throw new InvalidDataException($"unwindMap RVA 无效 0x{unwindRva:x}");
                var m = new ByteCursor(image, checked(imageBase + unwindRva));
                var count = m.ReadCount();
                var stateByEntry = new Dictionary<ulong, int>(count + 1) { [m.Va - 1UL] = -1 };
                for (var state = 0; state < count; state++)
                {
                    var entryVa = m.Va;
                    var encoded = m.ReadCompressedUInt32();
                    var back = encoded >> 2;
                    var kind = (byte)(encoded & 3u);
                    if (back == 0 || back > entryVa || !stateByEntry.TryGetValue(entryVa - back, out var nextState))
                        throw new InvalidDataException($"unwindMap 回链无效 state={state} back={back}");
                    ulong? actionVa = null;
                    if (kind != 0)
                    {
                        var actionRva = m.ReadU32();
                        actionVa = checked(imageBase + actionRva);
                        if (!image.IsExecutable(actionVa.Value))
                            throw new InvalidDataException($"unwindMap action 0x{actionVa.Value:x} 不可执行");
                    }
                    uint? objOffset = kind is 1 or 2 ? m.ReadCompressedUInt32() : null;
                    actions.Add(new WindowsFh4UnwindAction(state, nextState, kind, actionVa, objOffset));
                    stateByEntry[entryVa] = state;
                }
            }

            // 2. IPtoStateMap4（含分离 IP 表）
            var ipStates = new List<WindowsFh4IpState>();
            var segments = new List<ulong>();
            void ReadIpMap(uint tableRva, ulong segStartVa)
            {
                if (tableRva == 0) return;
                if (!IsNonExecMappedRva(image, imageBase, tableRva, 1))
                    throw new InvalidDataException($"ipMap RVA 无效 0x{tableRva:x}");
                var m = new ByteCursor(image, checked(imageBase + tableRva));
                var count = m.ReadCount();
                var pc = segStartVa;
                for (var i = 0; i < count; i++)
                {
                    var delta = m.ReadCompressedUInt32();
                    var encodedState = m.ReadCompressedUInt32();
                    pc = checked(pc + delta);
                    ipStates.Add(new WindowsFh4IpState(pc, unchecked((int)encodedState) - 1, segStartVa));
                }
            }

            if ((header & 0x02) == 0)
            {
                segments.Add(root.Start);
                ReadIpMap(ipRva, root.Start);
            }
            else
            {
                if (ipRva == 0 || !IsNonExecMappedRva(image, imageBase, ipRva, 1))
                    throw new InvalidDataException($"分离 ipMap RVA 无效 0x{ipRva:x}");
                var m = new ByteCursor(image, checked(imageBase + ipRva));
                var segCount = m.ReadCount();
                for (var i = 0; i < segCount; i++)
                {
                    var segStartVa = checked(imageBase + m.ReadU32());
                    var segTableRva = m.ReadU32();
                    segments.Add(segStartVa);
                    ReadIpMap(segTableRva, segStartVa);
                }
            }

            // 3. TryBlockMap4 + HandlerMap4
            var tries = new List<WindowsFh4TryBlock>();
            if (tryRva != 0)
            {
                if (!IsNonExecMappedRva(image, imageBase, tryRva, 1))
                    throw new InvalidDataException($"tryMap RVA 无效 0x{tryRva:x}");
                var m = new ByteCursor(image, checked(imageBase + tryRva));
                var tryCount = m.ReadCount();
                for (var ti = 0; ti < tryCount; ti++)
                {
                    var low = checked((int)m.ReadCompressedUInt32());
                    var high = checked((int)m.ReadCompressedUInt32());
                    var catchHigh = checked((int)m.ReadCompressedUInt32());
                    var handlersRva = m.ReadU32();
                    if (!IsNonExecMappedRva(image, imageBase, handlersRva, 1))
                        throw new InvalidDataException($"handlerMap RVA 无效 0x{handlersRva:x}");
                    var hm = new ByteCursor(image, checked(imageBase + handlersRva));
                    var hCount = hm.ReadCount();
                    var handlers = new WindowsFh4Handler[hCount];
                    for (var hi = 0; hi < hCount; hi++)
                    {
                        var flags = hm.ReadByte();
                        var contCount = (flags >> 4) & 3;
                        if ((flags & 0xC0) != 0 || contCount == 3)
                            throw new InvalidDataException($"handler flags 无效 0x{flags:x2}");
                        var adjectives = (flags & 0x01) != 0 ? hm.ReadCompressedUInt32() : 0u;
                        var typeRva = (flags & 0x02) != 0 ? hm.ReadU32() : 0u;
                        ulong? typeDescVa = typeRva != 0 ? checked(imageBase + typeRva) : null;
                        string? typeName = typeDescVa is { } tdVa ? ReadTypeDescriptorName(image, tdVa) : null;
                        uint? objOffset = (flags & 0x04) != 0 ? hm.ReadCompressedUInt32() : null;
                        var entryVa = checked(imageBase + hm.ReadU32());
                        if (!image.IsExecutable(entryVa))
                            throw new InvalidDataException($"handler 入口 0x{entryVa:x} 不可执行");
                        var contIsRva = (flags & 0x08) != 0;
                        var continuations = new ulong[contCount];
                        for (var ci = 0; ci < contCount; ci++)
                        {
                            var target = contIsRva
                                ? checked(imageBase + hm.ReadU32())
                                : checked(root.Start + hm.ReadCompressedUInt32());
                            if (!image.IsExecutable(target))
                                throw new InvalidDataException($"handler 接续目标 0x{target:x} 不可执行");
                            continuations[ci] = target;
                        }
                        handlers[hi] = new WindowsFh4Handler(flags, adjectives, typeDescVa, typeName, objOffset, entryVa, continuations);
                    }
                    tries.Add(new WindowsFh4TryBlock(low, high, catchHigh, handlers));
                }
            }

            result = new WindowsFh4FuncInfo(
                infoVa,
                header,
                bbtFlags,
                catchFrameOffset,
                actions.ToArray(),
                ipStates.ToArray(),
                tries.ToArray(),
                segments.ToArray());
            return true;
        }
        catch (Exception e) when (e is InvalidDataException or OverflowException)
        {
            error = e.Message;
            return false;
        }
    }

    public static string? ReadTypeDescriptorName(ImageDocument image, ulong typeDescriptorVa)
    {
        var raw = image.ReadUpTo(checked(typeDescriptorVa + 16UL), 512);
        var nul = raw.IndexOf((byte)0);
        if (nul < 0) return null;
        return Encoding.ASCII.GetString(raw[..nul]);
    }

    public static WindowsThrowInfo? ReadThrowInfo(ImageDocument image, ulong throwInfoVa)
    {
        var imageBase = image.PreferredBase;
        var raw = image.ReadUpTo(throwInfoVa, 16);
        if (raw.Length < 16) return null;
        var attributes = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(0, 4));
        var unwindRva = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(4, 4));
        var fwdRva = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(8, 4));
        var ctaRva = BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(12, 4));
        if (ctaRva == 0) return null;
        var ctaVa = checked(imageBase + ctaRva);
        var countSpan = image.ReadUpTo(ctaVa, 4);
        if (countSpan.Length < 4) return null;
        var count = BinaryPrimitives.ReadUInt32LittleEndian(countSpan);
        if (count > 256) return null;
        var list = new List<WindowsCatchableType>((int)count);
        for (uint i = 0; i < count; i++)
        {
            var ptrSpan = image.ReadUpTo(checked(ctaVa + 4UL + i * 4UL), 4);
            if (ptrSpan.Length < 4) return null;
            var ctRva = BinaryPrimitives.ReadUInt32LittleEndian(ptrSpan);
            var ctSpan = image.ReadUpTo(checked(imageBase + ctRva), 28);
            if (ctSpan.Length < 28) return null;
            var props = BinaryPrimitives.ReadUInt32LittleEndian(ctSpan.Slice(0, 4));
            var tdRva = BinaryPrimitives.ReadUInt32LittleEndian(ctSpan.Slice(4, 4));
            var mdisp = BinaryPrimitives.ReadInt32LittleEndian(ctSpan.Slice(8, 4));
            var pdisp = BinaryPrimitives.ReadInt32LittleEndian(ctSpan.Slice(12, 4));
            var vdisp = BinaryPrimitives.ReadInt32LittleEndian(ctSpan.Slice(16, 4));
            var size = BinaryPrimitives.ReadUInt32LittleEndian(ctSpan.Slice(20, 4));
            var copyRva = BinaryPrimitives.ReadUInt32LittleEndian(ctSpan.Slice(24, 4));
            var tdVa = checked(imageBase + tdRva);
            var name = ReadTypeDescriptorName(image, tdVa);
            if (name is null) return null;
            list.Add(new WindowsCatchableType(props, tdVa, name, mdisp, pdisp, vdisp, size, copyRva == 0 ? null : checked(imageBase + copyRva)));
        }
        return new WindowsThrowInfo(
            throwInfoVa,
            attributes,
            unwindRva == 0 ? null : checked(imageBase + unwindRva),
            fwdRva == 0 ? null : checked(imageBase + fwdRva),
            list.ToArray());
    }

    /// <summary>抛出信息可读且没有析构函数；不核对抛出对象的类型。</summary>
    public static bool HasNoDestructor(ImageDocument image, ulong throwInfoVa) =>
        image.SectionAt(throwInfoVa) is { Executable: false } && ReadThrowInfo(image, throwInfoVa) is { UnwindVa: null };

    public static bool IsWrapperThrowInfo(ImageDocument image, ulong throwInfoVa)
    {
        if (image.SectionAt(throwInfoVa) is not { Executable: false }) return false;
        if (ReadThrowInfo(image, throwInfoVa) is not { } info) return false;
        if (info.Attributes != 0 || info.UnwindVa is not null || info.ForwardCompatVa is not null) return false;
        return info.CatchableTypes is [{ Properties: var p, TypeName: WrapperTypeName, Mdisp: 0, Pdisp: -1, Vdisp: 0, SizeOrOffset: 8, CopyFunctionVa: null }]
            && (p & ~1u) == 0;
    }
}

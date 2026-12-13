using System.Buffers.Binary;
using System.Text;
using System.Text.Json;
using Cpp2CS.Image;

namespace Cpp2CS.Judge.Execution;

internal enum PeHandlerKind
{
    None,
    Fh4,
    Seh,
    Fh3,
    GsCheckOnly,
    Unknown,
}

internal sealed record PeUnwindOp(byte PrologOffset, byte Op, byte Info, ulong Value);

internal sealed record PeUnwindInfo(
    ulong Address,
    byte Version,
    byte Flags,
    byte PrologSize,
    byte FrameRegister,
    byte FrameOffset,
    PeUnwindOp[] Ops,
    bool HasUnknownOp,
    ulong? HandlerVa,
    ulong? HandlerDataVa,
    (ulong BeginVa, ulong EndVa, ulong UnwindInfoVa)? Chained)
{
    public bool IsChained => (Flags & 0x04) != 0;
    public bool HasHandler => !IsChained && (Flags & 0x03) != 0;
    public ulong FrameOffsetBytes => (ulong)FrameOffset * 16UL;
}

internal sealed record PeRuntimeFunction(ulong Start, ulong End, ulong RootStart, PeUnwindInfo Unwind)
{
    public bool Contains(ulong pc) => Start <= pc && pc < End;
}

internal sealed record Fh4UnwindAction(int State, int NextState, byte Kind, ulong? ActionVa, uint? ObjectOffset);

internal sealed record Fh4IpState(ulong Address, int State, ulong SegmentStart);

internal sealed record Fh4Handler(
    byte Flags,
    uint Adjectives,
    ulong? TypeDescriptorVa,
    string? TypeName,
    uint? ObjectOffset,
    ulong EntryVa,
    ulong[] Continuations)
{
    public bool IsConst => (Adjectives & 0x01) != 0;
    public bool IsVolatile => (Adjectives & 0x02) != 0;
    public bool IsUnaligned => (Adjectives & 0x04) != 0;
    public bool IsReference => (Adjectives & 0x08) != 0;
    public bool IsCatchAll => TypeDescriptorVa is null || string.IsNullOrEmpty(TypeName);
}

internal sealed record Fh4TryBlock(int Low, int High, int CatchHigh, Fh4Handler[] Handlers);

internal sealed record Fh4FuncInfo(
    ulong InfoVa,
    byte Header,
    uint? BbtFlags,
    uint? CatchFrameOffset,
    Fh4UnwindAction[] Actions,
    Fh4IpState[] IpStates,
    Fh4TryBlock[] Tries,
    ulong[] Segments)
{
    public bool IsCatchFunclet => (Header & 0x01) != 0;
    public bool IsSeparated => (Header & 0x02) != 0;
    public bool IsNoExcept => (Header & 0x40) != 0;

    /// <summary>
    /// 按 MSVC __FrameHandler4::StateFromIp 语义查找 ip 所处状态：
    /// 在匹配代码段内顺序扫描 IP 状态表，取最后一个满足 entry.Address &lt;= ip 的状态；位于首项之前或空表返回 -1。
    /// </summary>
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

internal sealed record PeRootFunction(
    PeRuntimeFunction Root,
    PeRuntimeFunction[] Fragments,
    PeHandlerKind HandlerKind,
    string? HandlerDetail,
    Fh4FuncInfo? Fh4)
{
    public bool Contains(ulong pc)
    {
        if (Root.Contains(pc)) return true;
        for (var i = 0; i < Fragments.Length; i++)
            if (Fragments[i].Contains(pc)) return true;
        return false;
    }
}

internal sealed record Fh4CatchableType(
    uint Properties,
    ulong TypeDescriptorVa,
    string TypeName,
    int Mdisp,
    int Pdisp,
    int Vdisp,
    uint SizeOrOffset,
    ulong? CopyFunctionVa);

internal sealed record Fh4ThrowInfo(
    ulong Address,
    uint Attributes,
    ulong? UnwindVa,
    ulong? ForwardCompatVa,
    Fh4CatchableType[] CatchableTypes);

internal sealed class Fh4Image
{
    public ulong ImageBase { get; }
    public PeRuntimeFunction[] AllRuntimeFunctions { get; }
    public IReadOnlyDictionary<ulong, PeRootFunction> RootsByStart { get; }

    public Fh4Image(ulong imageBase, PeRuntimeFunction[] allRuntimeFunctions, Dictionary<ulong, PeRootFunction> rootsByStart)
    {
        ImageBase = imageBase;
        AllRuntimeFunctions = allRuntimeFunctions;
        RootsByStart = rootsByStart;
    }

    public PeRuntimeFunction? RuntimeFunctionAt(ulong pc)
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

    public PeRootFunction? RootOf(ulong pc) =>
        RuntimeFunctionAt(pc) is { } rf && RootsByStart.TryGetValue(rf.RootStart, out var root) ? root : null;
}

/// <summary>
/// 对照器独立读取 PE32+ .pdata、UNWIND_INFO、MSVC FH4（__CxxFrameHandler4）表及 ThrowInfo；
/// 与 <see cref="IndependentLsda"/> 并列，不引用产品侧 PE 异常读表器。
/// 格式依据 Microsoft x64 Exception Handling 文档、MSVC vcruntime FH4 实现与映像内实测解码。
/// </summary>
internal static class IndependentFh4
{
    public const string WrapperTypeName = ".?AUIl2CppExceptionWrapper@@";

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

    public static Fh4Image ReadImage(ImageDocument image)
    {
        if (image.Format != BinaryFormat.Pe64)
            throw new InvalidDataException($"IndependentFh4 需要 PE32+ 映像，实际为 {image.Format}");

        var (pdataVa, pdataSize) = ReadExceptionDirectory(image);
        if (pdataSize == 0 || pdataSize % 12 != 0)
            throw new InvalidDataException($"PE .pdata 目录大小异常：0x{pdataSize:x}");

        var imageBase = image.PreferredBase;
        var pdataBytes = image.Read(pdataVa, checked((int)pdataSize));
        var count = pdataBytes.Length / 12;
        var rawEntries = new List<(ulong Start, ulong End, ulong UnwindVa, PeUnwindInfo Unwind)>(count);
        var byStart = new Dictionary<ulong, int>(count);
        var unwindCache = new Dictionary<ulong, PeUnwindInfo>();

        for (var i = 0; i < count; i++)
        {
            var beginRva = BinaryPrimitives.ReadUInt32LittleEndian(pdataBytes.Slice(i * 12, 4));
            var endRva = BinaryPrimitives.ReadUInt32LittleEndian(pdataBytes.Slice(i * 12 + 4, 4));
            var unwindRva = BinaryPrimitives.ReadUInt32LittleEndian(pdataBytes.Slice(i * 12 + 8, 4));
            if (beginRva == 0 && endRva == 0 && unwindRva == 0) continue;
            if (endRva < beginRva) throw new InvalidDataException($".pdata 项 {i} 范围逆序：0x{beginRva:x}..0x{endRva:x}");
            var startVa = checked(imageBase + beginRva);
            var endVa = checked(imageBase + endRva);
            var unwindVa = checked(imageBase + unwindRva);
            if (!unwindCache.TryGetValue(unwindVa, out var unwind))
            {
                unwind = ParseUnwindInfo(image, imageBase, unwindVa);
                unwindCache[unwindVa] = unwind;
            }
            byStart[startVa] = rawEntries.Count;
            rawEntries.Add((startVa, endVa, unwindVa, unwind));
        }

        // 沿 UNW_FLAG_CHAININFO 折叠片段到所属根函数。
        var runtimeFunctions = new PeRuntimeFunction[rawEntries.Count];
        var fragmentsByRoot = new Dictionary<ulong, List<PeRuntimeFunction>>();
        var roots = new List<PeRuntimeFunction>();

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
            var rf = new PeRuntimeFunction(entry.Start, entry.End, cur.Start, entry.Unwind);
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
        var rootsByStart = new Dictionary<ulong, PeRootFunction>(roots.Count);

        foreach (var root in roots)
        {
            var fragments = fragmentsByRoot.TryGetValue(root.Start, out var fragList)
                ? fragList.OrderBy(f => f.Start).ToArray()
                : [];
            var (kind, detail, fh4) = ClassifyAndDecodeHandler(image, imageBase, root, fragments);
            rootsByStart[root.Start] = new PeRootFunction(root, fragments, kind, detail, fh4);
        }

        return new Fh4Image(imageBase, runtimeFunctions, rootsByStart);
    }

    private static (ulong Address, ulong Size) ReadExceptionDirectory(ImageDocument image)
    {
        var bytes = image.Bytes.Span;
        if (bytes.Length < 0x40 || BinaryPrimitives.ReadUInt16LittleEndian(bytes) != 0x5A4D)
            throw new InvalidDataException("无效的 PE DOS 头");
        var peOffset = (int)BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(0x3C, 4));
        if (peOffset < 0x40 || peOffset + 24 > bytes.Length || BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(peOffset, 4)) != 0x00004550)
            throw new InvalidDataException("无效的 PE 签名");
        var optSize = BinaryPrimitives.ReadUInt16LittleEndian(bytes.Slice(peOffset + 20, 2));
        var optOffset = peOffset + 24;
        if (optSize < 144 || optOffset + optSize > bytes.Length || BinaryPrimitives.ReadUInt16LittleEndian(bytes.Slice(optOffset, 2)) != 0x020B)
            throw new InvalidDataException("需要 PE32+ 可选头");
        var dirCount = BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(optOffset + 108, 4));
        if (dirCount <= 3) return (0, 0);
        var rva = BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(optOffset + 112 + 3 * 8, 4));
        var size = BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(optOffset + 116 + 3 * 8, 4));
        return rva == 0 ? (0, 0) : (checked(image.PreferredBase + rva), size);
    }

    private static PeUnwindInfo ParseUnwindInfo(ImageDocument image, ulong imageBase, ulong unwindVa)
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
        var ops = new List<PeUnwindOp>();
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
                    ops.Add(new PeUnwindOp(prologOff, op, info, 0));
                    i += 1;
                    break;
                case 1: // UWOP_ALLOC_LARGE
                    if (info == 0)
                    {
                        if (i + 1 >= slots) throw new InvalidDataException($"UNWIND_OP ALLOC_LARGE 截断 @0x{unwindVa:x}");
                        var size = (ulong)BinaryPrimitives.ReadUInt16LittleEndian(codeBytes.Slice((i + 1) * 2, 2)) * 8UL;
                        ops.Add(new PeUnwindOp(prologOff, op, info, size));
                        i += 2;
                    }
                    else if (info == 1)
                    {
                        if (i + 2 >= slots) throw new InvalidDataException($"UNWIND_OP ALLOC_LARGE(32) 截断 @0x{unwindVa:x}");
                        var size = (ulong)BinaryPrimitives.ReadUInt32LittleEndian(codeBytes.Slice((i + 1) * 2, 4));
                        ops.Add(new PeUnwindOp(prologOff, op, info, size));
                        i += 3;
                    }
                    else
                    {
                        hasUnknownOp = true;
                        ops.Add(new PeUnwindOp(prologOff, op, info, 0));
                        i += 1;
                    }
                    break;
                case 2: // UWOP_ALLOC_SMALL
                    ops.Add(new PeUnwindOp(prologOff, op, info, ((ulong)info + 1UL) * 8UL));
                    i += 1;
                    break;
                case 3: // UWOP_SET_FPREG
                    ops.Add(new PeUnwindOp(prologOff, op, info, 0));
                    i += 1;
                    break;
                case 4: // UWOP_SAVE_NONVOL
                    if (i + 1 >= slots) throw new InvalidDataException($"UNWIND_OP SAVE_NONVOL 截断 @0x{unwindVa:x}");
                    ops.Add(new PeUnwindOp(prologOff, op, info, (ulong)BinaryPrimitives.ReadUInt16LittleEndian(codeBytes.Slice((i + 1) * 2, 2)) * 8UL));
                    i += 2;
                    break;
                case 5: // UWOP_SAVE_NONVOL_FAR
                    if (i + 2 >= slots) throw new InvalidDataException($"UNWIND_OP SAVE_NONVOL_FAR 截断 @0x{unwindVa:x}");
                    ops.Add(new PeUnwindOp(prologOff, op, info, BinaryPrimitives.ReadUInt32LittleEndian(codeBytes.Slice((i + 1) * 2, 4))));
                    i += 3;
                    break;
                case 6: // UWOP_EPILOG (version 2)
                    ops.Add(new PeUnwindOp(prologOff, op, info, 0));
                    i += 1;
                    break;
                case 8: // UWOP_SAVE_XMM128
                    if (i + 1 >= slots) throw new InvalidDataException($"UNWIND_OP SAVE_XMM128 截断 @0x{unwindVa:x}");
                    ops.Add(new PeUnwindOp(prologOff, op, info, (ulong)BinaryPrimitives.ReadUInt16LittleEndian(codeBytes.Slice((i + 1) * 2, 2)) * 16UL));
                    i += 2;
                    break;
                case 9: // UWOP_SAVE_XMM128_FAR
                    if (i + 2 >= slots) throw new InvalidDataException($"UNWIND_OP SAVE_XMM128_FAR 截断 @0x{unwindVa:x}");
                    ops.Add(new PeUnwindOp(prologOff, op, info, BinaryPrimitives.ReadUInt32LittleEndian(codeBytes.Slice((i + 1) * 2, 4))));
                    i += 3;
                    break;
                default:
                    hasUnknownOp = true;
                    ops.Add(new PeUnwindOp(prologOff, op, info, 0));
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

        return new PeUnwindInfo(unwindVa, version, flags, prologSize, frameReg, frameOff, ops.ToArray(), hasUnknownOp, handlerVa, handlerDataVa, chained);
    }

    private static (PeHandlerKind Kind, string? Detail, Fh4FuncInfo? Fh4) ClassifyAndDecodeHandler(
        ImageDocument image, ulong imageBase, PeRuntimeFunction root, PeRuntimeFunction[] fragments)
    {
        if (root.Unwind.HandlerVa is not { } handlerVa || root.Unwind.HandlerDataVa is not { } hdataVa)
            return (PeHandlerKind.None, null, null);

        var symLabel = FormatHandlerSymbol(image, handlerVa);
        var d0Bytes = image.ReadUpTo(hdataVa, 4);
        if (d0Bytes.Length < 4)
            return (PeHandlerKind.Unknown, WithSymbol("语言处理器数据截断", symLabel), null);
        var d0 = BinaryPrimitives.ReadUInt32LittleEndian(d0Bytes);

        // 1. FH3（__CxxFrameHandler3 / __GSHandlerCheck_EH）：首字指向 FuncInfo3，魔数低 29 位为 0x19930520..0x19930522。
        if (IsNonExecMappedRva(image, imageBase, d0, 4))
        {
            var magic = image.ReadU32(checked(imageBase + d0)) & 0x1FFFFFFFu;
            if (magic is 0x19930520u or 0x19930521u or 0x19930522u)
                return (PeHandlerKind.Fh3, WithSymbol("FH3", symLabel), null);
        }

        // 2. SEH（__C_specific_handler / __C_specific_handler_noexcept / __GSHandlerCheck_SEH）：
        //    SCOPE_TABLE 首字为条目数，每条 16 字节 (BeginRva, EndRva, HandlerRva, TargetRva)，范围落在本函数内。
        if (IsValidSehScopeTable(image, imageBase, hdataVa, d0, root, fragments))
            return (PeHandlerKind.Seh, WithSymbol("SEH", symLabel), null);

        // 3. FH4（__CxxFrameHandler4）：首字指向非可执行只读节内的 FuncInfo4。
        if (IsNonExecMappedRva(image, imageBase, d0, 1))
        {
            if (TryDecodeFuncInfo4(image, imageBase, root, checked(imageBase + d0), out var fh4, out var fh4Error))
                return (PeHandlerKind.Fh4, WithSymbol("FH4", symLabel), fh4);
            // 若 d0 明显在数据节中但解码失败，按未知处理器保留原始错误原因，不误判为 GS。
            if (IsGsCookieData(image, imageBase, d0))
                return (PeHandlerKind.GsCheckOnly, WithSymbol("仅 GS 检查", symLabel), null);
            return (PeHandlerKind.Unknown, WithSymbol($"未知语言处理器（FH4 解码失败：{fh4Error}）", symLabel), null);
        }

        // 4. 仅 GS 检查（__GSHandlerCheck）：d0 为栈 cookie 偏移与标志位，不是数据节 RVA。
        if (IsGsCookieData(image, imageBase, d0))
            return (PeHandlerKind.GsCheckOnly, WithSymbol("仅 GS 检查", symLabel), null);

        return (PeHandlerKind.Unknown, WithSymbol($"未知语言处理器（data0=0x{d0:x}）", symLabel), null);
    }

    private static string? FormatHandlerSymbol(ImageDocument image, ulong handlerVa) =>
        image.DebugFunctionSymbols.TryGetValue(handlerVa, out var syms) && syms.Length > 0
            ? string.Join("|", syms.Select(s => s.QualifiedName).Distinct())
            : null;

    private static string WithSymbol(string kind, string? sym) =>
        string.IsNullOrEmpty(sym) ? kind : $"{kind} ({sym})";

    private static bool IsNonExecMappedRva(ImageDocument image, ulong imageBase, uint rva, int minBytes)
    {
        if (rva == 0) return false;
        var va = unchecked(imageBase + rva);
        if (va < imageBase) return false;
        return image.SectionAt(va) is { Executable: false }
            && image.ReadUpTo(va, minBytes).Length == minBytes;
    }

    private static bool IsValidSehScopeTable(
        ImageDocument image, ulong imageBase, ulong hdataVa, uint count, PeRuntimeFunction root, PeRuntimeFunction[] fragments)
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
        // GS_HANDLER_DATA：低 3 位为标志（EHandler=1, UHandler=2, HasAlignment=4），高 29 位为栈 cookie 偏移（8 字节对齐）。
        // 合法 cookie 偏移通常远小于 PE 数据节起始 RVA，且不指向非可执行数据节。
        var offset = d0 & ~7u;
        return offset > 0 && offset <= 0x100_000u && !IsNonExecMappedRva(image, imageBase, d0, 4);
    }

    private static bool TryDecodeFuncInfo4(
        ImageDocument image, ulong imageBase, PeRuntimeFunction root, ulong infoVa, out Fh4FuncInfo? result, out string? error)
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
            var actions = new List<Fh4UnwindAction>();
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
                    }
                    uint? objOffset = kind is 1 or 2 ? m.ReadCompressedUInt32() : null;
                    actions.Add(new Fh4UnwindAction(state, nextState, kind, actionVa, objOffset));
                    stateByEntry[entryVa] = state;
                }
            }

            // 2. IPtoStateMap4（含分离 IP 表）
            var ipStates = new List<Fh4IpState>();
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
                    ipStates.Add(new Fh4IpState(pc, unchecked((int)encodedState) - 1, segStartVa));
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
            var tries = new List<Fh4TryBlock>();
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
                    var handlers = new Fh4Handler[hCount];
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
                        var contIsRva = (flags & 0x08) != 0;
                        var continuations = new ulong[contCount];
                        for (var ci = 0; ci < contCount; ci++)
                            continuations[ci] = contIsRva
                                ? checked(imageBase + hm.ReadU32())
                                : checked(root.Start + hm.ReadCompressedUInt32());
                        handlers[hi] = new Fh4Handler(flags, adjectives, typeDescVa, typeName, objOffset, entryVa, continuations);
                    }
                    tries.Add(new Fh4TryBlock(low, high, catchHigh, handlers));
                }
            }

            result = new Fh4FuncInfo(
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

    /// <summary>独立读取 MSVC _ThrowInfo -> CatchableTypeArray -> CatchableType -> TypeDescriptor。</summary>
    public static Fh4ThrowInfo? ReadThrowInfo(ImageDocument image, ulong throwInfoVa)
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
        var list = new List<Fh4CatchableType>((int)count);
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
            list.Add(new Fh4CatchableType(props, tdVa, name, mdisp, pdisp, vdisp, size, copyRva == 0 ? null : checked(imageBase + copyRva)));
        }
        return new Fh4ThrowInfo(
            throwInfoVa,
            attributes,
            unwindRva == 0 ? null : checked(imageBase + unwindRva),
            fwdRva == 0 ? null : checked(imageBase + fwdRva),
            list.ToArray());
    }

    /// <summary>只读核对入口：将独立解码出的全部根函数与 FH4 表导出为 JSONL，用于外部核对。</summary>
    public static int DumpCommand(string binary, string[] options)
    {
        var symbols = options.SkipWhile(o => o != "--symbols").Skip(1).FirstOrDefault();
        var output = options.SkipWhile(o => o != "--output").Skip(1).FirstOrDefault();
        var image = ImageDocument.Load(binary, symbols);
        var fh4 = ReadImage(image);
        using var writer = output is null ? Console.Out : new StreamWriter(output);
        foreach (var root in fh4.RootsByStart.Values.OrderBy(r => r.Root.Start))
        {
            var info = root.Fh4;
            var row = new
            {
                start = root.Root.Start,
                end = root.Root.End,
                fragments = root.Fragments.Select(f => new { start = f.Start, end = f.End }).ToArray(),
                handler = root.Root.Unwind.HandlerVa,
                handlerKind = root.HandlerKind.ToString(),
                handlerDetail = root.HandlerDetail,
                frameRegister = root.Root.Unwind.FrameRegister,
                frameOffset = root.Root.Unwind.FrameOffset,
                header = info?.Header,
                functionInfo = info?.InfoVa,
                bbtFlags = info?.BbtFlags,
                catchFrameOffset = info?.CatchFrameOffset,
                actions = info?.Actions.Select(a => new
                {
                    state = a.State,
                    next = a.NextState,
                    kind = a.Kind,
                    action = a.ActionVa,
                    objectOffset = a.ObjectOffset,
                }).ToArray(),
                ipStates = info?.IpStates.Select(x => new
                {
                    address = x.Address,
                    state = x.State,
                    segment = x.SegmentStart,
                }).ToArray(),
                tries = info?.Tries.Select(t => new
                {
                    low = t.Low,
                    high = t.High,
                    catchHigh = t.CatchHigh,
                    handlers = t.Handlers.Select(h => new
                    {
                        flags = h.Flags,
                        adjectives = h.Adjectives,
                        typeDescriptor = h.TypeDescriptorVa,
                        typeName = h.TypeName,
                        objectOffset = h.ObjectOffset,
                        entry = h.EntryVa,
                        continuations = h.Continuations,
                    }).ToArray(),
                }).ToArray(),
            };
            writer.WriteLine(JsonSerializer.Serialize(row));
        }
        var byKind = fh4.RootsByStart.Values.GroupBy(r => r.HandlerKind).OrderBy(g => g.Key)
            .Select(g => $"{g.Key}={g.Count()}");
        Console.Error.WriteLine($"IndependentFh4: runtimeFunctions={fh4.AllRuntimeFunctions.Length}, roots={fh4.RootsByStart.Count}, {string.Join(", ", byKind)}");
        return 0;
    }
}

using System.Buffers.Binary;
using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Judge.Differential;
using Iced.Intel;

namespace Cpp2CS.Judge.Execution;

using IcedOpKind = Iced.Intel.OpKind;

/// <summary>
/// Windows x64（PE32+ AMD64 / Microsoft x64 调用约定）原生执行平台层：
/// 复用 <see cref="UnicornX64"/>，负责 PE 节装载与重定位、canonical 48 位 PE IAT 哨兵映射、
/// TEB（GS_BASE：StackBase/StackLimit/Self，支撑原生 __chkstk）、LoadConfig 48 位安全 cookie
/// （支撑原生 __security_check_cookie）、Microsoft x64 寄存器/32B 影子空间/栈实参布局、
/// call 后 int3 覆盖率扣除、间接尾跳判定、Iced 内联栅栏扫描与独立 FH4 异常展开状态机接入。
/// </summary>
internal sealed class Win64NativePlatform(ProgramFacts facts) : INativePlatform
{
    internal const ulong ThreadBase = 0x7190_0000_0000UL;
    internal const ulong ImportBase = 0x7380_0000_0000UL;
    internal const ulong ImportSize = 0x10_0000UL;
    private const ulong DefaultSecurityCookie = 0x0000_2B99_2DDFA232UL;
    private const ulong WrapperBase = World.StackBase + 0x1000UL;
    private const ulong WrapperLimit = World.StackBase + 0xF000UL;
    // 函数入口 RSP 满足 rsp % 16 == 8（模拟 call 压入 8 字节返回地址后的对齐）；上方留 0x200 字节覆盖 32B 影子空间与栈实参。
    private const ulong EntryRsp = World.StackBase + World.StackSize - 0x208UL;
    private static readonly int[] IntArgRegIndices = [1, 2, 8, 9]; // RCX, RDX, R8, R9
    private static readonly byte[] emptyRuntime = new byte[World.RuntimeSize];

    private readonly UnicornX64 uc = new();
    private readonly Dictionary<ulong, string> importSentinels = new();
    private readonly HashSet<ulong> cxxThrowEntries = [];
    private readonly HashSet<ulong> terminateEntries = [];
    private ulong? securityCookieSlot;
    private ulong securityCookieValue = DefaultSecurityCookie;
    private Fh4Image? fh4Image;
    private Win64Unwinder? unwinder;
    private Win64ExceptionObjects exceptionObjects = null!;

    private UnicornX64.CodeHook? blockHook;
    private UnicornX64.MemoryHook? writeHook;
    private UnicornX64.InvalidMemoryHook? unmappedHook;

    public ulong Pc
    {
        get => uc.Reg(UnicornX64.RegRip);
        set => uc.SetReg(UnicornX64.RegRip, value);
    }

    public ulong Sp
    {
        get => uc.Reg(UnicornX64.GprIds[4]); // RSP
        set => uc.SetReg(UnicornX64.GprIds[4], value);
    }

    /// <summary>被调入口与调用拦截点均在 call 压入 8 字节返回地址之后，因此调用前 SP = RSP + 8。</summary>
    public ulong StackArgBase => Sp + 8;

    public ulong ReturnAddress => ReadU64(Sp);

    /// <summary>Microsoft x64 约定：通过隐藏指针返回大结构时，被调方同时在 RAX 返回该缓冲区指针。</summary>
    public bool ReturnBufferReturnedInIntResult => true;

    public void Read(ulong address, Span<byte> bytes) => uc.Read(address, bytes);
    public void Write(ulong address, ReadOnlySpan<byte> bytes) => uc.Write(address, bytes);
    public bool TryRead(ulong address, Span<byte> bytes) => uc.TryRead(address, bytes);

    public void Initialize(
        Action<ulong, uint> onBlock,
        Action<ulong, int> onWrite,
        Func<ulong, int, bool> onUnmapped,
        Action<ulong> onNullPage,
        Action<string> onUnsupported)
    {
        var image = facts.Model.Image;
        var pages = image.Ranges
            .Select(r => (Start: r.Address & ~0xFFFUL, End: (r.Address + r.MemorySize + 0xFFF) & ~0xFFFUL))
            .OrderBy(p => p.Start)
            .ToList();
        for (var i = 0; i < pages.Count; i++)
        {
            var (start, end) = pages[i];
            while (i + 1 < pages.Count && pages[i + 1].Start <= end) end = Math.Max(end, pages[++i].End);
            uc.Map(start, end - start);
        }

        var bytes = image.Bytes.ToArray();
        var zeroFill = new List<(ulong Address, ulong Value)>();
        foreach (var (address, target) in image.RelocatedPointers)
        {
            var mapping = image.Resolve(address);
            if (mapping.Kind == AddressKind.FileBacked)
                BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan((int)mapping.FileOffset!.Value), target);
            else if (mapping.Kind == AddressKind.ZeroFill)
                zeroFill.Add((address, target));
        }

        // PE 导入表项（IAT）逐一落到规范 48 位地址区的独立哨兵地址上，命中时按外部调用处理。
        uc.Map(ImportBase, ImportSize);
        var importTrap = new byte[ImportSize];
        Array.Fill(importTrap, (byte)0xCC);
        uc.Write(ImportBase, importTrap);
        var importIdx = 0UL;
        foreach (var (iatAddress, importName) in image.Imports.OrderBy(p => p.Key))
        {
            var sentinel = ImportBase + importIdx * 4;
            if (sentinel + 4 > ImportBase + ImportSize)
                throw new InvalidOperationException("PE 导入哨兵区已满");
            importIdx++;
            importSentinels[sentinel] = importName;
            var mapping = image.Resolve(iatAddress);
            if (mapping.Kind == AddressKind.FileBacked)
                BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan((int)mapping.FileOffset!.Value), sentinel);
            else if (mapping.Kind == AddressKind.ZeroFill)
                zeroFill.Add((iatAddress, sentinel));
        }

        foreach (var range in image.Ranges.Where(r => r.FileSize > 0))
            uc.Write(range.Address, bytes.AsSpan((int)range.FileOffset, (int)range.FileSize));

        Span<byte> pointer = stackalloc byte[8];
        foreach (var (address, value) in zeroFill)
        {
            BinaryPrimitives.WriteUInt64LittleEndian(pointer, value);
            uc.Write(address, pointer);
        }

        // LoadConfig /GS 安全 cookie：保持或初始化为合法 48 位值（高 16 位为 0），使原生 __security_check_cookie 正常通过。
        if (image.WindowsLoader?.SecurityCookieSlot is { } cookieSlot)
        {
            securityCookieSlot = cookieSlot;
            if (uc.TryRead(cookieSlot, pointer))
            {
                var initial = BinaryPrimitives.ReadUInt64LittleEndian(pointer);
                securityCookieValue = initial != 0 && (initial >> 48) == 0 ? initial : DefaultSecurityCookie;
            }
            else
            {
                securityCookieValue = DefaultSecurityCookie;
            }
            BinaryPrimitives.WriteUInt64LittleEndian(pointer, securityCookieValue);
            uc.Write(cookieSlot, pointer);
        }

        uc.Map(World.RuntimeBase, World.RuntimeSize);
        uc.Map(World.HeapBase, World.HeapSize);
        uc.Map(World.ExceptionBase, World.ExceptionSize);
        uc.Map(World.StackBase, World.StackSize);
        MapThread(onUnsupported);
        uc.Map(World.CodeBase, World.CodeSize);
        var codeTrap = new byte[World.CodeSize];
        Array.Fill(codeTrap, (byte)0xCC);
        uc.Write(World.CodeBase, codeTrap);

        blockHook = (_, address, size, _) => onBlock(address, size);
        writeHook = (_, _, address, size, _, _) => onWrite(address, size);
        unmappedHook = (_, _, address, size, _, _) =>
        {
            if (address < 0x1000)
            {
                onNullPage(address);
                uc.Stop();
                return false;
            }
            return onUnmapped(address, size);
        };
        uc.OnBlock(blockHook);
        uc.OnWrite(writeHook);
        uc.OnUnmapped(unmappedHook);
    }

    /// <summary>
    /// Windows x64 TEB（GS_BASE）只建模已核对的字段：+0x08 StackBase、+0x10 StackLimit（供 __chkstk 探测栈界）、+0x30 Self。
    /// 其他 TLS 槽访问报不可检查。
    /// </summary>
    private void MapThread(Action<string> unsupported)
    {
        uc.Map(ThreadBase, 0x1000);
        uc.OnAccess(ThreadBase, ThreadBase + 0xFFF, (_, kind, address, size, _, _) =>
        {
            var offset = address - ThreadBase;
            var end = offset + (ulong)size;
            var allowedRead = kind == 16 && size > 0 && (
                (offset >= 0x08 && end <= 0x18) || // TEB.StackBase (+0x08), TEB.StackLimit (+0x10)
                (offset >= 0x30 && end <= 0x38));  // TEB.Self (+0x30)
            if (allowedRead) return;
            unsupported($"未建模的线程区访问 +0x{offset:x}，宽度 {size}，种类 {kind}");
            uc.Stop();
        });
    }

    public void Observe(Action<ulong, uint> instruction, Action<ulong, int, bool, long> access)
    {
        uc.OnCode((_, pc, size, _) => instruction(pc, size));
        uc.OnAccess(1, 0, (_, kind, address, size, value, _) => access(address, size, kind == 17, value));
    }

    public void InitializeRuntime(ReadOnlySpan<byte> initial)
    {
        uc.Write(World.RuntimeBase, emptyRuntime);
        uc.Write(World.RuntimeBase, initial);
    }

    public void InitializeThread()
    {
        uc.Write(ThreadBase + 0x08, StructAbi.Bytes(World.StackBase + World.StackSize, 8));
        uc.Write(ThreadBase + 0x10, StructAbi.Bytes(World.StackBase, 8));
        uc.Write(ThreadBase + 0x30, StructAbi.Bytes(ThreadBase, 8));
        uc.SetReg(UnicornX64.RegGsBase, ThreadBase);
        uc.SetReg(UnicornX64.RegFsBase, 0);
        if (securityCookieSlot is { } slot)
            uc.Write(slot, StructAbi.Bytes(securityCookieValue, 8));
    }

    public void ResetEntryState(ulong returnSentinel)
    {
        for (var r = 0; r < 16; r++)
        {
            if (r is 4 or 5) continue; // RSP, RBP
            uc.SetReg(UnicornX64.GprIds[r], 0x5A5A_0000_0000_0000UL | ((ulong)r << 8));
        }
        for (var v = 0; v < 16; v++)
            uc.SetReg128(UnicornX64.Xmm(v), UInt128.Zero);
        uc.SetReg(UnicornX64.GprIds[5], 0); // RBP
        uc.SetReg(UnicornX64.GprIds[4], EntryRsp); // RSP
        uc.SetReg(UnicornX64.RegEflags, 0x202UL);
        uc.Write(EntryRsp, StructAbi.Bytes(returnSentinel, 8));
    }

    public int Start(ulong start, ulong instructionLimit, ulong timeoutMicros) => uc.Start(start, instructionLimit, timeoutMicros);
    public void Stop() => uc.Stop();
    public string FormatError(int errorCode) => UnicornX64.Error(errorCode);

    public ulong GetRegisterPiece(NativeAbiPiece piece) => piece.Register.Bank switch
    {
        Bank.Gpr => Side.Mask(uc.Reg(UnicornX64.GprIds[piece.Register.Index]), piece.Width),
        Bank.Vec => Side.Mask((ulong)uc.Reg128(UnicornX64.Xmm(piece.Register.Index)), piece.Width),
        _ => throw new Unsupported($"位置 {piece.Register}"),
    };

    public void SetRegisterPiece(NativeAbiPiece piece, ulong value)
    {
        if (piece.Register.Bank == Bank.Gpr)
            uc.SetReg(UnicornX64.GprIds[piece.Register.Index], Side.Mask(value, piece.Width));
        else if (piece.Register.Bank == Bank.Vec)
            uc.SetReg128(UnicornX64.Xmm(piece.Register.Index), new UInt128(0, Side.Mask(value, piece.Width)));
        else
            throw new Unsupported($"实参位置 {piece.Register}");
    }

    public ulong GetIntArg(int index) => index < IntArgRegIndices.Length
        ? uc.Reg(UnicornX64.GprIds[IntArgRegIndices[index]])
        : ReadU64(StackArgBase + 0x20UL + (ulong)(index - 4) * 8);

    public void SetIntResult(ulong value) => uc.SetReg(UnicornX64.GprIds[0], value); // RAX

    public ulong GetCIntArg(int positionalIndex, int intOnlyIndex) => GetIntArg(positionalIndex);

    public ulong GetCFloatArgBits(int positionalIndex, int floatOnlyIndex, int width)
    {
        var raw = positionalIndex < 4
            ? (ulong)uc.Reg128(UnicornX64.Xmm(positionalIndex))
            : ReadU64(StackArgBase + 0x20UL + (ulong)(positionalIndex - 4) * 8);
        return Side.Mask(raw, width);
    }

    public void SetFloatResultBits(ulong bits, int width) =>
        uc.SetReg128(UnicornX64.Xmm(0), new UInt128(0, Side.Mask(bits, width)));

    public bool ReturnToCaller(ulong returnSentinel)
    {
        var ret = ReadU64(Sp);
        Sp += 8;
        if (ret == returnSentinel) return true;
        Pc = ret;
        return false;
    }

    public bool EndsWithIndirectJump(ulong address, uint size)
    {
        if (size == 0) return false;
        var buf = new byte[size];
        if (!uc.TryRead(address, buf)) return false;
        var reader = new ByteArrayCodeReader(buf);
        var decoder = Decoder.Create(64, reader, address);
        var end = address + size;
        Instruction last = default;
        var any = false;
        while (decoder.IP < end)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) return false;
            last = ins;
            any = true;
        }
        return any && decoder.IP == end && last.Mnemonic == Mnemonic.Jmp
            && last.Op0Kind is IcedOpKind.Register or IcedOpKind.Memory;
    }

    public ulong? TrailingCallTrapByte(ulong blockAddress, uint blockSize, CodeFunction function)
    {
        if (blockSize == 0) return null;
        var next = blockAddress + blockSize;
        if (!function.Contains(next)) return null;
        Span<byte> trap = stackalloc byte[1];
        if (!uc.TryRead(next, trap) || trap[0] != 0xCC) return null;
        var buf = new byte[blockSize];
        if (!uc.TryRead(blockAddress, buf)) return null;
        var reader = new ByteArrayCodeReader(buf);
        var decoder = Decoder.Create(64, reader, blockAddress);
        Instruction last = default;
        var any = false;
        while (decoder.IP < next)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) return null;
            last = ins;
            any = true;
        }
        return any && decoder.IP == next && last.Mnemonic == Mnemonic.Call ? next : null;
    }

    public bool HasInlineFence(ulong entry)
    {
        if (facts.Code.At(entry) is not { } function) return false;
        var image = facts.Model.Image;
        foreach (var (start, end) in function.Fragments.Select(f => (f.Start, f.End)).Prepend((function.Start, function.End)))
        {
            if (end <= start) continue;
            var span = image.ReadUpTo(start, checked((int)(end - start)));
            if (span.IsEmpty) continue;
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(span.ToArray()), start);
            var limit = start + (ulong)span.Length;
            while (decoder.IP < limit)
            {
                decoder.Decode(out var ins);
                if (ins.IsInvalid || ins.Length == 0) break;
                if (ins.HasLockPrefix
                    || ins.Mnemonic is Mnemonic.Mfence or Mnemonic.Sfence or Mnemonic.Lfence
                    || (ins.Mnemonic == Mnemonic.Xchg && (ins.Op0Kind == IcedOpKind.Memory || ins.Op1Kind == IcedOpKind.Memory)))
                    return true;
            }
        }
        return false;
    }

    public bool ReturnsMetadataValue(ulong entry) => false;

    public bool IsErratumStub(ulong address) => false;
    public bool IsCardMark(ulong address) => false;
    public bool IsPassThroughBarrier(ulong address) => false;
    public string? ImportAtSentinel(ulong address) => importSentinels.GetValueOrDefault(address);
    public bool TryHandlePlatformUtility(ulong address, NativeSide side, Action back) => false;
    public bool TryResolveGenericVirtual(ProgramFacts facts, ulong address, World world) => false;

    public void ResetUnwind()
    {
        if (fh4Image is null)
        {
            var image = facts.Model.Image;
            fh4Image = IndependentFh4.ReadImage(image);
            unwinder = new Win64Unwinder(image, fh4Image, uc, facts.Code);
            DiscoverCxxExceptionEntries(image);
        }
        unwinder!.Reset();
        exceptionObjects = new Win64ExceptionObjects(WrapperBase, WrapperLimit);
    }

    private void DiscoverCxxExceptionEntries(ImageDocument image)
    {
        cxxThrowEntries.Clear();
        terminateEntries.Clear();
        foreach (var (address, symbols) in image.DebugFunctionSymbols)
        {
            foreach (var sym in symbols)
            {
                if (sym.QualifiedName == "_CxxThrowException" || sym.RawName == "_CxxThrowException")
                    cxxThrowEntries.Add(address);
                else if (sym.QualifiedName is "terminate" or "__std_terminate" || sym.RawName is "terminate" or "__std_terminate")
                    terminateEntries.Add(address);
            }
        }
    }

    public void EnterHelperFrame() { }
    public void ClearHelperFrame() { }
    public bool IsInActiveHandler(ulong address) => unwinder?.IsInActiveHandler(address) == true;
    public bool IsCurrentCallProtected(CodeFunction function) => unwinder?.IsCurrentCallProtected() == true;
    public (int Unwinds, int Catches, int Cleanups) UnwindStats =>
        unwinder is null ? (0, 0, 0) : (unwinder.UnwindsStarted, unwinder.CatchesEntered, unwinder.CleanupsExecuted);
    public bool TryHandleHandlerReturn(ulong address, NativeSide side, CodeFunction function) =>
        unwinder?.TryHandleReturn(address, side) == true;

    public bool TryHandleExceptionEntry(ulong address, NativeSide side, CodeFunction function)
    {
        if (cxxThrowEntries.Contains(address))
        {
            HandleCxxThrow(side);
            return true;
        }
        if (terminateEntries.Contains(address))
            throw new InvalidDataException("异常展开 可达 terminate，不能当成托管异常离开");
        return false;
    }

    public void RaiseObject(ulong value, NativeSide side, CodeFunction function)
    {
        var ex = exceptionObjects.Wrap(value, side);
        unwinder!.Throw(ex, side);
    }

    public bool TryExceptionHelper(RuntimeHelper helper, NativeSide side, CodeFunction function, Action back)
    {
        switch (helper.Kind)
        {
            case HelperKind.Raise or HelperKind.Rethrow:
                RaiseObject(GetIntArg(0), side, function);
                return true;
            case HelperKind.Throw:
                RaiseObject(side.ExceptionObject(side.World.Types.Corlib(helper.Detail!)), side, function);
                return true;
            case HelperKind.Terminate:
                throw new InvalidDataException("异常展开 可达 terminate，不能当成托管异常离开");
            case HelperKind.Import when helper.Detail is "terminate" or "__std_terminate":
                throw new InvalidDataException("异常展开 可达 terminate，不能当成托管异常离开");
            case HelperKind.Import when helper.Detail == "_CxxThrowException":
                HandleCxxThrow(side);
                return true;
            case HelperKind.Import when helper.Detail == "RaiseException" && (uint)GetIntArg(0) == 0xE06D7363u:
                HandleRaiseExceptionCxx(side);
                return true;
            default:
                return false;
        }
    }

    private void HandleCxxThrow(NativeSide side)
    {
        var pObject = GetIntArg(0);    // RCX
        var pThrowInfo = GetIntArg(1); // RDX
        DispatchCxxThrow(pObject, pThrowInfo, side);
    }

    private void HandleRaiseExceptionCxx(NativeSide side)
    {
        // KERNEL32!RaiseException(0xE06D7363, flags, nArgs, pArgs): pArgs = [magic, pObject, pThrowInfo, imageBase]
        var nArgs = (uint)GetIntArg(2);
        var pArgs = GetIntArg(3);
        if (nArgs < 3 || pArgs == 0)
            throw new Unsupported("不支持的 RaiseException(0xE06D7363) 参数格式");
        var pObject = ReadU64(checked(pArgs + 8UL));
        var pThrowInfo = ReadU64(checked(pArgs + 16UL));
        DispatchCxxThrow(pObject, pThrowInfo, side);
    }

    private void DispatchCxxThrow(ulong pObject, ulong pThrowInfo, NativeSide side)
    {
        if (pObject == 0 && pThrowInfo == 0)
        {
            var current = unwinder!.CurrentCaughtException
                ?? throw new InvalidOperationException("无活动 catch 时执行 C++ 空 rethrow");
            unwinder.Throw(current, side);
            return;
        }
        if (pThrowInfo == 0 || pObject == 0)
            throw new Unsupported($"不支持的 _CxxThrowException 参数（pObject=0x{pObject:x}, pThrowInfo=0x{pThrowInfo:x}）");

        var throwInfo = IndependentFh4.ReadThrowInfo(facts.Model.Image, pThrowInfo)
            ?? throw new Unsupported($"无法解析 _CxxThrowException 的 ThrowInfo @0x{pThrowInfo:x}");
        if (throwInfo.UnwindVa is not null)
            throw new Unsupported($"不支持带析构器的 C++ 异常类型（ThrowInfo 0x{pThrowInfo:x}）");

        var wrapperCt = throwInfo.CatchableTypes.FirstOrDefault(ct =>
            ct.TypeName == IndependentFh4.WrapperTypeName && ct.SizeOrOffset == 8 && ct.CopyFunctionVa is null);
        if (wrapperCt is null)
        {
            var names = string.Join(", ", throwInfo.CatchableTypes.Select(ct => ct.TypeName));
            throw new Unsupported($"不支持的非包装类 C++ 异常：{names}（ThrowInfo 0x{pThrowInfo:x}）");
        }

        var managedEx = ReadU64(pObject);
        var wrapped = exceptionObjects.Wrap(managedEx, side);
        unwinder!.Throw(wrapped, side);
    }

    private ulong ReadU64(ulong address)
    {
        Span<byte> buf = stackalloc byte[8];
        uc.Read(address, buf);
        return BinaryPrimitives.ReadUInt64LittleEndian(buf);
    }

    public void Dispose() => uc.Dispose();
}

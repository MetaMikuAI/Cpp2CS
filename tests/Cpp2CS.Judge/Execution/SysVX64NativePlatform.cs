using System.Buffers.Binary;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Judge.Differential;
using Iced.Intel;

namespace Cpp2CS.Judge.Execution;

using IcedOpKind = Iced.Intel.OpKind;

/// <summary>
/// Android x86-64（ELF64 / System V AMD64）原生执行平台层：
/// 复用 <see cref="UnicornX64"/>，负责 ELF PT_LOAD 装载与重定位、canonical 48 位导入哨兵、
/// Bionic FS_BASE 栈保护槽（[fs:0x28]）、SysV AMD64 寄存器与栈实参布局、call 后 int3 覆盖率扣除、
/// 间接尾跳判定与基于独立 LSDA 的 Itanium 异常展开。
/// </summary>
internal sealed class SysVX64NativePlatform(ProgramFacts facts) : INativePlatform
{
    internal const ulong ThreadBase = 0x7190_0000_0000UL;
    internal const ulong ThreadCanary = 0x9e3779b97f4a7c00UL;
    internal const ulong ImportBase = 0x7380_0000_0000UL;
    internal const ulong ImportSize = 0x10_0000UL;
    private const ulong WrapperBase = World.StackBase + 0x1000UL;
    // 函数入口 RSP 满足 rsp % 16 == 8（模拟 call 压入 8 字节返回地址后的对齐）。
    private const ulong EntryRsp = World.StackBase + World.StackSize - 0x208UL;
    private static readonly int[] IntArgRegIndices = [7, 6, 2, 1, 8, 9];          // RDI, RSI, RDX, RCX, R8, R9
    private static readonly int[] CalleeSavedGprIndices = [3, 5, 12, 13, 14, 15]; // RBX, RBP, R12..R15
    private static readonly byte[] emptyRuntime = new byte[World.RuntimeSize];

    private readonly UnicornX64 uc = new();
    private readonly Dictionary<ulong, string> importSentinels = new();

    private UnicornX64.CodeHook? blockHook;
    private UnicornX64.MemoryHook? writeHook;
    private UnicornX64.InvalidMemoryHook? unmappedHook;

    private Dictionary<ulong, UnwindTable>? unwindTables;
    private NativeUnwinder unwinder = new();
    private NativeExceptionObjects exceptionObjects = null!;
    private ulong wrapperType;
    private (ulong Site, ulong CallerSp, ulong[] Saved)? helperFrame;
    private bool helperUnwind;
    private bool callerRestored;
    private int unwindCount;
    private int catchCount;
    private int cleanupCount;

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

    /// <summary>System V AMD64 约定：通过隐藏指针返回 MEMORY 结构体时，被调方同时在 RAX 返回该缓冲区指针。</summary>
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

        // ELF 导入槽写入 canonical 48 位哨兵地址并填充 int3（0xCC），防止 x86-64 跳入非规范地址触发异常。
        uc.Map(ImportBase, ImportSize);
        var importTrap = new byte[ImportSize];
        Array.Fill(importTrap, (byte)0xCC);
        uc.Write(ImportBase, importTrap);
        var importIdx = 0UL;
        foreach (var (gotAddress, importName) in image.Imports.OrderBy(p => p.Key))
        {
            var sentinel = ImportBase + importIdx * 4;
            if (sentinel + 4 > ImportBase + ImportSize)
                throw new InvalidOperationException("ELF 导入哨兵区已满");
            importIdx++;
            importSentinels[sentinel] = importName;
            var mapping = image.Resolve(gotAddress);
            if (mapping.Kind == AddressKind.FileBacked)
                BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan((int)mapping.FileOffset!.Value), sentinel);
            else if (mapping.Kind == AddressKind.ZeroFill)
                zeroFill.Add((gotAddress, sentinel));
        }

        foreach (var range in image.Ranges.Where(r => r.FileSize > 0))
            uc.Write(range.Address, bytes.AsSpan((int)range.FileOffset, (int)range.FileSize));

        Span<byte> pointer = stackalloc byte[8];
        foreach (var (address, value) in zeroFill)
        {
            BinaryPrimitives.WriteUInt64LittleEndian(pointer, value);
            uc.Write(address, pointer);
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
        // 零链接基址的 ELF 头映射到 0x0..0x1000，拦截空指针页读写避免误读文件头。
        uc.OnAccess(0, 0xFFF, (_, _, address, _, _, _) =>
        {
            onNullPage(address);
            uc.Stop();
        });
    }

    /// <summary>Android x86-64 线程区（FS_BASE）只建模栈保护槽 [fs:0x28..0x30]；其他 TLS 访问报不可检查。</summary>
    private void MapThread(Action<string> unsupported)
    {
        uc.Map(ThreadBase, 0x1000);
        uc.OnAccess(ThreadBase, ThreadBase + 0xFFF, (_, kind, address, size, _, _) =>
        {
            var offset = address - ThreadBase;
            var end = offset + (ulong)size;
            if (kind == 16 && size > 0 && offset >= 0x28 && end <= 0x30) return;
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
        uc.Write(ThreadBase + 0x28, StructAbi.Bytes(ThreadCanary, 8));
        uc.SetReg(UnicornX64.RegFsBase, ThreadBase);
        uc.SetReg(UnicornX64.RegGsBase, 0);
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
        : ReadU64(StackArgBase + (ulong)(index - IntArgRegIndices.Length) * 8);

    public void SetIntResult(ulong value) => uc.SetReg(UnicornX64.GprIds[0], value); // RAX

    public ulong GetCIntArg(int positionalIndex, int intOnlyIndex) => GetIntArg(intOnlyIndex);

    public ulong GetCFloatArgBits(int positionalIndex, int floatOnlyIndex, int width)
    {
        var raw = floatOnlyIndex < 8
            ? (ulong)uc.Reg128(UnicornX64.Xmm(floatOnlyIndex))
            : ReadU64(StackArgBase + (ulong)(floatOnlyIndex - 8) * 8);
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

    public void EnterHelperFrame() => helperFrame ??= (ReturnAddress - 1, Sp + 8,
        CalleeSavedGprIndices.Select(i => uc.Reg(UnicornX64.GprIds[i])).ToArray());

    public void ClearHelperFrame() => helperFrame = null;
    public bool IsInActiveHandler(ulong address) => false;
    public bool TryHandleHandlerReturn(ulong address, NativeSide side, CodeFunction function) => false;
    public bool TryHandleExceptionEntry(ulong address, NativeSide side, CodeFunction function) => false;
    public (int Unwinds, int Catches, int Cleanups) UnwindStats => (unwindCount, catchCount, cleanupCount);

    public bool IsCurrentCallProtected(CodeFunction function)
    {
        if (unwindTables is null) return false;
        var ret = ReturnAddress;
        if (ret == World.Sentinel) return false;
        var site = ret - 1;
        if (helperFrame is { } frame && !function.Contains(site))
        {
            if (facts.Code.At(site) is { } body && unwindTables.GetValueOrDefault(body.Start) is { Lsda: not 0 } own
                && own.Sites.Any(s => s.Start <= site && site < s.End && s.Landing != 0))
                return true;
            site = frame.Site;
        }
        if (!function.Contains(site)) return false;
        return unwindTables.GetValueOrDefault(function.Start) is { Lsda: not 0 } table
            && table.Sites.Any(s => s.Start <= site && site < s.End && s.Landing != 0);
    }

    public void ResetUnwind()
    {
        unwindTables ??= IndependentLsda.ReadImage(facts.Model.Image).ToDictionary(t => t.Start);
        if (wrapperType == 0)
            wrapperType = unwindTables.Values.SelectMany(t => t.Sites).SelectMany(s => s.Actions).Select(a => a.TypeInfo)
                .OfType<ulong>().Where(t => t != 0).Distinct()
                .Single(t => X64ExceptionFacts.TypeName(facts.Model.Image, t) == X64ExceptionFacts.WrapperName);
        unwinder = new NativeUnwinder();
        exceptionObjects = new NativeExceptionObjects(WrapperBase, wrapperType);
        helperFrame = null;
        helperUnwind = false;
        callerRestored = false;
        unwindCount = 0;
        catchCount = 0;
        cleanupCount = 0;
    }

    private UnwindTable TestedTable(CodeFunction function) =>
        unwindTables!.GetValueOrDefault(function.Start) ?? new UnwindTable(function.Start, function.End, 0, 0, []);

    private IReadOnlyList<UnwindFrame> ExceptionFrames(CodeFunction function)
    {
        callerRestored = false;
        var ret = ReturnAddress;
        if (ret == World.Sentinel) return [];
        var site = ret - 1;
        if (helperFrame is { } frame && !function.Contains(site))
        {
            if (facts.Code.At(site) is { } body && unwindTables!.GetValueOrDefault(body.Start) is { Lsda: not 0 } own
                && own.Sites.Any(s => s.Start <= site && site < s.End))
            {
                helperUnwind = true;
                return [new(own, site), new(TestedTable(function), frame.Site)];
            }
            RestoreHelperCaller();
            callerRestored = true;
            site = frame.Site;
            if (site + 1 == World.Sentinel) return [];
        }
        if (!function.Contains(site))
            throw new Unsupported($"异常展开 调用点不在被测帧 0x{site:x}");
        return [new(TestedTable(function), site)];
    }

    /// <summary>SysV AMD64 callee-saved 契约：从普通 helper 展开回被测帧时恢复 RBX/RBP/R12–R15 与调用前 RSP。</summary>
    private void RestoreHelperCaller()
    {
        if (helperFrame is not { } frame) return;
        Sp = frame.CallerSp;
        for (var i = 0; i < CalleeSavedGprIndices.Length; i++)
            uc.SetReg(UnicornX64.GprIds[CalleeSavedGprIndices[i]], frame.Saved[i]);
        helperFrame = null;
    }

    public void RaiseObject(ulong value, NativeSide side, CodeFunction function)
    {
        if (value == 0) value = side.ExceptionObject(side.World.Types.Corlib("System.NullReferenceException"));
        var wrapper = exceptionObjects.Allocate(8);
        side.Synthesized(wrapper, StructAbi.Bytes(value, 8));
        exceptionObjects.StoreObject(wrapper, value);
        unwindCount++;
        Transfer(unwinder.Throw(exceptionObjects.Throw(wrapper, wrapperType, 0), ExceptionFrames(function)), side);
    }

    private void Transfer(UnwindTransfer transfer, NativeSide side)
    {
        if (transfer.Escaped) { side.ThrowObject(transfer.Exception.Object); uc.Stop(); return; }
        if (transfer.Selector == 0) cleanupCount++;
        if (helperUnwind && transfer.Frame > 0) { RestoreHelperCaller(); helperUnwind = false; }
        else if (transfer.Frame == 0 && !callerRestored) { Sp += 8; }
        callerRestored = false;
        NativeUnwinder.InstallSysVX64(
            transfer,
            (i, v) => uc.SetReg(UnicornX64.GprIds[i], v),
            (i, v) => uc.SetReg128(UnicornX64.Xmm(i), v),
            v => Pc = v,
            v => uc.SetReg(UnicornX64.RegEflags, v));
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
            case HelperKind.UnwindResume:
                Transfer(unwinder.Resume(GetIntArg(0)), side);
                return true;
            case HelperKind.Terminate:
                throw new InvalidDataException("异常展开 可达 terminate，不能当成托管异常离开");
            case HelperKind.Import:
                var imp = helper.Detail;
                if (imp is not null && imp.IndexOf('@') is var at and > 0) imp = imp[..at];
                switch (imp)
                {
                    case "__cxa_allocate_exception":
                        SetIntResult(exceptionObjects.Allocate(GetIntArg(0)));
                        back();
                        return true;
                    case "__cxa_throw":
                        exceptionObjects.StoreObject(GetIntArg(0), side.Read64(GetIntArg(0)));
                        unwindCount++;
                        Transfer(unwinder.Throw(exceptionObjects.Throw(GetIntArg(0), GetIntArg(1), GetIntArg(2)), ExceptionFrames(function)), side);
                        return true;
                    case "__cxa_begin_catch":
                        catchCount++;
                        SetIntResult(unwinder.BeginCatch(GetIntArg(0)));
                        back();
                        return true;
                    case "__cxa_end_catch":
                        unwinder.EndCatch();
                        back();
                        return true;
                    case "__cxa_rethrow":
                        unwindCount++;
                        Transfer(unwinder.Rethrow(ExceptionFrames(function)), side);
                        return true;
                    case "_Unwind_Resume":
                        Transfer(unwinder.Resume(GetIntArg(0)), side);
                        return true;
                    case "_ZSt9terminatev" or "terminate":
                        throw new InvalidDataException("异常展开 可达 terminate，不能当成托管异常离开");
                }
                break;
        }
        return false;
    }

    private ulong ReadU64(ulong address)
    {
        Span<byte> buf = stackalloc byte[8];
        uc.Read(address, buf);
        return BinaryPrimitives.ReadUInt64LittleEndian(buf);
    }

    public void Dispose() => uc.Dispose();
}

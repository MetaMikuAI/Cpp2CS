using System.Buffers.Binary;
using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Judge.Execution;

/// <summary>
/// ARM64（Android ELF64 / AAPCS64）原生执行平台层：
/// 封装 Unicorn ARM64、ELF PT_LOAD 装载与重定位、Bionic TLS 栈保护、AAPCS64 寄存器/帧、
/// 勘误跳板、写屏障卡表与 Itanium LSDA 异常展开。
/// </summary>
internal sealed class Arm64NativePlatform : INativePlatform
{
    internal const ulong ThreadBase = 0x7190_0000_0000;
    internal const ulong ThreadCanary = 0x9e3779b97f4a7c00;
    private const ulong WrapperBase = World.StackBase + 0x1000;
    private static readonly byte[] emptyRuntime = new byte[World.RuntimeSize];

    private readonly ProgramFacts facts;
    private readonly RuntimeHelpers barrierHelpers;
    private readonly CodeMap codeMap;
    private readonly HashSet<ulong> erratumStubs;
    private readonly Unicorn uc = new();
    private readonly Dictionary<ulong, bool> genericVirtualHelpers = new();

    private Unicorn.CodeHook? blockHook;
    private Unicorn.MemoryHook? writeHook;
    private Unicorn.InvalidMemoryHook? unmappedHook;

    private Dictionary<ulong, UnwindTable>? unwindTables;
    private NativeUnwinder unwinder = new();
    private NativeExceptionObjects exceptionObjects = null!;
    private ulong wrapperType;
    private (ulong Site, ulong Sp, ulong[] Saved, ulong[] Floats)? helperFrame;
    private bool helperUnwind;
    private int unwindCount;
    private int catchCount;
    private int cleanupCount;

    public Arm64NativePlatform(ProgramFacts facts)
    {
        this.facts = facts;
        barrierHelpers = facts.Helpers as RuntimeHelpers
            ?? new RuntimeHelpers(facts.Code, facts.Scan, facts.RuntimeLayout, facts.Usages.SlotAddressBeforeCall);
        codeMap = (CodeMap)facts.Code;
        erratumStubs = codeMap.Patches.Values.Select(p => p.Stub).ToHashSet();
    }

    public ulong Pc
    {
        get => uc.Reg(Unicorn.RegPc);
        set => uc.SetReg(Unicorn.RegPc, value);
    }

    public ulong Sp
    {
        get => uc.Reg(Unicorn.RegSp);
        set => uc.SetReg(Unicorn.RegSp, value);
    }

    public ulong StackArgBase => uc.Reg(Unicorn.RegSp);
    public ulong ReturnAddress => uc.Reg(Unicorn.X(30));
    public bool ReturnBufferReturnedInIntResult => false;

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
        var pages = image.Ranges.Select(r => (Start: r.Address & ~0xFFFUL, End: (r.Address + r.MemorySize + 0xFFF) & ~0xFFFUL)).OrderBy(p => p.Start).ToList();
        for (var i = 0; i < pages.Count; i++)
        {
            var (start, end) = pages[i];
            while (i + 1 < pages.Count && pages[i + 1].Start <= end) end = Math.Max(end, pages[++i].End);
            uc.Map(start, end - start);
        }
        var bytes = image.Bytes.ToArray();
        var zeroFill = new List<(ulong, ulong)>();
        foreach (var (address, target) in image.RelocatedPointers)
        {
            var mapping = image.Resolve(address);
            if (mapping.Kind == AddressKind.FileBacked) BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan((int)mapping.FileOffset!.Value), target);
            else if (mapping.Kind == AddressKind.ZeroFill) zeroFill.Add((address, target));
        }
        foreach (var address in image.Imports.Keys)
            if (image.Resolve(address) is { Kind: AddressKind.FileBacked } mapping)
                BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan((int)mapping.FileOffset!.Value), 0x6B6B_0000_0000_0000UL | (address & 0xFFFF_FFFF));
        foreach (var range in image.Ranges.Where(r => r.FileSize > 0))
            uc.Write(range.Address, bytes.AsSpan((int)range.FileOffset, (int)range.FileSize));
        Span<byte> pointer = stackalloc byte[8];
        foreach (var (address, target) in zeroFill)
        {
            BinaryPrimitives.WriteUInt64LittleEndian(pointer, target);
            uc.Write(address, pointer);
        }
        uc.Map(World.RuntimeBase, World.RuntimeSize);
        uc.Map(World.HeapBase, World.HeapSize);
        uc.Map(World.ExceptionBase, World.ExceptionSize);
        uc.Map(World.StackBase, World.StackSize);
        MapThread(onUnsupported);
        uc.Map(World.CodeBase, World.CodeSize);
        var trap = new byte[World.CodeSize];
        for (var i = 0; i < trap.Length; i += 4) BinaryPrimitives.WriteUInt32LittleEndian(trap.AsSpan(i), 0xD4200000); // brk #0
        uc.Write(World.CodeBase, trap);

        blockHook = (_, address, size, _) => onBlock(address, size);
        writeHook = (_, _, address, size, _, _) => onWrite(address, size);
        unmappedHook = (_, _, address, size, _, _) => onUnmapped(address, size);
        uc.OnBlock(blockHook);
        uc.OnWrite(writeHook);
        uc.OnUnmapped(unmappedHook);
        // 零链接基址的映像头不是真实进程中的空指针页；无效指针访问不能借 ELF 头映射伪装成正常返回。
        uc.OnNullPage((_, _, address, _, _, _) =>
        {
            onNullPage(address);
            uc.Stop();
        });
    }

    /// <summary>Android ARM64 线程区只建模已识别的栈保护槽；其他 TLS 读取仍报告不可检查。</summary>
    private void MapThread(Action<string> unsupported)
    {
        uc.Map(ThreadBase, 0x1000);
        uc.OnAccess(ThreadBase, ThreadBase + 0xfff, (_, kind, address, size, _, _) =>
        {
            if (kind == 16 && size > 0 && address >= ThreadBase + 0x28 && address + (ulong)size <= ThreadBase + 0x30) return;
            unsupported($"未建模的线程区访问 +0x{address - ThreadBase:x}，宽度 {size}，种类 {kind}");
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
        // 本例未分配区也须恢复初值，原生指针访问不能读到上一例残留。
        uc.Write(World.RuntimeBase, emptyRuntime);
        uc.Write(World.RuntimeBase, initial);
    }

    public void InitializeThread()
    {
        uc.Write(ThreadBase + 0x28, StructAbi.Bytes(ThreadCanary, 8));
        uc.SetReg(Unicorn.RegTpidrEl0, ThreadBase);
    }

    public void ResetEntryState(ulong returnSentinel)
    {
        for (var i = 0; i <= 28; i++) uc.SetReg(Unicorn.X(i), 0x5A5A_0000_0000_0000UL | (ulong)i << 8);
        for (var i = 0; i < 32; i++) uc.SetReg(Unicorn.D(i), 0);
        uc.SetReg(Unicorn.X(29), 0);
        uc.SetReg(Unicorn.X(30), returnSentinel);
        uc.SetReg(Unicorn.RegSp, World.StackBase + World.StackSize - 0x100);
        uc.SetReg(Unicorn.RegNzcv, 0);
    }

    public int Start(ulong start, ulong instructionLimit, ulong timeoutMicros) => uc.Start(start, instructionLimit, timeoutMicros);
    public void Stop() => uc.Stop();
    public string FormatError(int errorCode) => Unicorn.Error(errorCode);

    public ulong GetRegisterPiece(NativeAbiPiece piece) => piece.Register.Bank switch
    {
        Bank.Gpr => Side.Mask(uc.Reg(Unicorn.X(piece.Register.Index)), piece.Width),
        Bank.Vec => Side.Mask(uc.Reg(Unicorn.D(piece.Register.Index)), piece.Width),
        _ => throw new Unsupported($"位置 {piece.Register}"),
    };

    public void SetRegisterPiece(NativeAbiPiece piece, ulong value)
    {
        if (piece.Register.Bank == Bank.Gpr) uc.SetReg(Unicorn.X(piece.Register.Index), value);
        else if (piece.Register.Bank == Bank.Vec) uc.SetReg(Unicorn.D(piece.Register.Index), Side.Mask(value, piece.Width));
        else throw new Unsupported($"实参位置 {piece.Register}");
    }

    public ulong GetIntArg(int index) => uc.Reg(Unicorn.X(index));
    public void SetIntResult(ulong value) => uc.SetReg(Unicorn.X(0), value);
    public ulong GetCIntArg(int positionalIndex, int intOnlyIndex) => uc.Reg(Unicorn.X(intOnlyIndex));

    public ulong GetCFloatArgBits(int positionalIndex, int floatOnlyIndex, int width) => width == 32
        ? (uint)uc.Reg(Unicorn.S(floatOnlyIndex))
        : uc.Reg(Unicorn.D(floatOnlyIndex));

    public void SetFloatResultBits(ulong bits, int width)
    {
        if (width == 32) uc.SetReg(Unicorn.S(0), (uint)bits);
        else uc.SetReg(Unicorn.D(0), bits);
    }

    public bool ReturnToCaller(ulong returnSentinel)
    {
        var lr = uc.Reg(Unicorn.X(30));
        if (lr == returnSentinel) return true;
        uc.SetReg(Unicorn.RegPc, lr);
        return false;
    }

    public bool EndsWithIndirectJump(ulong address, uint size)
    {
        if (size < 4) return false;
        Span<byte> raw = stackalloc byte[4];
        return uc.TryRead(address + size - 4, raw) && A64.IsBr(BinaryPrimitives.ReadUInt32LittleEndian(raw));
    }

    public ulong? TrailingCallTrapByte(ulong blockAddress, uint blockSize, CodeFunction function) => null;

    public bool HasInlineFence(ulong entry)
    {
        if (facts.Code.At(entry) is not { } range) return false;
        for (var pc = range.Start; pc < range.End; pc += 4)
            if (facts.Code.Word(pc) is { } word && (word & 0xFFFFF09F) == 0xD503309F) return true;
        return false;
    }

    public bool ReturnsMetadataValue(ulong entry)
    {
        var seen = new HashSet<ulong>();
        var pc = entry;
        while (seen.Add(pc) && facts.Code.Word(pc) is { } word)
        {
            if (A64.IsB(word)) { pc = A64.Imm26Target(word, pc); continue; }
            break;
        }
        if (facts.Code.Word(pc) is not { } first) return false;
        if (first == 0x52800021 && facts.Code.Word(pc + 4) is { } tail && A64.IsB(tail)) return true;
        if (first == 0xf81f0ffe
            && facts.Code.Word(pc + 4) is { } call && A64.IsBl(call)
            && facts.Code.Word(pc + 8) == 0xD5033BBF
            && facts.Code.Word(pc + 12) == 0xf84107fe
            && facts.Code.Word(pc + 16) == 0xd65f03c0) return false;
        return false;
    }

    public bool IsErratumStub(ulong address) => erratumStubs.Contains(address);
    public bool IsCardMark(ulong address) => barrierHelpers.CardMark is { } mark && address == mark;
    public bool IsPassThroughBarrier(ulong address) => barrierHelpers.BarrierAt(address) is not null;
    public string? ImportAtSentinel(ulong address) => null;
    public bool TryHandlePlatformUtility(ulong address, NativeSide side, Action back) => false;

    public bool TryResolveGenericVirtual(ProgramFacts facts, ulong address, World world)
    {
        if (!genericVirtualHelpers.TryGetValue(address, out var genericVirtual))
            genericVirtualHelpers[address] = genericVirtual = GenericVirtualDispatch.Matches(facts, address);
        if (!genericVirtual) return false;
        uc.SetReg(Unicorn.X(0), GenericVirtualDispatch.Resolve(world, uc.Reg(Unicorn.X(0)), uc.Reg(Unicorn.X(1))));
        return true;
    }

    public void EnterHelperFrame() => helperFrame ??= (uc.Reg(Unicorn.X(30)) - 4, uc.Reg(Unicorn.RegSp),
        Enumerable.Range(19, 11).Select(i => uc.Reg(Unicorn.X(i))).ToArray(),
        Enumerable.Range(8, 8).Select(i => uc.Reg(Unicorn.D(i))).ToArray());

    public void ClearHelperFrame() => helperFrame = null;
    public bool IsInActiveHandler(ulong address) => false;
    public bool TryHandleHandlerReturn(ulong address, NativeSide side, CodeFunction function) => false;
    public bool TryHandleExceptionEntry(ulong address, NativeSide side, CodeFunction function) => false;
    public (int Unwinds, int Catches, int Cleanups) UnwindStats => (unwindCount, catchCount, cleanupCount);

    public bool IsCurrentCallProtected(CodeFunction function)
    {
        if (unwindTables is null) return false;
        var site = uc.Reg(Unicorn.X(30)) - 4;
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
                .OfType<ulong>().Where(t => t != 0).Distinct().Single(t => ExceptionFacts.TypeName(facts.Model.Image, t) == ExceptionFacts.WrapperName);
        unwinder = new NativeUnwinder();
        exceptionObjects = new NativeExceptionObjects(WrapperBase, wrapperType);
        helperFrame = null;
        helperUnwind = false;
        unwindCount = 0;
        catchCount = 0;
        cleanupCount = 0;
    }

    private UnwindTable TestedTable(CodeFunction function) =>
        unwindTables!.GetValueOrDefault(function.Start) ?? new UnwindTable(function.Start, function.End, 0, 0, []);

    private IReadOnlyList<UnwindFrame> ExceptionFrames(CodeFunction function)
    {
        var site = uc.Reg(Unicorn.X(30)) - 4;
        if (helperFrame is { } frame && !function.Contains(site))
        {
            // 外提的函数可能带自己的 LSDA（finally 体里的 catch）：personality 逐帧查表（Itanium EH ABI 1.6），
            // 调用点在它的表内时先进它的落地块，SP 和保存寄存器此时就是这一帧的；继续展开到被测帧时才恢复。
            if (facts.Code.At(site) is { } body && unwindTables!.GetValueOrDefault(body.Start) is { Lsda: not 0 } own
                && own.Sites.Any(s => s.Start <= site && site < s.End))
            {
                helperUnwind = true;
                return [new(own, site), new(TestedTable(function), frame.Site)];
            }
            RestoreHelperCaller();
            site = frame.Site;
        }
        if (!function.Contains(site))
        {
            // 真尾调用已释放本帧，方法外的哨兵没有本帧落地块。
            if (site + 4 == World.Sentinel) return [];
            throw new Unsupported($"异常展开 调用点不在被测帧 0x{site:x}");
        }
        return [new(TestedTable(function), site)];
    }

    /// <summary>AAPCS64 的 callee-saved 契约：从普通 helper 展开回被测帧，恢复调用时的保存寄存器和 SP。仅捕获 helper 入口状态；不从被测方法的指令猜 CFI。</summary>
    private void RestoreHelperCaller()
    {
        if (helperFrame is not { } frame) return;
        uc.SetReg(Unicorn.RegSp, frame.Sp);
        for (var i = 0; i < frame.Saved.Length; i++) uc.SetReg(Unicorn.X(19 + i), frame.Saved[i]);
        for (var i = 0; i < frame.Floats.Length; i++) uc.SetReg(Unicorn.D(8 + i), frame.Floats[i]);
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
        // Qn 的上半部同时置毒，Dn 的 callee-saved 下半部按 AAPCS64 保留。
        NativeUnwinder.Install(transfer, (i, v) => uc.SetReg(Unicorn.X(i), v),
            (i, v) => uc.SetReg(Unicorn.D(i), v), (i, v) => uc.SetVectorHigh(i, v),
            v => uc.SetReg(Unicorn.RegPc, v), v => uc.SetReg(Unicorn.RegNzcv, v));
    }

    public bool TryExceptionHelper(RuntimeHelper helper, NativeSide side, CodeFunction function, Action back)
    {
        ulong X(int i) => uc.Reg(Unicorn.X(i));
        switch (helper.Kind)
        {
            case HelperKind.Raise or HelperKind.Rethrow: RaiseObject(X(0), side, function); return true;
            case HelperKind.Throw: RaiseObject(side.ExceptionObject(side.World.Types.Corlib(helper.Detail!)), side, function); return true;
            case HelperKind.UnwindResume: Transfer(unwinder.Resume(X(0)), side); return true;
            case HelperKind.Terminate: throw new InvalidDataException("异常展开 可达 terminate，不能当成托管异常离开");
            case HelperKind.Import:
                switch (helper.Detail)
                {
                    case "__cxa_allocate_exception": uc.SetReg(Unicorn.X(0), exceptionObjects.Allocate(X(0))); back(); return true;
                    case "__cxa_throw":
                        exceptionObjects.StoreObject(X(0), side.Read64(X(0)));
                        unwindCount++;
                        Transfer(unwinder.Throw(exceptionObjects.Throw(X(0), X(1), X(2)), ExceptionFrames(function)), side); return true;
                    case "__cxa_begin_catch": catchCount++; uc.SetReg(Unicorn.X(0), unwinder.BeginCatch(X(0))); back(); return true;
                    case "__cxa_end_catch": unwinder.EndCatch(); back(); return true;
                    case "__cxa_rethrow": unwindCount++; Transfer(unwinder.Rethrow(ExceptionFrames(function)), side); return true;
                    case "_Unwind_Resume": Transfer(unwinder.Resume(X(0)), side); return true;
                }
                break;
        }
        return false;
    }

    public void Dispose() => uc.Dispose();
}

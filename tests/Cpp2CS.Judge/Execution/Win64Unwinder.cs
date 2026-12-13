using System.Buffers.Binary;
using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Judge.Differential;
using Iced.Intel;

namespace Cpp2CS.Judge.Execution;

internal sealed record Win64NativeException(ulong WrapperAddress, ulong ManagedObject, string TypeName);

/// <summary>
/// Win64 原生 Il2CppExceptionWrapper 分配池。
/// 布局依据 libil2cpp 头文件 il2cpp-object-internals.h:984-991（struct Il2CppExceptionWrapper { Il2CppException* ex; }，8 字节，无析构）
/// 与映像内 il2cpp::vm::Exception::Raise / ThrowInfo（CatchableType size=8, copy=0, pmfnUnwind=0）的实测核对。
/// </summary>
internal sealed class Win64ExceptionObjects(ulong start, ulong limit)
{
    private ulong next = start;

    public Win64NativeException Wrap(ulong managedObject, NativeSide side)
    {
        if (managedObject == 0)
            managedObject = side.ExceptionObject(side.World.Types.Corlib("System.NullReferenceException"));
        var wrapper = next;
        next = checked(next + 0x40UL);
        if (next > limit) throw new Unsupported("Win64 异常包装对象区已满");
        side.Synthesized(wrapper, StructAbi.Bytes(managedObject, 8));
        return new Win64NativeException(wrapper, managedObject, IndependentFh4.WrapperTypeName);
    }
}

/// <summary>Win64 x64 展开上下文快照（GPR、非易失 XMM6..XMM15、RIP、EFLAGS）。</summary>
internal sealed class Win64Context
{
    public ulong Rip;
    public ulong Eflags;
    public readonly ulong[] Gprs = new ulong[16];
    public readonly UInt128[] Xmms = new UInt128[16];

    public ulong Rsp
    {
        get => Gprs[4];
        set => Gprs[4] = value;
    }

    public ulong Rbp
    {
        get => Gprs[5];
        set => Gprs[5] = value;
    }

    public static Win64Context Capture(UnicornX64 uc)
    {
        var ctx = new Win64Context
        {
            Rip = uc.Reg(UnicornX64.RegRip),
            Eflags = uc.Reg(UnicornX64.RegEflags),
        };
        for (var i = 0; i < 16; i++) ctx.Gprs[i] = uc.Reg(UnicornX64.GprIds[i]);
        for (var i = 0; i < 16; i++) ctx.Xmms[i] = uc.Reg128(UnicornX64.Xmm(i));
        return ctx;
    }

    public Win64Context Clone()
    {
        var copy = new Win64Context { Rip = Rip, Eflags = Eflags };
        Array.Copy(Gprs, copy.Gprs, 16);
        Array.Copy(Xmms, copy.Xmms, 16);
        return copy;
    }

    /// <summary>按 Microsoft x64 ABI 恢复 RSP、被调用者保存寄存器（RBX/RBP/RSI/RDI/R12..R15/XMM6..XMM15）并置毒易失寄存器。</summary>
    public void RestorePreserved(UnicornX64 uc)
    {
        // 易失整数寄存器（RAX/RCX/RDX/R8..R11）置毒，避免误依赖残留值。
        int[] volatileGprs = [0, 1, 2, 8, 9, 10, 11];
        foreach (var r in volatileGprs)
            uc.SetReg(UnicornX64.GprIds[r], 0xDEAD_0000_0000_0000UL | (uint)r);
        int[] preservedGprs = [3, 4, 5, 6, 7, 12, 13, 14, 15];
        foreach (var r in preservedGprs)
            uc.SetReg(UnicornX64.GprIds[r], Gprs[r]);
        for (var v = 0; v < 6; v++)
            uc.SetReg128(UnicornX64.Xmm(v), new UInt128(0xDEAD_0000_0000_2000UL | (uint)v, 0xDEAD_0000_0000_1000UL | (uint)v));
        for (var v = 6; v < 16; v++)
            uc.SetReg128(UnicornX64.Xmm(v), Xmms[v]);
        uc.SetReg(UnicornX64.RegEflags, 0x202UL);
    }
}

/// <summary>
/// Win64 FH4（__CxxFrameHandler4）原生异常展开状态机（K7 第 21 处）：
/// 1. 依据 PE .pdata 与 UNWIND_INFO 虚拟展开栈帧，计算建立者帧（含 frameReg=0 与 RBP+0x20/0x30）；
/// 2. 依据独立解码的 FuncInfo4（<see cref="IndependentFh4"/>）执行两阶段搜索与展开：
///    按 IP 状态表定当前状态，顺序查找匹配的 try/handler，沿状态前驱执行清理动作（kind 0/1/2/3），
///    未匹配则继续展开上一帧直至逃出方法；
/// 3. 通过返回哨兵跳板在 Unicorn 中真实执行 catch 处理体与清理动作的机器码，按接续表或直接返回地址恢复根函数执行。
/// </summary>
[ShapeModel("异常", Basis = "Microsoft x64 UNWIND_INFO 虚拟展开与 MSVC __CxxFrameHandler4 两阶段异常展开（IndependentFh4 独立解码）")]
internal sealed class Win64Unwinder
{
    public const ulong CatchReturnSentinel = World.CodeBase + 0x20UL;
    public const ulong CleanupReturnSentinel = World.CodeBase + 0x40UL;
    private const ulong StackGuardLow = World.StackBase + 0x30000UL;
    private const int MaxFrameDepth = 64;

    private abstract record UnwindStep;
    private sealed record PopCatchStep : UnwindStep;
    private sealed record CleanupActionStep(Fh4UnwindAction Action, ulong EstablisherFrame, Win64Context OwnerContext) : UnwindStep;

    private sealed record CatchDestination(
        Win64Context OwnerContext,
        ulong EstablisherFrame,
        PeRootFunction OwnerRoot,
        Fh4FuncInfo FuncInfo,
        Fh4TryBlock MatchedTry,
        Fh4Handler Handler,
        PeRuntimeFunction HandlerRf);

    private sealed record ActiveCatchFrame(
        Win64Context OwnerContext,
        ulong EstablisherFrame,
        PeRootFunction OwnerRoot,
        Fh4FuncInfo FuncInfo,
        Fh4TryBlock MatchedTry,
        Fh4Handler Handler,
        PeRuntimeFunction HandlerRf,
        Win64NativeException Exception,
        ulong TrampolineRsp);

    private sealed record ActiveCleanupFrame(
        ulong ActionVa,
        PeRuntimeFunction? RuntimeFunction,
        (ulong Start, ulong End)? FallbackRange,
        ulong TrampolineRsp);

    private sealed class ActiveUnwind(Win64NativeException exception, Queue<UnwindStep> steps, CatchDestination? destination)
    {
        public Win64NativeException Exception { get; } = exception;
        public Queue<UnwindStep> Steps { get; } = steps;
        public CatchDestination? Destination { get; } = destination;
    }

    private readonly ImageDocument image;
    private readonly Fh4Image fh4Image;
    private readonly UnicornX64 uc;
    private readonly IFunctionDirectory code;
    private readonly Dictionary<(ulong OwnerStart, ulong HandlerEntry), string?> prologueCache = [];
    private readonly Stack<ActiveCatchFrame> activeCatches = new();

    private ActiveCleanupFrame? activeCleanup;
    private ActiveUnwind? activeUnwind;

    public int UnwindsStarted { get; private set; }
    public int CatchesEntered { get; private set; }
    public int CleanupsExecuted { get; private set; }

    public Win64Unwinder(ImageDocument image, Fh4Image fh4Image, UnicornX64 uc, IFunctionDirectory code)
    {
        this.image = image;
        this.fh4Image = fh4Image;
        this.uc = uc;
        this.code = code;
    }

    public void Reset()
    {
        activeCatches.Clear();
        activeCleanup = null;
        activeUnwind = null;
        UnwindsStarted = 0;
        CatchesEntered = 0;
        CleanupsExecuted = 0;
    }

    public Win64NativeException? CurrentCaughtException =>
        activeCatches.TryPeek(out var top) ? top.Exception : null;

    public bool IsInActiveHandler(ulong address)
    {
        if (activeCleanup is { } cleanup)
        {
            if (cleanup.RuntimeFunction is { } rf && rf.Contains(address)) return true;
            if (cleanup.FallbackRange is { } range && range.Start <= address && address < range.End) return true;
        }
        if (activeCatches.TryPeek(out var top) && top.HandlerRf.Contains(address))
            return true;
        return false;
    }

    public bool IsCurrentCallProtected()
    {
        try
        {
            var ctx = Win64Context.Capture(uc);
            ctx.Rip = ReadStackU64(ctx.Rsp);
            ctx.Rsp = checked(ctx.Rsp + 8UL);
            var catchSnapshot = activeCatches.ToArray();
            var popped = 0;
            for (var depth = 0; depth < MaxFrameDepth; depth++)
            {
                if (ctx.Rip == World.Sentinel || ctx.Rip == CleanupReturnSentinel) return false;
                if (ctx.Rip == CatchReturnSentinel)
                {
                    if (popped >= catchSnapshot.Length) return false;
                    var ac = catchSnapshot[popped++];
                    ctx = ac.OwnerContext.Clone();
                    var state = ac.MatchedTry.CatchHigh;
                    if (IsStateProtected(ac.FuncInfo, state)) return true;
                    var p = ctx.Rip > 0 ? ctx.Rip - 1UL : 0UL;
                    StepUpFrame(ctx, fh4Image.RuntimeFunctionAt(p) ?? ac.OwnerRoot.Root, p);
                    continue;
                }
                var lookupPc = ctx.Rip > 0 ? ctx.Rip - 1UL : 0UL;
                var rf = fh4Image.RuntimeFunctionAt(lookupPc);
                if (rf is null)
                {
                    ctx.Rip = ReadStackU64(ctx.Rsp);
                    ctx.Rsp = checked(ctx.Rsp + 8UL);
                    continue;
                }
                var root = fh4Image.RootsByStart[rf.RootStart];
                if (root.HandlerKind == PeHandlerKind.Fh4 && root.Fh4 is { } fh4 && !fh4.IsCatchFunclet)
                {
                    var state = fh4.StateFromIp(lookupPc, rf.Start);
                    if (IsStateProtected(fh4, state)) return true;
                }
                StepUpFrame(ctx, rf, lookupPc);
            }
            return false;
        }
        catch
        {
            return false;
        }
    }

    private static bool IsStateProtected(Fh4FuncInfo fh4, int state)
    {
        if (state < 0) return false;
        for (var i = 0; i < fh4.Tries.Length; i++)
            if (fh4.Tries[i].Low <= state && state <= fh4.Tries[i].High) return true;
        var s = state;
        while (s >= 0 && s < fh4.Actions.Length)
        {
            if (fh4.Actions[s].Kind != 0) return true;
            if (fh4.Actions[s].NextState >= s) break;
            s = fh4.Actions[s].NextState;
        }
        return false;
    }

    /// <summary>从当前模拟态（刚被 call 拦截，[RSP] 为调用方返回地址）开始抛出 exception 并进入两阶段展开。</summary>
    public void Throw(Win64NativeException exception, NativeSide side)
    {
        UnwindsStarted++;
        var ctx = Win64Context.Capture(uc);
        // 弹出导致抛出的 call 压入的返回地址，得到抛出调用点的直接调用帧上下文。
        ctx.Rip = ReadStackU64(ctx.Rsp);
        ctx.Rsp = checked(ctx.Rsp + 8UL);

        var steps = new Queue<UnwindStep>();
        var catchSnapshot = activeCatches.ToArray(); // 索引 0 为栈顶
        var poppedCatches = 0;
        CatchDestination? destination = null;

        for (var depth = 0; depth < MaxFrameDepth; depth++)
        {
            if (ctx.Rip == World.Sentinel)
            {
                destination = null;
                break;
            }
            if (ctx.Rip == CleanupReturnSentinel)
            {
                // C++ FrameUnwindToState (__FrameUnwindFilter)：清理析构期间逃出的未捕获异常触发 terminate。
                throw new InvalidDataException("异常展开 清理动作抛出未捕获异常（terminate）");
            }

            PeRootFunction root;
            Fh4FuncInfo fh4;
            ulong establisher;
            int curState;
            PeRuntimeFunction? stepRf;

            if (ctx.Rip == CatchReturnSentinel)
            {
                if (poppedCatches >= catchSnapshot.Length)
                    throw new InvalidOperationException("CatchReturnSentinel 与活动 catch 栈不匹配");
                var ac = catchSnapshot[poppedCatches++];
                steps.Enqueue(new PopCatchStep());
                ctx = ac.OwnerContext.Clone();
                root = ac.OwnerRoot;
                fh4 = ac.FuncInfo;
                establisher = ac.EstablisherFrame;
                curState = ac.MatchedTry.CatchHigh;
                stepRf = root.Root;
            }
            else
            {
                var lookupPc = ctx.Rip > 0 ? ctx.Rip - 1UL : 0UL;
                var rf = fh4Image.RuntimeFunctionAt(lookupPc);
                if (rf is null)
                {
                    // 叶函数没有 .pdata 项，不改 RSP 或非易失寄存器，直接弹返回地址到上一帧。
                    ctx.Rip = ReadStackU64(ctx.Rsp);
                    ctx.Rsp = checked(ctx.Rsp + 8UL);
                    continue;
                }
                root = fh4Image.RootsByStart[rf.RootStart];
                if (root.HandlerKind == PeHandlerKind.None)
                {
                    StepUpFrame(ctx, rf, lookupPc);
                    continue;
                }
                if (root.HandlerKind != PeHandlerKind.Fh4 || root.Fh4 is null)
                    throw new Unsupported($"不支持的 Win64 异常处理器：{root.HandlerDetail ?? root.HandlerKind.ToString()} @0x{root.Root.Start:x}");

                fh4 = root.Fh4;
                if (fh4.IsCatchFunclet)
                    throw new Unsupported($"不支持嵌套 catch FuncInfo4（header=0x{fh4.Header:x2}） @0x{root.Root.Start:x}");

                establisher = ComputeEstablisherFrame(ctx, rf, lookupPc);
                curState = fh4.StateFromIp(lookupPc, rf.Start);
                stepRf = rf;
            }

            // 在当前 FH4 帧搜索匹配的 try / handler。
            if (curState >= fh4.Actions.Length && !(curState == -1 && fh4.Actions.Length == 0))
                throw new InvalidDataException($"FH4 当前状态 {curState} 越界（展开表长度 {fh4.Actions.Length}） @0x{root.Root.Start:x}");

            Fh4TryBlock? matchedTry = null;
            Fh4Handler? matchedHandler = null;
            PeRuntimeFunction? matchedHandlerRf = null;

            if (curState >= 0)
            {
                for (var ti = 0; ti < fh4.Tries.Length; ti++)
                {
                    var tb = fh4.Tries[ti];
                    if (curState < tb.Low || curState > tb.High) continue;
                    for (var hi = 0; hi < tb.Handlers.Length; hi++)
                    {
                        var h = tb.Handlers[hi];
                        if (!MatchesHandler(h, exception, root)) continue;
                        matchedTry = tb;
                        matchedHandler = h;
                        matchedHandlerRf = fh4Image.RuntimeFunctionAt(h.EntryVa)
                            ?? throw new Unsupported($"catch 处理体缺少 .pdata @0x{h.EntryVa:x}");
                        VerifyCatchPrologue(root, h, matchedHandlerRf);
                        break;
                    }
                    if (matchedHandler is not null) break;
                }
            }

            if (matchedTry is not null && matchedHandler is not null && matchedHandlerRf is not null)
            {
                // 命中 catch：先将本帧从 curState 展开到 try.Low（不含 try.Low 自身），再进入 catch 处理体。
                EnqueueCleanupSteps(fh4, curState, matchedTry.Low, establisher, ctx, steps, root.Root.Start);
                destination = new CatchDestination(ctx.Clone(), establisher, root, fh4, matchedTry, matchedHandler, matchedHandlerRf);
                break;
            }

            // 本帧未匹配：noexcept 函数直接 terminate，否则运行本帧全部清理至 -1 后继续展开上一帧。
            if (fh4.IsNoExcept)
                throw new InvalidDataException($"异常展开 逃出 noexcept 函数 @0x{root.Root.Start:x}（terminate）");

            EnqueueCleanupSteps(fh4, curState, -1, establisher, ctx, steps, root.Root.Start);
            var prevPc = ctx.Rip > 0 ? ctx.Rip - 1UL : 0UL;
            StepUpFrame(ctx, fh4Image.RuntimeFunctionAt(prevPc) ?? stepRf, prevPc);

            if (depth == MaxFrameDepth - 1)
                throw new Unsupported($"Win64 异常展开超过最大帧深度 {MaxFrameDepth}");
        }

        // 若正处于外层清理中又重新抛出且被内层捕获，保留原有外层 unwind 仅当新异常未越过它；
        // 在本模型中，任何逃出 cleanup 的异常上面已直接 terminate，故进入此处时 activeCleanup 必为 null。
        activeUnwind = new ActiveUnwind(exception, steps, destination);
        AdvanceUnwind(side);
    }

    public bool TryHandleReturn(ulong address, NativeSide side)
    {
        if (address == CleanupReturnSentinel)
        {
            if (activeCleanup is null || activeUnwind is null)
                throw new InvalidOperationException("CleanupReturnSentinel 命中但无活动清理状态");
            activeCleanup = null;
            AdvanceUnwind(side);
            return true;
        }
        if (address == CatchReturnSentinel)
        {
            if (!activeCatches.TryPop(out var ac))
                throw new InvalidOperationException("CatchReturnSentinel 命中但活动 catch 栈为空");
            var retVal = uc.Reg(UnicornX64.GprIds[0]); // RAX
            ulong nextPc;
            if (unchecked((long)retVal) >= 2L)
            {
                // MSVC CxxCallCatchBlock（0x12d043）：返回值 >= 2 时直接作为接续地址使用（多于 2 个接续目标的情形）。
                if (!ac.OwnerRoot.Contains(retVal))
                    throw new InvalidDataException($"catch 处理体返回地址 0x{retVal:x} 不在所属函数 @0x{ac.OwnerRoot.Root.Start:x} 范围内");
                nextPc = retVal;
            }
            else if (retVal < (ulong)ac.Handler.Continuations.Length)
            {
                nextPc = ac.Handler.Continuations[(int)retVal];
            }
            else
            {
                throw new InvalidDataException($"catch 处理体返回越界接续索引 {retVal}（接续表长度 {ac.Handler.Continuations.Length}） @0x{ac.Handler.EntryVa:x}");
            }

            ac.OwnerContext.RestorePreserved(uc);
            uc.SetReg(UnicornX64.RegRip, nextPc);
            return true;
        }
        return false;
    }

    private void AdvanceUnwind(NativeSide side)
    {
        var unwind = activeUnwind ?? throw new InvalidOperationException("无活动展开状态");
        while (unwind.Steps.TryDequeue(out var step))
        {
            if (step is PopCatchStep)
            {
                if (!activeCatches.TryPop(out _))
                    throw new InvalidOperationException("展开期间弹出空的活动 catch 栈");
                continue;
            }
            if (step is CleanupActionStep cleanupStep)
            {
                var action = cleanupStep.Action;
                if (action.Kind == 0 || action.ActionVa is not { } actionVa) continue;
                ulong rcx;
                var rdx = cleanupStep.EstablisherFrame;
                switch (action.Kind)
                {
                    case 1: // DtorWithObj: rcx = establisher + objOffset
                        if (action.ObjectOffset is not { } off1)
                            throw new InvalidDataException($"FH4 清理动作 kind=1 缺少对象偏移 @0x{actionVa:x}");
                        rcx = checked(rdx + off1);
                        break;
                    case 2: // DtorWithPtrToObj: rcx = *(ulong*)(establisher + objOffset)
                        if (action.ObjectOffset is not { } off2)
                            throw new InvalidDataException($"FH4 清理动作 kind=2 缺少对象偏移 @0x{actionVa:x}");
                        rcx = ReadStackU64(checked(rdx + off2));
                        break;
                    case 3: // DtorWithFrame: _CallSettingFrame(actionVa, &establisher, 0x103)
                        rcx = actionVa;
                        break;
                    default:
                        throw new Unsupported($"未知的 FH4 清理动作种类 {action.Kind} @0x{actionVa:x}");
                }

                var trampolineRsp = AllocateTrampolineRsp(cleanupStep.OwnerContext.Rsp);
                var cleanupRf = fh4Image.RuntimeFunctionAt(actionVa);
                (ulong Start, ulong End)? fallback = cleanupRf is null && code.At(actionVa) is { } cf
                    ? (cf.Start, cf.End)
                    : null;
                activeCleanup = new ActiveCleanupFrame(actionVa, cleanupRf, fallback, trampolineRsp);
                CleanupsExecuted++;

                cleanupStep.OwnerContext.RestorePreserved(uc);
                uc.SetReg(UnicornX64.GprIds[4], trampolineRsp); // RSP
                uc.Write(trampolineRsp, StructAbi.Bytes(CleanupReturnSentinel, 8));
                uc.SetReg(UnicornX64.GprIds[1], rcx); // RCX
                uc.SetReg(UnicornX64.GprIds[2], rdx); // RDX
                uc.SetReg(UnicornX64.RegRip, actionVa);
                return;
            }
        }

        // 所有清理动作已完成：进入 catch 处理体或异常逃出被测方法。
        activeUnwind = null;
        if (unwind.Destination is not { } dest)
        {
            side.ThrowObject(unwind.Exception.ManagedObject);
            uc.Stop();
            return;
        }

        // BuildCatchObject：将异常包装对象写入所有者帧的 dispCatchObj 槽位。
        if (dest.Handler.ObjectOffset is { } catchObjOff)
        {
            var slot = checked(dest.EstablisherFrame + catchObjOff);
            if (dest.Handler.IsReference)
            {
                // catch (Il2CppExceptionWrapper& e)：写入包装对象的地址（8 字节指针）。
                uc.Write(slot, StructAbi.Bytes(unwind.Exception.WrapperAddress, 8));
            }
            else if (!dest.Handler.IsCatchAll)
            {
                // 按值捕获 8 字节 Il2CppExceptionWrapper：写入包装对象的值（Il2CppException*）。
                uc.Write(slot, StructAbi.Bytes(unwind.Exception.ManagedObject, 8));
            }
        }

        var catchTrampolineRsp = AllocateTrampolineRsp(dest.OwnerContext.Rsp);
        activeCatches.Push(new ActiveCatchFrame(
            dest.OwnerContext,
            dest.EstablisherFrame,
            dest.OwnerRoot,
            dest.FuncInfo,
            dest.MatchedTry,
            dest.Handler,
            dest.HandlerRf,
            unwind.Exception,
            catchTrampolineRsp));
        CatchesEntered++;

        dest.OwnerContext.RestorePreserved(uc);
        uc.SetReg(UnicornX64.GprIds[4], catchTrampolineRsp); // RSP
        uc.Write(catchTrampolineRsp, StructAbi.Bytes(CatchReturnSentinel, 8));
        uc.SetReg(UnicornX64.GprIds[1], dest.Handler.EntryVa); // RCX
        uc.SetReg(UnicornX64.GprIds[2], dest.EstablisherFrame); // RDX
        uc.SetReg(UnicornX64.RegRip, dest.Handler.EntryVa);
    }

    private ulong AllocateTrampolineRsp(ulong ownerRsp)
    {
        var floor = ownerRsp;
        if (activeCatches.TryPeek(out var topCatch) && topCatch.TrampolineRsp < floor)
            floor = topCatch.TrampolineRsp - 0x80UL;
        if (activeCleanup is { } cleanup && cleanup.TrampolineRsp < floor)
            floor = cleanup.TrampolineRsp - 0x80UL;
        // Win64 ABI：call 刚进入被调体时 RSP % 16 == 8；上方留出 0x40 字节保护调用方栈帧与影子空间。
        var aligned = ((floor - 0x40UL) & ~0xFUL) - 8UL;
        if (aligned < StackGuardLow || aligned >= World.StackBase + World.StackSize - 8UL)
            throw new Unsupported($"Win64 异常展开跳板栈越界 0x{aligned:x}");
        return aligned;
    }

    private static bool MatchesHandler(Fh4Handler handler, Win64NativeException exception, PeRootFunction root)
    {
        // 核对 adjectives：允许 0（值/无修饰）、0x1（const）、0x8（引用）、0x9（const 引用）、0x40（catch-all 标记）。
        const uint supportedAdjectives = 0x01u | 0x08u | 0x40u;
        if ((handler.Adjectives & ~supportedAdjectives) != 0)
            throw new Unsupported($"不支持的 FH4 catch adjectives 0x{handler.Adjectives:x} @0x{handler.EntryVa:x}（所属 0x{root.Root.Start:x}）");
        if (handler.IsCatchAll) return true;
        return string.Equals(handler.TypeName, exception.TypeName, StringComparison.Ordinal);
    }

    private static void EnqueueCleanupSteps(
        Fh4FuncInfo fh4, int fromState, int stopState, ulong establisher, Win64Context ownerCtx, Queue<UnwindStep> steps, ulong rootStart)
    {
        var s = fromState;
        while (s > stopState)
        {
            if (s < 0 || s >= fh4.Actions.Length)
                throw new InvalidDataException($"FH4 展开状态 {s} 越界 @0x{rootStart:x}");
            var action = fh4.Actions[s];
            if (action.Kind > 3)
                throw new Unsupported($"未知的 FH4 清理动作种类 {action.Kind}（state={s}） @0x{rootStart:x}");
            if (action.Kind != 0 && action.ActionVa is not null)
                steps.Enqueue(new CleanupActionStep(action, establisher, ownerCtx.Clone()));
            if (action.NextState >= s)
                throw new InvalidDataException($"FH4 展开表前驱未递减 {s} -> {action.NextState} @0x{rootStart:x}");
            s = action.NextState;
        }
    }

    /// <summary>
    /// 校验 catch 处理体序言确实按所有者 UNWIND_INFO 的帧偏置建立 RBP：
    /// 无帧指针时为 mov rbp, rdx；RBP 偏置时为 lea rbp, [rdx + frameOffset*16]（如 +0x20 / +0x30）。
    /// 读不懂的序言判不可检查，不猜。
    /// </summary>
    private void VerifyCatchPrologue(PeRootFunction owner, Fh4Handler handler, PeRuntimeFunction handlerRf)
    {
        var key = (owner.Root.Start, handler.EntryVa);
        if (prologueCache.TryGetValue(key, out var cachedError))
        {
            if (cachedError is not null) throw new Unsupported(cachedError);
            return;
        }

        var frameReg = owner.Root.Unwind.FrameRegister;
        if (frameReg is not (0 or 5))
        {
            var err = $"不支持的所有者帧寄存器 {frameReg} @0x{owner.Root.Start:x}";
            prologueCache[key] = err;
            throw new Unsupported(err);
        }
        var expectedBias = frameReg == 5 ? owner.Root.Unwind.FrameOffsetBytes : 0UL;

        var scanEnd = Math.Min(handlerRf.End, handler.EntryVa + 64UL);
        var len = checked((int)(scanEnd - handler.EntryVa));
        var bytes = image.ReadUpTo(handler.EntryVa, len);
        if (bytes.Length == 0)
        {
            var err = $"无法读取 catch 处理体字节 @0x{handler.EntryVa:x}";
            prologueCache[key] = err;
            throw new Unsupported(err);
        }

        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes.ToArray()), handler.EntryVa);
        ulong? observedBias = null;
        while (decoder.IP < scanEnd)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) break;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op1Kind == Iced.Intel.OpKind.Register
                && ins.Op0Register == Register.RBP && ins.Op1Register == Register.RDX)
            {
                observedBias = 0UL;
                break;
            }
            if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op0Register == Register.RBP
                && ins.Op1Kind == Iced.Intel.OpKind.Memory && ins.MemoryBase == Register.RDX && ins.MemoryIndex == Register.None)
            {
                observedBias = ins.MemoryDisplacement64;
                break;
            }
            if (ins.FlowControl != FlowControl.Next) break;
        }

        if (observedBias != expectedBias)
        {
            var err = $"读不懂的 catch 处理体序言 @0x{handler.EntryVa:x}（所有者 0x{owner.Root.Start:x} 期望 RBP=RDX+0x{expectedBias:x}，实际 {(observedBias is { } b ? $"RDX+0x{b:x}" : "未识别")}）";
            prologueCache[key] = err;
            throw new Unsupported(err);
        }

        prologueCache[key] = null;
    }

    private ulong ComputeEstablisherFrame(Win64Context ctx, PeRuntimeFunction rf, ulong lookupPc)
    {
        if (rf.Unwind.HasUnknownOp)
            throw new Unsupported($"不支持的 UNWIND_OP @0x{rf.Start:x}");
        var work = rf.Unwind.IsChained ? ctx.Clone() : ctx;
        var cur = rf;
        var curLookup = lookupPc;
        while (cur.Unwind.IsChained)
        {
            ApplyUnwindOps(work, cur, curLookup);
            var chain = cur.Unwind.Chained!.Value;
            cur = fh4Image.RuntimeFunctionAt(chain.BeginVa)
                ?? throw new InvalidDataException($"链式 UNWIND_INFO 目标缺失 @0x{chain.BeginVa:x}");
            curLookup = cur.End - 1UL;
        }

        if (cur.Unwind.FrameRegister == 0)
            return work.Rsp;

        var inProlog = cur == rf && curLookup >= cur.Start && curLookup - cur.Start < cur.Unwind.PrologSize;
        if (inProlog)
        {
            var prologOff = curLookup - cur.Start;
            var fpSet = cur.Unwind.Ops.Any(o => o.Op == 3 && o.PrologOffset <= prologOff);
            if (!fpSet) return work.Rsp;
        }
        if (cur.Unwind.FrameRegister >= 16)
            throw new Unsupported($"非法 UNWIND_INFO 帧寄存器编号 {cur.Unwind.FrameRegister} @0x{cur.Start:x}");
        return checked(work.Gprs[cur.Unwind.FrameRegister] - cur.Unwind.FrameOffsetBytes);
    }

    private void StepUpFrame(Win64Context ctx, PeRuntimeFunction rf, ulong lookupPc)
    {
        var cur = rf;
        var curLookup = lookupPc;
        var seen = new HashSet<ulong>();
        while (true)
        {
            if (!seen.Add(cur.Start))
                throw new InvalidDataException($"UNWIND_INFO 链式展开环路 @0x{cur.Start:x}");
            ApplyUnwindOps(ctx, cur, curLookup);
            if (!cur.Unwind.IsChained) break;
            var chain = cur.Unwind.Chained!.Value;
            cur = fh4Image.RuntimeFunctionAt(chain.BeginVa)
                ?? throw new InvalidDataException($"链式 UNWIND_INFO 目标缺失 @0x{chain.BeginVa:x}");
            curLookup = cur.End - 1UL;
        }
        ctx.Rip = ReadStackU64(ctx.Rsp);
        ctx.Rsp = checked(ctx.Rsp + 8UL);
    }

    private void ApplyUnwindOps(Win64Context ctx, PeRuntimeFunction rf, ulong lookupPc)
    {
        var u = rf.Unwind;
        if (u.HasUnknownOp)
            throw new Unsupported($"不支持的 UNWIND_OP @0x{rf.Start:x}");

        var inProlog = lookupPc >= rf.Start && lookupPc - rf.Start < u.PrologSize;
        var prologOff = inProlog ? lookupPc - rf.Start : ulong.MaxValue;
        var fpActive = u.FrameRegister != 0 && (!inProlog || u.Ops.Any(o => o.Op == 3 && o.PrologOffset <= prologOff));
        if (fpActive && u.FrameRegister >= 16)
            throw new Unsupported($"非法 UNWIND_INFO 帧寄存器编号 {u.FrameRegister} @0x{rf.Start:x}");
        var frameBase = fpActive ? checked(ctx.Gprs[u.FrameRegister] - u.FrameOffsetBytes) : ctx.Rsp;

        foreach (var op in u.Ops)
        {
            if (inProlog && op.PrologOffset > prologOff) continue;
            switch (op.Op)
            {
                case 0: // UWOP_PUSH_NONVOL
                    ctx.Gprs[op.Info] = ReadStackU64(ctx.Rsp);
                    ctx.Rsp = checked(ctx.Rsp + 8UL);
                    break;
                case 1: // UWOP_ALLOC_LARGE
                case 2: // UWOP_ALLOC_SMALL
                    ctx.Rsp = checked(ctx.Rsp + op.Value);
                    break;
                case 3: // UWOP_SET_FPREG
                    ctx.Rsp = checked(ctx.Gprs[u.FrameRegister] - u.FrameOffsetBytes);
                    break;
                case 4: // UWOP_SAVE_NONVOL
                case 5: // UWOP_SAVE_NONVOL_FAR
                    ctx.Gprs[op.Info] = ReadStackU64(checked(frameBase + op.Value));
                    break;
                case 6: // UWOP_EPILOG
                    break;
                case 8: // UWOP_SAVE_XMM128
                case 9: // UWOP_SAVE_XMM128_FAR
                    ctx.Xmms[op.Info] = ReadStackU128(checked(frameBase + op.Value));
                    break;
                default:
                    throw new Unsupported($"不支持的 UNWIND_OP {op.Op} @0x{rf.Start:x}");
            }
        }
    }

    private ulong ReadStackU64(ulong address)
    {
        if (address < World.StackBase || address > World.StackBase + World.StackSize - 8UL)
            throw new Unsupported($"Win64 异常展开读栈越界 0x{address:x}");
        Span<byte> buf = stackalloc byte[8];
        uc.Read(address, buf);
        return BinaryPrimitives.ReadUInt64LittleEndian(buf);
    }

    private UInt128 ReadStackU128(ulong address)
    {
        if (address < World.StackBase || address > World.StackBase + World.StackSize - 16UL)
            throw new Unsupported($"Win64 异常展开读栈越界 0x{address:x}");
        Span<byte> buf = stackalloc byte[16];
        uc.Read(address, buf);
        return new UInt128(
            BinaryPrimitives.ReadUInt64LittleEndian(buf.Slice(8, 8)),
            BinaryPrimitives.ReadUInt64LittleEndian(buf.Slice(0, 8)));
    }
}

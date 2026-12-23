using Cpp2CS.Facts;
using Cpp2CS.Image;

namespace Cpp2CS.Judge.Execution;

/// <summary>原生侧模拟内存读写契约，使 <see cref="NativeSide"/> 与具体 CPU 模拟器解耦。</summary>
internal interface INativeMemory
{
    void Read(ulong address, Span<byte> bytes);
    void Write(ulong address, ReadOnlySpan<byte> bytes);
    bool TryRead(ulong address, Span<byte> bytes);
}

/// <summary>
/// 原生执行器的平台层契约：封装映像装载、模拟器寄存器读写、调用/返回拦截、
/// 间接尾跳判定、线程/栈保护环境与平台异常展开；平台无关核心保留在 <see cref="NativeMachine"/>。
/// </summary>
internal interface INativePlatform : INativeMemory, IDisposable
{
    ulong Pc { get; set; }
    ulong Sp { get; set; }
    /// <summary>按当前入口/调用点 SP 计算栈实参基址（ARM64 为 SP；x86-64 因返回地址占 8 字节，若栈偏移相对调用前 SP 则为 SP+8）。</summary>
    ulong StackArgBase { get; }
    /// <summary>当前帧的返回地址（ARM64 为 LR，x86-64 为 [RSP]）。</summary>
    ulong ReturnAddress { get; }
    /// <summary>大结构经隐藏返回缓冲区返回时，被调方是否同时在整数结果寄存器返回该指针（Win64 为 true，ARM64 为 false）。</summary>
    bool ReturnBufferReturnedInIntResult { get; }

    void Initialize(
        Action<ulong, uint> onBlock,
        Action<ulong, int> onWrite,
        Func<ulong, int, bool> onUnmapped,
        Action<ulong> onNullPage,
        Action<string> onUnsupported);

    /// <summary>只在隔离的原生普查中安装逐指令及数据访存观察点。</summary>
    void Observe(Action<ulong, uint> instruction, Action<ulong, int, bool, long> access);

    void InitializeRuntime(ReadOnlySpan<byte> initial);
    void InitializeThread();
    void ResetEntryState(ulong returnSentinel);

    /// <summary>从 start 执行到返回哨兵、被停止或执行满 instructionLimit 条指令。不按时间中断。</summary>
    int Start(ulong start, ulong instructionLimit);
    void Stop();
    string FormatError(int errorCode);

    ulong GetRegisterPiece(NativeAbiPiece piece);
    void SetRegisterPiece(NativeAbiPiece piece, ulong value);
    ulong GetIntArg(int index);
    void SetIntResult(ulong value);
    /// <summary>读取混合类型 C 导入函数的整数/指针实参（分槽 ABI 取 intOnlyIndex，按位置共享槽 ABI 取 positionalIndex）。</summary>
    ulong GetCIntArg(int positionalIndex, int intOnlyIndex);
    /// <summary>读取混合类型 C 导入函数的浮点实参位型（32 位或 64 位）。</summary>
    ulong GetCFloatArgBits(int positionalIndex, int floatOnlyIndex, int width);
    void SetFloatResultBits(ulong bits, int width);

    /// <summary>从被拦截的 helper 或被调方法返回调用方；若返回目标为哨兵则返回 true（被测方法结束）。</summary>
    bool ReturnToCaller(ulong returnSentinel);

    /// <summary>刚执行完的原生基本块是否以间接跳转结束（ARM64 br / x86-64 jmp reg/mem）。</summary>
    bool EndsWithIndirectJump(ulong address, uint size);

    /// <summary>若已执行基本块以 call 结尾且紧跟其后的单字节为函数范围内的 int3（0xCC），返回该字节地址，否则返回 null。</summary>
    ulong? TrailingCallTrapByte(ulong blockAddress, uint blockSize, CodeFunction function);

    /// <summary>被测原生函数体内是否含内联内存栅栏指令（无法按块调用拦截记录栅栏事件）。</summary>
    bool HasInlineFence(ulong entry);

    /// <summary>未标 ReturnsInitializedMetadata 的元数据初始化包装是否实际向调用方返回已解析槽值。</summary>
    bool ReturnsMetadataValue(ulong entry);

    bool IsErratumStub(ulong address);
    bool IsCardMark(ulong address);
    bool IsPassThroughBarrier(ulong address);
    string? ImportAtSentinel(ulong address);
    bool TryHandlePlatformUtility(ulong address, NativeSide side, Action back);
    bool TryResolveGenericVirtual(ProgramFacts facts, ulong address, World world);

    void ResetUnwind();
    void EnterHelperFrame();
    void ClearHelperFrame();
    /// <summary>当前是否处于平台异常展开调用的处理体或清理动作代码范围内。</summary>
    bool IsInActiveHandler(ulong address);
    /// <summary>拦截处理体或清理动作返回哨兵，按平台展开状态机解析接续地址或继续展开。</summary>
    bool TryHandleHandlerReturn(ulong address, NativeSide side, CodeFunction function);
    /// <summary>拦截平台原生抛出/终止入口（如 C++ 运行库抛出函数），交由平台展开状态机处理。</summary>
    bool TryHandleExceptionEntry(ulong address, NativeSide side, CodeFunction function);
    /// <summary>当前被拦截调用点是否处于异常表保护范围内（供原生对原生核对枚举注入点）。</summary>
    bool IsCurrentCallProtected(CodeFunction function);
    /// <summary>单次执行内异常展开统计（展开次数、进入 catch 次数、执行清理动作次数）。</summary>
    (int Unwinds, int Catches, int Cleanups) UnwindStats { get; }
    void RaiseObject(ulong value, NativeSide side, CodeFunction function);
    bool TryExceptionHelper(RuntimeHelper helper, NativeSide side, CodeFunction function, Action back);
}

/// <summary>按映像架构与格式装配原生执行平台层、独立 ABI 分类器与未读输入提升器。</summary>
internal static class NativePlatformFactory
{
    /// <summary>
    /// 默认 NaN 的双精度位型；转成单精度时符号和静默位不变。ARM ARM 的 FPDefaultNaN（FPCR.DN = 0，Unicorn 与 Android 的默认值）是正号，
    /// x86 SSE 的 QNaN floating-point indefinite 是负号（Intel SDM 卷 1，4.8.3.7）。
    /// </summary>
    public static ulong DefaultNaN(Cpp2CS.Model.Architecture architecture) =>
        architecture == Cpp2CS.Model.Architecture.X64 ? 0xfff8000000000000 : 0x7ff8000000000000;

    public static INativePlatform CreatePlatform(ProgramFacts facts) => (facts.Model.Image.Architecture, facts.Model.Image.Format) switch
    {
        (Cpp2CS.Model.Architecture.Arm64, BinaryFormat.Elf64) => new Arm64NativePlatform(facts),
        (Cpp2CS.Model.Architecture.X64, BinaryFormat.Elf64) => new SysVX64NativePlatform(facts),
        (Cpp2CS.Model.Architecture.X64, BinaryFormat.Pe64) => new Win64NativePlatform(facts),
        var (m, f) => throw new NotSupportedException($"原生执行对照器暂不支持架构 {m}（格式 {f}）"),
    };

    public static INativeAbiClassifier CreateClassifier(ProgramFacts facts) => (facts.Model.Image.Architecture, facts.Model.Image.Format) switch
    {
        (Cpp2CS.Model.Architecture.Arm64, BinaryFormat.Elf64) => new Aapcs64Classifier(facts.Layouts),
        (Cpp2CS.Model.Architecture.X64, BinaryFormat.Elf64) => new SysVClassifier(facts.Layouts),
        (Cpp2CS.Model.Architecture.X64, BinaryFormat.Pe64) => new Win64Classifier(facts.Layouts),
        var (m, f) => throw new NotSupportedException($"独立 ABI 分类器暂不支持架构 {m}（格式 {f}）"),
    };
}

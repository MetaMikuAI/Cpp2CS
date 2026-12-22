using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Contracts;

/// <summary>C 原型实参或返回值的寄存器类别。</summary>
public enum CArgKind : byte { Void, Integer, Float }

/// <summary>窄于 32 位的标量整数（含 bool/char/窄枚举）实参或返回值的高位扩展约定。</summary>
public enum NarrowIntegerExtension : byte
{
    /// <summary>高位未定义，由接收方自行截断或按类型扩展。</summary>
    None,
    /// <summary>发送方按类型的有无符号将其扩展至 32 位，接收方可直接读取完整 32 位槽。</summary>
    ExtendedTo32,
}

/// <summary>调用约定契约：栈指针、实参与返回寄存器、保存与破坏寄存器、返回地址位置、红区、影子空间与窄整数扩展约定。</summary>
public sealed class CallingConvention
{
    public required Storage StackPointer { get; init; }
    public Storage? FramePointer { get; init; }
    /// <summary>用寄存器保存调用返回地址时指明物理来源；返回地址在栈上时为 null。</summary>
    public Storage? ReturnLink { get; init; }
    public bool ReturnAddressOnStack => ReturnLink is null;
    /// <summary>被调用者入口 SP 到第 0 个栈实参的字节偏移（返回地址在栈上时为指针宽度，否则为 0）。</summary>
    public int IncomingStackArgumentOffset(TargetDataLayout layout) => ReturnAddressOnStack ? layout.PointerSize : 0;
    /// <summary>对外调用点 SP 到被调方栈槽 0 的字节偏移：普通调用为 0，尾调用时栈顶保留本函数返回地址故等于入口偏移。有影子空间时栈实参的槽号从影子空间之后开始。</summary>
    public int CallStackArgumentOffset(TargetDataLayout layout, bool isTail) => isTail ? IncomingStackArgumentOffset(layout) : 0;
    /// <summary>对外调用点 SP 到被调方实际读取的栈实参区的字节偏移：再跳过影子空间，它只供被调方写入。</summary>
    public int CallStackReadOffset(TargetDataLayout layout, bool isTail) => CallStackArgumentOffset(layout, isTail) + ShadowSpaceSize;
    /// <summary>调用方在入口 SP 上方为本函数预留的私有影子/归位空间起点偏移（存在影子空间且返回地址在栈上时为指针宽度）。</summary>
    public int HomeSpaceStart(TargetDataLayout layout) => ShadowSpaceSize > 0 && ReturnAddressOnStack ? layout.PointerSize : 0;
    /// <summary>本函数私有的影子/归位空间字节区间 [Start, End)；不存在或不私有时为 null。</summary>
    public (long Start, long End)? PrivateHomeRange(TargetDataLayout layout) => PrivateHomeRange(layout.PointerSize);
    /// <summary>按指针字节宽计算本函数私有的影子/归位空间字节区间 [Start, End)；不存在或不私有时为 null。</summary>
    public (long Start, long End)? PrivateHomeRange(int pointerBytes)
    {
        if (!IncomingStackParametersPrivate || ShadowSpaceSize <= 0) return null;
        long start = ReturnAddressOnStack ? pointerBytes : 0;
        return (start, start + ShadowSpaceSize);
    }
    /// <summary>调用方为本次调用在入口栈实参区分配的槽位是否归被调方私有（地址未逃逸前不被外部指针别名）。</summary>
    public bool IncomingStackParametersPrivate { get; init; }
    /// <summary>按值传递的大结构体经隐藏副本地址传入时，该副本是否归被调方私有（地址未逃逸前不被外部指针别名）。</summary>
    public bool ByValueCopyPrivate { get; init; }
    /// <summary>栈指针下方的红区字节数（如 SysV x86_64 为 128，其余为 0）。</summary>
    public int RedZoneSize { get; init; }
    /// <summary>调用方在栈上为寄存器实参预留的影子空间字节数（如 Win64 为 32，其余为 0）。</summary>
    public int ShadowSpaceSize { get; init; }
    /// <summary>整数与浮点实参是否共享位置序号（Win64 为 true，AAPCS64/SysV 为 false）。</summary>
    public bool PositionalSlots { get; init; }
    /// <summary>窄于 32 位的整数实参高位是否由调用方按有无符号扩展至 32 位。</summary>
    public NarrowIntegerExtension NarrowArgumentExtension { get; init; } = NarrowIntegerExtension.None;
    /// <summary>窄于 32 位的整数返回值高位是否由被调用方按有无符号扩展至 32 位。</summary>
    public NarrowIntegerExtension NarrowReturnExtension { get; init; } = NarrowIntegerExtension.None;
    /// <summary>经隐藏指针传递大结构返回缓冲区（sret）时，被调用方是否同时在首个整数结果寄存器返回该缓冲区指针（Win64 为 true，AAPCS64 为 false）。</summary>
    public bool ResultBufferReturnedInIntegerResult { get; init; }
    /// <summary>被调用者在所有出口完整保留的通用寄存器。</summary>
    public IReadOnlyList<Storage> PreservedIntegers { get; init; } = [];
    /// <summary>被调用者在所有出口完整保留的向量寄存器（如 Win64 的 XMM6–XMM15）。</summary>
    public IReadOnlyList<Storage> PreservedVectors { get; init; } = [];
    public required Storage[] IntegerArguments { get; init; }
    public required Storage[] FloatArguments { get; init; }
    /// <summary>实例方法未绑定接收者的位置；没有统一约定时为 null。</summary>
    public AbiPiece? UnboundReceiver { get; init; }
    /// <summary>大结构返回值的专用地址寄存器（无专用寄存器而走首个整数参数时为 null）。</summary>
    public Storage? IndirectResult { get; init; }
    public required Storage[] IntegerResults { get; init; }
    public required Storage[] FloatResults { get; init; }
    /// <summary>调用后整体失效的存储单元。</summary>
    public required Storage[] Clobbered { get; init; }
    /// <summary>调用后仅低 64 位保留的向量寄存器。</summary>
    public Storage[] LowHalfPreserved { get; init; } = [];

    private IReadOnlyList<Storage>? generalRegisters;

    /// <summary>调用约定涉及的通用寄存器：汇总实参/结果/间接结果/破坏/保留寄存器及帧指针、返回链接，排除栈指针，去重并按编号升序。</summary>
    public IReadOnlyList<Storage> GeneralRegisters => generalRegisters ??= CollectGeneralRegisters();

    private IReadOnlyList<Storage> CollectGeneralRegisters()
    {
        var indices = new SortedSet<int>();
        void Add(Storage register)
        {
            if (register.Bank == Bank.Gpr && register != StackPointer) indices.Add(register.Index);
        }
        foreach (var register in IntegerArguments) Add(register);
        foreach (var register in IntegerResults) Add(register);
        if (IndirectResult is { } indirect) Add(indirect);
        foreach (var register in Clobbered) Add(register);
        foreach (var register in PreservedIntegers) Add(register);
        if (FramePointer is { } frame) Add(frame);
        if (ReturnLink is { } link) Add(link);
        return indices.Select(Storage.Gpr).ToArray();
    }

    /// <summary>按 C 原型将纯整数/指针 helper 原型换算为寄存器签名（超出寄存器槽的参数经栈传递，不在寄存器读集中）。</summary>
    public CallSignature PrototypeSignature(HelperPrototype prototype)
    {
        var count = Math.Min(prototype.ParameterCount, IntegerArguments.Length);
        var reads = new Storage[count];
        for (var i = 0; i < count; i++) reads[i] = IntegerArguments[i];
        Storage[] results = prototype.ReturnsValue ? [IntegerResults[0]] : [];
        return new(reads, results, prototype.Evidence) { HelperPrototype = prototype };
    }

    /// <summary>按 C 原型的实参与返回类别换算寄存器签名（支持分槽与按位置共享槽两种 ABI；超出寄存器槽的参数经栈传递）。</summary>
    public CallSignature CCallSignature(ReadOnlySpan<CArgKind> parameters, CArgKind returnKind, string source)
    {
        var reads = new List<Storage>(parameters.Length);
        int gpr = 0, vec = 0;
        for (var i = 0; i < parameters.Length; i++)
        {
            if (PositionalSlots)
            {
                if (parameters[i] == CArgKind.Float)
                {
                    if (i < FloatArguments.Length) reads.Add(FloatArguments[i]);
                }
                else if (i < IntegerArguments.Length)
                {
                    reads.Add(IntegerArguments[i]);
                }
            }
            else if (parameters[i] == CArgKind.Float)
            {
                if (vec < FloatArguments.Length) reads.Add(FloatArguments[vec++]);
            }
            else if (gpr < IntegerArguments.Length)
            {
                reads.Add(IntegerArguments[gpr++]);
            }
        }
        Storage[] results = returnKind switch
        {
            CArgKind.Integer => [IntegerResults[0]],
            CArgKind.Float => [FloatResults[0]],
            _ => [],
        };
        return new(reads.ToArray(), results, source);
    }

    /// <summary>按 C 原型换算 libm 数学导入函数的寄存器签名。</summary>
    public CallSignature MathCallSignature(MathImportSignature signature)
    {
        var args = new CArgKind[signature.Parameters.Length];
        for (var i = 0; i < args.Length; i++)
            args[i] = signature.IsInteger(i) ? CArgKind.Integer : CArgKind.Float;
        return CCallSignature(args, CArgKind.Float, "libm");
    }
}

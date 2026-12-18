using System.Text;
using Cpp2CS.Ir;

namespace Cpp2CS.Contracts;

/// <summary>异常处理入口处运行时交付的寄存器：异常对象存储与可选的 selector 存储。</summary>
public sealed record ExceptionEntryAbi(Storage ExceptionRegister, Storage? SelectorRegister);

/// <summary>平台异常合同：入口交付寄存器、异常区域、selector 取值、辅助调用角色与包装类型识别。</summary>
public interface IExceptionContract
{
    ExceptionEntryAbi EntryAbi { get; }
    ExceptionRegion[] RegionsOf(CodeFunction function) => function.ExceptionRegions;
    bool HasExceptions(CodeFunction function) => function.HasExceptionRegions;
    long SelectorFilterAt(CodeFunction function, ulong landingPad);
    string? UnsupportedReason(CodeFunction function) => null;
    ExceptionCallRole ClassifyCall(RuntimeHelper? helper) => ExceptionCallRole.None;
    ExceptionCallRole ClassifyImport(string? importName) => ExceptionCallRole.None;
    bool IsWrapperTypeInfo(ImageDocument image, ulong address) => false;
}

/// <summary>标准异常合同：接收入口 ABI 与各查询委托，未提供的查询采用平台无关的默认实现。</summary>
public sealed class StandardExceptionContract(
    ExceptionEntryAbi entryAbi,
    Func<CodeFunction, ulong, long>? selectorFilter = null,
    Func<CodeFunction, string?>? unsupportedReason = null,
    Func<RuntimeHelper?, ExceptionCallRole>? classifyCall = null,
    Func<string?, ExceptionCallRole>? classifyImport = null,
    Func<ImageDocument, ulong, bool>? isWrapperTypeInfo = null,
    Func<CodeFunction, ExceptionRegion[]>? regionsOf = null,
    Func<CodeFunction, bool>? hasExceptions = null) : IExceptionContract
{
    public ExceptionEntryAbi EntryAbi { get; } = entryAbi;

    public ExceptionRegion[] RegionsOf(CodeFunction function) => regionsOf?.Invoke(function) ?? function.ExceptionRegions;

    public bool HasExceptions(CodeFunction function) => hasExceptions?.Invoke(function) ?? function.HasExceptionRegions;

    public long SelectorFilterAt(CodeFunction function, ulong landingPad) =>
        selectorFilter is { } filter ? filter(function, landingPad)
        : RegionsOf(function).Where(r => r.LandingPad == landingPad).SelectMany(r => r.Actions)
            .FirstOrDefault(a => a.Kind == "typed-catch")?.Filter ?? 0;

    public string? UnsupportedReason(CodeFunction function) => unsupportedReason?.Invoke(function);
    public ExceptionCallRole ClassifyCall(RuntimeHelper? helper) => classifyCall?.Invoke(helper) ?? ExceptionCallRole.None;
    public ExceptionCallRole ClassifyImport(string? importName) => classifyImport?.Invoke(importName) ?? ExceptionCallRole.None;
    public bool IsWrapperTypeInfo(ImageDocument image, ulong address) => isWrapperTypeInfo?.Invoke(image, address) ?? false;
}

/// <summary>Itanium C++ ABI 的 RTTI 类型名：类型信息对象 +8 处的指针指向以 0 结尾的 UTF-8 名称。</summary>
public static class ItaniumRttiName
{
    public static string? Read(ImageDocument image, ulong type)
    {
        if (image.Resolve(type).AvailableBytes < 16 || image.ReadPointer(type + 8) is not { } name) return null;
        var bytes = image.ReadUpTo(name, 256);
        var end = bytes.IndexOf((byte)0);
        return end < 0 ? null : Encoding.UTF8.GetString(bytes[..end]);
    }
}

/// <summary>前端声明的异常运行时调用身份（不按指令形状或符号名在高层判断）。</summary>
public enum ExceptionCallRole : byte
{
    None,
    /// <summary>进入捕获处理体，返回异常包装对象指针。</summary>
    BeginCatch,
    /// <summary>结束当前捕获处理体（无实参）。</summary>
    EndCatch,
    /// <summary>清理完成后继续向外展开（实参 0 为异常展开对象）。</summary>
    ResumeUnwind,
    /// <summary>异常不可恢复时终止进程（如 noexcept 中再次抛出）。</summary>
    Terminate,
    /// <summary>无实参原样再抛当前活动异常。</summary>
    RethrowActive,
    /// <summary>携带托管异常对象的再抛辅助函数（不重置堆栈）。</summary>
    RethrowManaged,
    /// <summary>分配异常包装对象（实参 0 为字节数）。</summary>
    AllocateWrapper,
    /// <summary>抛出异常包装对象（实参 0 为包装指针，1 为类型信息，2 为析构函数）。</summary>
    ThrowWrapper,
}

/// <summary>归一后的处理入口种类：捕获入口交付被接住的托管异常对象，清理入口不交付值。</summary>
public enum HandlerEntryKind : byte { Catch, Cleanup }

/// <summary>归一后的处理体四种显式出口。</summary>
public enum HandlerExitKind : byte
{
    /// <summary>接住以后回到正常流（跳到目标块或正常返回/尾调用）。</summary>
    Normal,
    /// <summary>把接住的同一个托管异常对象原样再抛。</summary>
    RethrowSame,
    /// <summary>清理完继续向外展开。</summary>
    ContinueUnwind,
    /// <summary>抛一个新对象或已保存的托管异常对象（普通抛出/托管再抛调用）。</summary>
    ThrowNew,
}

/// <summary>处理体的一处显式出口。</summary>
public sealed record NormalizedHandlerExit(ulong BlockAddress, ulong StatementAddress, HandlerExitKind Kind, ulong? TargetBlock = null);

/// <summary>归一后的单个异常处理入口及其保护块、入口交付值与处理体出口。</summary>
public sealed record NormalizedHandler(
    ulong EntryBlock,
    HandlerEntryKind Kind,
    Variable? CaughtException,
    ulong[] ProtectedBlocks,
    ulong[] ProtectedCallSites,
    NormalizedHandlerExit[] Exits);

/// <summary>函数级异常归一结果状态。</summary>
public enum ExceptionNormalizationStatus : byte { None, Succeeded, Failed }

/// <summary>异常归一失败的分类原因（供全库统计与内核按因留洞）。</summary>
public enum ExceptionFailureKind : byte
{
    None,
    /// <summary>当前前端尚未接入的异常表格式。</summary>
    UnsupportedFormat,
    /// <summary>全映像异常事实未成立，禁止消去非托管异常代码。</summary>
    FactsNotProven,
    /// <summary>异常表含负 action（exception specification）。</summary>
    NegativeAction,
    /// <summary>存在未识别或无法归一的异常辅助函数、selector 分派或包装对象用法。</summary>
    UnrecognizedHelper,
    /// <summary>控制流不变式不成立（异常边不只从调用出发或该调用未结束所在块）。</summary>
    InvariantViolated,
    /// <summary>异常处理体中存在未展开的无登记入口直接调用（闭包等）。</summary>
    ClosureNotInlined,
    /// <summary>其他未能归一的异常形态。</summary>
    Other,
}

/// <summary>非托管异常代码消去统计与清理副本可达标志。</summary>
public sealed record ExceptionNormalizationStats(
    int EliminatedNonWrapperBranches,
    int EliminatedUnmanagedCleanups,
    int EliminatedTerminatePads,
    int EliminatedEndCatches,
    int TranslatedRethrows,
    int TranslatedContinueUnwinds,
    int TranslatedThrowManaged,
    bool HasReachableCleanupCopy)
{
    public static readonly ExceptionNormalizationStats Empty = new(0, 0, 0, 0, 0, 0, 0, false);
}

/// <summary>前端交付给内核的平台无关归一异常形状。内核不看 selector、落地块或寄存器。</summary>
public sealed record NormalizedExceptions(
    ExceptionNormalizationStatus Status,
    ExceptionFailureKind FailureKind,
    string? FailureReason,
    NormalizedHandler[] Handlers,
    ExceptionNormalizationStats Stats)
{
    public bool Succeeded => Status == ExceptionNormalizationStatus.Succeeded;
}

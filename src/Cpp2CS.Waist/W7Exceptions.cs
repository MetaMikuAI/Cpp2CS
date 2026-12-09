using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Waist;

/// <summary>异常处理入口处运行时交付的寄存器：异常对象存储与可选的 selector 存储。</summary>
public sealed record ExceptionEntryAbi(Storage ExceptionRegister, Storage? SelectorRegister);

/// <summary>W7 异常区域契约：受保护区间到处理入口的映射、处理入口异常对象所在存储。</summary>
public interface IExceptionContract
{
    ExceptionEntryAbi EntryAbi { get; }
    ExceptionRegion[] RegionsOf(CodeFunction function) => function.ExceptionRegions;
}

/// <summary>基于 <see cref="CodeFunction.ExceptionRegions"/> 的标准异常契约实现。</summary>
public sealed class StandardExceptionContract(ExceptionEntryAbi entryAbi) : IExceptionContract
{
    public ExceptionEntryAbi EntryAbi { get; } = entryAbi;
}

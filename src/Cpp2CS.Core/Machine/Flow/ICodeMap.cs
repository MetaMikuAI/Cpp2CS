using Cpp2CS.Image;

namespace Cpp2CS.Machine.Flow;

/// <summary>机器层查询代码范围、指令字与代码区域所需的事实接口。</summary>
public interface ICodeMap
{
    ImageDocument Image { get; }
    CodeFunction? At(ulong address);
    uint? Word(ulong pc);
    CodeRegion RegionOf(ulong address);
}

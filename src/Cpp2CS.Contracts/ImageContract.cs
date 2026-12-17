using Cpp2CS.Image;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Contracts;

/// <summary>映像契约：节表、地址解析、已应用重定位、导出表、指针宽度与只读常量读取。</summary>
public interface IImageContract
{
    ImageDocument Image { get; }
    TargetDataLayout DataLayout { get; }
    RuntimeStructLayout RuntimeLayout { get; }
    int PointerSize => DataLayout.PointerSize;
    int PointerBits => DataLayout.PointerBits;
    ulong PreferredBase => Image.PreferredBase;

    /// <summary>常量内存 address 处 width 位的值（含只经重定位写入的只读指针槽）；非常量内存返回 null。</summary>
    ulong? ConstantAt(ulong address, int width);
}

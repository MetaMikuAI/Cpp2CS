using Cpp2CS.Image;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Waist;

/// <summary>W1 映像契约：节表、地址解析、已应用重定位、导出表、指针宽度与只读常量读取。</summary>
public interface IImageContract
{
    ImageDocument Image { get; }
    TargetDataLayout DataLayout { get; }
    RuntimeStructLayout RuntimeLayout { get; }
    int PointerSize => DataLayout.PointerSize;
    int PointerBits => DataLayout.PointerBits;
    ulong PreferredBase => Image.PreferredBase;

    /// <summary>常量内存 address 处 width 位的值（含只读重定位槽，如 RELRO GOT）；非常量内存返回 null。</summary>
    ulong? ConstantAt(ulong address, int width);
}

/// <summary>基于 <see cref="ImageDocument"/> 的标准映像视图实现。</summary>
public sealed class ImageView : IImageContract
{
    private readonly ImageSection? got;

    public ImageView(ImageDocument image, RuntimeStructLayout? runtimeLayout = null, string versionSeries = "2022.3")
    {
        Image = image;
        DataLayout = TargetDataLayout.For(image);
        RuntimeLayout = runtimeLayout ?? RuntimeLayoutTable.Get(DataLayout, versionSeries);
        got = image.Section(".got");
    }

    public ImageDocument Image { get; }
    public TargetDataLayout DataLayout { get; }
    public RuntimeStructLayout RuntimeLayout { get; }

    public ulong? ConstantAt(ulong address, int width)
    {
        if (got is not null && got.Contains(address))
            return width == DataLayout.PointerBits ? Image.FixedReadOnlyPointer(address) : null;
        return Image.ReadConstantBits(address, width);
    }
}

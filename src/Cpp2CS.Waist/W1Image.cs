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

    /// <summary>常量内存 address 处 width 位的值（含只经重定位写入的只读指针槽）；非常量内存返回 null。</summary>
    ulong? ConstantAt(ulong address, int width);

    /// <summary>判断地址是否为初值为零、可写且无加载器指针重定位的单字节全局守卫存储。</summary>
    bool IsZeroInitializedGuardByte(ulong address);

    /// <summary>判断地址在符号表中是否声明为指定入口方法的独占初始化守卫标志。</summary>
    bool HasMethodGuardSymbol(ulong address, ulong entry);
}

/// <summary>基于 <see cref="ImageDocument"/> 的标准映像视图实现。</summary>
public sealed class ImageView : IImageContract
{
    public ImageView(ImageDocument image, RuntimeStructLayout? runtimeLayout = null, string versionSeries = "2022.3")
    {
        Image = image;
        DataLayout = TargetDataLayout.For(image);
        RuntimeLayout = runtimeLayout ?? RuntimeLayoutTable.Get(DataLayout, versionSeries);
    }

    public ImageDocument Image { get; }
    public TargetDataLayout DataLayout { get; }
    public RuntimeStructLayout RuntimeLayout { get; }

    public ulong? ConstantAt(ulong address, int width)
    {
        if (Image.IsReadOnlyRelocatedPointerSlot(address))
            return width == DataLayout.PointerBits ? Image.FixedReadOnlyPointer(address) : null;
        return Image.ReadConstantBits(address, width);
    }

    public bool IsZeroInitializedGuardByte(ulong address) => Image.IsZeroInitializedGuardByte(address);

    public bool HasMethodGuardSymbol(ulong address, ulong entry) =>
        Image.MethodGuardSymbols.TryGetValue(address, out var decl) && decl.Entry == entry;
}

using System.Text;
using Cpp2CS.Image;

namespace Cpp2CS.Facts;

/// <summary>只读映像中的 C 字符串读取：目标必须在只读数据节（.rodata / .rdata）内，且为以 0 结尾的可打印 ASCII。</summary>
public static class ImageStrings
{
    public static string? CString(ImageDocument image, ulong address)
    {
        var section = image.SectionAt(address);
        if (section is null || section.Writable || section.Executable || section.Name is not (".rodata" or ".rdata")) return null;
        var bytes = image.ReadUpTo(address, 512);
        var end = bytes.IndexOf((byte)0);
        if (end <= 0) return null;
        foreach (var b in bytes[..end]) if (b < 0x20 || b > 0x7e) return null;
        return Encoding.ASCII.GetString(bytes[..end]);
    }
}

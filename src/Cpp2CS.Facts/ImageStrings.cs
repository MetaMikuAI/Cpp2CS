using System.Text;
using Cpp2CS.Image;

namespace Cpp2CS.Facts;

/// <summary>只读映像中的 C 字符串读取：目标必须在只读数据节（.rodata / .rdata）内，且为以 0 结尾的可打印 ASCII。</summary>
public static class ImageStrings
{
    private static ReadOnlySpan<byte> Bytes(ImageDocument image, ulong address)
    {
        var section = image.SectionAt(address);
        return section is null || section.Writable || section.Executable || section.Name is not (".rodata" or ".rdata") ? default : image.ReadUpTo(address, 512);
    }

    /// <summary>以零结尾的 UTF-16 字符串，内容都是可见的 ASCII 字符。</summary>
    public static string? WideString(ImageDocument image, ulong address)
    {
        var bytes = Bytes(image, address);
        var text = new StringBuilder();
        for (var i = 0; i + 1 < bytes.Length; i += 2)
        {
            if (bytes[i + 1] != 0 || bytes[i] is not 0 and (< 0x20 or > 0x7e)) return null;
            if (bytes[i] == 0) return text.Length == 0 ? null : text.ToString();
            text.Append((char)bytes[i]);
        }
        return null;
    }

    public static string? CString(ImageDocument image, ulong address)
    {
        var bytes = Bytes(image, address);
        var end = bytes.IndexOf((byte)0);
        if (end <= 0) return null;
        foreach (var b in bytes[..end]) if (b < 0x20 || b > 0x7e) return null;
        return Encoding.ASCII.GetString(bytes[..end]);
    }
}

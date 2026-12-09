using System.Buffers.Binary;
using System.Security.Cryptography;

namespace Cpp2CS.Image;

/// <summary>具名参考正文中一个已绑定的四字节重定位字段；掩码保留操作码、寄存器等不参与重定位的位。</summary>
public readonly record struct ReferenceField(int Offset, uint Keep = 0)
{
    public static implicit operator ReferenceField(int offset) => new(offset);
}

public static class NativeReferenceBody
{
    public static bool Matches(ImageDocument image, ulong entry, int length, ReadOnlySpan<ReferenceField> fields, string expected)
    {
        var bytes = image.ReadUpTo(entry, length).ToArray();
        if (bytes.Length != length) return false;
        foreach (var field in fields)
        {
            if (field.Offset < 0 || field.Offset > length - sizeof(uint)) return false;
            var word = bytes.AsSpan(field.Offset, sizeof(uint));
            BinaryPrimitives.WriteUInt32LittleEndian(word, BinaryPrimitives.ReadUInt32LittleEndian(word) & field.Keep);
        }
        return Convert.ToHexString(SHA256.HashData(bytes)) == expected;
    }
}

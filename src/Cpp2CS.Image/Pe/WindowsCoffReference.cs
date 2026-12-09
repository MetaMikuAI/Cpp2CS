using System.Buffers.Binary;

namespace Cpp2CS.Image;

/// <summary>比较展开表给出的完整只读代码与独立 COFF 成员，重定位目标由调用者按符号分别绑定。</summary>
internal static class WindowsCoffReference
{
    internal static bool Matches(ImageDocument image, FunctionTable functions, ulong entry, int length, ReadOnlySpan<ReferenceField> relocations, string expected)
    {
        if (functions.Locate(entry) is not { } hit || hit.Root.Start != entry || hit.Range.Size != (ulong)length
            || hit.Root.Fragments.Length != 0 || image.SectionAt(entry) is not { Executable: true } section
            || (section.Flags & 1) != 0) return false;
        return HashMatches(image, entry, length, relocations, expected);
    }

    internal static bool HashMatches(ImageDocument image, ulong entry, int length, ReadOnlySpan<ReferenceField> relocations, string expected)
        => NativeReferenceBody.Matches(image, entry, length, relocations, expected);

    internal static ulong Relative(ImageDocument image, ulong field) =>
        Relative(field, image.Read(field, 4));

    internal static ulong Relative(ulong field, ReadOnlySpan<byte> data) =>
        unchecked(field + 4 + (ulong)(long)BinaryPrimitives.ReadInt32LittleEndian(data));
}

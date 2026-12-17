using Cpp2CS.Image;

namespace Cpp2CS.Judge.Execution;

/// <summary>代码引用读取不可变重定位字时取得的指针（与对照器逐项核对的只读数据读取一致）。</summary>
internal static class CodeRefImageExtensions
{
    public static ulong? LoadedPointer(this CodeRef reference, ImageDocument image)
    {
        if (reference.Kind != RefKind.Load || reference.Size != 8) return null;
        var address = reference.Target;
        if (address % 8 != 0) return null;
        if (image.RelocatedPointer(address) is not { } pointer) return null;
        if (image.SymbolSlots.ContainsKey(address) || image.Imports.ContainsKey(address)) return null;
        var mapping = image.Resolve(address);
        if (mapping.Kind != AddressKind.FileBacked || mapping.AvailableBytes < 8) return null;
        var section = image.SectionAt(address);
        if (section is null || section.Executable || section.Size - (address - section.Address) < 8) return null;
        var relro = image.RelroRanges.Any(r => r.Size > 0 && address >= r.Address && address - r.Address < r.Size
            && 8 <= r.Size - (address - r.Address));
        if (!relro && (section.Flags & 1) != 0) return null;
        return pointer;
    }
}

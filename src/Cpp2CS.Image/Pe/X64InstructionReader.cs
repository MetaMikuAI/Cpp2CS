using Iced.Intel;

namespace Cpp2CS.Image;

/// <summary>读取完整落在可执行文件映射和调用方给定的物理边界内的一条 x64 指令。</summary>
internal static class X64InstructionReader
{
    internal static bool Read(ImageDocument image, ulong pc, ulong end, out Instruction instruction, bool allowSegmentOverride = false)
    {
        instruction = default;
        if (pc >= end || image.Resolve(pc) is not { Kind: AddressKind.FileBacked, Range.Executable: true } mapping) return false;
        var count = (int)Math.Min(15UL, Math.Min(end - pc, mapping.AvailableBytes));
        Decoder.Create(64, image.Read(pc, count).ToArray(), pc).Decode(out instruction);
        return !instruction.IsInvalid && (instruction.SegmentPrefix == Register.None || allowSegmentOverride);
    }
}

using Cpp2CS.Image;

namespace Cpp2CS.Model;

/// <summary>由已验证的映像格式确定的 IL2CPP 目标数据布局。对象头依次保存类指针和监视器指针。</summary>
public sealed class TargetDataLayout
{
    public const int ObjectHeaderPointers = 2;
    public static readonly TargetDataLayout ElfArm64 = new(InstructionSet.Arm64, TargetAbi.Itanium, sizeof(ulong));
    public static readonly TargetDataLayout ElfX64 = new(InstructionSet.X64, TargetAbi.Itanium, sizeof(ulong));
    public static readonly TargetDataLayout PeX64 = new(InstructionSet.X64, TargetAbi.Msvc, sizeof(ulong));

    private TargetDataLayout(InstructionSet instructionSet, TargetAbi targetAbi, int pointerSize) =>
        (InstructionSet, TargetAbi, PointerSize) = (instructionSet, targetAbi, pointerSize);

    public static TargetDataLayout For(InstructionSet instructionSet, TargetAbi targetAbi) => (instructionSet, targetAbi) switch
    {
        (InstructionSet.Arm64, TargetAbi.Itanium) => ElfArm64,
        (InstructionSet.X64, TargetAbi.Itanium) => ElfX64,
        (InstructionSet.X64, TargetAbi.Msvc) => PeX64,
        _ => throw new NotSupportedException($"不支持的目标组合：{instructionSet}/{targetAbi}"),
    };

    public static TargetDataLayout For(ImageDocument image) => For(image.InstructionSet, image.TargetAbi);

    public InstructionSet InstructionSet { get; }
    public TargetAbi TargetAbi { get; }
    public int PointerSize { get; }
    public int ObjectHeaderSize => ObjectHeaderPointers * PointerSize;
    public int PointerBits => PointerSize * 8;
    public ulong PointerSlotStart(ulong address) => address - address % (ulong)PointerSize;

    // Il2CppArray 在对象头后依次保存 bounds 指针和本机宽度的元素数，随后是按 8 字节对齐的数据区。
    public int ArrayBoundsOffset => ObjectHeaderSize;
    public int ArrayLengthOffset => ArrayBoundsOffset + PointerSize;
    public int ArrayDataOffset => (ArrayLengthOffset + PointerSize + 7) & ~7;
    public int ArrayBoundSize => 2 * PointerSize;
    public bool IsArrayCountWidth(int width) => width == 32 || width == PointerBits;
    public bool IsArrayLength(long offset, int width) => offset == ArrayLengthOffset && IsArrayCountWidth(width);

    public int StringLengthOffset => ObjectHeaderSize;
    public bool IsStringLength(long offset, int width) => offset == StringLengthOffset && width == sizeof(int) * 8;
    public int StringCharsOffset => StringLengthOffset + sizeof(int);
}

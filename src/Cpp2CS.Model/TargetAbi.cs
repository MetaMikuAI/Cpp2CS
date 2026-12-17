using Cpp2CS.Image;

namespace Cpp2CS.Model;

/// <summary>目标平台的 C++ ABI：Itanium（LP64，Android ARM64 与 x86_64）或 MSVC（LLP64，Windows x64）。</summary>
public enum TargetAbi { Itanium, Msvc }

/// <summary>由已验证的映像格式确定的 IL2CPP 目标数据布局。对象头依次保存类指针和监视器指针。</summary>
public sealed class TargetDataLayout
{
    public const int ObjectHeaderPointers = 2;
    public static readonly TargetDataLayout ElfArm64 = new(Architecture.Arm64, TargetAbi.Itanium, sizeof(ulong));
    public static readonly TargetDataLayout ElfX64 = new(Architecture.X64, TargetAbi.Itanium, sizeof(ulong));
    public static readonly TargetDataLayout PeX64 = new(Architecture.X64, TargetAbi.Msvc, sizeof(ulong));

    private TargetDataLayout(Architecture architecture, TargetAbi targetAbi, int pointerSize) =>
        (Architecture, TargetAbi, PointerSize) = (architecture, targetAbi, pointerSize);

    public static TargetDataLayout For(Architecture architecture, TargetAbi targetAbi) => (architecture, targetAbi) switch
    {
        (Architecture.Arm64, TargetAbi.Itanium) => ElfArm64,
        (Architecture.X64, TargetAbi.Itanium) => ElfX64,
        (Architecture.X64, TargetAbi.Msvc) => PeX64,
        _ => throw new NotSupportedException($"不支持的目标组合：{architecture}/{targetAbi}"),
    };

    public static TargetDataLayout For(ImageDocument image) => (image.Format, image.Architecture) switch
    {
        (BinaryFormat.Elf64, Architecture.Arm64) => ElfArm64,
        (BinaryFormat.Elf64, Architecture.X64) => ElfX64,
        (BinaryFormat.Pe64, Architecture.X64) => PeX64,
        _ => throw new NotSupportedException($"不支持的映像格式与架构组合：{image.Format}/{image.Architecture}"),
    };

    public Architecture Architecture { get; }
    public TargetAbi TargetAbi { get; }
    /// <summary>目标字节序是否为小端（ARM64 与 x86_64/Win64 均为小端）。</summary>
    public bool IsLittleEndian => true;
    /// <summary>派生类实例字段是否复用基类的尾部对齐填充（Itanium C++ ABI 为 true，MSVC C++ ABI 为 false）。</summary>
    public bool ReusesBaseTailPadding => TargetAbi == Cpp2CS.Model.TargetAbi.Itanium;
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

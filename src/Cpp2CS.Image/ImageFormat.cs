namespace Cpp2CS.Image;

/// <summary>原生映像容器格式。</summary>
public enum BinaryFormat { Elf64, Pe64 }

/// <summary>指令集架构。</summary>
public enum InstructionSet { Arm64, X64 }

/// <summary>目标 C++ / 运行时 ABI。</summary>
public enum TargetAbi { Itanium, Msvc }

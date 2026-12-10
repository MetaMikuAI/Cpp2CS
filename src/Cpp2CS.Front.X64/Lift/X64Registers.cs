using Cpp2CS.Ir;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// x64 架构寄存器的单一编号表（设计图纸 5.2）：
/// Bank.Gpr 0–15 依次对应 rax–r15（与硬件编码一致）；Bank.Vec 0–15 依次对应 xmm0–xmm15。
/// ymm/zmm/xmm16–31/x87/mmx 等超出模型范围的寄存器返回 null，由提升器写出 Opaque。
/// </summary>
public static class X64Registers
{
    public const int Rax = 0;
    public const int Rcx = 1;
    public const int Rdx = 2;
    public const int Rbx = 3;
    public const int Rsp = 4;
    public const int Rbp = 5;
    public const int Rsi = 6;
    public const int Rdi = 7;
    public const int R8 = 8;
    public const int R9 = 9;
    public const int R10 = 10;
    public const int R11 = 11;
    public const int R12 = 12;
    public const int R13 = 13;
    public const int R14 = 14;
    public const int R15 = 15;

    public static readonly Storage GprRax = Storage.Gpr(Rax);
    public static readonly Storage GprRcx = Storage.Gpr(Rcx);
    public static readonly Storage GprRdx = Storage.Gpr(Rdx);
    public static readonly Storage GprRbx = Storage.Gpr(Rbx);
    public static readonly Storage GprRsp = Storage.Gpr(Rsp);
    public static readonly Storage GprRbp = Storage.Gpr(Rbp);
    public static readonly Storage GprRsi = Storage.Gpr(Rsi);
    public static readonly Storage GprRdi = Storage.Gpr(Rdi);

    /// <summary>单个架构寄存器视图在底层完整存储槽上的位切片描述。</summary>
    public readonly record struct RegisterSlice(Storage Slot, int BitOffset, int BitWidth, bool ZeroExtendsFullGpr);

    /// <summary>将 Iced 寄存器映射到统一 IR 存储切片；不受支持（如 YMM/ZMM/XMM16+）返回 null。</summary>
    public static RegisterSlice? TryMap(Register register) => register switch
    {
        // 64 位通用寄存器（Bank.Gpr 0–15）
        Register.RAX => new(Storage.Gpr(Rax), 0, 64, false),
        Register.RCX => new(Storage.Gpr(Rcx), 0, 64, false),
        Register.RDX => new(Storage.Gpr(Rdx), 0, 64, false),
        Register.RBX => new(Storage.Gpr(Rbx), 0, 64, false),
        Register.RSP => new(Storage.Gpr(Rsp), 0, 64, false),
        Register.RBP => new(Storage.Gpr(Rbp), 0, 64, false),
        Register.RSI => new(Storage.Gpr(Rsi), 0, 64, false),
        Register.RDI => new(Storage.Gpr(Rdi), 0, 64, false),
        Register.R8 => new(Storage.Gpr(R8), 0, 64, false),
        Register.R9 => new(Storage.Gpr(R9), 0, 64, false),
        Register.R10 => new(Storage.Gpr(R10), 0, 64, false),
        Register.R11 => new(Storage.Gpr(R11), 0, 64, false),
        Register.R12 => new(Storage.Gpr(R12), 0, 64, false),
        Register.R13 => new(Storage.Gpr(R13), 0, 64, false),
        Register.R14 => new(Storage.Gpr(R14), 0, 64, false),
        Register.R15 => new(Storage.Gpr(R15), 0, 64, false),

        // 32 位通用寄存器（写入自动零扩展到完整 64 位）
        Register.EAX => new(Storage.Gpr(Rax), 0, 32, true),
        Register.ECX => new(Storage.Gpr(Rcx), 0, 32, true),
        Register.EDX => new(Storage.Gpr(Rdx), 0, 32, true),
        Register.EBX => new(Storage.Gpr(Rbx), 0, 32, true),
        Register.ESP => new(Storage.Gpr(Rsp), 0, 32, true),
        Register.EBP => new(Storage.Gpr(Rbp), 0, 32, true),
        Register.ESI => new(Storage.Gpr(Rsi), 0, 32, true),
        Register.EDI => new(Storage.Gpr(Rdi), 0, 32, true),
        Register.R8D => new(Storage.Gpr(R8), 0, 32, true),
        Register.R9D => new(Storage.Gpr(R9), 0, 32, true),
        Register.R10D => new(Storage.Gpr(R10), 0, 32, true),
        Register.R11D => new(Storage.Gpr(R11), 0, 32, true),
        Register.R12D => new(Storage.Gpr(R12), 0, 32, true),
        Register.R13D => new(Storage.Gpr(R13), 0, 32, true),
        Register.R14D => new(Storage.Gpr(R14), 0, 32, true),
        Register.R15D => new(Storage.Gpr(R15), 0, 32, true),

        // 16 位通用寄存器（写入保持高 48 位不变）
        Register.AX => new(Storage.Gpr(Rax), 0, 16, false),
        Register.CX => new(Storage.Gpr(Rcx), 0, 16, false),
        Register.DX => new(Storage.Gpr(Rdx), 0, 16, false),
        Register.BX => new(Storage.Gpr(Rbx), 0, 16, false),
        Register.SP => new(Storage.Gpr(Rsp), 0, 16, false),
        Register.BP => new(Storage.Gpr(Rbp), 0, 16, false),
        Register.SI => new(Storage.Gpr(Rsi), 0, 16, false),
        Register.DI => new(Storage.Gpr(Rdi), 0, 16, false),
        Register.R8W => new(Storage.Gpr(R8), 0, 16, false),
        Register.R9W => new(Storage.Gpr(R9), 0, 16, false),
        Register.R10W => new(Storage.Gpr(R10), 0, 16, false),
        Register.R11W => new(Storage.Gpr(R11), 0, 16, false),
        Register.R12W => new(Storage.Gpr(R12), 0, 16, false),
        Register.R13W => new(Storage.Gpr(R13), 0, 16, false),
        Register.R14W => new(Storage.Gpr(R14), 0, 16, false),
        Register.R15W => new(Storage.Gpr(R15), 0, 16, false),

        // 低 8 位通用寄存器（写入保持高 56 位不变）
        Register.AL => new(Storage.Gpr(Rax), 0, 8, false),
        Register.CL => new(Storage.Gpr(Rcx), 0, 8, false),
        Register.DL => new(Storage.Gpr(Rdx), 0, 8, false),
        Register.BL => new(Storage.Gpr(Rbx), 0, 8, false),
        Register.SPL => new(Storage.Gpr(Rsp), 0, 8, false),
        Register.BPL => new(Storage.Gpr(Rbp), 0, 8, false),
        Register.SIL => new(Storage.Gpr(Rsi), 0, 8, false),
        Register.DIL => new(Storage.Gpr(Rdi), 0, 8, false),
        Register.R8L => new(Storage.Gpr(R8), 0, 8, false),
        Register.R9L => new(Storage.Gpr(R9), 0, 8, false),
        Register.R10L => new(Storage.Gpr(R10), 0, 8, false),
        Register.R11L => new(Storage.Gpr(R11), 0, 8, false),
        Register.R12L => new(Storage.Gpr(R12), 0, 8, false),
        Register.R13L => new(Storage.Gpr(R13), 0, 8, false),
        Register.R14L => new(Storage.Gpr(R14), 0, 8, false),
        Register.R15L => new(Storage.Gpr(R15), 0, 8, false),

        // 高 8 位通用寄存器（位 8..15）
        Register.AH => new(Storage.Gpr(Rax), 8, 8, false),
        Register.CH => new(Storage.Gpr(Rcx), 8, 8, false),
        Register.DH => new(Storage.Gpr(Rdx), 8, 8, false),
        Register.BH => new(Storage.Gpr(Rbx), 8, 8, false),

        // 128 位 XMM 向量寄存器（Bank.Vec 0–15）
        Register.XMM0 => new(Storage.Vec(0), 0, 128, false),
        Register.XMM1 => new(Storage.Vec(1), 0, 128, false),
        Register.XMM2 => new(Storage.Vec(2), 0, 128, false),
        Register.XMM3 => new(Storage.Vec(3), 0, 128, false),
        Register.XMM4 => new(Storage.Vec(4), 0, 128, false),
        Register.XMM5 => new(Storage.Vec(5), 0, 128, false),
        Register.XMM6 => new(Storage.Vec(6), 0, 128, false),
        Register.XMM7 => new(Storage.Vec(7), 0, 128, false),
        Register.XMM8 => new(Storage.Vec(8), 0, 128, false),
        Register.XMM9 => new(Storage.Vec(9), 0, 128, false),
        Register.XMM10 => new(Storage.Vec(10), 0, 128, false),
        Register.XMM11 => new(Storage.Vec(11), 0, 128, false),
        Register.XMM12 => new(Storage.Vec(12), 0, 128, false),
        Register.XMM13 => new(Storage.Vec(13), 0, 128, false),
        Register.XMM14 => new(Storage.Vec(14), 0, 128, false),
        Register.XMM15 => new(Storage.Vec(15), 0, 128, false),

        _ => null,
    };

    public static bool IsGpr(Register register) =>
        TryMap(register) is { Slot.Bank: Bank.Gpr };

    public static bool IsXmm(Register register) =>
        TryMap(register) is { Slot.Bank: Bank.Vec };
}

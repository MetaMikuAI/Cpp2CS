using Cpp2CS.Ir;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>Android/Linux x86_64（SysV）栈保护契约（W9）：fs:[0x28] 处的栈金丝雀与 __stack_chk_fail。</summary>
public sealed class SysVX64StackGuard : IStackGuardContract
{
    public const int SysVStackGuardOffset = 0x28;
    public static readonly SysVX64StackGuard Instance = new();

    public bool IsThreadPointer(Expr value) => value is Intrinsic { Name: "fs_base", Arguments.Length: 0 };

    public bool IsGuardLoad(Expr expression) => expression is Load
    {
        Width: 64,
        Address: Binary { Op: BinOp.Add, Left: var register, Right: Const { Value: SysVStackGuardOffset } },
    } && IsThreadPointer(register);

    public bool IsFailureImport(string importSymbol) => importSymbol == "__stack_chk_fail";
}

/// <summary>x86_64 机器前端（W3/W4/W7/W8/W9）。当前接入 SysV 调用约定，Win64 将在 P3.4 补齐。</summary>
public sealed class X64Machine : IInstructionLifter
{
    public X64Machine(IImageContract imageContract)
    {
        ImageContract = imageContract;
        Convention = CreateSysVConvention();
        // Itanium SysV x86_64 落地块入口：rax = 异常对象，rdx = 类型选择器
        Exceptions = new StandardExceptionContract(new ExceptionEntryAbi(X64Registers.GprRax, X64Registers.GprRdx));
        JumpTables = new ExpressionJumpTableContract(
            JumpTableEntryEncoding.RelativeToTable,
            JumpTableEntryEncoding.ScaledOffsetFromAnchor,
            JumpTableEntryEncoding.DirectAddress);
        StackGuard = SysVX64StackGuard.Instance;
    }

    public IImageContract ImageContract { get; }
    public ImageDocument Image => ImageContract.Image;
    public CallingConvention Convention { get; }
    public IExceptionContract Exceptions { get; }
    public IJumpTableContract JumpTables { get; }
    public IStackGuardContract StackGuard { get; }

    /// <summary>System V AMD64 ABI 调用约定（设计图纸 5.3）：rdi/rsi/rdx/rcx/r8/r9、xmm0–7、返回地址在栈上、128 字节红区。</summary>
    public static CallingConvention CreateSysVConvention() => new()
    {
        StackPointer = X64Registers.GprRsp,
        FramePointer = X64Registers.GprRbp,
        ReturnLink = null,
        RedZoneSize = 128,
        ShadowSpaceSize = 0,
        PositionalSlots = false,
        PreservedIntegers =
        [
            X64Registers.GprRbx,
            X64Registers.GprRbp,
            Storage.Gpr(X64Registers.R12),
            Storage.Gpr(X64Registers.R13),
            Storage.Gpr(X64Registers.R14),
            Storage.Gpr(X64Registers.R15),
        ],
        UnboundReceiver = new(X64Registers.GprRdi, TargetDataLayout.ElfX64.PointerBits, 0),
        IntegerArguments =
        [
            X64Registers.GprRdi,
            X64Registers.GprRsi,
            X64Registers.GprRdx,
            X64Registers.GprRcx,
            Storage.Gpr(X64Registers.R8),
            Storage.Gpr(X64Registers.R9),
        ],
        FloatArguments = Enumerable.Range(0, 8).Select(Storage.Vec).ToArray(),
        IndirectResult = X64Registers.GprRdi,
        IntegerResults = [X64Registers.GprRax, X64Registers.GprRdx],
        FloatResults = [Storage.Vec(0), Storage.Vec(1)],
        Clobbered =
        [
            X64Registers.GprRax,
            X64Registers.GprRcx,
            X64Registers.GprRdx,
            X64Registers.GprRsi,
            X64Registers.GprRdi,
            Storage.Gpr(X64Registers.R8),
            Storage.Gpr(X64Registers.R9),
            Storage.Gpr(X64Registers.R10),
            Storage.Gpr(X64Registers.R11),
            .. Enumerable.Range(0, 16).Select(Storage.Vec),
            Storage.Flags,
        ],
        LowHalfPreserved = [],
    };

    public int Lift(ulong address, List<Stmt> output) => X64Lifter.Lift(Image, address, output);

    public bool HasGlobalDataReference(ulong start, ulong end)
    {
        if (end <= start) return false;
        var bytes = Image.ReadUpTo(start, checked((int)(end - start)));
        if (bytes.IsEmpty) return false;
        var reader = new ByteArrayCodeReader(bytes.ToArray());
        var decoder = Decoder.Create(64, reader, start);
        var limit = start + (ulong)bytes.Length;
        while (decoder.IP < limit)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) break;
            if (ins.IsIPRelativeMemoryOperand) return true;
        }
        return false;
    }
}

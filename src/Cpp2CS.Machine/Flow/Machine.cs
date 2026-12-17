using Cpp2CS.Machine.Arm64;
using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>ARM64 机器：指令字经 <see cref="ICodeMap.Word"/> 读取，勘误 843419 补丁位置得到的是链接前的原指令。</summary>
public sealed class Arm64Machine(ICodeMap code) : IMachine
{
    public Cpp2CS.Model.Architecture Architecture => Cpp2CS.Model.Architecture.Arm64;
    public ImageDocument Image => Code.Image;
    public ICodeMap Code { get; } = code;

    public CallingConvention Convention { get; } = CreateConvention();

    public static CallingConvention CreateConvention() => new()
    {
        StackPointer = Storage.Gpr(Arm64Lifter.Sp),
        FramePointer = Storage.Gpr(29),
        ReturnLink = Storage.Gpr(Arm64Lifter.Lr),
        RedZoneSize = 0,
        ShadowSpaceSize = 0,
        PositionalSlots = false,
        IncomingStackParametersPrivate = true,
        ByValueCopyPrivate = true,
        // AAPCS64 不要求调用方或被调方扩展窄于 32 位的整数高位，由接收方自行截断/扩展
        NarrowArgumentExtension = NarrowIntegerExtension.None,
        NarrowReturnExtension = NarrowIntegerExtension.None,
        ResultBufferReturnedInIntegerResult = false,
        PreservedIntegers = Enumerable.Range(19, 11).Select(Storage.Gpr).ToArray(),
        PreservedVectors = [],
        IntegerArguments = Enumerable.Range(0, 8).Select(Storage.Gpr).ToArray(),
        FloatArguments = Enumerable.Range(0, 8).Select(Storage.Vec).ToArray(),
        UnboundReceiver = new(Storage.Gpr(0), TargetDataLayout.ElfArm64.PointerBits, 0),
        IndirectResult = Storage.Gpr(8),
        IntegerResults = [Storage.Gpr(0), Storage.Gpr(1)],
        FloatResults = Enumerable.Range(0, 4).Select(Storage.Vec).ToArray(),
        Clobbered =
        [
            .. Enumerable.Range(0, 19).Select(Storage.Gpr),
            Storage.Gpr(Arm64Lifter.Lr),
            .. Enumerable.Range(0, 8).Select(Storage.Vec),
            .. Enumerable.Range(16, 16).Select(Storage.Vec),
            Storage.Flags,
        ],
        LowHalfPreserved = Enumerable.Range(8, 8).Select(Storage.Vec).ToArray(),
    };

    public int Lift(ulong address, List<Stmt> output)
    {
        if ((address & 3) != 0 || Code.Word(address) is not { } word) return 0;
        Arm64Lifter.Lift(address, word, output);
        return 4;
    }
}

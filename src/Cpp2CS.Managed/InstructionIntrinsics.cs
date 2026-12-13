using Cpp2CS.Ir;

namespace Cpp2CS.Managed;

/// <summary>单条机器运算可借用的核心库静态方法。恢复与写出共用目标和参数类型。</summary>
public static class InstructionIntrinsics
{
    public const string MathOwner = "System.Math";
    public const string BitsOwner = "System.BitConverter";

    public static string? MathName(UnOp op) => op switch
    {
        UnOp.FAbs => "Abs",
        UnOp.FSqrt => "Sqrt",
        UnOp.FFloor => "Floor",
        UnOp.FCeil => "Ceiling",
        UnOp.FTrunc => "Truncate",
        UnOp.FRoundEven => "Round",
        _ => null,
    };

    public static MethodRef? MathMethod(ManagedTypes types, UnaryValue value) => MathName(value.Op) is { } name
        ? types.CorlibMethod(MathOwner, name, value is { Op: UnOp.FAbs, Width: 32 } ? types.Single : types.Double)
        : null;

    public static (string From, string To, string Name) BitMethod(int width, bool floating) => (width, floating) switch
    {
        (32, false) => ("Single", "Int32", "SingleToInt32Bits"),
        (32, true) => ("Int32", "Single", "Int32BitsToSingle"),
        (64, false) => ("Double", "Int64", "DoubleToInt64Bits"),
        (64, true) => ("Int64", "Double", "Int64BitsToDouble"),
        _ => throw new ArgumentOutOfRangeException(nameof(width)),
    };
}

namespace Cpp2CS.Managed;

/// <summary>没有对应 IL 指令、写成 System.Math 方法调用的浮点运算。</summary>
public static class MathFunctions
{
    public static string? Name(UnOp op) => op switch
    {
        UnOp.FAbs => "Abs",
        UnOp.FSqrt => "Sqrt",
        UnOp.FFloor => "Floor",
        UnOp.FCeil => "Ceiling",
        UnOp.FTrunc => "Truncate",
        UnOp.FRoundEven => "Round",
        _ => null,
    };

    /// <summary>
    /// 写出 width 位的运算时调用的方法：绝对值按自己的宽度取重载，其余只有双精度，单精度先扩展、算完再收窄。
    /// 核心库会按需剪裁，没有这个重载时为 null，调用方留洞或保留原来的写法。
    /// </summary>
    public static MethodRef? Target(ManagedTypes types, UnOp op, int width) => Name(op) is { } name
        ? types.CorlibMethod("System.Math", name, op == UnOp.FAbs && width == 32 ? types.Single : types.Double) : null;

    /// <summary>
    /// 反过来：调用这个方法做的就是哪种运算。这些方法只由实参算出结果，不读写内存、不抛异常，写成运算与写成调用是同一段代码。
    /// </summary>
    public static UnOp? Operation(MethodRef method) => method.Method is { Owner.FullName: "System.Math", IsStatic: true, Parameters: [var parameter] } math
        && ManagedTypes.PrimitiveName(parameter.Type) is "Double" or "Single" && Operations.FirstOrDefault(o => Name(o) == math.Name) is not UnOp.Neg and var operation ? operation : null;

    private static readonly UnOp[] Operations = [UnOp.FAbs, UnOp.FSqrt, UnOp.FFloor, UnOp.FCeil, UnOp.FTrunc, UnOp.FRoundEven];
}

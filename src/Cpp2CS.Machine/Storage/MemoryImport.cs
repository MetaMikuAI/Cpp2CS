using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Storage;

/// <summary>libc 复制或填充的三个原始操作数；大小未知时仍保留实参指向内存的读写。</summary>
public readonly record struct MemoryImport(Expr Destination, Expr Source, Expr Length, bool Copies)
{
    public bool HasPointerWidths(TargetDataLayout layout) => Destination.Width == layout.PointerBits
        && Length.Width == layout.PointerBits && (!Copies || Source.Width == layout.PointerBits);

    public bool RegisterArguments(Call call, CallingConvention convention, TargetDataLayout layout) =>
        convention.IntegerArguments.Length >= 3 && HasPointerWidths(layout)
        && call.CapturedIndex(convention.IntegerArguments[0], layout.PointerBits) == 0
        && call.CapturedIndex(convention.IntegerArguments[1], Copies ? layout.PointerBits : 32) == 1
        && call.CapturedIndex(convention.IntegerArguments[2], layout.PointerBits) == 2;

    public int BoundedBytes(TargetDataLayout layout) => HasPointerWidths(layout) && Length is Const { Value: > 0 and <= 4096 } size
        ? (int)size.Value : -1;

    public static MemoryImport? From(Call call)
    {
        if (call is not { Op.Kind: OpKind.Import, Arguments: [var destination, var source, var size] }) return null;
        return call.Op.Operand switch
        {
            "memcpy" or "memmove" => new(destination, source, size, true),
            "memset" => new(destination, source, size, false),
            _ => null,
        };
    }
}

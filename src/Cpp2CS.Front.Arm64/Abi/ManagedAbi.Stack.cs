using Cpp2CS.Ir;

namespace Cpp2CS.Front.Arm64;

public sealed partial class ManagedAbi
{
    public AbiPiece? MethodInfoPiece(AbiSignature signature) => MethodInfoPiece(signature, null);

    internal AbiPiece? MethodInfoPiece(AbiSignature signature, StackArguments? stack) =>
        signature.MethodInfo ?? ((stack ?? StackArguments(signature)).MethodInfoOffset is { } offset
            ? new AbiPiece(Storage.Slot(offset), 64, 0) : null);

    public AbiPiece[] StackPieces(StackParameter value)
    {
        if (value.Indirect || Kind(value.Type) != TypeKind.Struct) return [];
        if (Hfa(value.Type) is { } hfa)
            return Enumerable.Range(0, hfa.Count).Select(i => new AbiPiece(Storage.Slot(value.Offset + i * hfa.Width / 8), hfa.Width, i * hfa.Width / 8)).ToArray();
        if (value.Size is <= 0 or > 16) return [];
        return Enumerable.Range(0, (value.Size + 7) / 8).Select(i => new AbiPiece(Storage.Slot(value.Offset + i * 8), Math.Min(8, value.Size - i * 8) * 8, i * 8)).ToArray();
    }

    /// <summary>
    /// 补齐既有 Stack 分类未表达的存储位置。AAPCS64 B.4 先把大非 HFA 值替换为指针，
    /// C.6/C.17 按至少 8 字节对齐分配栈槽；隐藏 MethodInfo 是最后一个指针参数。
    /// 寄存器分类仍由 Classify 提供；独立 AAPCS 分类器逐签名复核这些偏移。
    /// </summary>
    public StackArguments StackArguments(AbiSignature signature)
    {
        var stack = 0;
        var parameters = new List<StackParameter>();
        static int Round(int n, int alignment) => checked((n + alignment - 1) / alignment * alignment);
        for (var i = 0; i < signature.Parameters.Length; i++)
        {
            var value = signature.Parameters[i];
            if (value.Passing != Passing.Stack) continue;
            var indirect = Kind(value.Type) == TypeKind.Struct && Size(value.Type) > 16 && Hfa(value.Type) is null;
            var shape = layouts.SizeAndAlignment(value.Type);
            var size = indirect ? 8 : shape.Size;
            var alignment = indirect ? 8 : Math.Max(8, shape.Alignment);
            stack = Round(stack, alignment);
            parameters.Add(new(i, value.Type, stack, size, alignment, indirect));
            stack += Round(size, 8);
        }
        int? methodInfo = null;
        if (signature.MethodInfo is null) { stack = Round(stack, 8); methodInfo = stack; stack += 8; }
        return new(parameters.ToArray(), methodInfo, stack);
    }
}

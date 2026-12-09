using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Waist;

/// <summary>值在寄存器或栈槽中的一段：Register 的低 Width 位是值从 Offset 字节起的内容。</summary>
public sealed record AbiPiece(Storage Register, int Width, int Offset)
{
    public int CapturedPointerIndex(Call call) => Offset == 0 && call.CapturedIndex(Register, Width) is >= 0 and var index
        && call.Arguments[index].Width == Width ? index : -1;
}

public enum Passing
{
    /// <summary>值本身位于 Pieces 所列寄存器中。</summary>
    Registers,
    /// <summary>寄存器 Pieces[0] 中是值副本或返回缓冲区的地址。</summary>
    Indirect,
    /// <summary>经栈传递。</summary>
    Stack,
    /// <summary>完全共享的类型参数：引用值或值类型副本地址，占一个普通整数参数位置。</summary>
    Shared,
}

public sealed record AbiValue(TypeRef Type, Passing Passing, AbiPiece[] Pieces);

/// <summary>托管方法在机器上的粗分类签名。</summary>
public sealed record AbiSignature(AbiValue? This, AbiValue[] Parameters, AbiPiece? MethodInfo, AbiValue? Return)
{
    public IEnumerable<AbiValue> Arguments => This is null ? Parameters : [This, .. Parameters];

    public Storage[] Reads => [.. Arguments.SelectMany(a => a.Pieces).Select(p => p.Register).Distinct(),
        .. MethodInfo is { } m ? [m.Register] : Array.Empty<Storage>(),
        .. Return is { Passing: Passing.Indirect } r ? [r.Pieces[0].Register] : Array.Empty<Storage>()];

    public Storage[] Results => Return is { Passing: Passing.Registers } r ? r.Pieces.Select(p => p.Register).Distinct().ToArray() : [];
}

/// <summary>经指针实参对被指内存的访问。</summary>
[Flags]
public enum MemoryAccess : byte { None = 0, Read = 1, Write = 2, ReadWrite = Read | Write }

/// <summary>托管值跨调用边界的方式。</summary>
public enum Transfer : byte
{
    Value,
    Copy,
    Reference,
    ResultBuffer,
    RuntimeShared,
}

/// <summary>一个 IL 值在机器上的位置。Index：-1 为 this，0.. 为参数，<see cref="MachineSignature.ReturnIndex"/> 为返回值。</summary>
public sealed record MachineValue(int Index, TypeRef Type, Transfer Transfer, AbiPiece[] Pieces, int Size, MemoryAccess Access)
{
    public static MachineValue Direct(int index, TypeRef type, AbiPiece[] pieces, ParameterAttributes attributes, Func<TypeRef, int> size)
    {
        if (type is not ByRefRef byRef) return new(index, type, Transfer.Value, pieces, size(type), MemoryAccess.None);
        var direction = attributes & (ParameterAttributes.In | ParameterAttributes.Out);
        var access = direction == ParameterAttributes.Out ? MemoryAccess.Write : direction == ParameterAttributes.In ? MemoryAccess.Read : MemoryAccess.ReadWrite;
        return new(index, type, Transfer.Reference, pieces, SharedTypes.IsVariableSized(byRef.Element) ? -1 : size(byRef.Element), access);
    }

    public AbiPiece? Pointer => Transfer is Transfer.Copy or Transfer.Reference or Transfer.ResultBuffer && Pieces is [var piece] ? piece : null;
    public AbiPiece? PointerPiece(int bits) => Pieces is [{ Offset: 0 } piece] && piece.Width == bits ? piece : null;
    public Storage? PointerStorage(TargetDataLayout layout) => PointerPiece(layout.PointerBits)?.Register;
    public int PointerArgumentIndex(Call call, TargetDataLayout layout) => PointerPiece(layout.PointerBits)?.CapturedPointerIndex(call) ?? -1;
}

/// <summary>托管方法的完整机器签名：寄存器与栈上的实参、返回值、隐藏的 MethodInfo，以及经指针实参的内存效果。</summary>
public sealed record MachineSignature(MachineValue[] Arguments, MachineValue? Return, AbiPiece? MethodInfo, int StackSize)
{
    public const int ReturnIndex = int.MaxValue;
    public const int MethodInfoIndex = int.MinValue;

    public IEnumerable<(MachineValue? Value, AbiPiece Piece)> InputPieces()
    {
        foreach (var argument in Arguments)
            foreach (var piece in argument.Pieces) yield return (argument, piece);
        if (Return is { Transfer: Transfer.ResultBuffer } buffer)
            foreach (var piece in buffer.Pieces) yield return (buffer, piece);
        if (MethodInfo is { } hidden) yield return (null, hidden);
    }

    public IEnumerable<(MachineValue? Value, AbiPiece Piece)> StackInputs() =>
        InputPieces().Where(input => input.Piece.Register.Bank == Bank.Stack);

    public MachineValue? This => Arguments.FirstOrDefault(a => a.Index == -1);

    public AbiPiece? ReceiverPointer(int bits) => This is { Transfer: Transfer.Value or Transfer.Reference } self
        && self.PointerPiece(bits) is { Register.Bank: Bank.Gpr or Bank.Stack } receiver ? receiver : null;

    public (AbiPiece Receiver, AbiPiece MethodInfo)? InstanceInputPointers(int bits) =>
        ReceiverPointer(bits) is { } receiver && MethodInfo is { Offset: 0, Register.Bank: Bank.Gpr or Bank.Stack } info && info.Width == bits && info.Register != receiver.Register
        ? (receiver, info) : null;

    public IEnumerable<MachineValue> Indirections => Return is { Transfer: Transfer.ResultBuffer } ret
        ? Arguments.Where(a => a.Pointer is not null).Append(ret) : Arguments.Where(a => a.Pointer is not null);
}

/// <summary>经栈传递的单个参数：相对被调用者入口 SP 的偏移、大小、对齐及是否间接传地址。</summary>
public sealed record StackParameter(int Index, TypeRef Type, int Offset, int Size, int Alignment, bool Indirect);

/// <summary>全部栈实参以及隐藏 MethodInfo 的栈偏移（若经栈传递）。</summary>
public sealed record StackArguments(StackParameter[] Parameters, int? MethodInfoOffset, int Size);

/// <summary>W5 托管签名到机器位置契约：前端将托管方法签名分类为寄存器片、栈片、按引用副本、返回缓冲区与隐藏 MethodInfo 位置。</summary>
public interface IManagedAbi
{
    TargetDataLayout DataLayout { get; }
    CallingConvention Convention { get; }
    TypeKind? Kind(TypeRef type);
    int Size(TypeRef type);
    AbiSignature? Classify(MethodRef method, out string? problem);
    AbiValue? ClassifyReturn(TypeRef type, out string? problem);
    MachineSignature? Machine(MethodRef method, out string? problem);
    MachineSignature Invoker(MethodRef method);
    MachineSignature ConstrainedInvoker(TypeRef constraint, MethodRef method);
    MachineSignature? ConstrainedMachine(TypeRef constraint, MethodRef method);
    AbiPiece? MethodInfoPiece(AbiSignature signature);
    StackArguments StackArguments(AbiSignature signature);
    AbiPiece[] StackPieces(StackParameter parameter);
}

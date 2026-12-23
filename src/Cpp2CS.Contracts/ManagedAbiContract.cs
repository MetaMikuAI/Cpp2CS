using Cpp2CS.Ir;

namespace Cpp2CS.Contracts;

/// <summary>值在寄存器中的一段：Register 的低 Width 位是值从 Offset 字节起的内容。</summary>
public sealed record AbiPiece(Storage Register, int Width, int Offset);

public enum Passing
{
    /// <summary>值本身在 Pieces 所列寄存器中。</summary>
    Registers,
    /// <summary>寄存器 Pieces[0] 中是值副本或返回缓冲区的地址。</summary>
    Indirect,
    /// <summary>经栈传递。</summary>
    Stack,
    /// <summary>完全共享的类型参数：引用值或值类型副本地址，占一个普通整数参数位置。</summary>
    Shared,
}

public sealed record AbiValue(TypeRef Type, Passing Passing, AbiPiece[] Pieces);

/// <summary>托管方法在机器上的签名。This 为实例方法的接收者（值类型为指向数据的指针），Return 为 null 表示 void。</summary>
public sealed record AbiSignature(AbiValue? This, AbiValue[] Parameters, AbiPiece? MethodInfo, AbiValue? Return)
{
    public IEnumerable<AbiValue> Arguments => This is null ? Parameters : [This, .. Parameters];

    /// <summary>调用读取的寄存器：参数、MethodInfo 及间接返回缓冲区。</summary>
    public Storage[] Reads => [.. Arguments.SelectMany(a => a.Pieces).Select(p => p.Register).Distinct(),
        .. MethodInfo is { } m ? [m.Register] : Array.Empty<Storage>(),
        .. Return is { Passing: Passing.Indirect } r ? [r.Pieces[0].Register] : Array.Empty<Storage>()];

    /// <summary>调用写出结果的寄存器（间接返回时没有）。</summary>
    public Storage[] Results => Return is { Passing: Passing.Registers } r ? r.Pieces.Select(p => p.Register).Distinct().ToArray() : [];
}

/// <summary>值的寄存器类别。</summary>
public enum ValueKind { Void, Integer, Reference, Float, Double, Struct }

/// <summary>托管值跨调用边界的方式。</summary>
[Flags]
public enum Transfer : byte
{
    /// <summary>值本身位于 Pieces（寄存器或栈槽）中。</summary>
    Value,
    /// <summary>Pieces[0] 是值副本的地址（大结构体、完全共享的类型参数）；被调用者只读这份副本。</summary>
    Copy,
    /// <summary>Pieces[0] 是调用者存储的地址（ref/out/in 参数、值类型的 this）。</summary>
    Reference,
    /// <summary>Pieces[0] 是结果缓冲区的地址；被调用者写入返回值。</summary>
    ResultBuffer,
}

/// <summary>
/// 一个 IL 值在机器上的位置。Index：-1 为 this，0.. 为参数，<see cref="MachineSignature.ReturnIndex"/> 为返回值。
/// Pieces 的 Register 为寄存器，或相对调用时 SP（被调用者入口 SP）的栈槽 <see cref="Storage.Slot"/>；
/// Piece.Offset 是该片在值中的字节偏移。Size 为值（或被指内存）的字节数，未知为 -1。
/// </summary>
public sealed record MachineValue(int Index, TypeRef Type, Transfer Transfer, AbiPiece[] Pieces, int Size, MemoryAccess Access)
{
    /// <summary>经指针传递时指针所在的位置。</summary>
    public AbiPiece? Pointer => Transfer == Transfer.Value ? null : Pieces[0];
}

/// <summary>托管方法的完整机器签名：寄存器与栈上的实参、返回值、隐藏的 MethodInfo，以及经指针实参的内存效果。</summary>
public sealed record MachineSignature(MachineValue[] Arguments, MachineValue? Return, AbiPiece? MethodInfo, int StackSize)
{
    public const int ReturnIndex = int.MaxValue;

    public MachineValue? This => Arguments.FirstOrDefault(a => a.Index == -1);

    /// <summary>被调方读取的全部位置与它们所属的值；隐藏的 MethodInfo 不属于任何 IL 值。</summary>
    public IEnumerable<(MachineValue? Value, AbiPiece Piece)> Inputs
    {
        get
        {
            foreach (var argument in Arguments)
                foreach (var piece in argument.Pieces) yield return (argument, piece);
            if (Return is { Transfer: Transfer.ResultBuffer } result) yield return (result, result.Pieces[0]);
            if (MethodInfo is { } info) yield return (null, info);
        }
    }

    /// <summary>调用读取或写出被指内存的全部值（含结果缓冲区）。</summary>
    public IEnumerable<MachineValue> Indirections => Return is { Transfer: Transfer.ResultBuffer } ret
        ? Arguments.Where(a => a.Transfer != Transfer.Value).Append(ret) : Arguments.Where(a => a.Transfer != Transfer.Value);
}

/// <summary>栈参数相对调用时 SP 的位置；Indirect 为大值类型副本的指针，而非值本身。</summary>
public sealed record StackAbiValue(int Index, TypeRef Type, int Offset, int Size, bool Indirect);
public sealed record StackAbiSignature(StackAbiValue[] Parameters, int? MethodInfoOffset, int Size);

/// <summary>托管签名的全部输入，按实参、隐藏的 MethodInfo、结果缓冲区的次序；寄存器与栈上的位置取自同一份合同。</summary>
public static class ManagedInputs
{
    public static CallInput[] Inputs(this IManagedAbi abi, AbiSignature signature, bool withMethodInfo = true)
    {
        var inputs = signature.Arguments.SelectMany(a => a.Pieces).Select(p => p.Register).Distinct().Select(r => (CallInput)r).ToList();
        foreach (var value in abi.StackArguments(signature).Parameters)
            if (!value.Indirect && abi.StackPieces(value) is { Length: > 0 } pieces) inputs.AddRange(pieces.Select(p => new CallInput(p.Register, p.Width)));
            else inputs.Add(new(Storage.Slot(value.Offset), value.Size * 8));
        if (withMethodInfo && abi.MethodInfo(signature) is { } hidden) inputs.Add(new(hidden.Register, hidden.Width));
        if (signature.Return is { Passing: Passing.Indirect } result) inputs.Add(result.Pieces[0].Register);
        return inputs.DistinctBy(i => i.Location).ToArray();
    }

    /// <summary>隐藏的 MethodInfo 所在的位置；寄存器放不下时在栈上。</summary>
    public static AbiPiece? MethodInfo(this IManagedAbi abi, AbiSignature signature) =>
        signature.MethodInfo ?? (abi.StackArguments(signature).MethodInfoOffset is { } offset ? new AbiPiece(Storage.Slot(offset), 64, 0) : null);
}

/// <summary>托管方法的 ABI 分类与机器签名合同：目标布局、调用约定、类型类别与大小、寄存器/栈签名及 invoker 布局。</summary>
public interface IManagedAbi
{
    TargetDataLayout DataLayout { get; }
    CallingConvention Convention { get; }
    ValueKind? Kind(TypeRef type);
    int Size(TypeRef type);
    IReadOnlyList<(TypeRef Type, int Offset)>? Fields(DefinitionRef type);
    AbiSignature? Classify(MethodRef method, out string? problem);
    AbiValue? ClassifyReturn(TypeRef type, out string? problem);
    MachineSignature? Machine(MethodRef method, out string? problem);
    MachineSignature Invoker(MethodRef method);
    MachineSignature ConstrainedInvoker(TypeRef constraint, MethodRef method);
    MachineSignature? ConstrainedMachine(TypeRef constraint, MethodRef method);
    StackAbiSignature StackArguments(AbiSignature signature);
    AbiPiece[] StackPieces(StackAbiValue value);
}

using Cpp2CS.Ir;

namespace Cpp2CS.Front.Arm64;

using Storage = Cpp2CS.Ir.Storage;

public sealed partial class ManagedAbi
{
    /// <summary>已拆包的 invoker：引用按值，值参数按地址，非 void 返回值写入最后一个存储。</summary>
    public MachineSignature Invoker(MethodRef method)
    {
        var arguments = new List<MachineValue>();
        AbiPiece Piece(int index) => new(Storage.Gpr(index), 64, 0);
        for (var index = method.FirstArgument; index < method.Method.Parameters.Count; index++)
        {
            var (type, attributes) = method.Argument(index);
            var piece = Piece(arguments.Count);
            var reference = ValueRepresentation.IsReference(type);
            // invoker 对引用性未知的共享接收者也传入地址。
            if (index < 0 && reference is null) type = new ByRefRef(type);
            if (type is ByRefRef || reference == true)
                arguments.Add(MachineValue.Direct(index, type, [piece], attributes, Size));
            else if (reference == false)
                arguments.Add(new(index, type, Transfer.Copy, [piece], SharedValue(type) ? -1 : Size(type), MemoryAccess.Read));
            else arguments.Add(new(index, type, Transfer.RuntimeShared, [piece], -1, MemoryAccess.None));
        }
        var info = Piece(arguments.Count);
        var returned = method.Concrete(method.Method.ReturnType);
        var result = ManagedTypes.IsVoid(returned) ? null : new MachineValue(MachineSignature.ReturnIndex, returned,
            Transfer.ResultBuffer, [Piece(arguments.Count + 1)], SharedValue(returned) ? -1 : Size(returned), MemoryAccess.Write);
        return new(arguments.ToArray(), result, info, 0);
    }

    /// <summary>受约束的 invoker：实参形式与 invoker 相同，接收者是约束类型的位置（值类型的存储，或存放引用的位置）。</summary>
    public MachineSignature ConstrainedInvoker(TypeRef constraint, MethodRef method) => Constrain(Invoker(method), constraint);

    /// <summary>受约束调用的直接形式：方法的机器签名，接收者换成约束类型的位置。</summary>
    public MachineSignature? ConstrainedMachine(TypeRef constraint, MethodRef method) =>
        Machine(method, out _) is { } signature ? Constrain(signature, constraint) : null;

    private MachineSignature Constrain(MachineSignature signature, TypeRef constraint) => signature with
    {
        Arguments = signature.Arguments.Select(a => a.Index == -1
            ? MachineValue.Direct(-1, new ByRefRef(constraint), a.Pieces, 0, Size) : a).ToArray(),
    };

    /// <summary>方法的机器签名；无法分类时返回 null 并给出原因。</summary>
    public MachineSignature? Machine(MethodRef method, out string? problem)
    {
        if (Classify(method, out problem) is not { } signature) return null;
        var stack = StackArguments(signature);
        var arguments = new List<MachineValue>();
        if (signature.This is { } self)
            arguments.Add(self.Type is ByRefRef ? MachineValue.Direct(-1, self.Type, self.Pieces, 0, Size)
                : new(-1, self.Type, Transfer.Value, self.Pieces, self.Pieces[0].Width / 8, MemoryAccess.None));
        for (var i = 0; i < signature.Parameters.Length; i++)
        {
            var value = signature.Parameters[i];
            var attributes = method.Method.Parameters[i].Attributes;
            if (value.Passing == Passing.Stack)
            {
                var slot = stack.Parameters.Single(p => p.Index == i);
                if (slot.Indirect)
                    arguments.Add(new(i, value.Type, Transfer.Copy, [new AbiPiece(Storage.Slot(slot.Offset), 64, 0)], Size(value.Type), MemoryAccess.Read));
                else
                    arguments.Add(MachineValue.Direct(i, value.Type, StackPieces(slot) is { Length: > 0 } pieces ? pieces : [new AbiPiece(Storage.Slot(slot.Offset), slot.Size * 8, 0)], attributes, Size));
                continue;
            }
            arguments.Add(value.Passing switch
            {
                Passing.Indirect => new(i, value.Type, Transfer.Copy, value.Pieces, Size(value.Type), MemoryAccess.Read),
                Passing.Shared => new(i, value.Type, Transfer.Copy, value.Pieces, -1, MemoryAccess.Read),
                _ => MachineValue.Direct(i, value.Type, value.Pieces, attributes, Size),
            });
        }
        MachineValue? result = signature.Return switch
        {
            null => null,
            { Passing: Passing.Indirect } r => new(MachineSignature.ReturnIndex, r.Type, Transfer.ResultBuffer, r.Pieces, SharedValue(r.Type) ? -1 : Size(r.Type), MemoryAccess.Write),
            var r => new(MachineSignature.ReturnIndex, r.Type, Transfer.Value, r.Pieces, Size(r.Type), MemoryAccess.None),
        };
        var methodInfo = MethodInfoPiece(signature, stack);
        return new MachineSignature(arguments.ToArray(), result, methodInfo, stack.Size);
    }
}

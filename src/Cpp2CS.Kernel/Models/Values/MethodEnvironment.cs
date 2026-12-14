using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Memory;
using Cpp2CS.Kernel.Models.Runtime;

namespace Cpp2CS.Kernel.Models.Values;

/// <summary>
/// 方法的 ABI 边界：入口寄存器按本方法的机器签名对应到 IL 参数的片，调用定义的寄存器按被调用者的签名对应到返回值的片；
/// 局部内存单元的入口内容来自栈传入的实参或实参副本，调用写出的单元按 <see cref="CellAccess"/> 拼入写出的值。
/// </summary>
internal sealed class MethodEnvironment(MethodRef method, MachineSignature signature, CallShapes shapes) : IValueEnvironment
{
    private readonly Dictionary<Call, CallShape> calls = new(ReferenceEqualityComparer.Instance);

    public MachineSignature Signature => signature;
    public MemoryLayout Layout { get; set; } = new([]);

    internal IEnumerable<Expr> ObservedOperands(Call call) => shapes.ObservedOperands(call);

    public CallShape Shape(Call call)
    {
        if (!calls.TryGetValue(call, out var shape)) calls[call] = shape = shapes.Of(call);
        return shape;
    }

    public Sym? Entry(SymTable syms, Storage storage)
    {
        if (Layout.Of(storage) is { } cell) return Initial(syms, cell);
        foreach (var (value, piece) in signature.InputPieces())
            if (piece.Register == storage) return Input(syms, value, piece);
        return null;
    }

    // 栈上传入的机器字与寄存器采用同一逻辑来源。ref 保留调用者地址，按值间接传递才产生副本。
    private Sym Input(SymTable syms, MachineValue? value, AbiPiece piece) => value switch
    {
        null => syms.Entity(new Symbol(SymbolKind.Method, method)),
        { Transfer: Transfer.Value } => NarrowExtendedArgument(syms, value, piece),
        { Transfer: Transfer.Reference } => syms.Arg(value.Index, piece.Width),
        { Transfer: Transfer.Copy } => syms.Local(LocalSpace.Copy(value.Index), 0),
        { Transfer: Transfer.ResultBuffer } => syms.Local(LocalSpace.Result, 0),
        _ => syms.Unknown($"入口 {piece.Register}", piece.Width, UnknownKind.UnboundEntry),
    };

    private Sym NarrowExtendedArgument(SymTable syms, MachineValue value, AbiPiece piece)
    {
        var width = ValueWidth(value);
        var slice = syms.Slice(syms.Arg(value.Index, width), piece.Offset * 8, piece.Width);
        if (shapes.Abi.Convention.NarrowArgumentExtension == NarrowIntegerExtension.ExtendedTo32
            && value.Pieces.Length == 1 && piece.Offset == 0 && piece.Width < 32 && width == piece.Width
            && value.Index >= 0 && value.Index < method.Method.Parameters.Count)
        {
            var paramType = method.Argument(value.Index).Type;
            if (ValueRepresentation.Kind(paramType) is TypeKind.Int or TypeKind.Bool)
                return ManagedTypes.IsSigned(paramType)
                    ? syms.Convert(ConvKind.SignExtend, slice, 32)
                    : syms.ZeroExtend(slice, 32);
        }
        return slice;
    }

    public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments)
    {
        var storage = call.Results[index];
        if (Layout.Of(storage) is { } cell) return Written(syms, call, cell, arguments);
        if (call.ReturnedInput(index) is { } inputIndex) return arguments[inputIndex];
        // K3 冷路径就地元数据初始化：il2cpp_codegen_initialize_runtime_metadata_inline(&slot) 的返回值即该槽对应的元数据实体。
        if (call.Op is { Kind: OpKind.InitializeRuntimeMetadata } && call.Results.Length == 1 && index == 0
            && arguments.Count == 1 && SymTable.Resolve(arguments[0]) is ConstSym initSlot
            && shapes.Facts.Usages.At(initSlot.Value) is { } initUsage && initUsage.CanRepresentValue(shapes.Facts.Model))
            return syms.Entity(Symbol.FromUsage(initUsage.Usage));
        if (call.Op is { } op && RuntimeOps.Of(op.Kind)?.ResultWidths?.Invoke(call) is { } widths && index < widths.Count)
            return syms.Result(call, widths.Count == 1 ? 0 : index + 1, widths[index]);
        var shape = Shape(call);
        if (shape.IsRuntime)
            return storage == shapes.Abi.Convention.IntegerResults[0] || call.Results.Length == 1 ? syms.Result(call, 0, shapes.Facts.ImageContract.PointerBits) : null;
        if (shapes.Abi.Convention.ResultBufferReturnedInIntegerResult
            && shapes.Abi.Convention.IntegerResults.Length > 0
            && storage == shapes.Abi.Convention.IntegerResults[0]
            && call.Op?.Kind is not (OpKind.InvokeGeneric or OpKind.InvokeVirtualGeneric or OpKind.InvokeConstrainedGeneric)
            && shape.Signature?.Return is { Transfer: Transfer.ResultBuffer, Size: > 0 } retBuf
            && retBuf.PointerArgumentIndex(call, shapes.Abi.DataLayout) is >= 0 and var bufIdx
            && bufIdx < arguments.Count)
            return arguments[bufIdx];
        if (shape.Signature?.Return is not { Transfer: Transfer.Value } result) return null;
        foreach (var piece in result.Pieces)
            if (piece.Register == storage)
            {
                var width = ValueWidth(result);
                var slice = syms.Slice(syms.Result(call, 0, width), piece.Offset * 8, piece.Width);
                if (shapes.Abi.Convention.NarrowReturnExtension == NarrowIntegerExtension.ExtendedTo32
                    && result.Pieces.Length == 1 && piece.Offset == 0 && piece.Width < 32 && width == piece.Width
                    && TryUniformNarrowReturnSignedness(shape.Candidates, out var isSigned))
                    return isSigned
                        ? syms.Convert(ConvKind.SignExtend, slice, 32)
                        : syms.ZeroExtend(slice, 32);
                return slice;
            }
        return null;
    }

    private static bool TryUniformNarrowReturnSignedness(IReadOnlyList<MethodRef> candidates, out bool isSigned)
    {
        isSigned = false;
        if (candidates.Count == 0) return false;
        bool? agreed = null;
        foreach (var candidate in candidates)
        {
            var retType = candidate.Concrete(candidate.Method.ReturnType);
            if (ValueRepresentation.Kind(retType) is not (TypeKind.Int or TypeKind.Bool)) return false;
            var signed = ManagedTypes.IsSigned(retType);
            if (agreed is { } prev && prev != signed) return false;
            agreed = signed;
        }
        isSigned = agreed!.Value;
        return true;
    }

    /// <summary>读取元数据槽、只读常量数据、已知类的静态字段区、MethodInfo.klass 及虚表项。</summary>
    public Sym? MetadataRead(SymTable syms, Sym address, int width)
    {
        var resolved = SymTable.Resolve(address);
        var imageContract = shapes.Facts.ImageContract;
        if (resolved is ConstSym constant)
        {
            // 按 K3 与 6.7：读取已登记且无直接写者的元数据槽直接得到实体；读取常量内存直接得到常量。
            if (width == imageContract.PointerBits && shapes.Facts.Usages.At(constant.Value) is { } slot && slot.CanRepresentValue(shapes.Facts.Model))
                return syms.Entity(Symbol.FromUsage(slot.Usage));
            if (imageContract.ConstantAt(constant.Value, width) is { } bits)
                return syms.Const(bits, width);
            return null;
        }
        if (width != imageContract.PointerBits && width != 16) return null;
        // 接口查找返回具体实现的表项。保留它的物理读取，调用或委托绑定时才解释声明。
        var (entity, offset) = resolved switch
        {
            EntitySym e => (e, 0L),
            OpSym { Op.Kind: OperatorKind.Binary, Args: [EntitySym e, ConstSym c] } add when add.Op.Binary == BinOp.Add => (e, c.Signed),
            _ => (null, 0L),
        };
        var runtimeLayout = imageContract.RuntimeLayout;
        if (width == 16)
        {
            if (entity is { Symbol: { Kind: SymbolKind.Method, Value: MethodRef slottedMethod } }
                && offset == runtimeLayout.MethodSlot
                && slottedMethod.Method.Slot is >= 0 and < ushort.MaxValue)
                return syms.Const((ulong)slottedMethod.Method.Slot, 16);
            return null;
        }
        if (entity is { Symbol: { Kind: SymbolKind.Class, Value: TypeRef staticOwner } } && offset == runtimeLayout.ClassStaticFields)
            return syms.Entity(new Symbol(SymbolKind.StaticFields, staticOwner));
        if (entity is { Symbol: { Kind: SymbolKind.Method, Value: MethodRef methodOwner } } && offset == runtimeLayout.MethodKlass)
            return syms.Entity(new Symbol(SymbolKind.Class, methodOwner.DeclaringType));
        if (entity is not { Symbol: { Kind: SymbolKind.Class, Value: DefinitionRef owner } }
            || runtimeLayout.VtableEntryAt(offset) is not (var slotIndex, var field)) return null;
        return DispatchResolution.Slot(owner, slotIndex, interfaceOnly: false) is { } method
            ? syms.Entity(new Symbol(field == VtableField.MethodInfo ? SymbolKind.Method : SymbolKind.MethodPointer, method)) : null;
    }

    /// <summary>单元的入口内容：栈传入的实参、实参副本的对应字节，其余未定义。</summary>
    private Sym Initial(SymTable syms, Cell cell)
    {
        if (cell.Space.Kind == LocalKind.Argument && signature.Arguments.FirstOrDefault(a => a.Index == cell.Space.Argument) is { Transfer: Transfer.Copy, Size: > 0 } copy)
            return Bytes(syms, cell, syms.Arg(copy.Index, copy.Size * 8), 0);
        var bytes = new Sym?[cell.Size];
        if (cell.Space == LocalSpace.Frame)
        {
            var incomingBias = shapes.Abi.Convention.IncomingStackArgumentOffset(shapes.Abi.DataLayout);
            foreach (var (value, piece) in signature.StackInputs())
            {
                var content = Input(syms, value, piece);
                var pieceStart = piece.Register.Index + incomingBias;
                var start = Math.Max(cell.Start, pieceStart);
                var end = Math.Min(cell.End, pieceStart + content.Width / 8);
                if (start >= end) continue;
                for (var at = start; at < end; at++)
                    bytes[at - cell.Start] ??= syms.Slice(content, (int)(at - pieceStart) * 8, 8);
            }
        }
        return syms.Concat(bytes.Select(b => b ?? syms.Undef(8)));
    }

    /// <summary>值 value 从 valueByte 字节起覆盖单元的部分。</summary>
    private static Sym Bytes(SymTable syms, Cell cell, Sym value, long valueByte)
    {
        var parts = new List<Sym>();
        for (var b = 0; b < cell.Size; b++)
        {
            var at = cell.Start - valueByte + b;
            parts.Add(at >= 0 && (at + 1) * 8 <= value.Width ? syms.Slice(value, (int)at * 8, 8) : syms.Undef(8));
        }
        return syms.Concat(parts);
    }

    /// <summary>调用之后的单元内容：调用读取的原内容（没有时未定义）拼入各次写出的值。</summary>
    private static Sym Written(SymTable syms, Call call, Cell cell, IReadOnlyList<Sym> arguments)
    {
        var position = call.ArgumentIndex(cell.Storage);
        var content = position >= 0 ? arguments[position] : syms.Undef(cell.Size * 8);
        foreach (var access in call.Memory.Where(m => m.Write && m.Cell == cell.Storage).OrderBy(m => m.CellBit))
        {
            var written = syms.Slice(syms.Out(call, access.Value, access.ValueWidth), access.ValueBit, access.Width);
            var parts = new List<Sym>();
            if (access.CellBit > 0) parts.Add(syms.Slice(content, 0, access.CellBit));
            parts.Add(written);
            var end = access.CellBit + access.Width;
            if (end < content.Width) parts.Add(syms.Slice(content, end, content.Width - end));
            content = syms.Concat(parts);
        }
        return content;
    }

    /// <summary>IL 值的位宽：已知大小时为整个值，否则为各片之和。</summary>
    internal static int ValueWidth(MachineValue value) => value.Size > 0 ? value.Size * 8 : value.Pieces.Max(p => p.Offset * 8 + p.Width);
}

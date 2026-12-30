using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery;

/// <summary>
/// 方法的 ABI 边界：入口寄存器按本方法的机器签名对应到 IL 参数的片，调用定义的寄存器按被调用者的签名对应到返回值的片；
/// 局部内存单元的入口内容来自栈传入的实参或实参副本，调用写出的单元按 <see cref="CellAccess"/> 拼入写出的值。
/// </summary>
internal sealed class MethodEnvironment(MethodRef method, MachineSignature signature, CallShapes shapes) : IValueEnvironment
{
    private readonly Dictionary<Call, CallShape> calls = new(ReferenceEqualityComparer.Instance);

    public MachineSignature Signature => signature;
    public MemoryLayout Layout { get; set; } = new([]);

    public bool HasAbsolute(int width) => MathFunctions.Target(shapes.Types, UnOp.FAbs, width) is not null;

    public CallShape Shape(Call call)
    {
        if (!calls.TryGetValue(call, out var shape)) calls[call] = shape = shapes.Of(call, method);
        return shape;
    }

    // 仅向内存提升提供待证祖先共有的机器位置与读写范围，不改变类型求解中的调用身份。
    internal CallShape PromotionShape(Call call, IReadOnlyDictionary<CallSite, MachineSignature> signatures)
    {
        var shape = Shape(call);
        return shape.Signature is null && signatures.TryGetValue(call.Site, out var common)
            ? shape with { Signature = common } : shape;
    }

    internal MachineSignature? ConstructorSignature(CallBinding binding)
    {
        MachineSignature? common = null;
        foreach (var input in binding.ConstructorInputs)
        {
            if (shapes.Abi.Machine(input, out _) is not { } current) return null;
            if (common is not null && (common.StackSize != current.StackSize || !CallShapes.SameShape(common, current)
                || common.Arguments.Zip(current.Arguments).Any(a =>
                    ManagedTypes.IsReferenceType(a.First.Type) != ManagedTypes.IsReferenceType(a.Second.Type)))) return null;
            common = current;
        }
        return common;
    }

    public Sym? Entry(SymTable syms, Storage storage)
    {
        if (Layout.Of(storage) is { } cell) return Initial(syms, cell);
        if (signature.Return is { Transfer: Transfer.ResultBuffer } result && result.Pieces[0].Register == storage)
            return syms.Local(LocalSpace.Result, 0);
        foreach (var value in signature.Arguments)
            foreach (var piece in value.Pieces)
            {
                if (piece.Register != storage) continue;
                return value.Transfer switch
                {
                    Transfer.Value => syms.Slice(syms.Arg(value.Index, ValueWidth(value)), piece.Offset * 8, piece.Width),
                    Transfer.Reference => syms.Arg(value.Index, 64),
                    Transfer.Copy => syms.Local(LocalSpace.Copy(value.Index), 0),
                    Transfer.ResultBuffer => syms.Local(LocalSpace.Result, 0),
                    _ => null,
                };
            }
        if (signature.MethodInfo is { } info && info.Register == storage)
            return syms.Entity(new Symbol(SymbolKind.Method, method));
        return null;
    }

    public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments)
    {
        var storage = call.Results[index];
        if (Layout.Of(storage) is { } cell) return Written(syms, call, cell, arguments);
        if (call.Op is { } op && Runtime.RuntimeOps.Of(op.Kind)?.ResultWidths?.Invoke(call) is { } widths && index < widths.Count)
            return syms.Result(call, widths.Count == 1 ? 0 : index + 1, widths[index]);
        if (Shape(call).IsRuntime)
            return storage == shapes.Convention.IntegerResults[0] || call.Results.Length == 1 ? syms.Result(call, 0, 64) : null;
        if (Shape(call).Signature?.Return is not { } result) return null;
        if (result.Transfer == Transfer.ResultBuffer)
            return shapes.Convention.ResultBufferReturnedInIntegerResult
                && shapes.Convention.IntegerResults.Length > 0
                && storage == shapes.Convention.IntegerResults[0]
                && result.Pieces.Length > 0
                && call.ArgumentIndex(result.Pieces[0].Register) is >= 0 and var bufferArg
                ? arguments[bufferArg]
                : null;
        if (result.Transfer != Transfer.Value) return null;
        foreach (var piece in result.Pieces)
            if (piece.Register == storage)
                return syms.Slice(syms.Result(call, 0, ValueWidth(result)), piece.Offset * 8, piece.Width);
        return null;
    }

    /// <summary>
    /// 运行时元数据上的读取：类的虚表槽（Il2CppClass.vtable[slot] 的方法指针与 MethodInfo）为该类在此槽上的方法；
    /// 字符串字面量槽是该字面量（地址经路径拆分才成为常量时，L2 还没有机会识别）。
    /// </summary>
    public Sym? MetadataRead(SymTable syms, Sym address, int width)
    {
        if (width != 64) return null;
        if (SymTable.Resolve(address) is ConstSym constant && shapes.Facts.Usages.At(constant.Value) is { Usage.Kind: UsageKind.StringLiteral } slot)
            return syms.Entity(new Symbol(SymbolKind.String, slot.Usage.Value));
        // 接口分派的查找结果是 VirtualInvokeData { methodPtr; method }：偏移 8 处是该槽接口方法的 MethodInfo。
        var resolved = SymTable.Resolve(address);
        var (lookup, lookupOffset) = resolved switch
        {
            ResultSym r => (r, 0L),
            OpSym { Op.Kind: OperatorKind.Binary, Args: [ResultSym r, ConstSym c] } add when add.Op.Binary == BinOp.Add => (r, c.Signed),
            _ => (null, 0L),
        };
        if (lookup is { Site: Call { Op: { Kind: OpKind.InterfaceInvokeData, Operand: ValueTuple<object?, int> { Item1: DefinitionRef itf } slotOperand } } }
            && lookupOffset == shapes.Facts.RuntimeLayout.VirtualInvokeDataMethod)
            return DispatchResolution.Slot(itf, slotOperand.Item2, interfaceOnly: true) is { } interfaceMethod
                ? syms.Entity(new Symbol(SymbolKind.Method, interfaceMethod)) : null;
        var (entity, offset) = resolved switch
        {
            EntitySym e => (e, 0L),
            OpSym { Op.Kind: OperatorKind.Binary, Args: [EntitySym e, ConstSym c] } add when add.Op.Binary == BinOp.Add => (e, c.Signed),
            // 刚分配或刚装箱的对象，类就是分配时的那个，虚表槽上是哪个方法也就定了。Nullable<T> 装箱得到的是装着 T 的箱子，不算。
            OpSym { Op.Kind: OperatorKind.Binary, Args: [ReadSym { Width: 64, Address: ResultSym { Index: 0, Site.Op: { Kind: OpKind.NewObject or OpKind.Box, Operand: TypeRef made } fresh } }, ConstSym c] } add
                when add.Op.Binary == BinOp.Add && (fresh.Kind == OpKind.NewObject || ManagedTypes.BoxesToObject(made)) =>
                ((EntitySym)syms.Entity(new Symbol(SymbolKind.Class, made)), c.Signed),
            _ => (null, 0L),
        };
        // 类的 static_fields 指针即该类的静态字段区（与 L2 的元数据符号规则相同）；路径拆分之后类才成为常量时在这里补上。
        if (entity is { Symbol: { Kind: SymbolKind.Class, Value: TypeRef staticOwner } } && offset == shapes.Facts.RuntimeLayout.ClassStaticFields)
            return syms.Entity(new Symbol(SymbolKind.StaticFields, staticOwner));
        if (entity is not { Symbol: { Kind: SymbolKind.Class, Value: DefinitionRef owner } } || offset < shapes.Facts.RuntimeLayout.ClassVtable) return null;
        var within = offset - shapes.Facts.RuntimeLayout.ClassVtable;
        if (within % shapes.Facts.RuntimeLayout.VirtualInvokeDataSize is not (0 or 8)) return null;
        return DispatchResolution.Slot(owner, (int)(within / shapes.Facts.RuntimeLayout.VirtualInvokeDataSize), interfaceOnly: false) is { } method
            ? syms.Entity(new Symbol(SymbolKind.Method, method)) : null;
    }

    public Sym Frame(SymTable syms, long frameOffset)
    {
        var (space, offset) = ResolveFrame(signature, shapes.Abi, frameOffset);
        return syms.Local(space, offset);
    }

    internal static (LocalSpace Space, long Offset) ResolveFrame(MachineSignature signature, IManagedAbi abi, long frameOffset)
    {
        if (abi.Convention.IncomingStackParametersPrivate)
        {
            var incomingBase = abi.Convention.IncomingStackArgumentOffset(abi.DataLayout);
            foreach (var arg in signature.Arguments)
            {
                if (!IsPrivateStackValueParameter(arg, abi)) continue;
                var start = incomingBase + arg.Pieces.Min(p => (long)p.Register.Index);
                if (frameOffset >= start && frameOffset < start + arg.Size)
                    return (LocalSpace.Copy(arg.Index), frameOffset - start);
            }
        }
        return (LocalSpace.Frame, frameOffset);
    }

    internal static bool IsPrivateStackValueParameter(MachineValue value, IManagedAbi abi) =>
        value.Transfer == Transfer.Value && value.Size > 0
        && abi.Kind(value.Type) == ValueKind.Struct
        && value.Pieces.Length > 0 && value.Pieces.All(p => p.Register.Bank == Bank.Stack);

    /// <summary>单元恰好是哪个按值经栈传入的实参的槽；不是时为 null。</summary>
    public int? StackArgument(Cell cell)
    {
        if (cell.Space != LocalSpace.Frame) return null;
        var incomingBase = shapes.Convention.IncomingStackArgumentOffset(shapes.Facts.Abi.DataLayout);
        return signature.Arguments.Where(v => v is { Transfer: Transfer.Value, Pieces: [{ Offset: 0, Register: { Bank: Bank.Stack, Index: var at } }] } && incomingBase + at == cell.Start && cell.Size <= v.Size)
            .Select(v => (int?)v.Index).FirstOrDefault();
    }

    /// <summary>单元的入口内容：栈传入的实参、实参副本的对应字节，其余未定义。</summary>
    private Sym Initial(SymTable syms, Cell cell)
    {
        var bytes = new Sym?[cell.Size];
        if (cell.Space.Kind == LocalKind.Argument && signature.Arguments.FirstOrDefault(a => a.Index == cell.Space.Argument) is { Size: > 0 } copy)
            return Bytes(syms, cell, syms.Arg(copy.Index, copy.Size * 8), 0);
        if (cell.Space == LocalSpace.Frame)
        {
            var incomingBase = shapes.Convention.IncomingStackArgumentOffset(shapes.Facts.Abi.DataLayout);
            foreach (var value in signature.Arguments)
                foreach (var piece in value.Pieces.Where(p => p.Register.Bank == Bank.Stack))
                {
                    Sym? content = value.Transfer switch
                    {
                        Transfer.Value => syms.Slice(syms.Arg(value.Index, ValueWidth(value)), piece.Offset * 8, piece.Width),
                        Transfer.Reference => syms.Arg(value.Index, 64),
                        Transfer.Copy => syms.Local(LocalSpace.Copy(value.Index), 0),
                        Transfer.ResultBuffer => syms.Local(LocalSpace.Result, 0),
                        _ => null,
                    };
                    if (content is null) continue;
                    for (var b = 0; b < content.Width / 8; b++)
                    {
                        var at = incomingBase + piece.Register.Index + b - cell.Start;
                        if (at >= 0 && at < cell.Size) bytes[at] = syms.Slice(content, b * 8, 8);
                    }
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

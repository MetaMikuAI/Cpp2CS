using System.Reflection;
using Cpp2CS.Ir;

namespace Cpp2CS.Front.X64;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// IL2CPP 托管方法的 Microsoft x64 (Win64) ABI 签名分类与机器位置：
/// - 前 4 个参数槽按位置共享（PositionalSlots）：整数/指针占 rcx、rdx、r8、r9，标量浮点占 xmm0–xmm3；
///   第 5 个参数槽起经栈传递，位于调用点 SP + 0x20 + (slot - 4) * 8（每槽固定 8 字节，跳过 32 字节影子空间）。
/// - 标量整数/指针返回占 rax，标量浮点返回占 xmm0。
/// - 结构体按字节大小分类（不看内部字段类型）：
///   - 大小为 1、2、4、8 字节：按值占单个通用寄存器槽（返回占 rax，实参占对应槽的 GPR 或 8 字节栈槽）；
///   - 其余大小（3、5、6、7 或大于 8 字节）：
///     - 作返回值时，隐藏返回缓冲区指针（sret）占第 0 槽 rcx（将实例方法的 this 后移至 rdx），且被调方同时在 rax 返回该指针；
///     - 作实参时，由调用方拷贝副本并传入 8 字节副本指针（占对应槽的 GPR 或栈槽，Transfer.Copy）。
/// - 完全共享的类型参数按指针占一个参数槽；其返回缓冲区作为显式参数放在实参之后、MethodInfo 之前（且 C++ 返回 void，不在 rax 返回）。
/// - 隐藏的 MethodInfo* 占最后一个参数槽（前 4 槽内走 GPR，否则进入栈实参区）。
/// </summary>
public sealed class Win64ManagedAbi(ITypeLayouts layouts, TargetDataLayout? dataLayout = null, CallingConvention? convention = null) : IManagedAbi
{
    public TargetDataLayout DataLayout { get; } = dataLayout ?? TargetDataLayout.PeX64;
    public CallingConvention Convention { get; } = convention ?? X64Machine.CreateWin64Convention();

    private int MaxRegisterSlots => Math.Min(Convention.IntegerArguments.Length, Convention.FloatArguments.Length);

    public static bool SharedValue(TypeRef type) => SharedTypes.IsVariableSized(type);
    private static bool IsByValueStructSize(int size) => size is 1 or 2 or 4 or 8;

    public ValueKind? Kind(TypeRef type)
    {
        switch (type)
        {
            case PrimitiveRef { Name: "void" }:
                return ValueKind.Void;
            case PointerRef or ByRefRef or ArrayRef:
                return ValueKind.Integer;
            case GenericParameterRef generic:
                return generic.IsReference ? ValueKind.Reference : generic.NativeScalar is { } scalar ? Kind(scalar)
                    : generic.NativeAggregate is not null ? ValueKind.Struct : null;
            case DefinitionRef d:
                if (SharedValue(d)) return null;
                var t = d.Definition;
                if (t.Assembly == "mscorlib.dll" && t.Namespace == "System" && t.DeclaringType is null)
                    switch (t.Name)
                    {
                        case "Void": return ValueKind.Void;
                        case "Single": return ValueKind.Float;
                        case "Double": return ValueKind.Double;
                    }
                if (!t.IsValueType) return ValueKind.Reference;
                if (t.IsEnum) return ValueKind.Integer;
                return PrimitiveOrStruct(d);
            default:
                return null;
        }
    }

    private static ValueKind PrimitiveOrStruct(DefinitionRef d)
    {
        var t = d.Definition;
        return t.Assembly == "mscorlib.dll" && t.Namespace == "System" && t.DeclaringType is null
            && t.Name is "Boolean" or "SByte" or "Byte" or "Int16" or "UInt16" or "Char" or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr"
            ? ValueKind.Integer : ValueKind.Struct;
    }

    public int Size(TypeRef type) => layouts.TrySizeAndAlignment(type)?.Size ?? -1;

    public IReadOnlyList<(TypeRef Type, int Offset)>? Fields(DefinitionRef type) =>
        layouts.Of(type) is { } layout ? layout.Fields.Select(f => (f.Type, f.Offset - DataLayout.ObjectHeaderSize)).ToList() : null;

    private int ScalarBits(TypeRef type, ValueKind? kind)
    {
        if (kind is null or ValueKind.Void or ValueKind.Struct) return -1;
        var bytes = Size(type);
        return bytes is > 0 and <= int.MaxValue / 8 ? bytes * 8 : -1;
    }

    public AbiSignature? Classify(MethodRef method, out string? problem)
    {
        problem = null;
        var definition = method.Method;
        var slot = 0;

        // 1. 先分类非完全共享的返回值：非 1/2/4/8 字节的结构体占用第 0 参数槽 rcx 作为隐藏 sret 指针。
        var returnType = method.Concrete(definition.ReturnType);
        var sharedReturn = SharedValue(returnType);
        AbiValue? result = null;
        if (!sharedReturn)
        {
            result = ClassifyReturn(returnType, out problem);
            if (problem is not null)
            {
                problem = $"返回值: {problem}";
                return null;
            }
            if (result is { Passing: Passing.Indirect })
                slot++; // 消耗第 0 槽 rcx
        }

        // 2. 实例接收者 this（IL2CPP 托管方法为 IL2CPP_EXTERN_C 自由函数，sret 在 __this 之前）
        AbiValue? self = null;
        if (!definition.IsStatic)
        {
            var owner = method.DeclaringType;
            var selfType = definition.Owner.IsValueType ? new ByRefRef(owner) : owner;
            self = slot < MaxRegisterSlots
                ? new AbiValue(selfType, Passing.Registers, [new AbiPiece(Convention.IntegerArguments[slot++], 64, 0)])
                : new AbiValue(selfType, Passing.Stack, []);
            if (self.Passing == Passing.Stack) slot++;
        }

        // 3. 显式参数（整数、浮点、结构体共享同一位置序号）
        var parameters = new AbiValue[definition.Parameters.Count];
        for (var i = 0; i < parameters.Length; i++)
        {
            if (ClassifyArgument(method.Concrete(definition.Parameters[i].Type), ref slot, out problem) is not { } value)
            {
                problem = $"参数 {definition.Parameters[i].Name}: {problem}";
                return null;
            }
            parameters[i] = value;
        }

        // 4. 完全共享返回缓冲区：IL2CPP 生成在显式参数之后、MethodInfo 之前
        if (sharedReturn)
        {
            if (slot >= MaxRegisterSlots)
            {
                problem = "完全共享返回缓冲区的栈传递尚未支持";
                return null;
            }
            result = new AbiValue(returnType, Passing.Indirect, [new AbiPiece(Convention.IntegerArguments[slot++], 64, 0)]);
        }

        // 5. 隐藏 MethodInfo*
        AbiPiece? methodInfo = slot < MaxRegisterSlots
            ? new AbiPiece(Convention.IntegerArguments[slot], 64, 0)
            : null;

        return new AbiSignature(self, parameters, methodInfo, result);
    }

    public AbiValue? ClassifyReturn(TypeRef type, out string? problem)
    {
        problem = null;
        switch (Kind(type))
        {
            case ValueKind.Void:
                return null;
            case null:
                problem = $"无法确定类别的类型 {type}";
                return null;
            case ValueKind.Struct:
                {
                    var size = Size(type);
                    if (size <= 0)
                    {
                        problem = $"大小未知的结构 {type}";
                        return null;
                    }
                    // Win64：1/2/4/8 字节结构体（无论内部字段是否为浮点）一律在 rax 按值返回；其余经第 0 槽 rcx 间接返回。
                    if (IsByValueStructSize(size))
                        return new AbiValue(type, Passing.Registers, [new AbiPiece(Convention.IntegerResults[0], size * 8, 0)]);
                    return new AbiValue(type, Passing.Indirect, [new AbiPiece(Convention.IntegerArguments[0], 64, 0)]);
                }
            case { } scalar:
                {
                    var width = ScalarBits(type, scalar);
                    if (width is not (8 or 16 or 32 or 64))
                    {
                        problem = $"无法确定标量位宽 {type}";
                        return null;
                    }
                    var reg = scalar is ValueKind.Float or ValueKind.Double ? Convention.FloatResults[0] : Convention.IntegerResults[0];
                    return new AbiValue(type, Passing.Registers, [new AbiPiece(reg, width, 0)]);
                }
        }
    }

    private AbiValue? ClassifyArgument(TypeRef type, ref int slot, out string? problem)
    {
        problem = null;
        if (SharedValue(type))
        {
            if (slot < MaxRegisterSlots)
                return new AbiValue(type, Passing.Shared, [new AbiPiece(Convention.IntegerArguments[slot++], 64, 0)]);
            slot++;
            return new AbiValue(type, Passing.Stack, []);
        }

        switch (Kind(type))
        {
            case null:
                problem = $"无法确定类别的类型 {type}";
                return null;
            case ValueKind.Void:
                problem = "void 参数";
                return null;
            case ValueKind.Struct:
                {
                    var size = Size(type);
                    if (size <= 0)
                    {
                        problem = $"大小未知的结构 {type}";
                        return null;
                    }
                    if (IsByValueStructSize(size))
                    {
                        if (slot < MaxRegisterSlots)
                            return new AbiValue(type, Passing.Registers, [new AbiPiece(Convention.IntegerArguments[slot++], size * 8, 0)]);
                        slot++;
                        return new AbiValue(type, Passing.Stack, []);
                    }
                    // 非 1/2/4/8 字节结构体按副本指针传入（占对应槽的 GPR 或栈槽）
                    if (slot < MaxRegisterSlots)
                        return new AbiValue(type, Passing.Indirect, [new AbiPiece(Convention.IntegerArguments[slot++], 64, 0)]);
                    slot++;
                    return new AbiValue(type, Passing.Stack, []);
                }
            case { } scalar:
                {
                    var width = ScalarBits(type, scalar);
                    if (width is not (8 or 16 or 32 or 64))
                    {
                        problem = $"无法确定标量位宽 {type}";
                        return null;
                    }
                    if (slot < MaxRegisterSlots)
                    {
                        var reg = scalar is ValueKind.Float or ValueKind.Double ? Convention.FloatArguments[slot] : Convention.IntegerArguments[slot];
                        slot++;
                        return new AbiValue(type, Passing.Registers, [new AbiPiece(reg, width, 0)]);
                    }
                    slot++;
                    return new AbiValue(type, Passing.Stack, []);
                }
        }
    }

    public MachineSignature? Machine(MethodRef method, out string? problem)
    {
        if (Classify(method, out problem) is not { } signature) return null;
        var stack = StackArguments(signature);
        var arguments = new List<MachineValue>();
        if (signature.This is { } self)
        {
            if (self.Passing == Passing.Stack)
            {
                var slot = stack.Parameters.Single(p => p.Index == -1);
                var piece = new AbiPiece(Storage.Slot(slot.Offset), 64, 0);
                arguments.Add(self.Type is ByRefRef ? Direct(-1, self.Type, [piece], 0)
                    : new(-1, self.Type, Transfer.Value, [piece], 8, MemoryAccess.None));
            }
            else
            {
                arguments.Add(self.Type is ByRefRef ? Direct(-1, self.Type, self.Pieces, 0)
                    : new(-1, self.Type, Transfer.Value, self.Pieces, self.Pieces[0].Width / 8, MemoryAccess.None));
            }
        }

        for (var i = 0; i < signature.Parameters.Length; i++)
        {
            var value = signature.Parameters[i];
            var attributes = method.Method.Parameters[i].Attributes;
            if (value.Passing == Passing.Stack)
            {
                var slot = stack.Parameters.Single(p => p.Index == i);
                if (slot.Indirect)
                {
                    var copySize = SharedValue(value.Type) ? -1 : Size(value.Type);
                    arguments.Add(new(i, value.Type, Transfer.Copy, [new AbiPiece(Storage.Slot(slot.Offset), 64, 0)], copySize, MemoryAccess.Read));
                }
                else
                {
                    var pieces = StackPieces(slot);
                    arguments.Add(Direct(i, value.Type,
                        pieces.Length > 0 ? pieces : [new AbiPiece(Storage.Slot(slot.Offset), slot.Size * 8, 0)],
                        attributes));
                }
                continue;
            }
            arguments.Add(value.Passing switch
            {
                Passing.Indirect => new(i, value.Type, Transfer.Copy, value.Pieces, Size(value.Type), MemoryAccess.Read),
                Passing.Shared => new(i, value.Type, Transfer.Copy, value.Pieces, -1, MemoryAccess.Read),
                _ => Direct(i, value.Type, value.Pieces, attributes),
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

    private MachineValue Direct(int index, TypeRef type, AbiPiece[] pieces, ParameterAttributes attributes)
    {
        if (type is not ByRefRef byRef) return new(index, type, Transfer.Value, pieces, Size(type), MemoryAccess.None);
        var direction = attributes & (ParameterAttributes.In | ParameterAttributes.Out);
        var access = direction == ParameterAttributes.Out ? MemoryAccess.Write : direction == ParameterAttributes.In ? MemoryAccess.Read : MemoryAccess.ReadWrite;
        return new(index, type, Transfer.Reference, pieces, SharedTypes.IsVariableSized(byRef.Element) ? -1 : Size(byRef.Element), access);
    }

    public MachineSignature Invoker(MethodRef method)
    {
        var arguments = new List<MachineValue>();
        AbiPiece Piece(int index) => index < Convention.IntegerArguments.Length
            ? new AbiPiece(Convention.IntegerArguments[index], 64, 0)
            : new AbiPiece(Storage.Slot(Convention.ShadowSpaceSize + (index - Convention.IntegerArguments.Length) * 8), 64, 0);

        if (!method.Method.IsStatic)
        {
            var type = method.DeclaringType;
            var reference = ManagedTypes.IsReferenceType(type);
            arguments.Add(new(-1, reference ? type : new ByRefRef(type), reference ? Transfer.Value : Transfer.Reference,
                [Piece(0)], reference ? 8 : SharedValue(type) ? -1 : Size(type), reference ? MemoryAccess.None : MemoryAccess.ReadWrite));
        }
        for (var index = 0; index < method.Method.Parameters.Count; index++)
        {
            var type = method.Concrete(method.Method.Parameters[index].Type);
            var piece = Piece(arguments.Count);
            if (type is ByRefRef || ManagedTypes.IsReferenceType(type))
                arguments.Add(Direct(index, type, [piece], method.Method.Parameters[index].Attributes));
            else arguments.Add(new(index, type, Transfer.Copy, [piece], SharedValue(type) ? -1 : Size(type), MemoryAccess.Read));
        }
        var info = Piece(arguments.Count);
        var returned = method.Concrete(method.Method.ReturnType);
        var result = ManagedTypes.IsVoid(returned) ? null : new MachineValue(MachineSignature.ReturnIndex, returned,
            Transfer.ResultBuffer, [Piece(arguments.Count + 1)], SharedValue(returned) ? -1 : Size(returned), MemoryAccess.Write);
        var totalSlots = arguments.Count + 1 + (result is null ? 0 : 1);
        var stackSize = totalSlots > Convention.IntegerArguments.Length
            ? Convention.ShadowSpaceSize + (totalSlots - Convention.IntegerArguments.Length) * 8
            : 0;
        return new(arguments.ToArray(), result, info, stackSize);
    }

    public MachineSignature ConstrainedInvoker(TypeRef constraint, MethodRef method) => Constrain(Invoker(method), constraint);

    public MachineSignature? ConstrainedMachine(TypeRef constraint, MethodRef method) =>
        Machine(method, out _) is { } signature ? Constrain(signature, constraint) : null;

    private MachineSignature Constrain(MachineSignature signature, TypeRef constraint) => signature with
    {
        Arguments = signature.Arguments.Select(a => a.Index == -1
            ? Direct(-1, new ByRefRef(constraint), a.Pieces, 0) : a).ToArray(),
    };

    public AbiPiece? MethodInfoPiece(AbiSignature signature) => MethodInfoPiece(signature, null);

    private AbiPiece? MethodInfoPiece(AbiSignature signature, StackAbiSignature? stack) =>
        signature.MethodInfo ?? ((stack ?? StackArguments(signature)).MethodInfoOffset is { } offset
            ? new AbiPiece(Storage.Slot(offset), 64, 0) : null);

    public StackAbiSignature StackArguments(AbiSignature signature)
    {
        var hasStack = signature.This is { Passing: Passing.Stack }
            || signature.Parameters.Any(p => p.Passing == Passing.Stack)
            || signature.MethodInfo is null;
        if (!hasStack) return new([], null, 0);

        // Win64 栈实参区在 32 字节影子空间之后，每个槽固定 8 字节。
        var stack = Convention.ShadowSpaceSize;
        var parameters = new List<StackAbiValue>();

        if (signature.This is { Passing: Passing.Stack } self)
        {
            parameters.Add(new(-1, self.Type, stack, 8, Indirect: false));
            stack += 8;
        }
        for (var i = 0; i < signature.Parameters.Length; i++)
        {
            var value = signature.Parameters[i];
            if (value.Passing != Passing.Stack) continue;
            var indirect = SharedValue(value.Type)
                || (Kind(value.Type) == ValueKind.Struct && !IsByValueStructSize(Size(value.Type)));
            if (indirect)
            {
                parameters.Add(new(i, value.Type, stack, 8, Indirect: true));
            }
            else
            {
                var shape = layouts.SizeAndAlignment(value.Type);
                parameters.Add(new(i, value.Type, stack, shape.Size, Indirect: false));
            }
            stack += 8;
        }
        int? methodInfo = null;
        if (signature.MethodInfo is null)
        {
            methodInfo = stack;
            stack += 8;
        }
        return new(parameters.ToArray(), methodInfo, stack);
    }

    public AbiPiece[] StackPieces(StackAbiValue value)
    {
        if (value.Indirect || Kind(value.Type) != ValueKind.Struct || value.Size <= 0) return [];
        return [new AbiPiece(Storage.Slot(value.Offset), value.Size * 8, 0)];
    }
}

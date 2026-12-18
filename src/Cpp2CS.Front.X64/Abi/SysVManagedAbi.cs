using System.Reflection;
using Cpp2CS.Ir;

namespace Cpp2CS.Front.X64;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// IL2CPP 托管方法的 System V AMD64 ABI 签名分类与机器位置（遵循 System V AMD64 ABI 规范）：
/// - 整数实参占 rdi、rsi、rdx、rcx、r8、r9（6 个），浮点/SSE 实参占 xmm0–xmm7（8 个）。
/// - 整数返回占 rax、rdx（2 个），浮点/SSE 返回占 xmm0、xmm1（2 个）。
/// - 大于 16 字节或含未对齐字段的结构体归为 MEMORY：
///   - 作返回值时，调用方传入隐藏返回缓冲区指针，占用首个整数参数寄存器 rdi（将实例方法的 this 后移至 rsi）；
///   - 作实参时，直接按值拷贝到调用栈（不经间接指针，不消耗寄存器）。
/// - 不超过 16 字节的结构体按每 8 字节（eightbyte）递归分类合并（INTEGER 优先于 SSE）；
///   任一 eightbyte 缺少可用寄存器时，整体回退到栈上且不消耗任何寄存器（all-or-nothing）。
/// - 完全共享的类型参数按指针占一个整数位置；其返回缓冲区作为显式参数放在实参之后、MethodInfo 之前。
/// - 隐藏的 MethodInfo* 占最后一个整数参数位置（寄存器不足时进入栈实参区）。
/// </summary>
public sealed class SysVManagedAbi(ITypeLayouts layouts, TargetDataLayout? dataLayout = null, CallingConvention? convention = null) : IManagedAbi
{
    private enum EightbyteClass : byte { NoClass, Sse, Integer, Memory }

    public TargetDataLayout DataLayout { get; } = dataLayout ?? TargetDataLayout.ElfX64;
    public CallingConvention Convention { get; } = convention ?? X64Machine.CreateSysVConvention();

    private int MaxIntegerArguments => Convention.IntegerArguments.Length;
    private int MaxFloatArguments => Convention.FloatArguments.Length;

    public static bool SharedValue(TypeRef type) => SharedTypes.IsVariableSized(type);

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
        int gpr = 0, vec = 0;

        // 1. 先分类非完全共享的返回值：若为 MEMORY 结构体，隐藏返回指针占用首个整数实参（rdi）！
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
                gpr++; // 消耗 rdi
        }

        // 2. 实例接收者 this
        AbiValue? self = null;
        if (!definition.IsStatic)
        {
            var owner = method.DeclaringType;
            var selfType = definition.Owner.IsValueType ? new ByRefRef(owner) : owner;
            self = gpr < MaxIntegerArguments
                ? new AbiValue(selfType, Passing.Registers, [new AbiPiece(Convention.IntegerArguments[gpr++], 64, 0)])
                : new AbiValue(selfType, Passing.Stack, []);
        }

        // 3. 显式参数
        var parameters = new AbiValue[definition.Parameters.Count];
        for (var i = 0; i < parameters.Length; i++)
        {
            if (ClassifyArgument(method.Concrete(definition.Parameters[i].Type), ref gpr, ref vec, out problem) is not { } value)
            {
                problem = $"参数 {definition.Parameters[i].Name}: {problem}";
                return null;
            }
            parameters[i] = value;
        }

        // 4. 完全共享返回缓冲区：IL2CPP 生成在显式参数之后、MethodInfo 之前
        if (sharedReturn)
        {
            if (gpr >= MaxIntegerArguments)
            {
                problem = "完全共享返回缓冲区的栈传递尚未支持";
                return null;
            }
            result = new AbiValue(returnType, Passing.Indirect, [new AbiPiece(Convention.IntegerArguments[gpr++], 64, 0)]);
        }

        // 5. 隐藏 MethodInfo*
        AbiPiece? methodInfo = gpr < MaxIntegerArguments
            ? new AbiPiece(Convention.IntegerArguments[gpr], 64, 0)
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
                    if (!TryClassifyStruct(type, size, out var classes, out problem))
                        return null;
                    if (classes is null)
                        return new AbiValue(type, Passing.Indirect, [new AbiPiece(Convention.IntegerArguments[0], 64, 0)]);

                    var pieces = new List<AbiPiece>(classes.Length);
                    int retGpr = 0, retSse = 0;
                    for (var k = 0; k < classes.Length; k++)
                    {
                        var width = Math.Min(8, size - k * 8) * 8;
                        switch (classes[k])
                        {
                            case EightbyteClass.Integer:
                                pieces.Add(new AbiPiece(Convention.IntegerResults[retGpr++], width, k * 8));
                                break;
                            case EightbyteClass.Sse:
                                pieces.Add(new AbiPiece(Convention.FloatResults[retSse++], width, k * 8));
                                break;
                            case EightbyteClass.NoClass:
                                break;
                            default:
                                problem = $"结构体 {type} 分类结果异常";
                                return null;
                        }
                    }
                    return new AbiValue(type, Passing.Registers, pieces.ToArray());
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

    private AbiValue? ClassifyArgument(TypeRef type, ref int gpr, ref int vec, out string? problem)
    {
        problem = null;
        if (SharedValue(type))
        {
            if (gpr >= MaxIntegerArguments)
            {
                problem = "完全共享参数的栈传递尚未支持";
                return null;
            }
            return new AbiValue(type, Passing.Shared, [new AbiPiece(Convention.IntegerArguments[gpr++], 64, 0)]);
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
                    if (!TryClassifyStruct(type, size, out var classes, out problem))
                        return null;
                    if (classes is null)
                        // SysV MEMORY 实参直接按值放栈上，不消耗任何寄存器
                        return new AbiValue(type, Passing.Stack, []);

                    int needGpr = 0, needSse = 0;
                    foreach (var cls in classes)
                    {
                        if (cls == EightbyteClass.Integer) needGpr++;
                        else if (cls == EightbyteClass.Sse) needSse++;
                    }
                    // SysV §3.2.3 all-or-nothing：任一 eightbyte 缺少寄存器则整体入栈，且回退寄存器计数
                    if (gpr + needGpr > MaxIntegerArguments || vec + needSse > MaxFloatArguments)
                        return new AbiValue(type, Passing.Stack, []);

                    var pieces = new List<AbiPiece>(classes.Length);
                    for (var k = 0; k < classes.Length; k++)
                    {
                        var width = Math.Min(8, size - k * 8) * 8;
                        switch (classes[k])
                        {
                            case EightbyteClass.Integer:
                                pieces.Add(new AbiPiece(Convention.IntegerArguments[gpr++], width, k * 8));
                                break;
                            case EightbyteClass.Sse:
                                pieces.Add(new AbiPiece(Convention.FloatArguments[vec++], width, k * 8));
                                break;
                            case EightbyteClass.NoClass:
                                break;
                        }
                    }
                    return new AbiValue(type, Passing.Registers, pieces.ToArray());
                }
            case { } scalar:
                {
                    var width = ScalarBits(type, scalar);
                    if (width is not (8 or 16 or 32 or 64))
                    {
                        problem = $"无法确定标量位宽 {type}";
                        return null;
                    }
                    if (scalar is ValueKind.Float or ValueKind.Double)
                    {
                        if (vec >= MaxFloatArguments) return new AbiValue(type, Passing.Stack, []);
                        return new AbiValue(type, Passing.Registers, [new AbiPiece(Convention.FloatArguments[vec++], width, 0)]);
                    }
                    if (gpr >= MaxIntegerArguments) return new AbiValue(type, Passing.Stack, []);
                    return new AbiValue(type, Passing.Registers, [new AbiPiece(Convention.IntegerArguments[gpr++], width, 0)]);
                }
        }
    }

    /// <summary>
    /// 按 SysV AMD64 §3.2.3 对结构体分类。
    /// 返回 true 时：classes 为 null 表示 MEMORY（超过 16 字节或含未对齐字段）；否则长度为 1 或 2，给出各 eightbyte 的类别。
    /// </summary>
    private bool TryClassifyStruct(TypeRef type, int size, out EightbyteClass[]? classes, out string? problem)
    {
        problem = null;
        if (size > 16)
        {
            classes = null;
            return true;
        }
        var unwrapped = type is GenericParameterRef { NativeAggregate: { } aggregate } ? aggregate : type;
        if (unwrapped is not DefinitionRef def || layouts.Of(def) is not { } layout)
        {
            classes = null;
            problem = $"结构体 {type} 缺少字段布局";
            return false;
        }

        var count = (size + 7) / 8;
        var slots = new EightbyteClass[count];

        if (!ClassifyFields(def, 0, slots, out var isMemory, out problem))
        {
            classes = null;
            return false;
        }
        if (isMemory)
        {
            classes = null;
            return true;
        }

        // IL2CPP 为空结构体或显式 ClassSize 的尾部填充生成 uint8_t __padding[N] 联合体，
        // 使没有显式字段的空结构体 / 填充 eightbyte 归为 INTEGER。
        if (layout.Fields.Count == 0 || (def.Definition.Attributes & TypeAttributes.ExplicitLayout) != 0
            || def.Definition.ClassSizeIsDefault == false)
        {
            for (var k = 0; k < count; k++)
                if (slots[k] == EightbyteClass.NoClass)
                    slots[k] = EightbyteClass.Integer;
        }
        else if (slots.All(s => s == EightbyteClass.NoClass))
        {
            slots[0] = EightbyteClass.Integer;
        }

        classes = slots;
        return true;
    }

    private bool ClassifyFields(DefinitionRef def, int baseOffset, EightbyteClass[] slots, out bool isMemory, out string? problem)
    {
        isMemory = false;
        problem = null;
        if (layouts.Of(def) is not { } layout)
        {
            problem = $"嵌套结构体 {def} 缺少字段布局";
            return false;
        }

        var header = DataLayout.ObjectHeaderSize;
        foreach (var field in layout.Fields)
        {
            var fieldOffset = baseOffset + (field.Offset - header);
            if (fieldOffset < 0)
            {
                problem = $"字段 {field.Field} 偏移异常 ({fieldOffset})";
                return false;
            }
            var fieldType = field.Type;
            var fieldKind = Kind(fieldType);
            if (fieldKind is null)
            {
                problem = $"字段 {field.Field} 类型类别未知 ({fieldType})";
                return false;
            }

            if (fieldKind == ValueKind.Struct)
            {
                var nested = fieldType is GenericParameterRef { NativeAggregate: { } agg } ? agg : fieldType;
                if (nested is not DefinitionRef nestedDef)
                {
                    problem = $"嵌套结构体 {fieldType} 缺少定义";
                    return false;
                }
                if (!ClassifyFields(nestedDef, fieldOffset, slots, out isMemory, out problem))
                    return false;
                if (isMemory) return true;
                continue;
            }

            var shape = layouts.TrySizeAndAlignment(fieldType);
            if (shape is not { Size: > 0, Alignment: > 0 } s)
            {
                problem = $"字段 {field.Field} 大小或对齐未知 ({fieldType})";
                return false;
            }
            // SysV ABI：含未对齐字段的聚合整体归为 MEMORY
            if (fieldOffset % s.Alignment != 0)
            {
                isMemory = true;
                return true;
            }
            var firstEightbyte = fieldOffset / 8;
            var lastEightbyte = (fieldOffset + s.Size - 1) / 8;
            if (firstEightbyte >= slots.Length || lastEightbyte >= slots.Length)
            {
                isMemory = true;
                return true;
            }
            var leafClass = fieldKind.Value is ValueKind.Float or ValueKind.Double ? EightbyteClass.Sse : EightbyteClass.Integer;
            for (var eb = firstEightbyte; eb <= lastEightbyte; eb++)
            {
                slots[eb] = Merge(slots[eb], leafClass);
                if (slots[eb] == EightbyteClass.Memory)
                {
                    isMemory = true;
                    return true;
                }
            }
        }
        return true;
    }

    private static EightbyteClass Merge(EightbyteClass a, EightbyteClass b)
    {
        if (a == b) return a;
        if (a == EightbyteClass.NoClass) return b;
        if (b == EightbyteClass.NoClass) return a;
        if (a == EightbyteClass.Memory || b == EightbyteClass.Memory) return EightbyteClass.Memory;
        if (a == EightbyteClass.Integer || b == EightbyteClass.Integer) return EightbyteClass.Integer;
        return EightbyteClass.Sse;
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
                // SysV 全部栈实参（含 >16B 结构体）均按值直接落在栈实参区，Indirect 恒为 false。
                var pieces = StackPieces(slot);
                arguments.Add(Direct(i, value.Type,
                    pieces.Length > 0 ? pieces : [new AbiPiece(Storage.Slot(slot.Offset), slot.Size * 8, 0)],
                    attributes));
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
            : new AbiPiece(Storage.Slot((index - Convention.IntegerArguments.Length) * 8), 64, 0);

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
        var stackSize = Math.Max(0, totalSlots - Convention.IntegerArguments.Length) * 8;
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
        var stack = 0;
        var parameters = new List<StackAbiValue>();
        static int Round(int n, int alignment) => checked((n + alignment - 1) / alignment * alignment);

        if (signature.This is { Passing: Passing.Stack } self)
        {
            parameters.Add(new(-1, self.Type, stack, 8, Indirect: false));
            stack += 8;
        }
        for (var i = 0; i < signature.Parameters.Length; i++)
        {
            var value = signature.Parameters[i];
            if (value.Passing != Passing.Stack) continue;
            var shape = layouts.SizeAndAlignment(value.Type);
            // 栈实参按 max(8, 自然对齐) 对齐（16 字节对齐的结构体除外，仍按至少 8 字节），占用 RoundUp(size, 8) 字节。
            var alignment = Math.Max(8, shape.Alignment);
            stack = Round(stack, alignment);
            parameters.Add(new(i, value.Type, stack, shape.Size, Indirect: false));
            stack += Round(shape.Size, 8);
        }
        int? methodInfo = null;
        if (signature.MethodInfo is null)
        {
            stack = Round(stack, 8);
            methodInfo = stack;
            stack += 8;
        }
        return new(parameters.ToArray(), methodInfo, stack);
    }

    public AbiPiece[] StackPieces(StackAbiValue value)
    {
        if (value.Indirect || Kind(value.Type) != ValueKind.Struct || value.Size <= 0) return [];
        var words = (value.Size + 7) / 8;
        var pieces = new AbiPiece[words];
        for (var i = 0; i < words; i++)
        {
            var width = Math.Min(8, value.Size - i * 8) * 8;
            pieces[i] = new AbiPiece(Storage.Slot(value.Offset + i * 8), width, i * 8);
        }
        return pieces;
    }
}

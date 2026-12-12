using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;
using Cpp2CS.Output;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Judge.Execution;

/// <summary>Cecil 引用 → 程序模型的引用（在内存中的骨架上解析，定义对象与骨架一一对应）。</summary>
internal sealed class CecilModel
{
    private readonly Dictionary<TypeDefinition, TypeDef> types = new();
    private readonly Dictionary<MethodDefinition, MethodDef> methods = new();
    private readonly Dictionary<FieldDefinition, FieldDef> fields = new();
    public MethodRef? Context { get; set; }
    public CompiledSource? Compiled { get; private set; }

    public CecilModel(ProgramModel model, Skeleton skeleton)
    {
        foreach (var type in model.Types) types.Add(skeleton.Type(type), type);
        foreach (var method in model.Methods) methods.Add(skeleton.Method(method), method);
        foreach (var (method, definition) in skeleton.SupplementalMethods) methods.Add(definition, method);
        foreach (var field in model.Fields) fields.Add(skeleton.Field(field), field);
    }

    private CecilModel(CecilModel source, MethodRef context)
    {
        types = source.types;
        methods = source.methods;
        fields = source.fields;
        Compiled = source.Compiled;
        Context = context;
    }

    public void UseCompiled(string path, string assembly, string references) =>
        Compiled = new CompiledSource(path, assembly, references, types, methods, fields);

    public CecilModel InContext(MethodRef context) => new(this, context);

    public TypeRef Type(TypeReference type) => type switch
    {
        GenericInstanceType g => new DefinitionRef(Definition(g.ElementType), g.GenericArguments.Select(Type).ToArray()),
        ArrayType a => new ArrayRef(Type(a.ElementType), a.Rank) { IsVector = a.IsVector },
        PointerType p => new PointerRef(Type(p.ElementType)),
        ByReferenceType r => new ByRefRef(Type(r.ElementType)),
        PinnedType p => Type(p.ElementType),
        IModifierType m => Type(m.ElementType),
        GenericParameter p when Context is { } context => new GenericParameterRef(p.Name, p.Type == GenericParameterType.Method, p.Position)
            .Substitute(context.TypeArguments, context.MethodArguments),
        GenericParameter => throw new Unsupported($"泛型参数 {type}"),
        _ => new DefinitionRef(Definition(type), []),
    };

    // 输出端附加的显式布局局部不在输入模型里。按字段的实际定义核对其存储，业务类型仍走原模型。
    internal bool IsBitStorage(TypeDefinition type)
    {
        if (type.Name != BitConversions.StorageName || types.ContainsKey(type) || !type.IsNotPublic || !type.IsSealed
            || !type.IsSpecialName || !type.IsExplicitLayout || type.HasGenericParameters || type.HasMethods
            || type.ClassSize > 8 || type.Fields.Count != 4) return false;
        const string prefix = "Cpp2CS.Generated";
        if (type.Namespace != "Cpp2CS" && !(type.Namespace.StartsWith(prefix, StringComparison.Ordinal)
            && int.TryParse(type.Namespace.AsSpan(prefix.Length), out var suffix) && suffix > 0 && type.Namespace == $"{prefix}{suffix}")) return false;
        var core = BitConversions.CoreLibrary(type.Module);
        return type.BaseType?.Resolve() == core.GetType("System", "ValueType")
            && new[] { "Single", "Int32", "Double", "Int64" }.All(name => type.Fields.Any(field => field.IsAssembly && !field.IsStatic
                && field.Offset == 0 && field.Name == name && field.FieldType.Resolve() == core.GetType("System", name)));
    }

    private TypeDef Definition(TypeReference type)
    {
        if (Compiled is { } compiled && type.Module == compiled.Module)
            return compiled.Type(type) ?? throw new Unsupported($"骨架里没有 C# 的类型 {type}");
        return type.Resolve() is { } definition && types.TryGetValue(definition, out var found) ? found : throw new Unsupported($"无法解析类型 {type}");
    }

    public MethodRef Method(MethodReference method)
    {
        var element = method is GenericInstanceMethod generic ? generic.ElementMethod : method;
        var definition = Compiled is { } compiled && element.Module == compiled.Module
            ? compiled.Method(element) ?? throw new Unsupported($"骨架里没有 C# 的方法 {method}")
            : element.Resolve() is { } d && methods.TryGetValue(d, out var found) ? found : throw new Unsupported($"无法解析方法 {method}");
        TypeRef[] typeArguments = method.DeclaringType is GenericInstanceType g ? g.GenericArguments.Select(Type).ToArray() : [];
        TypeRef[] methodArguments = method is GenericInstanceMethod m ? m.GenericArguments.Select(Type).ToArray() : [];
        return new MethodRef(definition, typeArguments, methodArguments);
    }

    public FieldRef Field(FieldReference field) =>
        new(Compiled is { } compiled && field.Module == compiled.Module
            ? compiled.Field(field) ?? throw new Unsupported($"骨架里没有 C# 的字段 {field}")
            : field.Resolve() is { } d && fields.TryGetValue(d, out var found) ? found : throw new Unsupported($"无法解析字段 {field}"), Type(field.DeclaringType));
}

internal enum StackKind { I4, I8, F, O, Struct }

/// <summary>求值栈上的值：I4 保存 32 位位型，I8 为 64 位（含 native int），F 保存相应精度的原始位型，O 为对象或托管指针地址，Struct 保存不可变的值类型字节。</summary>
/// <summary>Single：F 上的 float32。双方都是 float32 的运算结果仍是 float32：IL2CPP 和 CLR 都这样编译，ECMA-335 只是允许更高精度。</summary>
internal readonly record struct StackValue(StackKind Kind, ulong Bits, byte[]? Data = null, bool Single = false)
{
    public static StackValue I4(long value) => new(StackKind.I4, (uint)value);
    public static StackValue I8(ulong value) => new(StackKind.I8, value);
    public static StackValue F(double value) => new(StackKind.F, BitConverter.DoubleToUInt64Bits(value));
    public static StackValue F32(float value) => new(StackKind.F, BitConverter.SingleToUInt32Bits(value), Single: true);
    public static StackValue O(ulong address) => new(StackKind.O, address);
    public int Int32 => unchecked((int)(uint)Bits);
    public float Float => Single ? BitConverter.UInt32BitsToSingle((uint)Bits) : (float)Double;
    public double Double => Single ? BitConverter.UInt32BitsToSingle((uint)Bits) : BitConverter.UInt64BitsToDouble(Bits);
    public long Integer => Kind == StackKind.I4 ? Int32 : unchecked((long)Bits);
}

/// <summary>CIL 一侧：内存为 World 初始字节之上的覆盖层。</summary>
internal sealed class CilSide(World world) : Side(world)
{
    private readonly Dictionary<ulong, byte> overlay = new();
    private ulong temporaryTop = World.StackBase;
    public ulong Temporary(int size)
    {
        var address = temporaryTop;
        temporaryTop = (temporaryTop + (ulong)Math.Max(size, 1) + 15) & ~15UL;
        if (temporaryTop >= World.StackBase + World.StackSize / 2) throw new Unsupported("CIL 临时存储已满");
        Store(address, new byte[size]);
        return address;
    }

    /// <summary>依次调用的方法（已按运行时类型分派）。</summary>
    public List<MethodRef> Callees { get; } = [];
    /// <summary>诊断实际完成的数组读写；不参与执行结果或事件比较。</summary>
    public HashSet<Instruction>? ArrayAccesses { get; } = Environment.GetEnvironmentVariable("EXECUTION_ARRAY_COVERAGE") == "1" ? [] : null;
    /// <summary>仅供输入计划枚举：实际发生且位于 try 内的调用事件序号，不参与事件比较。</summary>
    public HashSet<int> ProtectedCallEvents { get; } = [];

    public override void Read(ulong address, Span<byte> bytes)
    {
        for (var i = 0; i < bytes.Length; i++)
        {
            var a = address + (ulong)i;
            if (overlay.TryGetValue(a, out var b)) bytes[i] = b;
            else if (World.Compared(a) || InExceptionRegion(a)) bytes[i] = World.Initial(a);
            else throw new Unsupported($"CIL 侧读取了合成区域之外的地址 0x{a:x}");
        }
    }

    protected override void Store(ulong address, ReadOnlySpan<byte> bytes)
    {
        for (var i = 0; i < bytes.Length; i++) overlay[address + (ulong)i] = bytes[i];
    }
}

/// <summary>CIL 语义抛出的异常（判空、越界、类型不符）。</summary>
internal sealed class CilThrow(TypeRef type, ulong value = 0) : Exception(type.ToString())
{
    public TypeRef Type { get; } = type;
    public ulong Object { get; set; } = value;
}

/// <summary>K7 第 10 处：CIL 侧调用到不返回的原生入口后结束本组输入（不进入外围 try/catch）。</summary>
internal sealed class NoReturnExit : Exception
{
    public static readonly NoReturnExit Instance = new();
}

/// <summary>
/// 解释 BodyEmitter 写出的 CIL（只实现它用到的指令）。内存操作按字段布局读写与原生侧相同的合成内存；
/// 调用不进入被调方法：记录调用事件，返回值取 World 按调用序号给出的值。
/// </summary>
[ShapeModel("CIL 基本语义", Basis = "ECMA-335 第 III 部分的指令语义，由解释器逐条实现；托管对象、数组与静态字段按 L1 运行时布局放在两侧共用的合成内存里")]
internal sealed partial class CilInterpreter(CecilModel model, WorldIndex index)
{
    // K7 第 15 处：CIL 侧步数上限取原生指令数上限的 64 倍；超过仍记 diverge、判 mismatch。
    private const int StepLimit = (int)(NativeMachine.InstructionLimit * 64);
    private NoReturnOracle? noReturn;
    private ManagedTypes Types => index.Types;

    /// <summary>K7 第 10 处：绑定与原生侧共用的不返回判定器。</summary>
    public void SetNoReturn(NoReturnOracle oracle) => noReturn = oracle;

    public CilSide Run(World world, MethodDefinition method, MethodRef tested, IReadOnlyList<StackValue> arguments)
    {
        var side = new CilSide(world);
        world.Active = side;
        try
        {
            Execute(side, method, tested, arguments);
        }
        catch (NoReturnExit)
        {
        }
        catch (CilThrow e)
        {
            side.ThrowObject(e.Object == 0 ? side.ExceptionObject(e.Type) : e.Object);
        }
        finally
        {
            world.Active = null;
        }
        return side;
    }

    private StackValue? Execute(CilSide side, MethodDefinition method, MethodRef tested, IReadOnlyList<StackValue> arguments, bool transparent = false, MethodBody? ownBody = null)
    {
        var context = model.InContext(tested);
        var world = side.World;
        var executed = ownBody ?? method.Body;
        var instructions = executed.Instructions;
        var positions = new Dictionary<Instruction, int>();
        for (var i = 0; i < instructions.Count; i++) positions.Add(instructions[i], i);
        var bitStorage = executed.Variables.Select(v => v.VariableType).OfType<TypeDefinition>()
            .FirstOrDefault(t => t.Module == executed.Method.Module && context.IsBitStorage(t));
        var localTypes = executed.Variables.Select(v => v.VariableType == bitStorage ? Types.UInt64 : context.Type(v.VariableType)).ToArray();
        var locals = localTypes.Select(t => FromBytes(t, new byte[world.StorageSize(t)])).ToArray();
        var localAddresses = new Dictionary<int, ulong>();
        var argumentTypes = StructAbi.ArgumentTypes(tested);
        var argumentAddresses = new Dictionary<int, ulong>();
        StackValue Local(int i) => localAddresses.TryGetValue(i, out var address) ? ReadValue(side, localTypes[i], address) : locals[i];
        StackValue Argument(int i) => argumentAddresses.TryGetValue(i, out var address) ? ReadValue(side, argumentTypes[i], address) : arguments[i];
        ulong LocalAddress(int i)
        {
            if (localAddresses.TryGetValue(i, out var address)) return address;
            localAddresses.Add(i, address = side.Temporary(world.StorageSize(localTypes[i])));
            WriteValue(side, localTypes[i], address, locals[i]);
            return address;
        }
        ulong ArgumentAddress(int i)
        {
            if (argumentAddresses.TryGetValue(i, out var address)) return address;
            argumentAddresses.Add(i, address = side.Temporary(world.StorageSize(argumentTypes[i])));
            WriteValue(side, argumentTypes[i], address, arguments[i]);
            side.ArgumentCopy(address, argumentTypes[i], i);
            return address;
        }
        void StoreLocal(int i, StackValue value)
        {
            locals[i] = Coerce(localTypes[i], value);
            if (localAddresses.TryGetValue(i, out var address)) WriteValue(side, localTypes[i], address, locals[i]);
        }
        int ArgIndex(object operand) => ((ParameterDefinition)operand).Index + (method.HasThis ? 1 : 0);
        var stack = new Stack<StackValue>();
        StackValue Pop() => stack.Pop();
        StackValue[] PopMany(int count)
        {
            var values = new StackValue[count];
            for (var i = count - 1; i >= 0; i--) values[i] = stack.Pop();
            return values;
        }
        var returnType = tested.Method.ReturnType.Substitute(tested.TypeArguments, tested.MethodArguments);
        var pc = 0;
        var exceptionFlow = executed.HasExceptionHandlers ? new CilExceptionFlow(executed) : null;
        var escaping = false;
        TypeRef? constraint = null;
        for (var steps = 0; ; steps++)
        {
            if (steps > StepLimit)
            {
                side.Diverge();
                return null;
            }
            if ((steps & 0xFFF) == 0) world.CheckDeadline();
            var at = pc;
            var instruction = instructions[pc++];
            var operand = instruction.Operand;
            var callsBefore = side.CallEvents;
            try
            {
            switch (instruction.OpCode.Code)
            {
                case Code.Nop: break;
                case Code.Ldarg_0: stack.Push(Argument(0)); break;
                case Code.Ldarg_1: stack.Push(Argument(1)); break;
                case Code.Ldarg_2: stack.Push(Argument(2)); break;
                case Code.Ldarg_3: stack.Push(Argument(3)); break;
                case Code.Ldarg or Code.Ldarg_S: stack.Push(Argument(ArgIndex(operand))); break;
                case Code.Starg or Code.Starg_S:
                {
                    var position = ArgIndex(operand);
                    WriteValue(side, argumentTypes[position], ArgumentAddress(position), Pop());
                    break;
                }
                case Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3: stack.Push(Local(instruction.OpCode.Code - Code.Ldloc_0)); break;
                case Code.Ldloc or Code.Ldloc_S: stack.Push(Local(((VariableDefinition)operand).Index)); break;
                case Code.Stloc_0 or Code.Stloc_1 or Code.Stloc_2 or Code.Stloc_3:
                {
                    var i = instruction.OpCode.Code - Code.Stloc_0;
                    StoreLocal(i, Pop());
                    break;
                }
                case Code.Stloc or Code.Stloc_S:
                {
                    var i = ((VariableDefinition)operand).Index;
                    StoreLocal(i, Pop());
                    break;
                }
                case Code.Ldloca or Code.Ldloca_S: stack.Push(StackValue.O(LocalAddress(((VariableDefinition)operand).Index))); break;
                case Code.Ldarga or Code.Ldarga_S: stack.Push(StackValue.O(ArgumentAddress(ArgIndex(operand)))); break;
                case Code.Ldobj:
                    stack.Push(ReadValue(side, context.Type((TypeReference)operand), NotNull(Pop()))); break;
                case Code.Stobj:
                {
                    var value = Pop();
                    WriteValue(side, context.Type((TypeReference)operand), NotNull(Pop()), value);
                    break;
                }
                case Code.Ldind_I1 or Code.Ldind_U1 or Code.Ldind_I2 or Code.Ldind_U2 or Code.Ldind_I4 or Code.Ldind_U4 or Code.Ldind_I8
                    or Code.Ldind_I or Code.Ldind_R4 or Code.Ldind_R8 or Code.Ldind_Ref:
                    stack.Push(ReadValue(side, Primitive(instruction.OpCode.Code), NotNull(Pop()))); break;
                case Code.Stind_I1 or Code.Stind_I2 or Code.Stind_I4 or Code.Stind_I8 or Code.Stind_I or Code.Stind_R4 or Code.Stind_R8 or Code.Stind_Ref:
                {
                    var value = Pop();
                    WriteValue(side, Primitive(instruction.OpCode.Code), NotNull(Pop()), value);
                    break;
                }
                case Code.Readonly or Code.Volatile: break;
                case Code.Conv_Ovf_I when stack.Peek().Kind is StackKind.I4 or StackKind.I8:
                    // ECMA-335 III.3.30：有符号整数转成 64 位 native int 不会溢出。
                    stack.Push(StackValue.I8(unchecked((ulong)Pop().Integer))); break;
                case Code.Sizeof: stack.Push(StackValue.I4(world.StorageSize(context.Type((TypeReference)operand)))); break;
                case Code.Initobj:
                {
                    var type = context.Type((TypeReference)operand);
                    side.Write(NotNull(Pop()), new byte[world.StorageSize(type)]);
                    break;
                }
                case Code.Ldc_I4_M1: stack.Push(StackValue.I4(-1)); break;
                case >= Code.Ldc_I4_0 and <= Code.Ldc_I4_8: stack.Push(StackValue.I4(instruction.OpCode.Code - Code.Ldc_I4_0)); break;
                case Code.Ldc_I4_S: stack.Push(StackValue.I4((sbyte)operand)); break;
                case Code.Ldc_I4: stack.Push(StackValue.I4((int)operand)); break;
                case Code.Ldc_I8: stack.Push(StackValue.I8(unchecked((ulong)(long)operand))); break;
                case Code.Ldc_R4: stack.Push(StackValue.F32((float)operand)); break;
                case Code.Ldc_R8: stack.Push(StackValue.F((double)operand)); break;
                case Code.Ldnull: stack.Push(StackValue.O(0)); break;
                case Code.Ldstr: stack.Push(StackValue.O(world.String((string)operand))); break;
                case Code.Ldtoken:
                    // ECMA-335 III.4.17：ldtoken 接受类型、字段与方法；IL2CPP 的 RuntimeMethodHandle 即 MethodInfo*，与 ldftn 取到的相同。
                    stack.Push(StackValue.I8(operand switch
                    {
                        FieldReference token => world.FieldInfo(context.Field(token)),
                        MethodReference target => world.MethodInfo(context.Method(target)),
                        _ => world.TypePointer(context.Type((TypeReference)operand)),
                    }));
                    break;
                case Code.Pop: Pop(); break;
                case Code.Dup: stack.Push(stack.Peek()); break;

                case Code.Ldfld or Code.Stfld when bitStorage is not null && operand is FieldDefinition bitsField && bitsField.DeclaringType == bitStorage:
                {
                    var store = instruction.OpCode.Code == Code.Stfld;
                    var value = store ? Pop() : default;
                    var receiver = Pop();
                    if (receiver.Kind != StackKind.O || !localAddresses.Any(p => p.Value == receiver.Bits && executed.Variables[p.Key].VariableType == bitStorage))
                        throw new Unsupported($"重叠字段 {bitsField} 的接收者不是对应局部的地址");
                    var type = context.Type(bitsField.FieldType);
                    if (store) WriteValue(side, type, receiver.Bits, value);
                    else stack.Push(ReadValue(side, type, receiver.Bits));
                    break;
                }
                case Code.Ldfld:
                {
                    var field = context.Field((FieldReference)operand);
                    var receiver = Pop();
                    var type = world.FieldType(field);
                    if (receiver.Kind == StackKind.Struct)
                        stack.Push(FromBytes(type, receiver.Data!.AsSpan(world.FieldOffset(field) - RuntimeLayout.ObjectHeaderSize, world.StorageSize(type)).ToArray()));
                    else stack.Push(ReadValue(side, type, FieldAddress(world, field, receiver)));
                    // Roslyn 认定捕获的 this 和外层闭包不为空，不再判空（callvirt 换成 call）；这种输入在 C# 的语义里不会出现。
                    if (compiledSites.Contains(instruction) && stack.Peek().Bits == 0 && field.Field.Name is "<>4__this" or ['C', 'S', '$', '<', '>', '8', ..])
                        throw new Unsupported("闭包的捕获对象为空");
                    break;
                }
                case Code.Ldflda:
                {
                    var field = context.Field((FieldReference)operand);
                    stack.Push(StackValue.O(FieldAddress(world, field, Pop())));
                    break;
                }
                case Code.Stfld:
                {
                    var value = Pop();
                    var field = context.Field((FieldReference)operand);
                    WriteValue(side, world.FieldType(field), FieldAddress(world, field, Pop()), value);
                    break;
                }
                case Code.Ldsfld:
                {
                    var field = context.Field((FieldReference)operand);
                    if (ClassInitialization.TriggersOnStaticField(field.DeclaringType)) side.RunClassConstructor(field.DeclaringType);
                    var type = world.FieldType(field);
                    // ECMA-335 III.4.15：值类型的静态字段整体读出（与 ldfld 相同的结构体表示）。
                    stack.Push(ReadValue(side, type, world.StaticAddress(field)));
                    break;
                }
                // ECMA-335 III.4.14：静态字段的地址；与 ldsfld 一样先保证类型初始化。
                case Code.Ldsflda:
                {
                    var field = context.Field((FieldReference)operand);
                    if (ClassInitialization.TriggersOnStaticField(field.DeclaringType)) side.RunClassConstructor(field.DeclaringType);
                    stack.Push(StackValue.O(world.StaticAddress(field)));
                    break;
                }
                case Code.Stsfld:
                {
                    var field = context.Field((FieldReference)operand);
                    if (ClassInitialization.TriggersOnStaticField(field.DeclaringType)) side.RunClassConstructor(field.DeclaringType);
                    var type = world.FieldType(field);
                    WriteValue(side, type, world.StaticAddress(field), Pop());
                    break;
                }

                case Code.Newarr:
                {
                    var length = Pop().Integer;
                    stack.Push(StackValue.O(side.NewArray(new ArrayRef(context.Type((TypeReference)operand), 1), length)));
                    break;
                }
                case Code.Ldlen:
                {
                    var array = NotNull(Pop());
                    stack.Push(StackValue.I8(side.Read64(array + RuntimeLayout.ArrayMaxLength)));
                    break;
                }
                // ECMA-335 III.4.9：ldelema 返回元素存储地址，仍检查 null、下标及精确元素类型。
                case Code.Ldelema:
                {
                    var type = context.Type((TypeReference)operand);
                    var position = Pop();
                    var array = Pop();
                    var address = Element(side, type, position, array);
                    if (side.TypeOf(array.Bits) is not ArrayRef actual || !actual.Element.Equals(type))
                        throw new CilThrow(Types.Corlib("System.ArrayTypeMismatchException"));
                    stack.Push(StackValue.O(address));
                    side.ArrayAccesses?.Add(instruction);
                    break;
                }
                case Code.Ldelem_Any:
                {
                    var type = context.Type((TypeReference)operand);
                    var address = Element(side, type, Pop(), Pop());
                    stack.Push(ReadValue(side, type, address));
                    side.ArrayAccesses?.Add(instruction);
                    break;
                }
                case Code.Ldelem_I1 or Code.Ldelem_U1 or Code.Ldelem_I2 or Code.Ldelem_U2 or Code.Ldelem_I4 or Code.Ldelem_U4 or Code.Ldelem_I8
                    or Code.Ldelem_I or Code.Ldelem_R4 or Code.Ldelem_R8 or Code.Ldelem_Ref:
                {
                    var type = Primitive(instruction.OpCode.Code);
                    stack.Push(ReadValue(side, type, Element(side, type, Pop(), Pop())));
                    side.ArrayAccesses?.Add(instruction);
                    break;
                }
                case Code.Stelem_I1 or Code.Stelem_I2 or Code.Stelem_I4 or Code.Stelem_I8 or Code.Stelem_I or Code.Stelem_R4 or Code.Stelem_R8:
                {
                    var type = Primitive(instruction.OpCode.Code);
                    var value = Pop();
                    WriteValue(side, type, Element(side, type, Pop(), Pop()), value);
                    side.ArrayAccesses?.Add(instruction);
                    break;
                }
                case Code.Stelem_Ref:
                {
                    // K4 D1（模板目录 §2.3）：il2cpp 展开为 NullCheck → ArrayElementTypeCheck → SetAt（越界检查），
                    // 判空之后先做元素类型检查，最后才检查下标越界。
                    var type = Primitive(Code.Stelem_Ref);
                    var value = Pop();
                    var position = Pop();
                    var array = Pop();
                    var arrayRef = NotNull(array);
                    if (value.Bits != 0 && side.TypeOf(arrayRef) is ArrayRef { Element: var element } && !Types.IsAssignable(side.TypeOf(value.Bits), element))
                        throw new CilThrow(Types.Corlib("System.ArrayTypeMismatchException"));
                    var address = Element(side, type, position, array);
                    WriteValue(side, type, address, value);
                    break;
                }
                case Code.Stelem_Any:
                {
                    var rawOperand = (TypeReference)operand;
                    var type = context.Type(rawOperand);
                    var value = Pop();
                    var position = Pop();
                    var array = Pop();
                    if (rawOperand is not GenericParameter && ManagedTypes.IsReferenceType(type))
                    {
                        // K7 第 3 处补全（K4 D1）：具体引用类型的 stelem <T> 与 stelem.ref 同路径：
                        // 判空 → 按数组实际元素类型检查 ArrayTypeMismatchException → 越界检查。
                        // K4 D3：指令操作数（代入泛型实参之前）为泛型参数（!T / !!T）时，il2cpp 不生成
                        // ArrayElementTypeCheck，仅经 Element 判空与查越界。
                        var arrayRef = NotNull(array);
                        if (value.Bits != 0 && side.TypeOf(arrayRef) is ArrayRef { Element: var element } && !Types.IsAssignable(side.TypeOf(value.Bits), element))
                            throw new CilThrow(Types.Corlib("System.ArrayTypeMismatchException"));
                    }
                    var address = Element(side, type, position, array);
                    WriteValue(side, type, address, value);
                    side.ArrayAccesses?.Add(instruction);
                    break;
                }
                case Code.Box:
                {
                    var rawOperand = (TypeReference)operand;
                    var type = context.Type(rawOperand);
                    if (type is DefinitionRef { Definition.FullName: "System.Nullable" }) throw new Unsupported("Nullable 装箱");
                    // ECMA-335 III.4.1：box 是否分配取决于 T 的确切类型，不透明的 T 只有运行时才知道，这里无从选择。
                    if (ManagedAbi.SharedValue(type)) throw new Unsupported("完全共享泛型的不透明值");
                    var value = Pop();
                    // box !T 在 T 为引用类型时保留原引用，不创建装箱对象。
                    if (ManagedTypes.IsReferenceType(type)) { stack.Push(StackValue.O(value.Bits)); break; }
                    // K7 第 13 处：无约束类型参数的值与 null 比较时，IL 写成 box !T 后仅由一次空值判断消费；
                    // il2cpp 在非 Nullable 值类型实例上消去此装箱与空值判断，不记分配事件，判断结果按非空。
                    if (rawOperand is GenericParameter && TryElideValueTypeNullCheck(instructions, at, ref pc, positions, stack))
                        break;
                    var size = world.StorageSize(type);
                    var box = side.New(type, RuntimeLayout.ObjectHeaderSize + size);
                    if (ClassInitialization.TriggersOnBox(type)) side.RunClassConstructor(type);
                    // ECMA-335 III.4.1：box 将完整值复制到新对象，结构体不能缩成一个整数。
                    WriteValue(side, type, box + RuntimeLayout.ObjectHeaderSize, value);
                    stack.Push(StackValue.O(box));
                    break;
                }
                case Code.Castclass:
                case Code.Isinst:
                case Code.Unbox_Any when ManagedTypes.IsReferenceType(context.Type((TypeReference)operand)):
                {
                    var value = Pop();
                    var type = context.Type((TypeReference)operand);
                    var compatible = value.Bits == 0 || Types.IsAssignable(side.TypeOf(value.Bits), type);
                    if (!compatible && instruction.OpCode.Code != Code.Isinst)
                        throw new CilThrow(Types.Corlib("System.InvalidCastException"));
                    stack.Push(StackValue.O(compatible ? value.Bits : 0));
                    break;
                }
                case Code.Unbox:
                {
                    var instance = NotNull(Pop());
                    var target = context.Type((TypeReference)operand);
                    var actual = side.TypeOf(instance);
                    if (!ManagedTypes.Underlying(actual).Equals(ManagedTypes.Underlying(target)))
                        throw new CilThrow(Types.Corlib("System.InvalidCastException"));
                    stack.Push(StackValue.I8(instance + RuntimeLayout.ObjectHeaderSize));
                    break;
                }
                case Code.Ldftn:
                    // 原生委托 ctor 第三个参数为 Method<M>，与 ldftn 的方法身份一一对应。
                    stack.Push(StackValue.I8(world.MethodInfo(context.Method((MethodReference)operand))));
                    break;
                case Code.Ldvirtftn:
                {
                    // ECMA-335 III.4.18：先判空，再按接收者的运行时类型解析虚方法。
                    var receiver = NotNull(Pop());
                    var target = context.Method((MethodReference)operand);
                    var implementation = target.Method.IsVirtual ? Dispatch(side, receiver, target) : target;
                    stack.Push(StackValue.I8(world.MethodInfo(implementation)));
                    break;
                }
                case Code.Newobj:
                {
                    var constructor = context.Method((MethodReference)operand);
                    if (constructor.DeclaringType is not DefinitionRef type) throw new Unsupported("newobj 的声明类型");
                    var values = PopMany(constructor.Method.Parameters.Count);
                    if (type.Definition.IsValueType)
                    {
                        // newobj 为值类型创建零初始化的临时存储，以其地址调用构造，再把值压栈。
                        var temporary = side.Temporary(world.StorageSize(type));
                        if (ClassInitialization.TriggersOnNewObject(type)) side.RunClassConstructor(type);
                        InvokeAt(side, instruction, constructor, [StackValue.O(temporary), .. values]);
                        stack.Push(ReadValue(side, type, temporary));
                        break;
                    }
                    var layout = index.Facts.Layouts.Of(type) ?? throw new Unsupported($"对象 {type} 的布局");
                    var created = side.New(type, layout.InstanceSize);
                    if (ClassInitialization.TriggersOnNewObject(type)) side.RunClassConstructor(type);
                    InvokeAt(side, instruction, constructor, [StackValue.O(created), .. values]);
                    stack.Push(StackValue.O(created));
                    break;
                }
                case Code.Call or Code.Callvirt:
                {
                    if (instruction.OpCode.Code == Code.Call && ((MethodReference)operand).Resolve() is
                        { IsStatic: true, IsPInvokeImpl: true, ReturnType.FullName: "System.Void",
                            Parameters: [{ ParameterType.FullName: "System.Single" },
                                { ParameterType.FullName: "System.Single&" }, { ParameterType.FullName: "System.Single&" }],
                            PInvokeInfo: { EntryPoint: "sincosf", IsCallConvCdecl: true, Module.Name: "libm.so" or "libm.so.6" } })
                    {
                        var cosine = NotNull(Pop());
                        var sine = NotNull(Pop());
                        var value = (float)Pop().Double;
                        WriteValue(side, Types.Single, sine, StackValue.F32(NativeMathLibrary.Sinf(value)));
                        WriteValue(side, Types.Single, cosine, StackValue.F32(NativeMathLibrary.Cosf(value)));
                        break;
                    }
                    if (instruction.OpCode.Code == Code.Call && ((MethodReference)operand).Resolve() is
                        { IsStatic: true, IsPInvokeImpl: true, ReturnType.FullName: "System.Single", Parameters: [{ ParameterType.FullName: "System.Single" }],
                            PInvokeInfo: { EntryPoint: "sinf" or "tanf", IsCallConvCdecl: true, Module.Name: "libm.so" or "libm.so.6" } } unaryImport)
                    {
                        var operation = unaryImport.PInvokeInfo.EntryPoint == "sinf" ? NativeMathLibrary.Sinf : NativeMathLibrary.Tanf;
                        stack.Push(StackValue.F32(operation((float)Pop().Double)));
                        break;
                    }
                    if (instruction.OpCode.Code == Code.Call && ((MethodReference)operand).Resolve() is
                        { IsStatic: true, IsPInvokeImpl: true, ReturnType.FullName: "System.Single",
                            Parameters: [{ ParameterType.FullName: "System.Single" }, { ParameterType.FullName: "System.Single" }],
                            PInvokeInfo: { EntryPoint: "fmodf" or "powf" or "atan2f", IsCallConvCdecl: true, Module.Name: "libm.so" or "libm.so.6" } } binaryImport)
                    {
                        var divisor = (float)Pop().Double;
                        var value = (float)Pop().Double;
                        var operation = binaryImport.PInvokeInfo.EntryPoint switch { "fmodf" => NativeMathLibrary.Fmodf,
                            "powf" => NativeMathLibrary.Powf, _ => NativeMathLibrary.Atan2f };
                        stack.Push(StackValue.F32(operation(value, divisor)));
                        break;
                    }
                    if (instruction.OpCode.Code == Code.Call && ((MethodReference)operand).Resolve() is
                        { IsStatic: true, IsPInvokeImpl: true, ReturnType.FullName: "System.Double", Parameters: [{ ParameterType.FullName: "System.Double" }],
                            PInvokeInfo: { EntryPoint: "acos", IsCallConvCdecl: true, Module.Name: "libm.so" or "libm.so.6" } })
                    {
                        stack.Push(StackValue.F(NativeMathLibrary.Acos(Pop().Double)));
                        break;
                    }
                    if (instruction.OpCode.Code == Code.Call && ((MethodReference)operand).Resolve() is
                        { IsStatic: true, IsPInvokeImpl: true, ReturnType.FullName: "System.Double",
                            Parameters: [{ ParameterType.FullName: "System.Double" }, { ParameterType.FullName: "System.Double" }],
                            PInvokeInfo: { EntryPoint: "atan2", IsCallConvCdecl: true, Module.Name: "libm.so" or "libm.so.6" } })
                    {
                        var x = Pop().Double;
                        stack.Push(StackValue.F(NativeMathLibrary.Atan2(Pop().Double, x)));
                        break;
                    }
                    var target = context.Method((MethodReference)operand);
                    var values = PopMany(target.Method.Parameters.Count + (target.Method.IsStatic ? 0 : 1));
                    // 前缀只作用于这一条调用（ECMA-335 III.2.1）。先取走：下面可能抛异常，处理块里的调用不能再受它影响。
                    var constrainedTo = constraint;
                    constraint = null;
                    if (instruction.OpCode.Code == Code.Callvirt) NotNull(values[0]);
                    // 约束到引用类型时，指针先解引用，再按 callvirt 调用，空引用要抛异常（ECMA-335 III.2.1、III.4.2）。
                    if (constrainedTo is { } dereferenced && ManagedTypes.IsReferenceType(dereferenced))
                    {
                        values[0] = ReadValue(side, dereferenced, values[0].Bits);
                        NotNull(values[0]);
                    }
                    if (side.RuntimeTypeReturn(target, values.Select(v => v.Bits).ToArray()) is { } reflected)
                    {
                        stack.Push(Load(target.Method.ReturnType, reflected));
                        break;
                    }
                    MethodRef callee;
                    if (constrainedTo is { } thisType) callee = Constrained(side, thisType, target, values);
                    else callee = instruction.OpCode.Code == Code.Callvirt && target.Method.IsVirtual ? Dispatch(side, values[0].Bits, target) : target;
                    // 按单处类初始化触发规则（ClassInitialization）判定是否触发静态构造；
                    // 恢复侧为单条浮点/位重解释机器指令合成的 Math / BitConverter 内建调用不经过托管调用，也不触发类初始化。
                    var initTarget = constrainedTo is not null ? callee : target;
                    if (ClassInitialization.TriggersOnCall(initTarget, tested) && !IsInlineInstructionIntrinsic(initTarget.Method))
                        side.RunClassConstructor(initTarget.DeclaringType);
                    if (InvokeAt(side, instruction, callee, values) is { } result) stack.Push(result);
                    break;
                }
                case Code.Constrained: constraint = context.Type((TypeReference)operand); break;

                case Code.Add: stack.Push(Arithmetic(Pop(), Pop(), (a, b) => a + b, (a, b) => a + b)); break;
                case Code.Sub: stack.Push(Arithmetic(Pop(), Pop(), (a, b) => a - b, (a, b) => a - b)); break;
                case Code.Mul: stack.Push(Arithmetic(Pop(), Pop(), (a, b) => a * b, (a, b) => a * b)); break;
                case Code.Div or Code.Div_Un: stack.Push(Divide(Pop(), Pop(), instruction.OpCode.Code == Code.Div_Un)); break;
                case Code.Rem or Code.Rem_Un: stack.Push(Divide(Pop(), Pop(), instruction.OpCode.Code == Code.Rem_Un, remainder: true)); break;
                case Code.And: stack.Push(Arithmetic(Pop(), Pop(), (a, b) => a & b, null)); break;
                case Code.Or: stack.Push(Arithmetic(Pop(), Pop(), (a, b) => a | b, null)); break;
                case Code.Xor: stack.Push(Arithmetic(Pop(), Pop(), (a, b) => a ^ b, null)); break;
                case Code.Shl or Code.Shr or Code.Shr_Un:
                {
                    var amount = (int)Pop().Integer;
                    var value = Pop();
                    var code = instruction.OpCode.Code;
                    stack.Push(value.Kind == StackKind.I4
                        ? StackValue.I4(code == Code.Shl ? value.Int32 << amount : code == Code.Shr ? value.Int32 >> amount : (long)((uint)value.Int32 >> amount))
                        : StackValue.I8(code == Code.Shl ? value.Bits << amount : code == Code.Shr ? (ulong)((long)value.Bits >> amount) : value.Bits >> amount));
                    break;
                }
                case Code.Neg:
                {
                    var value = Pop();
                    stack.Push(value.Kind switch
                    {
                        StackKind.I4 => StackValue.I4(-value.Int32), StackKind.I8 => StackValue.I8(unchecked((ulong)-(long)value.Bits)),
                        StackKind.F => value.Single ? StackValue.F32(-value.Float) : StackValue.F(-value.Double), _ => throw new Unsupported("neg 的操作数"),
                    });
                    break;
                }
                case Code.Not:
                {
                    var value = Pop();
                    stack.Push(value.Kind == StackKind.I4 ? StackValue.I4(~value.Int32) : StackValue.I8(~value.Bits));
                    break;
                }
                case Code.Ceq or Code.Clt or Code.Cgt or Code.Clt_Un or Code.Cgt_Un:
                {
                    var right = Pop();
                    var left = Pop();
                    stack.Push(StackValue.I4(Compare(instruction.OpCode.Code, left, right) ? 1 : 0));
                    break;
                }
                case Code.Conv_I1 or Code.Conv_U1 or Code.Conv_I2 or Code.Conv_U2 or Code.Conv_I4 or Code.Conv_U4 or Code.Conv_I8 or Code.Conv_U8
                    or Code.Conv_I or Code.Conv_U or Code.Conv_R4 or Code.Conv_R8 or Code.Conv_R_Un:
                    stack.Push(Convert(instruction.OpCode.Code, Pop()));
                    break;

                case Code.Br or Code.Br_S: pc = positions[(Instruction)operand]; break;
                // ECMA-335 III.3.66：无符号下标在范围内时跳到对应目标，否则落到下一条指令。
                case Code.Switch:
                {
                    var targets = (Instruction[])operand;
                    var selector = (uint)Pop().Bits;
                    if (selector < targets.Length) pc = positions[targets[selector]];
                    break;
                }
                case Code.Beq or Code.Beq_S or Code.Bne_Un or Code.Bne_Un_S or Code.Bge or Code.Bge_S or Code.Bgt or Code.Bgt_S or Code.Ble or Code.Ble_S or Code.Blt or Code.Blt_S
                    or Code.Bge_Un or Code.Bge_Un_S or Code.Bgt_Un or Code.Bgt_Un_S or Code.Ble_Un or Code.Ble_Un_S or Code.Blt_Un or Code.Blt_Un_S:
                {
                    var right = Pop();
                    var left = Pop();
                    if (Branches(instruction.OpCode.Code, left, right)) pc = positions[(Instruction)operand];
                    break;
                }
                case Code.Brtrue or Code.Brtrue_S: if (Pop().Bits != 0) pc = positions[(Instruction)operand]; break;
                case Code.Brfalse or Code.Brfalse_S: if (Pop().Bits == 0) pc = positions[(Instruction)operand]; break;
                case Code.Leave or Code.Leave_S:
                    stack.Clear();
                    pc = positions[(Instruction)operand];
                    if (exceptionFlow is not null) pc = exceptionFlow.Leave(at, pc);
                    break;
                case Code.Rethrow:
                    if (exceptionFlow is null) throw new InvalidProgramException("rethrow 没有异常处理表");
                    throw exceptionFlow.Rethrow(at);
                case Code.Endfinally:
                    stack.Clear();
                    if (exceptionFlow is null) throw new InvalidProgramException("endfinally 没有异常处理表");
                    if (exceptionFlow.EndFault(at, out var pending) is { } resumed)
                    {
                        pc = resumed.Pc;
                        if (resumed.Object is { } caught) stack.Push(StackValue.O(caught));
                    }
                    else { escaping = true; throw pending!; }
                    break;
                case Code.Ret:
                {
                    StackValue? returned = ManagedTypes.IsVoid(returnType) ? null : Pop();
                    // 透明访问器（F9）不产生返回事件；返回值按结构体叶子观察（F3）
                    if (!transparent) side.Return(returned is { } value ? string.Join(", ", index.StructAbi.Observable(returnType, ToBytes(returnType, value)).Select(v => $"0x{v:x}")) : "void");
                    return returned;
                }
                case Code.Throw:
                    var thrown = NotNull(Pop());
                    throw new CilThrow(side.TypeOf(thrown), thrown);
                default:
                    throw new Unsupported($"指令 {instruction.OpCode}");
            }
            }
            catch (Exception raised) when (!escaping && raised is CilThrow or PlannedThrow)
            {
                var exception = raised is CilThrow cil ? cil : new CilThrow(side.TypeOf(((PlannedThrow)raised).Object), ((PlannedThrow)raised).Object);
                if (exception.Object == 0) exception.Object = side.ExceptionObject(exception.Type);
                stack.Clear();
                if (exceptionFlow?.Throw(at, exception, h => Types.IsAssignable(exception.Type, context.Type(h.CatchType))) is not { } transfer) throw exception;
                pc = transfer.Pc;
                if (transfer.Object is { } caught) stack.Push(StackValue.O(caught));
            }
            finally
            {
                if (exceptionFlow?.Protected(at) == true)
                    for (var call = callsBefore; call < side.CallEvents; call++) side.ProtectedCallEvents.Add(call);
            }
        }
    }

    // K7 第 13 处：识别“box !T 的结果仅被一次空值判断消费”的指令形状，按非空消去装箱分配事件。
    private static bool TryElideValueTypeNullCheck(
        Mono.Collections.Generic.Collection<Instruction> instructions,
        int boxIndex,
        ref int pc,
        Dictionary<Instruction, int> positions,
        Stack<StackValue> stack)
    {
        if (pc >= instructions.Count) return false;
        var next = instructions[pc];
        // 形状 1：box !T; brtrue(.s) / brfalse(.s)
        switch (next.OpCode.Code)
        {
            case Code.Brtrue or Code.Brtrue_S:
                pc = positions[(Instruction)next.Operand];
                return true;
            case Code.Brfalse or Code.Brfalse_S:
                pc++;
                return true;
        }
        // 形状 2：box !T; ldnull; ceq / cgt.un / beq(.s) / bne.un(.s)
        if (next.OpCode.Code == Code.Ldnull && pc + 1 < instructions.Count)
        {
            var cmp = instructions[pc + 1];
            switch (cmp.OpCode.Code)
            {
                case Code.Ceq:
                    stack.Push(StackValue.I4(0));
                    pc += 2;
                    return true;
                case Code.Cgt_Un:
                    stack.Push(StackValue.I4(1));
                    pc += 2;
                    return true;
                case Code.Beq or Code.Beq_S:
                    pc += 2;
                    return true;
                case Code.Bne_Un or Code.Bne_Un_S:
                    pc = positions[(Instruction)cmp.Operand];
                    return true;
            }
        }
        // 形状 3：ldnull; <纯值加载>; box !T; ceq / clt.un / beq(.s) / bne.un(.s)（反向操作数）
        if (next.OpCode.Code is Code.Ceq or Code.Clt_Un or Code.Beq or Code.Beq_S or Code.Bne_Un or Code.Bne_Un_S
            && stack.Count > 0 && stack.Peek() is { Kind: StackKind.O, Bits: 0 }
            && PrecededByLdnullLoad(instructions, boxIndex))
        {
            stack.Pop();
            switch (next.OpCode.Code)
            {
                case Code.Ceq:
                    stack.Push(StackValue.I4(0));
                    pc++;
                    return true;
                case Code.Clt_Un:
                    stack.Push(StackValue.I4(1));
                    pc++;
                    return true;
                case Code.Beq or Code.Beq_S:
                    pc++;
                    return true;
                case Code.Bne_Un or Code.Bne_Un_S:
                    pc = positions[(Instruction)next.Operand];
                    return true;
            }
        }
        return false;
    }

    private static bool PrecededByLdnullLoad(Mono.Collections.Generic.Collection<Instruction> instructions, int boxIndex)
    {
        static bool IsSimpleLoad(Code code) => code is Code.Ldarg_0 or Code.Ldarg_1 or Code.Ldarg_2 or Code.Ldarg_3 or Code.Ldarg or Code.Ldarg_S
            or Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3 or Code.Ldloc or Code.Ldloc_S;
        int ldnullIndex;
        if (boxIndex >= 2 && instructions[boxIndex - 2].OpCode.Code == Code.Ldnull && IsSimpleLoad(instructions[boxIndex - 1].OpCode.Code))
            ldnullIndex = boxIndex - 2;
        else if (boxIndex >= 3 && instructions[boxIndex - 3].OpCode.Code == Code.Ldnull && IsSimpleLoad(instructions[boxIndex - 2].OpCode.Code)
            && instructions[boxIndex - 1].OpCode.Code == Code.Ldfld)
            ldnullIndex = boxIndex - 3;
        else
            return false;
        // 中间加载指令与 box !T 本身不能是任何分支目标，确保栈顶下方静态必然为该 ldnull。
        for (var i = 0; i < instructions.Count; i++)
        {
            var op = instructions[i].Operand;
            if (op is Instruction target)
            {
                for (var j = ldnullIndex + 1; j <= boxIndex; j++)
                    if (ReferenceEquals(target, instructions[j])) return false;
            }
            else if (op is Instruction[] targets)
            {
                for (var j = ldnullIndex + 1; j <= boxIndex; j++)
                    for (var k = 0; k < targets.Length; k++)
                        if (ReferenceEquals(targets[k], instructions[j])) return false;
            }
        }
        return true;
    }

    // ECMA-335 III.3.31/3.32、III.3.55/3.56：整数除零及有符号溢出抛出；与 ARM64 原生除法的语义不同。浮点取余未接入。
    private StackValue Divide(StackValue right, StackValue left, bool unsigned, bool remainder = false)
    {
        if (left.Kind == StackKind.F && right.Kind == StackKind.F && !unsigned && !remainder)
            return Arithmetic(right, left, (_, _) => throw new InvalidOperationException(), (a, b) => a / b);
        if (left.Kind != right.Kind || left.Kind is not (StackKind.I4 or StackKind.I8)) throw new Unsupported("div 操作数类型");
        var result = CilIntegerDivision.Evaluate(left, right, unsigned, remainder);
        return result.Value ?? throw new CilThrow(Types.Corlib(result.Exception!));
    }

    /// <summary>
    /// 与 Invoke 内的内建拦截一致：恢复侧为单条浮点或位重解释机器指令合成的调用不经过托管调用，也不触发声明类型的类初始化。
    /// </summary>
    private static bool IsInlineInstructionIntrinsic(MethodDef method) => method is
        { IsStatic: true, Owner.FullName: "System.BitConverter", Parameters.Count: 1,
            Name: "SingleToInt32Bits" or "Int32BitsToSingle" or "DoubleToInt64Bits" or "Int64BitsToDouble" }
        || method is { IsStatic: true, Owner.FullName: "System.Math", Parameters: [var param] }
            && (ManagedTypes.PrimitiveName(param.Type) == "Single" && method.Name == "Abs"
                || ManagedTypes.PrimitiveName(param.Type) == "Double" && method.Name is "Abs" or "Sqrt" or "Floor" or "Ceiling" or "Truncate" or "Round");

    private static StackValue? MathIntrinsic(string name, StackValue value, TypeRef parameter)
    {
        var single = ManagedTypes.PrimitiveName(parameter) == "Single";
        if (!single && ManagedTypes.PrimitiveName(parameter) != "Double") return null;
        var x = value.Double;
        double? result = name switch
        {
            "Abs" => single ? BitConverter.Int32BitsToSingle(BitConverter.SingleToInt32Bits((float)x) & 0x7FFFFFFF) : BitConverter.Int64BitsToDouble(BitConverter.DoubleToInt64Bits(x) & 0x7FFFFFFFFFFFFFFF),
            "Sqrt" when !single => Math.Sqrt(x),
            "Floor" when !single => Math.Floor(x),
            "Ceiling" when !single => Math.Ceiling(x),
            "Truncate" when !single => Math.Truncate(x),
            "Round" when !single => Math.Round(x, MidpointRounding.ToEven),
            _ => null,
        };
        // 负数开平方产生的 NaN 按 ARM64 的默认 NaN（ArmNaN），不用宿主 x86 的负号 NaN。
        return result is { } r ? single ? StackValue.F32((float)ArmNaN(r, x, x)) : StackValue.F(ArmNaN(r, x, x)) : null;
    }

    private ulong NotNull(StackValue value) =>
        value.Bits != 0 ? value.Bits : throw new CilThrow(Types.Corlib("System.NullReferenceException"));

    /// <summary>字段地址：引用类型的字段相对对象（含对象头）；值类型的字段经指向数据的托管指针访问，减去对象头。</summary>
    private ulong FieldAddress(World world, FieldRef field, StackValue receiver)
    {
        var offset = world.FieldOffset(field);
        if (field.DeclaringType is DefinitionRef { Definition.IsValueType: true })
            return receiver.Bits + (ulong)(offset - RuntimeLayout.ObjectHeaderSize);
        return NotNull(receiver) + (ulong)offset;
    }

    private ulong Element(CilSide side, TypeRef type, StackValue indexValue, StackValue arrayValue)
    {
        var array = NotNull(arrayValue);
        var position = unchecked((ulong)indexValue.Integer);
        if (position >= side.Read64(array + RuntimeLayout.ArrayMaxLength)) throw new CilThrow(Types.Corlib("System.IndexOutOfRangeException"));
        return array + RuntimeLayout.ArrayData + position * (ulong)side.World.StorageSize(type);
    }

    /// <summary>callvirt 按接收者的运行时类型选择实现（接口方法经 interface offsets）。</summary>
    /// <summary>
    /// ECMA-335 III.2.1 constrained. 前缀：引用类型解引用后按 callvirt 分派；值类型自己实现了方法时，this 仍是地址，直接调用该实现。
    /// 值类型没有实现（要先装箱）的情形不支持。
    /// </summary>
    private MethodRef Constrained(CilSide side, TypeRef thisType, MethodRef target, IList<StackValue> values)
    {
        if (ManagedTypes.IsReferenceType(thisType))
        {
            return target.Method.IsVirtual ? Dispatch(side, values[0].Bits, target) : target;
        }
        if (thisType is not DefinitionRef { Definition.IsValueType: true } value) throw new Unsupported($"constrained {thisType}");
        var implementation = target.Method.IsVirtual ? Slot(value, target) : target;
        if (implementation.Method.Owner != value.Definition) throw new Unsupported($"constrained {thisType} 要装箱");
        return implementation;
    }

    private MethodRef Dispatch(CilSide side, ulong receiver, MethodRef target)
    {
        var type = side.TypeOf(receiver) switch
        {
            DefinitionRef definition => definition,
            ArrayRef { IsVector: true } when target.Method.Owner.FullName is "System.Array" or "System.Object" => Types.Corlib("System.Array"),
            _ => throw new Unsupported("数组上的虚调用"),
        };
        return Slot(type, target);
    }

    private static MethodRef Slot(DefinitionRef type, MethodRef target)
    {
        var slot = target.Method.Slot;
        if (target.Method.Owner.IsInterface)
        {
            var pair = type.Definition.InterfaceOffsets.FirstOrDefault(p => p.Interface.Substitute(type.Arguments, []).Equals(target.DeclaringType));
            if (pair.Interface is null) throw new Unsupported($"{type} 未实现 {target.DeclaringType}");
            slot += pair.Offset;
        }
        var implementation = WorldIndex.VTableEntry(type, slot) ?? throw new Unsupported($"{type} 的虚表槽位 {slot} 为空");
        if (implementation.Method.GenericParameters.Count != target.MethodArguments.Count)
            throw new Unsupported($"{implementation} 的泛型实参数量不匹配");
        // 共享代码里 T 的见证只保证布局，世界模型可能选到不实现这个方法的类型，同一槽位是别的方法。
        if (implementation.Method.Parameters.Count != target.Method.Parameters.Count
            || ManagedTypes.IsVoid(implementation.Method.ReturnType) != ManagedTypes.IsVoid(target.Method.ReturnType))
            throw new Unsupported($"{type} 的虚表槽位 {slot} 与 {target} 的签名不符");
        return implementation with { MethodArguments = target.MethodArguments };
    }

    /// <summary>
    /// 记录调用并给出返回值（被调方法不执行）。RuntimeHelpers.RunClassConstructor 按运行时语义处理（不是调用，不占调用序号）：
    /// 类尚未初始化时运行静态构造，与原生侧的类初始化守卫调用 helper 相对应。
    /// 对 beforefieldinit 选择 CLR 允许的延迟时机：访问该类型静态字段时运行，普通调用与分配可能保持冷态。
    /// 原生侧依照实际的守卫和 helper 调用独立决定是否运行构造。
    /// </summary>
    private StackValue? Invoke(CilSide side, MethodRef callee, StackValue[] values)
    {
        var world = side.World;
        if (callee.Method is { Name: "RunClassConstructor", Owner.FullName: "System.Runtime.CompilerServices.RuntimeHelpers" })
        {
            side.RunClassConstructor(world.TypeOfHandle(values[0].Bits));
            return null;
        }
        if (DelegateModel.IsInvoke(callee)) return InvokeDelegate(side, callee, values);
        // String.Length 返回 UTF-16 单元数；原生侧仍读取实际字符串头部。
        if (callee.Method is { Name: "get_Length", IsStatic: false, Owner.FullName: "System.String", Parameters.Count: 0 })
        {
            return ReadValue(side, Types.Int32, NotNull(values[0]) + RuntimeLayout.StringLength);
        }
        // Unsafe.As<T>(object) 只改变静态类型，方法体就是返回实参，不产生原生调用事件。
        if (callee.Method is { Name: "As", IsStatic: true, Owner.FullName: "System.Runtime.CompilerServices.Unsafe", Parameters.Count: 1 }) return values[0];
        // BitConverter 的四个按位转换由 BCL 契约定义；不产生原生调用事件，不做数值转换。
        if (callee.Method is { IsStatic: true, Owner.FullName: "System.BitConverter", Parameters.Count: 1 } conversion)
        {
            var converted = conversion.Name switch
            {
                "SingleToInt32Bits" => StackValue.I4(BitConverter.SingleToInt32Bits(values[0].Float)),
                "DoubleToInt64Bits" => StackValue.I8(Raw(Types.Double, values[0])),
                "Int32BitsToSingle" => StackValue.F32(BitConverter.Int32BitsToSingle(values[0].Int32)),
                "Int64BitsToDouble" => StackValue.F(BitConverter.UInt64BitsToDouble(values[0].Bits)),
                _ => (StackValue?)null,
            };
            if (converted is { } bitPattern) return bitPattern;
        }
        // System.Math 的绝对值、平方根与取整：按 IEEE 754 计算（与 ARM64 的 FABS 清符号位、FSQRT/FRINT* 相同），不是调用事件。
        if (callee.Method is { IsStatic: true, Owner.FullName: "System.Math", Parameters.Count: 1 } math && MathIntrinsic(math.Name, values[0], math.Parameters[0].Type) is { } computed)
            return computed;
        // 完全栅栏：对照在单线程中执行，栅栏不改变顺序语义（ECMA-335 I.12.6.5），原生侧的 dmb 也不产生事件。
        if (callee.Method is { Name: "MemoryBarrier", IsStatic: true, Owner.FullName: "System.Threading.Thread" }) return null;
        // 单线程对照按 BCL 的引用比较交换契约执行；原生侧仍执行独占读写指令。
        if (callee.Method is { Name: "CompareExchange", IsStatic: true, Owner.FullName: "System.Threading.Interlocked", GenericParameters.Count: 1 }
            && values.Length == 3 && callee.MethodArguments is [var exchangedType] && Types.Kind(exchangedType) == TypeKind.Reference)
        {
            var old = side.Read64(values[0].Bits);
            if (old == values[2].Bits) side.WriteValue(values[0].Bits, values[1].Bits, 8);
            return StackValue.O(old);
        }
        // 已有的无参异常构造抽象不产生调用事件；被 catch 后继续执行时也不能消耗调用序号。
        if (callee.Method is { Name: ".ctor", Parameters.Count: 0 } && Side.InExceptionRegion(values[0].Bits)) return null;
        var ordinal = side.NextCall();
        side.Callees.Add(callee);
        index.StructAbi.Signature(callee);
        var arguments = StructAbi.ArgumentTypes(callee);
        if (arguments.Length != values.Length) throw new Unsupported($"被调方法 {callee} 的实参个数");
        var rawArguments = arguments.Select((type, i) => ToBytes(type, values[i])).ToArray();
        var bits = index.StructAbi.ObservableArguments(side, callee, arguments, rawArguments, out var argOffsets);
        if (!(callee.Method is { Name: ".ctor", Parameters.Count: 0 } && Side.InExceptionRegion(values[0].Bits)))
        {
            var targetAddress = index.CodeAddress(callee);
            // K7 第 10 处：调用到不返回的原生入口时，记事件后本组输入到此结束（不触发 PlannedThrow、不走外围 try/catch）。
            if (noReturn?.IsNoReturn(targetAddress) == true)
            {
                side.Event($"call 0x{targetAddress:x}({string.Join(", ", index.StructAbi.CallInputs(callee, bits, argOffsets).Select(a => $"0x{a:x}"))}){(Side.IsGenericInstance(callee) ? $" <{callee}>" : "")}");
                throw NoReturnExit.Instance;
            }
            try { side.CallEvent(targetAddress, index.StructAbi.CallInputs(callee, bits, argOffsets), Side.IsGenericInstance(callee) ? callee : null); }
            catch (PlannedThrow e) { throw new CilThrow(side.TypeOf(e.Object), e.Object); }
        }
        index.StructAbi.WriteBack(side, callee, ordinal, rawArguments);
        var returnType = callee.Method.ReturnType.Substitute(callee.TypeArguments, callee.MethodArguments);
        return ManagedTypes.IsVoid(returnType) ? null : FromBytes(returnType, side.EnumArrayReturn(callee, bits) ?? world.ReturnBytes(ordinal, returnType));
    }

    // —— 值的表示 ——

    private bool IsHandle(TypeRef type) => type.Equals(Types.RuntimeTypeHandle) || type.Equals(Types.RuntimeFieldHandle) || type.Equals(Types.RuntimeMethodHandle);

    /// <summary>内存中的位型（零扩展到 64 位）→ 栈上的值。</summary>
    public StackValue Load(TypeRef type, ulong bits)
    {
        if (IsHandle(type)) return StackValue.I8(bits);
        switch (Types.Kind(type))
        {
            case TypeKind.Bool or TypeKind.Int:
            {
                var width = Types.Bits(type);
                if (width == 64) return StackValue.I8(bits);
                var signed = ManagedTypes.IsSigned(type);
                var shift = 64 - width;
                var value = signed ? (long)(bits << shift) >> shift : (long)(bits << shift >>> shift);
                return StackValue.I4(value);
            }
            case TypeKind.Float: return StackValue.F32(BitConverter.UInt32BitsToSingle((uint)bits));
            case TypeKind.Double: return StackValue.F(BitConverter.UInt64BitsToDouble(bits));
            case TypeKind.Reference: return StackValue.O(bits);
            case TypeKind.Pointer: return StackValue.I8(bits);
            default: throw new Unsupported($"类型 {type} 的值");
        }
    }

    /// <summary>栈上的值 → 按 type 存入内存的位型。</summary>
    private ulong Raw(TypeRef type, StackValue value)
    {
        if (IsHandle(type)) return value.Bits;
        return Types.Kind(type) switch
        {
            TypeKind.Bool or TypeKind.Int => Side.Mask(value.Kind == StackKind.I4 ? (ulong)(uint)value.Int32 : value.Bits, Types.Bits(type)),
            TypeKind.Float => BitConverter.SingleToUInt32Bits(value.Float),
            TypeKind.Double => BitConverter.DoubleToUInt64Bits(value.Double),
            TypeKind.Reference or TypeKind.Pointer => value.Bits,
            _ => throw new Unsupported($"类型 {type} 的值"),
        };
    }

    private StackValue Coerce(TypeRef type, StackValue value) => FromBytes(type, ToBytes(type, value));

    private static StackValue Arithmetic(StackValue right, StackValue left, Func<ulong, ulong, ulong> integer, Func<double, double, double>? floating)
    {
        if (left.Kind != right.Kind) throw new Unsupported($"运算数类别不同：{left.Kind} 与 {right.Kind}");
        return left.Kind switch
        {
            StackKind.I4 => StackValue.I4((uint)integer(left.Bits, right.Bits)),
            StackKind.I8 => StackValue.I8(integer(left.Bits, right.Bits)),
            // float32 的操作数在 double 里运算再舍入一次，加减乘除的结果和直接按 float32 运算相同（double 的精度超过 2p+2）。
            StackKind.F when floating is not null && left.Single && right.Single => StackValue.F32((float)ArmNaN(floating(left.Double, right.Double), left.Double, right.Double)),
            StackKind.F when floating is not null => StackValue.F(ArmNaN(floating(left.Double, right.Double), left.Double, right.Double)),
            _ => throw new Unsupported($"{left.Kind} 上的运算"),
        };
    }

    /// <summary>
    /// 被测 CIL 的语义按目标机器 ARM64 解释，不能带入宿主 x86 的浮点细节。ARM ARM 的 FPProcessNaNs 与 FPDefaultNaN（FPCR.DN = 0，
    /// Unicorn 与 Android 的默认值）：输入有 NaN 时传播该 NaN，静默 NaN 的选择与 x86 SSE 相同（先左操作数）；由非 NaN 输入产生的 NaN
    /// （0/0、∞−∞、0×∞）是默认 NaN，即正号、只有静默位，float 为 0x7fc00000。x86 产生的是负号的 "real indefinite"（0xffc00000）。
    /// 合入 F2、F3 后的全量对照中，有两个方法把这样产生的 NaN 作为实参传出，暴露了这处宿主依赖。
    /// </summary>
    private static double ArmNaN(double result, double left, double right) =>
        double.IsNaN(result) && !double.IsNaN(left) && !double.IsNaN(right) ? BitConverter.UInt64BitsToDouble(0x7ff8000000000000) : result;

    /// <summary>ECMA-335 III.3.5–3.15：条件分支等于比较加 brtrue 或 brfalse；浮点的 bge、ble 和无序比较配对，整数的是带符号比较。</summary>
    private static bool Branches(Code code, StackValue left, StackValue right)
    {
        var floating = left.Kind == StackKind.F || right.Kind == StackKind.F;
        return code switch
        {
            Code.Beq or Code.Beq_S => Compare(Code.Ceq, left, right),
            Code.Bne_Un or Code.Bne_Un_S => !Compare(Code.Ceq, left, right),
            Code.Bgt or Code.Bgt_S => Compare(Code.Cgt, left, right),
            Code.Bgt_Un or Code.Bgt_Un_S => Compare(Code.Cgt_Un, left, right),
            Code.Blt or Code.Blt_S => Compare(Code.Clt, left, right),
            Code.Blt_Un or Code.Blt_Un_S => Compare(Code.Clt_Un, left, right),
            Code.Bge or Code.Bge_S => !Compare(floating ? Code.Clt_Un : Code.Clt, left, right),
            Code.Ble or Code.Ble_S => !Compare(floating ? Code.Cgt_Un : Code.Cgt, left, right),
            Code.Bge_Un or Code.Bge_Un_S => !Compare(floating ? Code.Clt : Code.Clt_Un, left, right),
            Code.Ble_Un or Code.Ble_Un_S => !Compare(floating ? Code.Cgt : Code.Cgt_Un, left, right),
            _ => throw new Unsupported(code.ToString()),
        };
    }

    /// <summary>ldind、stind、ldelem、stelem 的简写形式对应的类型。</summary>
    private TypeRef Primitive(Code code) => Types.Corlib(code switch
    {
        Code.Ldind_I1 or Code.Stind_I1 or Code.Ldelem_I1 or Code.Stelem_I1 => "System.SByte",
        Code.Ldind_U1 or Code.Ldelem_U1 => "System.Byte",
        Code.Ldind_I2 or Code.Stind_I2 or Code.Ldelem_I2 or Code.Stelem_I2 => "System.Int16",
        Code.Ldind_U2 or Code.Ldelem_U2 => "System.UInt16",
        Code.Ldind_I4 or Code.Stind_I4 or Code.Ldelem_I4 or Code.Stelem_I4 => "System.Int32",
        Code.Ldind_U4 or Code.Ldelem_U4 => "System.UInt32",
        Code.Ldind_I8 or Code.Stind_I8 or Code.Ldelem_I8 or Code.Stelem_I8 => "System.Int64",
        Code.Ldind_I or Code.Stind_I or Code.Ldelem_I or Code.Stelem_I => "System.IntPtr",
        Code.Ldind_R4 or Code.Stind_R4 or Code.Ldelem_R4 or Code.Stelem_R4 => "System.Single",
        Code.Ldind_R8 or Code.Stind_R8 or Code.Ldelem_R8 or Code.Stelem_R8 => "System.Double",
        Code.Ldind_Ref or Code.Stind_Ref or Code.Ldelem_Ref or Code.Stelem_Ref => "System.Object",
        _ => throw new Unsupported(code.ToString()),
    });

    private static bool Compare(Code code, StackValue left, StackValue right)
    {
        if (left.Kind == StackKind.F || right.Kind == StackKind.F)
        {
            double a = left.Double, b = right.Double;
            var unordered = double.IsNaN(a) || double.IsNaN(b);
            return code switch
            {
                Code.Ceq => a == b, Code.Clt => a < b, Code.Cgt => a > b,
                Code.Clt_Un => unordered || a < b, Code.Cgt_Un => unordered || a > b,
                _ => throw new Unsupported(code.ToString()),
            };
        }
        if (left.Kind == StackKind.I4 && right.Kind == StackKind.I4)
            return code switch
            {
                Code.Ceq => left.Int32 == right.Int32, Code.Clt => left.Int32 < right.Int32, Code.Cgt => left.Int32 > right.Int32,
                Code.Clt_Un => (uint)left.Int32 < (uint)right.Int32, Code.Cgt_Un => (uint)left.Int32 > (uint)right.Int32,
                _ => throw new Unsupported(code.ToString()),
            };
        if (left.Kind == StackKind.I4 || right.Kind == StackKind.I4) throw new Unsupported("int32 与 64 位值比较");
        return code switch
        {
            Code.Ceq => left.Bits == right.Bits, Code.Clt => (long)left.Bits < (long)right.Bits, Code.Cgt => (long)left.Bits > (long)right.Bits,
            Code.Clt_Un => left.Bits < right.Bits, Code.Cgt_Un => left.Bits > right.Bits,
            _ => throw new Unsupported(code.ToString()),
        };
    }

    private static StackValue Convert(Code code, StackValue value)
    {
        if (value.Kind == StackKind.F)
            // K3 / ECMA-335 III.3.27 / 模板目录 §2.28：非 ovf 的浮点转整数输入越界时结果未指定，
            // 经 Unsupported 退出本例比较（现状已满足：范围内按向零截断，越界含 NaN/±∞ 均不比较）。
            return code switch
            {
                Code.Conv_R4 => StackValue.F32(value.Float),
                Code.Conv_R8 => value.Single ? StackValue.F(value.Double) : value,
                Code.Conv_I4 when value.Double >= -2147483648d && value.Double < 2147483648d => StackValue.I4((int)value.Double),
                Code.Conv_U4 when value.Double >= 0 && value.Double < 4294967296d => StackValue.I4(unchecked((int)(uint)value.Double)),
                Code.Conv_I8 when value.Double >= -9223372036854775808d && value.Double < 9223372036854775808d
                    => StackValue.I8(unchecked((ulong)(long)value.Double)),
                Code.Conv_U8 when value.Double >= 0 && value.Double < 18446744073709551616d => StackValue.I8((ulong)value.Double),
                _ => throw new Unsupported("浮点到整数的未定义越界转换"),
            };
        var integer = value.Integer;
        var unsigned = value.Kind == StackKind.I4 ? (uint)value.Int32 : value.Bits;
        return code switch
        {
            Code.Conv_I1 => StackValue.I4((sbyte)integer), Code.Conv_U1 => StackValue.I4((byte)integer),
            Code.Conv_I2 => StackValue.I4((short)integer), Code.Conv_U2 => StackValue.I4((ushort)integer),
            Code.Conv_I4 or Code.Conv_U4 => StackValue.I4((int)integer),
            Code.Conv_I8 or Code.Conv_I => StackValue.I8(unchecked((ulong)integer)),
            Code.Conv_U8 or Code.Conv_U => StackValue.I8(unsigned),
            Code.Conv_R4 => StackValue.F32((float)integer),
            Code.Conv_R8 => StackValue.F(integer),
            Code.Conv_R_Un => StackValue.F(unsigned),
            _ => throw new Unsupported(code.ToString()),
        };
    }
}

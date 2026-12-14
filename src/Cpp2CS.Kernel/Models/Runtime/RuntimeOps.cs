using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Effects;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Runtime;

/// <summary>运行时操作经指针实参的内存效果：Argument 为指针在 Arguments 中的位置，Value 为写出或读取的值的编号。</summary>
public sealed record PointerEffect(int Argument, int Value, int Size, MemoryAccess Access);

/// <summary>Address 表示仅观察数值地址，计算它时已经发生的读取仍在原程序点求值。</summary>
public enum RuntimeInputKind { Value, Location, Pointee, Address }
/// <summary>运行时操作实际使用的值与期望类型；Pointee 指名提升单元中的逻辑值编号，Width 不为 0 时只取逻辑值从 Low 位起的一段。</summary>
public sealed record RuntimeInput(Sym Value, TypeRef? Type, RuntimeInputKind Kind = RuntimeInputKind.Value, int Pointee = 0, int Low = 0, int Width = 0);

/// <summary>运行时操作的类型查询。</summary>
public interface IRuntimeTyping
{
    ManagedTypes Types { get; }
    CallingConvention Convention { get; }
    TypeRef? TypeOf(Sym value);
    Sym? ClassOwner(Sym value);
    DefinitionRef? ExceptionType(string fullName);
    /// <summary>操作的类操作数：L2 写入的 Operand，否则为实参中的类实体。</summary>
    TypeRef? ClassOperand(Call call);
    /// <summary>原始指针实参指向位置的类型。</summary>
    TypeRef? LocationType(Call call, int argument, int width);
    FieldRef? AddressedField(Call call);
}

/// <summary>下降一个运行时操作所需的上下文，由下降实现提供。</summary>
public interface IRuntimeLowering
{
    ManagedTypes Types { get; }
    CallingConvention Convention { get; }
    Call Call { get; }
    RuntimeOp Op { get; }
    /// <summary>操作的类操作数：L2 写入的 Operand，否则为实参中的类实体。</summary>
    TypeRef? ClassOperand { get; }
    /// <summary>原始实参；内存提升追加的单元由 Inputs 的 Pointee 契约读取，不参与原始实参数量和位置。</summary>
    IReadOnlyList<Sym> Arguments { get; }
    bool DischargeFieldAddress();
    /// <summary>操作的结果（<see cref="ResultSym"/>，序号 0）。</summary>
    Sym Result { get; }
    /// <summary>具有显式结果位宽契约的多结果操作，按机器结果序号取值。</summary>
    Sym ResultAt(int index);
    /// <summary>按本操作 Inputs 契约取得已定型的输入。</summary>
    ManagedValue Input(int index);
    /// <summary>把值写入第 index 个输入指向的位置。</summary>
    void Assign(int index, ManagedValue value);
    /// <summary>值的自然类型；不受约束时为 null。</summary>
    TypeRef? TypeOf(Sym sym);
    LocalValue Local(Sym sym, TypeRef type);
    /// <summary>运行时操作展开为多个托管调用时使用的独立局部。</summary>
    LocalValue Temporary(TypeRef type);
    void Emit(ManagedStatement statement);
    /// <summary>分配的对象等待随后的构造函数调用合为 newobj。</summary>
    void AwaitConstruction();
    /// <summary>判空被随后对同一对象的访问吸收。</summary>
    bool Absorb(Sym target);
    /// <summary>对象在判空处已知非空（此前已判空、已经它访问、为分配结果或在分支的非空一侧）。</summary>
    bool KnownNonNull(Sym target);
    /// <summary>越界检查被随后对同一数组、同一下标的元素访问吸收；length 是数组长度的读取。</summary>
    bool AbsorbBounds(Sym index, Sym length);
    /// <summary>引用数组元素类型检查被随后对同一数组、同一值的 stelem.ref 吸收（K4 D1）。</summary>
    bool AbsorbArrayElementTypeCheck(Sym value, Sym array) => false;
    /// <summary>当前语句位于捕获了 exception 的 catch 处理块中。</summary>
    bool InCatchOf(Sym exception);
    /// <summary>当前语句位于 fault 处理块中。</summary>
    bool InFault { get; }
    MethodRef? ExceptionConstructor(string fullName);
    ManagedValue Hole(string reason, TypeRef? type);
    /// <summary>类指针所属的对象：对象偏移 0 处的读取（运行时布局中对象头的 klass）。</summary>
    Sym? ClassOwner(Sym klass);
    /// <summary>直线路径上随后第一个有副作用的语句本身按 IL 语义触发 owner 的类初始化。</summary>
    bool InitializesNext(TypeRef owner);
    /// <summary>仅当此查找在相同异常上下文中由同一次 callvirt 承担时省去它。</summary>
    bool DischargeDispatchLookup() => false;
}

/// <summary>下降：返回 false 表示不支持（记为洞）；terminal 不为 null 时它结束所在的块。</summary>
public delegate bool RuntimeLowering(IRuntimeLowering context, out ManagedStatement? terminal);

/// <summary>一种运行时操作的语义：输入用途、结果类型、可观察效果、指针访问和下降。</summary>
public sealed record RuntimeOpRule(OpKind Kind)
{
    public Func<Call, IReadOnlyList<int>>? ResultWidths { get; init; }
    public Func<Call, IRuntimeTyping, TypeRef?>? ResultType { get; init; }
    public Func<Call, IManagedAbi, IEnumerable<PointerEffect>>? PointerEffects { get; init; }
    public EffectSummary Behavior { get; init; } = EffectSummary.Unknown;
    public Func<Call, IReadOnlyList<Sym>, IRuntimeTyping, IReadOnlyList<RuntimeInput>>? Inputs { get; init; }
    public RuntimeLowering? Lower { get; init; }
    public (string Code, string Reason)? Unrepresented { get; init; }
}

/// <summary>
/// 运行时操作的注册表：L2 把 codegen 的运行时惯用法归一为 <see cref="RuntimeOp"/>，这里给出每种操作在 IL 中的意义。
/// 新增一种运行时操作只需在此登记一项；内存提升、类型与下降都只经这张表读取它的语义。
/// </summary>
public static class RuntimeOps
{
    // 类型和字段槽是对应的 IL 记号。MethodInfo 同时可作隐藏参数，只有托管方法句柄位置把它作为值。
    internal static ManagedValue? MetadataConstant(Symbol symbol, ManagedTypes types, TypeRef? expected) => (symbol.Kind, symbol.Value) switch
    {
        (SymbolKind.String, string literal) => new StringValue(literal, types.String),
        (SymbolKind.Type, TypeRef token) => new TypeHandleValue(token, types.RuntimeTypeHandle, symbol.Width),
        (SymbolKind.Field, FieldRef field) => new FieldHandleValue(field, types.RuntimeFieldHandle, symbol.Width),
        (SymbolKind.Method, MethodRef method) when types.RuntimeMethodHandle.Equals(expected) => new MethodHandleValue(method, types.RuntimeMethodHandle, symbol.Width),
        _ => null,
    };

    private static readonly Dictionary<OpKind, RuntimeOpRule> rules = Build().ToDictionary(r => r.Kind);

    public static RuntimeOpRule? Of(OpKind kind) => rules.GetValueOrDefault(kind);

    internal static ManagedCall? MemoryBarrier(ManagedTypes types, ulong address) =>
        types.CorlibMethod("System.Threading.Thread", "MemoryBarrier") is { Method.IsStatic: true } method
            ? new ManagedCall(address, new ManagedInvocation(method, null, [], false), null) : null;

    internal static ManagedCall? ClassConstructor(ManagedTypes types, ulong address, TypeRef owner) =>
        types.CorlibMethod("System.Runtime.CompilerServices.RuntimeHelpers", "RunClassConstructor", types.RuntimeTypeHandle)
            is { Method.IsStatic: true } run
            ? new(address, new(run, null, [new TypeHandleValue(owner, types.RuntimeTypeHandle, 64)], false), null)
                { CacheInitializer = DelegateFacts.CacheInitializer(owner) } : null;

    public static MethodRef? EmptyClassInitializer(ManagedTypes types, TypeRef owner) =>
        owner is DefinitionRef { Definition.NoNativeClassConstructor: true } type && !type.Definition.Fields.Any(f=>f.IsStatic)
            && !type.Definition.Methods.Any(m=>m.Name==".cctor") ? ClassConstructor(types,0,owner)?.Invocation.Method : null;

    /// <summary>机器层上的类操作数：L2 写入的 Operand，否则为实参中的类元数据符号。</summary>
    public static TypeRef? ClassOperand(Call call) => call.Op?.Operand as TypeRef
        ?? RuntimeOpSymbols.ClassArgument(call.Op?.Kind, call.Arguments.Take(call.OriginalArgumentCount).Select(a => a as Symbol));

    private static bool? UsesUnboxStorage(TypeRef? t) => t switch
    {
        { } shared when SharedTypes.IsVariableSized(shared) => null,
        DefinitionRef { Definition: { Assembly: "mscorlib.dll", FullName: "System.Nullable" } } => true,
        DefinitionRef d => !d.Definition.IsValueType,
        { } reference when ManagedTypes.IsReferenceType(reference) => true,
        _ => null,
    };

    private static bool None(IRuntimeLowering context, out ManagedStatement? terminal)
    {
        terminal = null;
        return true;
    }

    /// <summary>从运行时操作数（字符串全名或异常元数据类型）提取异常类型全名。</summary>
    internal static string? ExceptionName(object? operand) => operand switch
    {
        string name when !string.IsNullOrEmpty(name) => name,
        DefinitionRef def => def.Definition.FullName,
        _ => null,
    };

    /// <summary>比较表示越界（或取反后表示越界）时，下标与长度的原始操作数。下标为 0 时可简化为判零。</summary>
    internal static (Sym Index, Sym Length)? BoundsCondition(Sym condition, bool outside = true) =>
        SymTable.Resolve(condition) is OpSym { Op: { Kind: OperatorKind.Compare } c, Args: [var left, var right] }
            ? BoundsCondition(c.Cond, left, right, outside, right is ConstSym { Value: 0 }) : null;

    // 同一无符号上下界关系可按相反方向比较；长度非零只证明下标零可用。
    internal static (T Index, T Length)? BoundsCondition<T>(Cond code, T left, T right, bool outside, bool rightIsZero)
    {
        if (code == (outside ? Cond.Uge : Cond.Ult)) return (left, right);
        if (code == (outside ? Cond.Ule : Cond.Ugt) || rightIsZero && code == (outside ? Cond.Eq : Cond.Ne)) return (right, left);
        return null;
    }

    private static IEnumerable<RuntimeOpRule> Build()
    {
        // 不透明值只按位置操作：对值类型是整体复制，对引用类型是引用赋值。
        yield return new(OpKind.CopyGenericValue)
        {
            Inputs = (call, a, t) => a.Count == 2 ? [new(a[0], t.ClassOperand(call), RuntimeInputKind.Location), new(a[1], t.ClassOperand(call), RuntimeInputKind.Location)] : [],
            Behavior = new(EffectKind.Read | EffectKind.Write),
            PointerEffects = (_, _) => [new PointerEffect(0, 0, -1, MemoryAccess.Write), new PointerEffect(1, 1, -1, MemoryAccess.Read)],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is null || c.Arguments.Count != 2) return false;
                c.Assign(0, c.Input(1));
                return true;
            },
        };
        yield return new(OpKind.ClearGenericValue)
        {
            Inputs = (call, a, t) => a.Count == 1 ? [new(a[0], t.ClassOperand(call), RuntimeInputKind.Location)] : [],
            Behavior = new(EffectKind.Write),
            PointerEffects = (_, _) => [new PointerEffect(0, 0, -1, MemoryAccess.Write)],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } type || c.Arguments.Count != 1) return false;
                c.Assign(0, new ComposedValue(type, []));
                return true;
            },
        };
        yield return new(OpKind.ReadByteArray)
        {
            Inputs = (_, a, t) => a.Count == 2 ? [new(a[0], t.TypeOf(a[0])), new(a[1], t.Types.Int32)] : [],
            ResultWidths = _ => [8],
            ResultType = (_, t) => t.Types.Byte,
            Behavior = new(EffectKind.Read, ExceptionEffect.NullReference | ExceptionEffect.Bounds),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 2 || c.TypeOf(c.Arguments[0]) is not ArrayRef { IsVector: true } array
                    || !array.Element.Equals(c.Types.Byte)) return false;
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, c.Types.Byte),
                    new ArrayElementValue(c.Input(0), c.Input(1), c.Types.Byte, 8)));
                return true;
            },
        };
        yield return new(OpKind.FieldAddress)
        {
            Inputs = (call, a, t) => a.Count == 2 ? [new(a[0], t.TypeOf(a[0]) ?? t.AddressedField(call)?.DeclaringType)] : [],
            ResultType = (call, typing) => typing.AddressedField(call) is { DeclaringType: DefinitionRef owner } field
                ? new ByRefRef(field.Field.Type.Substitute(owner.Arguments, [])) : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                return c.DischargeFieldAddress();
            },
        };
        yield return new(OpKind.CompareExchangeReference)
        {
            Inputs = (call, a, t) => a.Count == 3 ? [new(a[0], t.LocationType(call, 0, 64) ?? t.Types.Object, RuntimeInputKind.Location), new(a[1], t.LocationType(call, 0, 64) ?? t.Types.Object), new(a[2], t.LocationType(call, 0, 64) ?? t.Types.Object)] : [],
            Behavior = new(EffectKind.Read | EffectKind.Write | EffectKind.Capture | EffectKind.Order, ExceptionEffect.Any),
            ResultType = (call, typing) => typing.LocationType(call, 0, 64),
            PointerEffects = (_, _) => [new PointerEffect(0, 0, 8, MemoryAccess.ReadWrite)],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 3 || c.Input(0) is not { } location || !ManagedTypes.IsReferenceType(location.Type)) return false;
                var definition = c.Types.CorlibDefinition("System.Threading.Interlocked")?.Methods.FirstOrDefault(m => m.IsStatic
                    && m.Name == "CompareExchange" && m.GenericParameters.Count == 1 && m.Parameters.Count == 3
                    && m.Parameters[0].Type is ByRefRef { Element: GenericParameterRef } && m.Parameters[1].Type is GenericParameterRef
                    && m.Parameters[2].Type.Equals(m.Parameters[1].Type) && m.ReturnType.Equals(m.Parameters[1].Type));
                if (definition is null) return false;
                var method = new MethodRef(definition, [], [location.Type]);
                var arguments = new ManagedValue[] { new AddressValue(location), c.Input(1), c.Input(2) };
                c.Emit(new ManagedCall(c.Call.Address, new ManagedInvocation(method, null, arguments, false), c.Local(c.Result, location.Type)));
                return true;
            },
        };
        // L2 已核实纯 GC 位图通知；托管引用存储由 CLR 通知 GC。
        yield return new(OpKind.WriteBarrier)
        {
            // 取地址所用的早期 SSA 读取仍在原语句处求值。
            Inputs = (_, a, _) => a.Count == 1 ? [new(a[0], null, RuntimeInputKind.Address)] : [],
            Behavior = EffectSummary.None,
            Lower = None,
        };
        // 已证明不执行的冷路径由 CFG 消除；仍在图中的 InitClass 在原调用点有初始化义务。
        yield return new(OpKind.InitClass)
        {
            Behavior = EffectSummary.MetadataInitialization,
            PointerEffects = (_, _) => [new PointerEffect(0, 0, -1, MemoryAccess.ReadWrite)],
            Unrepresented = ("recovery.MetadataInitialization", "类布局初始化：慢路径可能发布布局或重新抛出缓存的初始化异常"),
        };
        // K3 冷路径上的就地初始化（il2cpp_codegen_initialize_runtime_metadata_inline）：实参是已登记元数据槽常量地址且返回值即该槽实体，
        // 其内部分配与屏障不计托管事件；未满足该条件的无返回值初始化调用仍报洞。
        yield return new(OpKind.InitializeRuntimeMetadata)
        {
            Behavior = EffectSummary.None,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                return c.Call.Results.Length == 1 && c.Arguments.Count == 1
                    && SymTable.Resolve(c.Arguments[0]) is ConstSym slot
                    && c.Types.Model.WritableUsageAt(slot.Value) is not null;
            },
            Unrepresented = ("recovery.MetadataInitialization", "元数据初始化：原址的原子读写和发布顺序缺少托管表示，冷解析还可能分配或抛出"),
        };
        yield return new(OpKind.ExecutingAssembly)
        {
            ResultType = (_, t) => t.Types.CorlibDefinition("System.Reflection.Assembly") is { } assembly ? new DefinitionRef(assembly, []) : null,
            Behavior = new(EffectKind.Allocate),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Types.CorlibMethod("System.Reflection.Assembly", "GetExecutingAssembly") is not { Method.IsStatic: true } executing) return false;
                c.Emit(new ManagedCall(c.Call.Address, new ManagedInvocation(executing, null, [], false), c.Local(c.Result, executing.Method.ReturnType)));
                return true;
            },
        };
        yield return new(OpKind.MemoryBarrier)
        {
            Behavior = new(EffectKind.Order),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (MemoryBarrier(c.Types, c.Call.Address) is not { } barrier) return false;
                c.Emit(barrier);
                return true;
            },
        };
        // 显式类构造：随后的第一个副作用按 ECMA-335 II.10.5.3 本身触发同一类型的初始化时省去（初始化点相同），
        // 否则写成 RuntimeHelpers.RunClassConstructor(typeof(T).TypeHandle)，保持原生代码中的初始化时机。
        yield return new(OpKind.RunClassConstructor)
        {
            Behavior = EffectSummary.Initialization,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } owner) return false;
                if (owner is DefinitionRef { Definition.NoNativeClassConstructor: true } || c.InitializesNext(owner)) return true;
                if (ClassConstructor(c.Types, c.Call.Address, owner) is not { } run) return false;
                c.Emit(run);
                return true;
            },
        };
        // 慢路径可能初始化 COM 类型、抛出 MethodAccessException，或锁定并填充泛型方法缓存。
        // 没有独立的 IL 查找指令，只有同一次 callvirt 能在其原有异常时点兑现查找。
        foreach (var kind in new[] { OpKind.InterfaceInvokeData, OpKind.ResolveGenericVirtual })
            yield return new(kind)
            {
                Behavior = EffectSummary.MetadataInitialization,
                Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
                {
                    terminal = null;
                    return c.DischargeDispatchLookup();
                },
            };

        // 判空：机器值为 0 时抛出 NullReferenceException。操作数通常是对象引用；clang 也会直接检验内联类型判断的结果
        // （对象已知非空时 isinst 的结果为空即判断失败），这时与 0 比较的是该判断的 bool 值。
        yield return new(OpKind.NullCheck)
        {
            Inputs = (_, a, t) => a.Count == 1 ? [new(a[0], t.TypeOf(a[0]) is { } natural && t.Types.Kind(natural) is TypeKind.Int or TypeKind.Bool ? natural : t.Types.Object)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.NullReference),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 1) return false;
                var target = SymTable.Resolve(c.Arguments[0]);
                if (c.KnownNonNull(target) || c.Absorb(target)) return true;
                if (c.ExceptionConstructor("System.NullReferenceException") is not { } nre) return false;
                var value = c.Input(0);
                var type = value.Type;
                c.Emit(new ManagedCheck(c.Call.Address, new ComparisonValue(Cond.Eq, value, new ConstantValue(0, type, c.Types.Kind(type) == TypeKind.Reference ? 64 : c.Types.Bits(type)), c.Types.Boolean), nre));
                return true;
            },
        };
        yield return new(OpKind.NewObject)
        {
            Behavior = new(EffectKind.Allocate, ExceptionEffect.Any),
            ResultType = (call, t) => t.ClassOperand(call),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is null) return false;
                c.AwaitConstruction();
                return true;
            },
        };
        // 向量的第二个实参是长度；其他数组（GenArrayNew）是栈上各维长度（il2cpp_array_size_t）的数组，取每项的低 32 位作 int32 长度。
        yield return new(OpKind.NewArray)
        {
            Inputs = (call, a, t) => a.Count != 2 ? [] : t.ClassOperand(call) is ArrayRef { IsVector: false } multi
                ? Enumerable.Range(0, multi.Rank).Select(d => new RuntimeInput(a[1], t.Types.Int32, RuntimeInputKind.Pointee, 1, d * 64, 32)).ToArray()
                : [new(a[1], t.Types.Int32)],
            PointerEffects = (call, abi) => ClassOperand(call) is ArrayRef { IsVector: false } multi && call.Arguments.Length == 2
                ? [new PointerEffect(1, 1, 8 * multi.Rank, MemoryAccess.Read)] : [],
            Behavior = new(EffectKind.Allocate, ExceptionEffect.Any),
            ResultType = (call, t) => t.ClassOperand(call),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not ArrayRef array || c.Arguments.Count != 2) return false;
                ManagedValue created = array.IsVector ? new NewArrayValue(array, c.Input(0))
                    : new NewMultiArrayValue(array, Enumerable.Range(0, array.Rank).Select(c.Input).ToArray());
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, array), created));
                return true;
            },
        };
        yield return new(OpKind.Box)
        {
            Inputs = (call, a, t) => a.Count == 2 ? [new(a[1], t.ClassOperand(call), RuntimeInputKind.Pointee, 1)] : [],
            Behavior = new(EffectKind.Read | EffectKind.Allocate, ExceptionEffect.Any),
            ResultType = (_, t) => t.Types.Object,
            PointerEffects = (call, abi) => ClassOperand(call) is { } boxed && call.Arguments.Length == 2 ? [new PointerEffect(1, 1, abi.Size(boxed), MemoryAccess.Read)] : [],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } boxed || c.Arguments.Count != 2) return false;
                var operand = c.Input(0);
                var local = c.Local(c.Result, c.Types.Object);
                c.Emit(new ManagedAssignment(c.Call.Address, local, new BoxValue(operand, boxed, local.Type)));
                return true;
            },
        };
        yield return new(OpKind.GenericHasValue)
        {
            Inputs = (call, a, t) => a.Count == 2 ? [new(a[1], t.ClassOperand(call), RuntimeInputKind.Pointee, 1)] : [],
            ResultWidths = _ => [1],
            ResultType = (_, t) => t.Types.Boolean,
            Behavior = new(EffectKind.Read, ExceptionEffect.None),
            PointerEffects = (call, abi) => ClassOperand(call) is { } type && call.Arguments.Length == 2
                ? [new PointerEffect(1, 1, abi.Kind(type) is null ? -1 : abi.Size(type), MemoryAccess.Read)] : [],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } type || c.Arguments.Count != 2) return false;
                var boxed = new BoxValue(c.Input(0), type, c.Types.Object);
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, c.Types.Boolean),
                    new ComparisonValue(Cond.Ne, boxed, new ConstantValue(0, c.Types.Object, 64), c.Types.Boolean)));
                return true;
            },
        };
        yield return new(OpKind.Unbox)
        {
            Inputs = (_, a, t) => a.Count == 1 ? [new(a[0], t.Types.Object)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Any),
            ResultType = (call, t) => t.ClassOperand(call) is { } unboxed ? new ByRefRef(unboxed) : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } unboxed || c.Arguments.Count != 1) return false;
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, new ByRefRef(unboxed)), new UnboxAddressValue(c.Input(0), unboxed)));
                return true;
            },
        };
        // UnBox_Any(obj, klass, storage)：普通值类型返回盒内地址；引用及 Nullable 写入调用者的 storage 并返回原地址。
        yield return new(OpKind.UnboxGenericValue)
        {
            Inputs = (call, a, t) => a.Count != 3 ? [] : UsesUnboxStorage(t.ClassOperand(call)) == true
                ? [new(a[0], t.Types.Object), new(a[2], t.ClassOperand(call), RuntimeInputKind.Location)] : [new(a[0], t.Types.Object)],
            // 返回值可能别名 storage，保留其可寻址单元；不得作为独立的调用内存输出提升。
            Behavior = new(EffectKind.Write, ExceptionEffect.Any),
            ResultType = (call, t) => t.ClassOperand(call) is { } unboxed ? new ByRefRef(unboxed) : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 3 || c.ClassOperand is not { } type || UsesUnboxStorage(type) is not { } stores) return false;
                var result = c.Local(c.Result, new ByRefRef(type));
                if (!stores)
                    c.Emit(new ManagedAssignment(c.Call.Address, result, new UnboxAddressValue(c.Input(0), type)));
                else
                {
                    c.Assign(1, new UnboxValue(c.Input(0), type, c.Types.StorageBits(type)));
                    c.Emit(new ManagedAssignment(c.Call.Address, result, new AddressValue(c.Input(1))));
                }
                return true;
            },
        };
        yield return new(OpKind.IsInst)
        {
            Inputs = (_, a, t) => a.Count >= 1 ? [new(a[0], t.Types.Object)] : [],
            Behavior = EffectSummary.None,
            ResultType = (call, t) => t.ClassOperand(call) is { } target && ManagedTypes.IsReferenceType(target) ? target : t.Types.Object,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } target || c.Arguments.Count < 1) return false;
                // isinst 总是返回对象引用或 null；值类型及开放泛型保留装箱状态，之后由显式拆箱读取值。
                var boxed = ManagedTypes.IsReferenceType(target) ? null : c.Types.Object;
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, boxed ?? target), new IsInstValue(c.Input(0), target, boxed)));
                return true;
            },
        };
        yield return new(OpKind.IsInstArrayElement)
        {
            Inputs = (_, a, t) => a.Count == 2 ? [new(a[0], t.Types.Object), new(a[1], t.TypeOf(a[1]) ?? t.Types.Object)] : [],
            Behavior = new(EffectKind.Read, ExceptionEffect.Any),
            ResultType = (_, t) => t.Types.Object,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                return c.Arguments.Count == 2 && c.AbsorbArrayElementTypeCheck(c.Arguments[0], c.Arguments[1]);
            },
            Unrepresented = ("recovery.RuntimeOperation",
                "读取数组的实际元素类并测试值；未证明同一数组、下标和值的完整托管写入及其异常顺序"),
        };
        // il2cpp_class_is_assignable_from(klass, oklass)：oklass 为对象的类指针时即对象是否为 klass 类型。
        yield return new(OpKind.IsAssignableFrom)
        {
            Inputs = (_, a, t) => a.Count == 2 && t.ClassOwner(a[1]) is { } owner ? [new(owner, t.Types.Object)] : [],
            ResultType = (_, t) => t.Types.Boolean,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 2 || SymTable.Resolve(c.Arguments[0]) is not EntitySym { Symbol: { Kind: SymbolKind.Class, Value: TypeRef target } }
                    || c.ClassOwner(c.Arguments[1]) is not { } owner) return false;
                var test = new ComparisonValue(Cond.Ne, new IsInstValue(c.Input(0), target), new ConstantValue(0, c.Types.Object, 64), c.Types.Boolean);
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, c.Types.Boolean), test));
                return true;
            },
        };
        // 内联的继承检查：实参是对象的类指针，结果为对象是否为 Operand 类型（或其子类、实现）。
        yield return new(OpKind.TypeCheck)
        {
            Inputs = (_, a, t) => a.Count == 1 && t.ClassOwner(a[0]) is { } owner ? [new(owner, t.Types.Object)] : [],
            Behavior = EffectSummary.None,
            ResultType = (_, t) => t.Types.Boolean,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Op.Operand is not TypeRef target || c.Arguments.Count != 1 || c.ClassOwner(c.Arguments[0]) is not { } owner) return false;
                var test = new ComparisonValue(Cond.Ne, new IsInstValue(c.Input(0), target), new ConstantValue(0, c.Types.Object, 64), c.Types.Boolean);
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, c.Types.Boolean), test));
                return true;
            },
        };
        // 内联的继承守卫检查：实参是对象的类指针，对象不是目标类型及其子类时抛出指定异常。
        yield return new(OpKind.CheckType)
        {
            Inputs = (_, a, t) => a.Count == 1 && t.ClassOwner(a[0]) is { } owner ? [new(owner, t.Types.Object)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Any),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Op.Operand is not ValueTuple<TypeRef, TypeRef> (var target, var exceptionType)
                    || ExceptionName(exceptionType) is not { } name || c.ExceptionConstructor(name) is not { } ctor
                    || c.Arguments.Count != 1 || c.ClassOwner(c.Arguments[0]) is null) return false;
                var failed = new ComparisonValue(Cond.Eq, new IsInstValue(c.Input(0), target), new ConstantValue(0, c.Types.Object, 64), c.Types.Boolean);
                c.Emit(new ManagedCheck(c.Call.Address, failed, ctor));
                return true;
            },
        };
        yield return new(OpKind.Throw)
        {
            Inputs = (_, a, t) => a.Count > 0 ? [new(a[0], t.Types.Object)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Any),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = c.Arguments.Count >= 1 ? new ManagedThrow(c.Call.Address, c.Input(0)) : null;
                return terminal is not null;
            },
        };
        // 逐点证明的 allocate/wrapper/__cxa_throw：抛出唯一实参中的托管异常。
        yield return new(OpKind.ThrowManaged)
        {
            Inputs = (_, a, t) => a.Count > 0 ? [new(a[0], t.Types.Object)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Any),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = c.Arguments.Count >= 1 ? new ManagedThrow(c.Call.Address, c.Input(0)) : null;
                return terminal is not null;
            },
        };
        yield return new(OpKind.ThrowNew)
        {
            Behavior = new(EffectKind.Allocate, ExceptionEffect.Any),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = ExceptionName(c.Op.Operand) is { } name && c.ExceptionConstructor(name) is { } ctor ? new ManagedThrow(c.Call.Address, new NewObjectValue(ctor, [])) : null;
                return terminal is not null;
            },
        };
        yield return new(OpKind.NewException)
        {
            Behavior = new(EffectKind.Allocate, ExceptionEffect.Any),
            ResultType = (call, t) => call.Op?.Operand is TypeRef tr ? tr : ExceptionName(call.Op?.Operand) is { } name ? t.ExceptionType(name) : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (ExceptionName(c.Op.Operand) is not { } name || c.ExceptionConstructor(name) is not { } ctor) return false;
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, ctor.DeclaringType), new NewObjectValue(ctor, [])));
                return true;
            },
        };
        yield return new(OpKind.ThrowIf)
        {
            Inputs = (_, a, t) => a.Count == 1 ? [new(a[0], t.Types.Boolean)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Any),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (ExceptionName(c.Op.Operand) is not { } name || c.Arguments.Count != 1 || c.ExceptionConstructor(name) is not { } ctor) return false;
                // 下标越界的条件：index >=u length；下标为常量 0 时 clang 化简为 length == 0。
                if (name == "System.IndexOutOfRangeException" && BoundsCondition(c.Arguments[0]) is var (index, length) && c.AbsorbBounds(index, length)) return true;
                c.Emit(new ManagedCheck(c.Call.Address, c.Input(0), ctor));
                return true;
            },
        };
        yield return new(OpKind.BoundsCheck)
        {
            Inputs = (_, a, t) => a.Count == 2 ? [new(a[0], t.Types.Int32), new(a[1], t.Types.Int32)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Bounds),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 2) return false;
                if (c.AbsorbBounds(c.Arguments[0], c.Arguments[1])) return true;
                if (c.ExceptionConstructor("System.IndexOutOfRangeException") is not { } ctor) return false;
                c.Emit(new ManagedCheck(c.Call.Address, new ComparisonValue(Cond.Uge, c.Input(0), c.Input(1), c.Types.Boolean), ctor));
                return true;
            },
        };
        // C++ 异常机制：取得与结束捕获不是 IL 操作；托管异常由区域的异常局部表示。
        foreach (var kind in new[] { OpKind.BeginCatch, OpKind.EndCatch })
            yield return new(kind) { Behavior = EffectSummary.None, Lower = None };
        // 继续展开：在 fault 处理块中即 endfault。
        yield return new(OpKind.ResumeUnwind)
        {
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = c.InFault ? new ManagedEndFault(c.Call.Address) : null;
                return terminal is not null;
            },
        };
        // IL rethrow 由捕获同一异常的处理程序执行，原生 Rethrow 不重置既有栈跟踪。
        yield return new(OpKind.Rethrow)
        {
            Inputs = (_, a, t) => a.Count > 0 ? [new(a[0], t.Types.Object)] : [],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 1) return false;
                terminal = c.InCatchOf(c.Arguments[0]) ? new ManagedRethrow(c.Call.Address)
                    : new ManagedThrow(c.Call.Address, c.Input(0), PreserveStackTrace: true);
                return true;
            },
        };
        yield return new(OpKind.ImportOutPair)
        {
            ResultWidths = _ => [32, 32],
            Inputs = (_, a, t) => a.Count == 1 ? [new(a[0], t.Types.Single)] : [],
            ResultType = (call, t) => call.Op?.Operand is ImportOutPairKind.SinCosSingle ? t.Types.Single : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Op.Operand is not ImportOutPairKind.SinCosSingle || c.Arguments.Count != 1 || c.Call.Results.Length != 2
                    || c.Types.SinCosImport() is not { } method) return false;
                var sine = c.Local(c.ResultAt(0), c.Types.Single);
                var cosine = c.Local(c.ResultAt(1), c.Types.Single);
                c.Emit(new ManagedCall(c.Call.Address, new(method, null,
                    [c.Input(0), new AddressValue(sine), new AddressValue(cosine)], false), null));
                return true;
            },
        };
        yield return new(OpKind.Import)
        {
            ResultWidths = call => MathImportSignature.Find(call.Op?.Operand as string) is { } signature ? [signature.Single ? 32 : 64] : [],
            Inputs = (call, a, t) => call.Op?.Operand is string symbol && MathImportSignature.Find(symbol) is { } signature
                && t.Types.MathImport(symbol) is { } method ? t.Convention.MathCallSignature(signature).Reads.Select((reg, i) => (Index: call.ArgumentIndex(reg), Type: method.Method.Parameters[i].Type))
                    .Where(p => p.Index >= 0 && p.Index < a.Count).Select(p => new RuntimeInput(a[p.Index], p.Type)).ToArray() : [],
            ResultType = (call, typing) => typing.Types.MathImport(call.Op?.Operand as string)?.Method.ReturnType,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Op.Operand is not string symbol || MathImportSignature.Find(symbol) is not { } signature
                    || c.Types.MathImport(symbol) is not { } method) return false;
                var reads = c.Convention.MathCallSignature(signature).Reads;
                var arguments = new List<ManagedValue>();
                for (var i = 0; i < signature.Parameters.Length; i++)
                {
                    var position = c.Call.ArgumentIndex(reads[i]);
                    if (position < 0 || position >= c.Arguments.Count) return false;
                    arguments.Add(c.Input(i));
                }
                c.Emit(new ManagedCall(c.Call.Address, new(method, null, arguments, false), c.Local(c.Result, method.Method.ReturnType)));
                return true;
            },
            PointerEffects = (call, abi) =>
            {
                if (MemoryImport.From(call) is not { } transfer) return [];
                var bytes = transfer.BoundedBytes(abi.DataLayout);
                return transfer.Copies ? [new(0, 0, bytes, MemoryAccess.Write), new(1, 1, bytes, MemoryAccess.Read)]
                    : [new(0, 0, bytes, MemoryAccess.Write)];
            },
        };
    }
}

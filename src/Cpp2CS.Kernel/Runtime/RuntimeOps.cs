using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Runtime;

/// <summary>运行时操作经指针实参的内存效果：Argument 为指针在 Arguments 中的位置，Value 为写出或读取的值的编号。</summary>
public sealed record PointerEffect(int Argument, int Value, int Size, MemoryAccess Access);

public enum RuntimeInputKind { Value, Location, Pointee }
/// <summary>运行时操作实际使用的值与期望类型；Pointee 指名提升单元中的逻辑值编号，Width 不为 0 时只取逻辑值从 Low 位起的一段。</summary>
public sealed record RuntimeInput(Sym Value, TypeRef? Type, RuntimeInputKind Kind = RuntimeInputKind.Value, int Pointee = 0, int Low = 0, int Width = 0);

/// <summary>运行时操作的类型查询。</summary>
public interface IRuntimeTyping
{
    ManagedTypes Types { get; }
    TypeRef? TypeOf(Sym value);
    Sym? ClassOwner(Sym value);
    DefinitionRef? ExceptionType(string fullName);
    /// <summary>操作的类操作数：L2 写入的 Operand，否则为实参中的类实体。</summary>
    TypeRef? ClassOperand(Call call);
    /// <summary>原始指针实参指向位置的类型。</summary>
    TypeRef? LocationType(Call call, int argument, int width);
    FieldRef? FieldOperand(Call call, int argument);
}

/// <summary>下降一个运行时操作所需的上下文，由下降实现提供。</summary>
public interface IRuntimeLowering
{
    ManagedTypes Types { get; }
    Call Call { get; }
    RuntimeOp Op { get; }
    /// <summary>操作的类操作数：L2 写入的 Operand，否则为实参中的类实体。</summary>
    TypeRef? ClassOperand { get; }
    /// <summary>原始实参；内存提升追加的单元由 Inputs 的 Pointee 契约读取，不参与原始实参数量和位置。</summary>
    IReadOnlyList<Sym> Arguments { get; }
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
    /// <summary>元数据指名的字段位置，仍遵守字段访问约束。</summary>
    ManagedValue Field(ManagedValue receiver, FieldRef field);
    /// <summary>分配的对象等待随后的构造函数调用合为 newobj。</summary>
    void AwaitConstruction();
    /// <summary>判空被随后对同一对象的访问吸收。</summary>
    bool Absorb(Sym target);
    /// <summary>对象在判空处已知非空（此前已判空、已经它访问、为分配结果或在分支的非空一侧）。</summary>
    bool KnownNonNull(Sym target);
    /// <summary>该检查在原生代码中是否位于异常保护区内（拥有落地块边缘）。</summary>
    bool InNativeHandler => true;
    /// <summary>越界检查被随后对同一数组、同一下标的元素访问吸收；length 是数组长度的读取。</summary>
    bool AbsorbBounds(Sym index, Sym length);
    /// <summary>当前语句位于捕获了 exception 的 catch 处理块中。</summary>
    bool InCatchOf(Sym exception);
    /// <summary>当前语句位于 fault 处理块中。</summary>
    bool InFault { get; }
    MethodRef? ExceptionConstructor(string fullName);
    /// <summary>目标方法是否就是正在恢复的方法自身（G9：合成调用不许指向自己）。</summary>
    bool IsCurrent(MethodRef target);
    ManagedValue Hole(string reason, TypeRef? type);
    /// <summary>类指针所属的对象：对象偏移 0 处的读取（运行时布局中对象头的 klass）。</summary>
    Sym? ClassOwner(Sym klass);
    /// <summary>直线路径上随后第一个有副作用的语句本身按 IL 语义触发 owner 的类初始化。</summary>
    bool InitializesNext(TypeRef owner);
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
}

/// <summary>
/// 运行时操作的注册表：L2 把 codegen 的运行时惯用法归一为 <see cref="RuntimeOp"/>，这里给出每种操作在 IL 中的意义。
/// 新增一种运行时操作只需在此登记一项；内存提升、类型与下降都只经这张表读取它的语义。
/// </summary>
public static class RuntimeOps
{
    private static readonly Dictionary<OpKind, RuntimeOpRule> rules = Build().ToDictionary(r => r.Kind);

    public static RuntimeOpRule? Of(OpKind kind) => rules.GetValueOrDefault(kind);

    /// <summary>操作的效果。没有静态构造的类型，显式初始化什么也不做；是不是这样的类型，开放的泛型参数说不清。</summary>
    public static EffectSummary Effects(RuntimeOp op) =>
        op is { Kind: OpKind.RunClassConstructor, Operand: DefinitionRef { Definition: var owner } } && !ClassInitialization.HasClassConstructor(owner)
            ? EffectSummary.None : Of(op.Kind)?.Behavior ?? EffectSummary.Unknown;

    /// <summary>
    /// isinst 的结果总是对象引用或 null：对值类型和类型形参保留为 object，在需要该类型的位置再显式拆箱。
    /// 定义由引用类型的实例恢复时，类型形参带引用绑定，但写出的定义同样由值类型的实例执行，不能把结果直接当作 T；
    /// 约束本身就限定为引用类型的形参没有值类型的实例，结果仍是 T，保留它的基类信息。
    /// </summary>
    internal static TypeRef? BoxedResult(TypeRef target, ManagedTypes types) =>
        target is GenericParameterRef { IsReferenceConstrained: true } || target is not GenericParameterRef && ManagedTypes.IsReferenceType(target) ? null : types.Object;

    /// <summary>机器层上的类操作数：L2 写入的 Operand，否则为实参中的类元数据符号。</summary>
    public static TypeRef? ClassOperand(Call call) => call.Op?.Operand as TypeRef
        ?? call.Arguments.OfType<Symbol>().FirstOrDefault(s => s.Kind == SymbolKind.Class)?.Value as TypeRef;

    private static bool None(IRuntimeLowering context, out ManagedStatement? terminal)
    {
        terminal = null;
        return true;
    }

    /// <summary>越界条件的下标与长度：index >=u length、length <=u index，或 length == 0（下标 0）。</summary>
    internal static (Sym Index, Sym Length)? BoundsCondition(Sym condition) => SymTable.Resolve(condition) switch
    {
        OpSym { Op: { Kind: OperatorKind.Compare } c, Args: [var a, var b] } when c.Cond == Cond.Uge => (a, b),
        OpSym { Op: { Kind: OperatorKind.Compare } c, Args: [var a, var b] } when c.Cond == Cond.Ule => (b, a),
        OpSym { Op: { Kind: OperatorKind.Compare } c, Args: [var a, ConstSym { Value: 0 } zero] } when c.Cond == Cond.Eq => (zero, a),
        _ => null,
    };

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
            // 大小可变的结构体数组：元素的地址只按位置认得，没有类型。
            Inputs = (call, a, t) => a.Count != 2 ? [] : t.TypeOf(a[0]) is { } known && (known is ByRefRef or PointerRef || ManagedTypes.IsReferenceType(known)) ? [new(a[0], known)]
                : t.LocationType(call, 0, -1) is DefinitionRef { Definition.IsValueType: true } located ? [new(a[0], located, RuntimeInputKind.Location)]
                : [new(a[0], t.TypeOf(a[0]) ?? t.FieldOperand(call, 1)?.DeclaringType)],
            ResultType = (call, typing) => typing.FieldOperand(call, 1) is { DeclaringType: DefinitionRef owner } field
                ? new ByRefRef(field.Field.Type.Substitute(owner.Arguments, [])) : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments is not [var receiver, EntitySym { Symbol: { Kind: SymbolKind.Field, Value: FieldRef field } }]) return false;
                var address = new AddressValue(c.Field(c.Input(0), field));
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, address.Type), address));
                return true;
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
                if (c.IsCurrent(method)) return false;
                var arguments = new ManagedValue[] { new AddressValue(location), c.Input(1), c.Input(2) };
                c.Emit(new ManagedCall(c.Call.Address, new ManagedInvocation(method, null, arguments, false), c.Local(c.Result, location.Type)));
                return true;
            },
        };
        yield return new(OpKind.ExchangeReference)
        {
            Inputs = (call, a, t) => a.Count == 2 ? [new(a[0], t.LocationType(call, 0, 64) ?? t.Types.Object, RuntimeInputKind.Location), new(a[1], t.LocationType(call, 0, 64) ?? t.Types.Object)] : [],
            Behavior = new(EffectKind.Read | EffectKind.Write | EffectKind.Capture | EffectKind.Order, ExceptionEffect.Any),
            ResultType = (call, typing) => typing.LocationType(call, 0, 64),
            PointerEffects = (_, _) => [new PointerEffect(0, 0, 8, MemoryAccess.ReadWrite)],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 2 || c.Input(0) is not { } location || !ManagedTypes.IsReferenceType(location.Type)) return false;
                var definition = c.Types.CorlibDefinition("System.Threading.Interlocked")?.Methods.FirstOrDefault(m => m.IsStatic
                    && m.Name == "Exchange" && m.GenericParameters.Count == 1 && m.Parameters.Count == 2
                    && m.Parameters[0].Type is ByRefRef { Element: GenericParameterRef }
                    && m.Parameters[1].Type is GenericParameterRef && m.ReturnType.Equals(m.Parameters[1].Type));
                if (definition is null) return false;
                var method = new MethodRef(definition, [], [location.Type]);
                if (c.IsCurrent(method)) return false;
                var arguments = new ManagedValue[] { new AddressValue(location), c.Input(1) };
                c.Emit(new ManagedCall(c.Call.Address, new ManagedInvocation(method, null, arguments, false), c.Local(c.Result, location.Type)));
                return true;
            },
        };
        // GC 写屏障由托管写入承担；元数据与 RGCTX 初始化不单独写出。
        foreach (var kind in new[] { OpKind.WriteBarrier, OpKind.InitClass, OpKind.InitMethodRgctx })
            yield return new(kind) { Behavior = EffectSummary.None, Lower = None };
        yield return new(OpKind.ExecutingAssembly)
        {
            ResultType = (_, t) => t.Types.CorlibDefinition("System.Reflection.Assembly") is { } assembly ? new DefinitionRef(assembly, []) : null,
            Behavior = new(EffectKind.Allocate),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Types.CorlibMethod("System.Reflection.Assembly", "GetExecutingAssembly") is not { Method.IsStatic: true } executing) return false;
                if (c.IsCurrent(executing)) return false;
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
                if (c.Types.CorlibMethod("System.Threading.Thread", "MemoryBarrier") is not { Method.IsStatic: true } barrier) return false;
                if (c.IsCurrent(barrier)) return false;
                c.Emit(new ManagedCall(c.Call.Address, new ManagedInvocation(barrier, null, [], false), null));
                return true;
            },
        };
        // 显式类构造：随后的第一个副作用按 ECMA-335 II.10.5.3 本身触发同一类型的初始化时省去（初始化点相同），
        // 否则写成 RuntimeHelpers.RunClassConstructor(typeof(T).TypeHandle)，保持原生代码中的初始化时机。
        yield return new(OpKind.RunClassConstructor)
        {
            Behavior = new(EffectKind.Initialize, ExceptionEffect.Any),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } owner) return false;
                if (c.InitializesNext(owner)) return true;
                if (c.Types.CorlibMethod("System.Runtime.CompilerServices.RuntimeHelpers", "RunClassConstructor", c.Types.RuntimeTypeHandle) is not { } run) return false;
                if (c.IsCurrent(run)) return false;
                c.Emit(new ManagedCall(c.Call.Address, new ManagedInvocation(run, null, [new TypeHandleValue(owner, c.Types.RuntimeTypeHandle, 64)], false), null));
                return true;
            },
        };
        // 只服务于分派：结果流向调用目标与 MethodInfo，不是 IL 值。
        foreach (var kind in new[] { OpKind.InterfaceInvokeData, OpKind.ResolveGenericVirtual })
            yield return new(kind) { Behavior = EffectSummary.None, Lower = None };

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
                c.Emit(new ManagedCheck(c.Call.Address, new ComparisonValue(Cond.Eq, value, new ConstantValue(0, type, c.Types.Kind(type) == TypeKind.Reference ? 64 : c.Types.Bits(type)), c.Types.Boolean), nre, c.InNativeHandler));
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
            PointerEffects = (call, abi) => ClassOperand(call) is ArrayRef { IsVector: false } multi && call.OriginalArgumentCount == 2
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
            PointerEffects = (call, abi) => ClassOperand(call) is { } boxed && call.OriginalArgumentCount == 2 ? [new PointerEffect(1, 1, abi.Size(boxed), MemoryAccess.Read)] : [],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } boxed || c.Arguments.Count != 2) return false;
                var operand = c.Input(0);
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, c.Types.Object), new BoxValue(operand, boxed, c.Types.Object)));
                return true;
            },
        };
        yield return new(OpKind.GenericHasValue)
        {
            Inputs = (call, a, t) => a.Count == 2 ? [new(a[1], t.ClassOperand(call), RuntimeInputKind.Pointee, 1)] : [],
            ResultWidths = _ => [1],
            ResultType = (_, t) => t.Types.Boolean,
            Behavior = new(EffectKind.Read, ExceptionEffect.None),
            PointerEffects = (call, abi) => ClassOperand(call) is { } type && call.OriginalArgumentCount == 2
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
            Inputs = (_, a, t) => a.Count == 2 ? [new(a[0], t.Types.Object)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Any),
            ResultType = (call, t) => t.ClassOperand(call) is { } unboxed ? new ByRefRef(unboxed) : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } unboxed || c.Arguments.Count != 2) return false;
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, new ByRefRef(unboxed)), new UnboxAddressValue(c.Input(0), unboxed)));
                return true;
            },
        };
        // unbox.any 的结果按值使用；运行时返回的地址指向盒内或 storage，这里统一为局部的地址。值类型的 null 与类型不符、引用类型的类型不符都在此抛出。
        yield return new(OpKind.UnboxGenericValue)
        {
            Inputs = (_, a, t) => a.Count == 2 ? [new(a[0], t.Types.Object)] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Any),
            ResultType = (call, t) => t.ClassOperand(call) is { } unboxed ? new ByRefRef(unboxed) : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } unboxed || c.Arguments.Count != 2) return false;
                var value = c.Temporary(unboxed);
                c.Emit(new ManagedAssignment(c.Call.Address, value, new UnboxValue(c.Input(0), unboxed, value.Width)));
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, new ByRefRef(unboxed)), new AddressValue(value)));
                return true;
            },
        };
        yield return new(OpKind.IsInst)
        {
            Inputs = (_, a, t) => a.Count >= 1 ? [new(a[0], t.Types.Object)] : [],
            Behavior = EffectSummary.None,
            ResultType = (call, t) => t.ClassOperand(call) is { } target ? BoxedResult(target, t.Types) ?? target : t.Types.Object,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.ClassOperand is not { } target || c.Arguments.Count < 1) return false;
                var boxed = BoxedResult(target, c.Types);
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, boxed ?? target), new IsInstValue(c.Input(0), target, boxed)));
                return true;
            },
        };
        yield return new(OpKind.IsInstArrayElement)
        {
            Inputs = (_, a, t) => a.Count == 2 ? [new(a[0], t.Types.Object), new(a[1], t.TypeOf(a[1]))] : [],
            Behavior = new(EffectKind.Read, ExceptionEffect.Any),
            ResultType = (_, t) => t.Types.Object,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments is not [var value, var array]
                    || c.TypeOf(array) is not ArrayRef arrayType || !ManagedTypes.IsReferenceType(arrayType.Element)
                    || c.Types.CorlibMethod("System.Object", "GetType") is not { } getType
                    || c.Types.CorlibMethod("System.Type", "GetElementType") is not { } getElementType
                    || c.Types.CorlibMethod("System.Type", "IsInstanceOfType", c.Types.Object) is not { } isInstance) return false;
                if (c.IsCurrent(getType) || c.IsCurrent(getElementType) || c.IsCurrent(isInstance)) return false;
                var operand = c.Temporary(c.Types.Object);
                var runtimeType = c.Temporary(getType.Method.ReturnType);
                var elementType = c.Temporary(getElementType.Method.ReturnType);
                var accepts = c.Temporary(c.Types.Boolean);
                c.Emit(new ManagedAssignment(c.Call.Address, operand, c.Input(0)));
                c.Emit(new ManagedCall(c.Call.Address, new(getType, c.Input(1), [], false), runtimeType));
                c.Emit(new ManagedCall(c.Call.Address, new(getElementType, runtimeType, [], true), elementType));
                c.Emit(new ManagedCall(c.Call.Address, new(isInstance, elementType, [operand], true), accepts));
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, c.Types.Object),
                    new ChoiceValue(accepts, operand, new ConstantValue(0, c.Types.Object, 64), c.Types.Object, 64)));
                return true;
            },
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
                var test = new ComparisonValue(Cond.Ne, new IsInstValue(c.Input(0), target, BoxedResult(target, c.Types)), new ConstantValue(0, c.Types.Object, 64), c.Types.Boolean);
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
                var test = new ComparisonValue(Cond.Ne, new IsInstValue(c.Input(0), target, BoxedResult(target, c.Types)), new ConstantValue(0, c.Types.Object, 64), c.Types.Boolean);
                c.Emit(new ManagedAssignment(c.Call.Address, c.Local(c.Result, c.Types.Boolean), test));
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
        // 逐点证明的分配/包装写入/包装抛出：抛出唯一实参中的托管异常。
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
                terminal = c.Op.Operand is string name && c.ExceptionConstructor(name) is { } ctor && !c.IsCurrent(ctor)
                    ? new ManagedThrow(c.Call.Address, new NewObjectValue(ctor, [])) : null;
                return terminal is not null;
            },
        };
        yield return new(OpKind.NewException)
        {
            Behavior = new(EffectKind.Allocate, ExceptionEffect.Any),
            ResultType = (call, t) => call.Op!.Operand is string name ? t.ExceptionType(name) : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Op.Operand is not string name || c.ExceptionConstructor(name) is not { } ctor || c.IsCurrent(ctor)) return false;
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
                if (c.Op.Operand is not string name || c.Arguments.Count != 1 || c.ExceptionConstructor(name) is not { } ctor) return false;
                // 下标越界的条件：index >=u length；下标为常量 0 时 clang 化简为 length == 0。
                if (name == "System.IndexOutOfRangeException" && BoundsCondition(c.Arguments[0]) is var (index, length) && c.AbsorbBounds(index, length)) return true;
                c.Emit(new ManagedCheck(c.Call.Address, c.Input(0), ctor, c.InNativeHandler));
                return true;
            },
        };
        yield return new(OpKind.BoundsCheck)
        {
            // 机器比较看多少位就写多少位：下标是 64 位时截成 32 位会放过界外的值。两边宽度不同时说不清比较的是什么，留洞。
            Inputs = (_, a, t) => a.Count == 2 && a[0].Width == a[1].Width && a[0].Width is 32 or 64 ? [.. a.Select(x => new RuntimeInput(x, t.Types.Integer(x.Width, true)))] : [],
            Behavior = new(EffectKind.None, ExceptionEffect.Bounds),
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Arguments.Count != 2) return false;
                if (c.AbsorbBounds(c.Arguments[0], c.Arguments[1])) return true;
                if (c.Arguments[0].Width != c.Arguments[1].Width || c.Arguments[0].Width is not (32 or 64)) return false;
                if (c.ExceptionConstructor("System.IndexOutOfRangeException") is not { } ctor) return false;
                c.Emit(new ManagedCheck(c.Call.Address, new ComparisonValue(Cond.Uge, c.Input(0), c.Input(1), c.Types.Boolean), ctor, c.InNativeHandler));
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
        // 重新抛出：在捕获了同一异常的 catch 中为 rethrow，否则抛出该异常对象（IL 的 rethrow 只能出现在 catch 中）。
        yield return new(OpKind.Rethrow)
        {
            Inputs = (_, a, t) => a.Count > 0 ? [new(a[0], t.Types.Object)] : [],
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = c.Arguments.Count == 0 || c.InCatchOf(c.Arguments[0]) ? new ManagedRethrow(c.Call.Address)
                    : new ManagedThrow(c.Call.Address, c.Input(0));
                return true;
            },
        };
        yield return new(OpKind.ImportOutPair)
        {
            ResultWidths = _ => [32, 32],
            Inputs = (_, a, t) => a.Count == 1 ? [new(a[0], t.Types.Single)] : [],
            ResultType = (call, t) => call.Op?.Operand is "sincosf" ? t.Types.Single : null,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Op.Operand is not "sincosf" || c.Arguments.Count != 1 || c.Call.Results.Length != 2
                    || c.Types.SinCosImport() is not { } method) return false;
                if (c.IsCurrent(method)) return false;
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
                && t.Types.MathImport(symbol) is { } method ? method.Method.Parameters.Zip(a, (p, value) => new RuntimeInput(value, p.Type)).ToArray() : [],
            ResultType = (call, typing) => typing.Types.MathImport(call.Op?.Operand as string)?.Method.ReturnType,
            Lower = (IRuntimeLowering c, out ManagedStatement? terminal) =>
            {
                terminal = null;
                if (c.Op.Operand is not string symbol || MathImportSignature.Find(symbol) is not { } signature
                    || c.Types.MathImport(symbol) is not { } method) return false;
                if (c.IsCurrent(method) || c.Arguments.Count < signature.Parameters.Length) return false;
                var arguments = signature.Parameters.Select((_, i) => c.Input(i)).ToArray();
                c.Emit(new ManagedCall(c.Call.Address, new(method, null, arguments, false), c.Local(c.Result, method.Method.ReturnType)));
                return true;
            },
            PointerEffects = (call, _) => call switch
            {
                { Op.Operand: "memcpy" or "memmove", OriginalArgumentCount: 3, Arguments: [_, _, Ir.Const { Value: > 0 and <= 4096 } count, ..] } =>
                    [new PointerEffect(0, 0, (int)count.Value, MemoryAccess.Write), new PointerEffect(1, 1, (int)count.Value, MemoryAccess.Read)],
                { Op.Operand: "memset", OriginalArgumentCount: 3, Arguments: [_, _, Ir.Const { Value: > 0 and <= 4096 } length, ..] } =>
                    [new PointerEffect(0, 0, (int)length.Value, MemoryAccess.Write)],
                // 长度未知的库函数只访问实参指向的内存，返回后不保留地址。
                { Op.Operand: "memcpy" or "memmove", Arguments.Length: 3 } =>
                    [new PointerEffect(0, 0, -1, MemoryAccess.Write), new PointerEffect(1, 1, -1, MemoryAccess.Read)],
                { Op.Operand: "memset", Arguments.Length: 3 } => [new PointerEffect(0, 0, -1, MemoryAccess.Write)],
                _ => [],
            },
        };
    }
}

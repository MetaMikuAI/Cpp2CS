using Cpp2CS.Ir;

namespace Cpp2CS.Managed;

/// <summary>带托管类型的值。Width 是值在机器上的位宽（比较结果为 1，bool 字段为 8）。</summary>
public abstract record ManagedValue(TypeRef Type, int Width);
/// <summary>方法参数；Index 为 -1 表示 this。</summary>
public sealed record ArgumentValue(int Index, TypeRef Type, int Width) : ManagedValue(Type, Width);
/// <summary>SSA 变量对应的局部变量。</summary>
public sealed record LocalValue(Variable Variable, TypeRef Type, int Width) : ManagedValue(Type, Width);
/// <summary>Bits 保存原始位型，浮点常量也不经过数值转换。</summary>
public sealed record ConstantValue(ulong Bits, TypeRef Type, int Width) : ManagedValue(Type, Width);
public sealed record StringValue(string Text, TypeRef Type) : ManagedValue(Type, 64);
public sealed record TypeHandleValue(TypeRef Target, TypeRef Type, int Width) : ManagedValue(Type, Width);
/// <summary>值类型的存储大小（IL sizeof，int32）。泛型定义里随类型实参变化。</summary>
public sealed record SizeOfValue(TypeRef Target, TypeRef Type) : ManagedValue(Type, 32);
/// <summary>ldtoken 字段：数组初始化器的 RuntimeFieldHandle。</summary>
public sealed record FieldHandleValue(FieldRef Field, TypeRef Type, int Width) : ManagedValue(Type, Width);
/// <summary>ldtoken 方法：表达式树中的 RuntimeMethodHandle。</summary>
public sealed record MethodHandleValue(MethodRef Method, TypeRef Type, int Width) : ManagedValue(Type, Width);
/// <summary>表达式里的无参静态调用（async 的 sm.&lt;&gt;t__builder = Builder.Create()），Roslyn 不经过局部，反编译器按这个形态识别。Inlined 含义同 <see cref="ManagedCall.Inlined"/>。</summary>
public sealed record StaticCallValue(MethodRef Method, TypeRef Type, int Width, bool Inlined) : ManagedValue(Type, Width);
public sealed record NewArrayValue(ArrayRef ArrayType, ManagedValue Length) : ManagedValue(ArrayType, 64);
public sealed record NewObjectValue(MethodRef Constructor, IReadOnlyList<ManagedValue> Arguments) : ManagedValue(Constructor.DeclaringType, 64)
{
    /// <summary>原生代码内联了这个构造函数：执行对照按构造函数的方法体透明执行。</summary>
    public bool Transparent { get; init; }
    /// <summary>联合执行或语义摘要实际采用的方法体。原生调用的本地副本和源码重组没有这份证明。</summary>
    internal ManagedBody? ProofBody { get; init; }
    /// <summary>构造函数对调用方不可访问，或只由别的方法新建，等待内联的逆找出包着它的工厂方法；只在恢复过程中出现。</summary>
    public PendingAccess? Pending { get; init; }
}
public enum DelegateBinding { Static, ClosedInstance, VirtualInstance }
/// <summary>方法身份只来自直接 Method 符号；不表示虚表选择、开放绑定或方法身份的 φ。</summary>
public sealed record DelegateValue(DefinitionRef DelegateType, ManagedValue Target, MethodRef Method, DelegateBinding Binding) : ManagedValue(DelegateType, 64);
/// <summary>把 Operand 按 Boxed 类型装箱（Boxed 决定对象的运行时类型，与 Operand 的整数符号无关）。</summary>
public sealed record BoxValue(ManagedValue Operand, TypeRef Boxed, TypeRef ObjectType) : ManagedValue(ObjectType, 64);
/// <summary>拆箱后的托管地址；保留 unbox 的判空与类型检查。</summary>
public sealed record UnboxAddressValue(ManagedValue Operand, TypeRef Target) : ManagedValue(new ByRefRef(Target), 64);
/// <summary>按目标类型执行 unbox.any；引用、值类型和 Nullable 均保留 CLR 的检查语义。</summary>
public sealed record UnboxValue(ManagedValue Operand, TypeRef Target, int Width) : ManagedValue(Target, Width);
/// <summary>isinst：Operand 是 Target 类型（或其子类、实现）时为 Operand，否则为 null。</summary>
public sealed record IsInstValue(ManagedValue Operand, TypeRef Target, TypeRef? BoxedType = null) : ManagedValue(BoxedType ?? Target, 64);
/// <summary>引用类型显式转换；null 原样通过，非兼容对象抛 InvalidCastException。</summary>
public sealed record CheckedCastValue(ManagedValue Operand, TypeRef Target) : ManagedValue(Target, 64)
{
    /// <summary>前面的检查已经说明转换不会失败，只是把静态类型写明。</summary>
    public bool Known { get; init; }
}
public sealed record ArrayLengthValue(ManagedValue Array, TypeRef Type, int Width) : ManagedValue(Type, Width);
public sealed record StringLengthValue(ManagedValue String, TypeRef Type) : ManagedValue(Type, 32);
public sealed record ArrayElementValue(ManagedValue Array, ManagedValue Index, TypeRef Type, int Width) : ManagedValue(Type, Width)
{
    /// <summary>原生代码在写入前执行了数组元素类型检查（或元素类型不可能触发 ArrayTypeMismatch）。</summary>
    public bool Checked { get; init; } = true;
}
/// <summary>多维数组的元素：读写与取址写出为数组类型的 Get、Set、Address（ECMA-335 II.14.2），各维下标为 int32，越界抛出 IndexOutOfRangeException。</summary>
public sealed record MultiArrayElementValue(ManagedValue Array, IReadOnlyList<ManagedValue> Indices, TypeRef Type, int Width) : ManagedValue(Type, Width);
/// <summary>分配多维数组：newobj 数组类型的构造函数，各维长度为 int32。</summary>
public sealed record NewMultiArrayValue(ArrayRef ArrayType, IReadOnlyList<ManagedValue> Lengths) : ManagedValue(ArrayType, 64);
/// <summary>数组一维的长度或下界（System.Array.GetLength / GetLowerBound，int32）。</summary>
public sealed record ArrayBoundValue(ManagedValue Array, int Dimension, bool Lower, TypeRef Type) : ManagedValue(Type, 32);
public sealed record FieldValue(ManagedValue Receiver, FieldRef Field, TypeRef Type, int Width) : ManagedValue(Type, Width)
{
    /// <summary>认回证明；保留原字段的求值位置，避免把条件表达式里的调用提前执行。</summary>
    public FieldAccessor? Accessor { get; init; }
    public PendingAccess? Pending { get; init; }
    /// <summary>内联的逆没有证明、按原生代码直接访问的同程序集字段；写出时不按访问权限拒绝，源码由主程序集声明的放宽承接。</summary>
    public bool Unfolded { get; init; }
}
/// <summary>对调用方不可访问、等待内联的逆证明的访问：原生地址、证明失败时洞的原因与是否为写入。只在恢复过程中出现。</summary>
public sealed record PendingAccess(ulong Address, string Reason, bool Write);
/// <summary>根或字段存储位置的托管地址；不把机器地址当整数。</summary>
public sealed record AddressValue(ManagedValue Target) : ManagedValue(new ByRefRef(Target.Type), 64);
/// <summary>固定数组并取得首元素地址；null 或空数组返回空指针。</summary>
public sealed record PinnedArrayValue(ManagedValue Array, ArrayRef ArrayType) : ManagedValue(new PointerRef(ArrayType.Element), 64);
/// <summary>数组第一个元素的引用，不检查长度：空数组也给出数据区的地址。写成核心库的内部方法，见 <see cref="UnsafeMethods.ArrayData"/>。</summary>
public sealed record ArrayDataValue(ManagedValue Array, TypeRef Element) : ManagedValue(new ByRefRef(Element), 64)
{
    /// <summary>调用方引用不到那个内部方法、等待内联的逆找出取它的方法（如由数组构造 Span）；只在恢复过程中出现。</summary>
    public PendingAccess? Pending { get; init; }
}
/// <summary>非托管指针按字节偏移，不增加数组边界检查。</summary>
public sealed record PointerOffsetValue(ManagedValue Pointer, ManagedValue Offset) : ManagedValue(Pointer.Type, 64);
/// <summary>叶子均已证明的结构体值；L4 用 initobj 和逐叶子写入构造。</summary>
public sealed record ComposedValue(TypeRef StructType, IReadOnlyList<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> Leaves) : ManagedValue(StructType, 0)
{
    /// <summary>有同程序集的不可访问叶子、构造没有证明，按原生代码逐个写入；见 <see cref="FieldValue.Unfolded"/>。</summary>
    public bool Unfolded { get; init; }
    /// <summary>等待内联的逆以工厂方法证明的构造；只在恢复过程中出现。</summary>
    public PendingAccess? Pending { get; init; }
}
/// <summary>读取/写入已定型的结构体根，地址必须由托管存储位置证明。</summary>
public sealed record IndirectValue(ManagedValue Address, TypeRef Type, int Width = 0) : ManagedValue(Type, Width);
public sealed record StaticFieldValue(FieldRef Field, TypeRef Type, int Width) : ManagedValue(Type, Width)
{
    public FieldAccessor? Accessor { get; init; }
    public PendingAccess? Pending { get; init; }
    /// <summary>见 <see cref="FieldValue.Unfolded"/>。</summary>
    public bool Unfolded { get; init; }
}
public sealed record BinaryValue(BinOp Op, ManagedValue Left, ManagedValue Right, TypeRef Type, int Width) : ManagedValue(Type, Width);
public sealed record UnaryValue(UnOp Op, ManagedValue Operand, TypeRef Type, int Width) : ManagedValue(Type, Width);
public sealed record ConversionValue(ConvKind Kind, ManagedValue Operand, TypeRef Type, int Width, FloatOverflowMode FloatOverflow = FloatOverflowMode.Saturate) : ManagedValue(Type, Width);
public sealed record ComparisonValue(Cond Condition, ManagedValue Left, ManagedValue Right, TypeRef Type) : ManagedValue(Type, 1);
public sealed record ChoiceValue(ManagedValue Condition, ManagedValue True, ManagedValue False, TypeRef Type, int Width) : ManagedValue(Type, Width);
public sealed record BooleanValue(bool IsAnd, ManagedValue Left, ManagedValue Right, TypeRef Type) : ManagedValue(Type, 1);
public sealed record NegatedValue(ManagedValue Operand, TypeRef Type) : ManagedValue(Type, 1);
/// <summary>async 方法的返回（只出现在 源码视图提升 提升出的方法体里）：以 Value（无结果时为 null）完成的任务，Type 是入口方法的返回类型。</summary>
public sealed record AsyncResultValue(ManagedValue? Value, TypeRef Type) : ManagedValue(Type, 0);
/// <summary>部分方法体中未恢复的值（只出现在 <see cref="MethodRecoveryResult.Partial"/> 里）。</summary>
public sealed record HoleValue(string Reason, TypeRef Type, int Width) : ManagedValue(Type, Width);

/// <summary>托管调用。Receiver 为 null 表示静态调用；Virtual 为真时按 callvirt 分派（并对接收者判空）。不含隐藏的 MethodInfo* 参数。</summary>
public sealed record ManagedInvocation(MethodRef Method, ManagedValue? Receiver, IReadOnlyList<ManagedValue> Arguments, bool Virtual)
{
    public TypeRef? Constraint { get; init; }

    /// <summary>
    /// 泛型定义上的方法体来自值类型实例时，原生直接调用实参类型自己的方法（如 Start&lt;TStateMachine&gt; 里状态机的 MoveNext）。
    /// 接收者是类型参数的存储，被调方法按 vtable 实现了约束里的接口方法时，写成对接口方法的受约束调用：值类型自己实现了该方法时，
    /// 以存储地址直接调用，不装箱也不判空（ECMA-335 III.2.1），和原生相同；泛型定义也不再引用某个实例的具体类型。
    /// 约束是泛型接口时，形参换成见证的类型后要和实例的接口完全相同（IComparable&lt;T&gt; 对 IComparable&lt;int&gt;），其余保持原样。
    /// 实例第一个字段的内层结构体地址与它相同，调用的可能是那个结构体的方法：声明类型须就是形参的见证实例。
    /// </summary>
    public (GenericParameterRef Parameter, MethodRef Method)? ThroughConstraint()
    {
        if (Virtual || Constraint is not null || Receiver is not { } receiver) return null;
        var parameter = receiver switch
        {
            { Type: ByRefRef { Element: GenericParameterRef open } } => open,
            LocalValue or ArgumentValue when receiver.Type is GenericParameterRef open => open,
            _ => null,
        };
        var method = Method.Method;
        if (parameter?.Parameter is null || method.IsStatic || !method.Owner.IsValueType
            || parameter.Binding?.Layout is not { } witness || !TypeRefs.SameInstantiation(witness, Method.DeclaringType)) return null;
        var owner = method.Owner;
        for (var slot = 0; slot < owner.VTable.Count; slot++)
        {
            if (owner.VTable[slot]?.Method != method) continue;
            // ToString、Equals、GetHashCode 在 object 上声明，不需要约束就能对 T 调用。
            if (Root(owner)?.Methods.FirstOrDefault(m => m.IsVirtual && m.Slot == slot) is { } general) return (parameter, new MethodRef(general, [], []));
            foreach (var (implemented, offset) in owner.InterfaceOffsets)
            {
                if (implemented is not DefinitionRef itf || slot < offset) continue;
                if (itf.Definition.Methods.FirstOrDefault(m => m.Slot == slot - offset && !m.IsStatic) is not { } declared) continue;
                var constraint = parameter.Parameter.Constraints.OfType<DefinitionRef>().FirstOrDefault(c => c.Definition == itf.Definition && c.Arguments.Select(a => ManagedTypeMap.Replace(a, parameter, witness)).SequenceEqual(itf.Arguments));
                if (constraint is not null && declared.GenericParameters.Count == Method.MethodArguments.Count) return (parameter, new MethodRef(declared, constraint.Arguments, Method.MethodArguments));
            }
        }
        return null;
    }

    /// <summary>
    /// 值类型显式实现的接口方法是私有的，源码里只能经接口调用；编译器对值类型的变量固定生成受约束的接口调用（如 using 的 Dispose），
    /// IL2CPP 去虚化成对实现方法的直接调用。这个类型自己实现了接口方法，受约束调用落到的就是它（ECMA-335 III.2.1），不装箱也不判空。
    /// </summary>
    public ManagedInvocation? ThroughInterface() => Virtual || Constraint is not null || Receiver?.Type is not ByRefRef || Implemented(Method) is not { } declared ? null
        : this with { Method = declared, Virtual = true, Constraint = Method.DeclaringType };

    /// <summary>值类型的方法按虚表实现的接口方法；没有时为 null。</summary>
    public static MethodRef? Implemented(MethodRef method)
    {
        if (method is not { Method: { IsStatic: false, IsVirtual: true, Owner: { IsValueType: true } owner } own, DeclaringType: DefinitionRef self }) return null;
        foreach (var (implemented, offset) in owner.InterfaceOffsets)
            if (implemented.Substitute(self.Arguments, []) is DefinitionRef contract && contract.Definition.Methods.FirstOrDefault(m => !m.IsStatic && m.Slot >= 0
                && offset + m.Slot < owner.VTable.Count && owner.VTable[offset + m.Slot]?.Method == own) is { } declared && declared.GenericParameters.Count == method.MethodArguments.Count)
                return new MethodRef(declared, contract.Arguments, method.MethodArguments);
        return null;
    }

    private static TypeDef? Root(TypeDef type)
    {
        while (type.BaseType is DefinitionRef { Definition: var parent }) type = parent;
        return type is { IsInterface: false, IsValueType: false, FullName: "System.Object" } ? type : null;
    }

    /// <summary>按接收者静态类型查槽，判断基类直调是否会因改用虚分派而改变目标。</summary>
    public bool CallsOverriddenBase()
    {
        var target = Method.Method;
        if (Virtual || Constraint is not null || !target.IsOverridable || target.IsStatic
            || Receiver?.Type is not DefinitionRef { Definition.IsValueType: false } receiver) return false;
        var table = receiver.Definition.VTable;
        if (target.Owner.IsInterface || (uint)target.Slot >= (uint)table.Count
            || table[target.Slot] is not { } implementation || implementation.Method == target) return false;
        // 装箱后的静态类型可能是目标的祖类，不能用祖类的同号槽推断覆盖关系。
        for (var parent = receiver.Definition.BaseType as DefinitionRef; parent is not null; parent = parent.Definition.BaseType as DefinitionRef)
            if (parent.Definition == target.Owner) return true;
        return false;
    }
}

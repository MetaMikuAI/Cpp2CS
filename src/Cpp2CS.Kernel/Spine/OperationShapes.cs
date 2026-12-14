using Cpp2CS.Runtime;

namespace Cpp2CS.Kernel.Spine;

/// <summary>运行时操作 <see cref="RuntimeOp.Operand"/> 的内核核对规则（设计图纸 6.3）。</summary>
internal enum OpOperandRule : byte
{
    /// <summary>不允许携带 Operand（必须为 null）。</summary>
    None,

    /// <summary>可选类操作数：调用事实只接受 null 或与内核从实参 ClassArgIndex 取到的类实体一致；区域事实须由被带走效果中的元数据实体印证。</summary>
    ClassFromCallArg,

    /// <summary>异常 helper 操作数（ThrowNew / NewException）：须与内核识别出的 helper 异常类型一致。</summary>
    ExceptionFromHelper,

    /// <summary>条件抛出操作数（ThrowIf）：须为可解析的异常元数据类型，且与区域内被吸收调用抛出的异常类型一致。</summary>
    ExceptionType,

    /// <summary>外部符号名（Import / Export）：须与内核识别出的导入/导出符号名一致。</summary>
    SymbolName,

    /// <summary>接口分派槽（InterfaceInvokeData）：须为 (DefinitionRef IsInterface, int slot) 且与实参 #1/#2 一致。</summary>
    InterfaceSlot,

    /// <summary>泛型虚方法解析（ResolveGenericVirtual，模板目录 §2.11 / il2cpp-codegen-il2cpp.h:398-423）：须为带方法泛型实参的虚方法，且与实参 #1（请求的 MethodInfo）及实参 #0（虚表/接口槽方法读取）一致。</summary>
    GenericVirtualMethod,

    /// <summary>内联类继承检查（TypeCheck，模板目录 §2.14 / ClassInlines.h:16）：Operand 须为非接口、非 System.Nullable、无型变泛型形参的类定义，且与区域内 HasParentUnsafe 检查一致。</summary>
    HierarchyClass,

    /// <summary>内联类继承守卫（CheckType，模板目录 §2.14 / il2cpp-codegen-il2cpp.h:259-296）：Operand 须为 (非接口非 Nullable 无型变类, 可解析异常类型)，且与区域内连续两条 ThrowIf 一致。</summary>
    HierarchyClassThrow,
}

/// <summary>内核持有的运行时操作形状定义：规定实参个数范围、结果个数范围以及操作数来源规则。</summary>
internal sealed record OperationShape(
    int MinCallArgs,
    int MaxCallArgs,
    int MinResults,
    int MaxResults,
    OpOperandRule OperandRule,
    int ClassArgIndex = -1,
    int? MinRegionArgs = null,
    int? MaxRegionArgs = null)
{
    public int EffectiveMinRegionArgs => MinRegionArgs ?? MinCallArgs;
    public int EffectiveMaxRegionArgs => MaxRegionArgs ?? MaxCallArgs;
}

/// <summary>
/// 内核持有的不可变运行时操作形状登记表（设计图纸 6.3）。
/// 调用事实与区域事实提交前均须对照本表核对实参个数、结果个数与操作数来源，不符或未登记的操作一律拒绝；
/// Catalog 识别器无权修改本表。
/// </summary>
internal static class OperationShapes
{
    private static readonly Dictionary<OpKind, OperationShape> Table = new()
    {
        // 类与元数据初始化
        [OpKind.InitializeRuntimeMetadata] = new(1, 1, 0, 1, OpOperandRule.None),
        [OpKind.InitClass] = new(1, 1, 1, 1, OpOperandRule.ClassFromCallArg, ClassArgIndex: 0),
        [OpKind.RunClassConstructor] = new(1, 1, 0, 0, OpOperandRule.ClassFromCallArg, ClassArgIndex: 0, MinRegionArgs: 0, MaxRegionArgs: 1),

        // 分配、装箱、拆箱与类型检查
        [OpKind.NewObject] = new(1, 1, 1, 1, OpOperandRule.ClassFromCallArg, ClassArgIndex: 0),
        [OpKind.NewArray] = new(2, 3, 1, 1, OpOperandRule.ClassFromCallArg, ClassArgIndex: 0),
        [OpKind.Box] = new(2, 2, 1, 1, OpOperandRule.ClassFromCallArg, ClassArgIndex: 0),
        [OpKind.GenericHasValue] = new(2, 2, 1, 1, OpOperandRule.ClassFromCallArg, ClassArgIndex: 0),
        [OpKind.IsInst] = new(2, 2, 1, 1, OpOperandRule.ClassFromCallArg, ClassArgIndex: 1),
        [OpKind.IsInstArrayElement] = new(2, 2, 0, 0, OpOperandRule.None),
        [OpKind.UnboxGenericValue] = new(3, 3, 1, 1, OpOperandRule.ClassFromCallArg, ClassArgIndex: 1),
        [OpKind.Unbox] = new(1, 2, 1, 1, OpOperandRule.None),
        [OpKind.IsAssignableFrom] = new(2, 2, 1, 1, OpOperandRule.None),
        // F4 内联类继承检查与守卫（模板目录 §2.14；ClassInlines.h:16；il2cpp-codegen-il2cpp.h:243-296；ECMA-335 III.4.3 / III.4.6）
        [OpKind.TypeCheck] = new(1, 1, 1, 1, OpOperandRule.HierarchyClass),
        [OpKind.CheckType] = new(1, 1, 0, 0, OpOperandRule.HierarchyClassThrow),

        // 检查与异常
        [OpKind.NullCheck] = new(1, 1, 0, 0, OpOperandRule.None),
        [OpKind.BoundsCheck] = new(2, 2, 0, 0, OpOperandRule.None),
        [OpKind.ThrowIf] = new(1, 1, 0, 0, OpOperandRule.ExceptionType),
        [OpKind.Throw] = new(1, 2, 0, 0, OpOperandRule.None),
        [OpKind.ThrowManaged] = new(1, 1, 0, 0, OpOperandRule.None),
        [OpKind.ThrowNew] = new(0, 0, 0, 0, OpOperandRule.ExceptionFromHelper),
        [OpKind.NewException] = new(0, 0, 1, 1, OpOperandRule.ExceptionFromHelper),
        [OpKind.Rethrow] = new(1, 1, 0, 0, OpOperandRule.None),

        // 内存屏障、原子操作、寻址与反射
        [OpKind.WriteBarrier] = new(0, 2, 0, 0, OpOperandRule.None),
        [OpKind.MemoryBarrier] = new(0, 0, 0, 0, OpOperandRule.None),
        [OpKind.CompareExchangeReference] = new(3, 3, 1, 1, OpOperandRule.None),
        [OpKind.ReadByteArray] = new(2, 2, 1, 1, OpOperandRule.None),
        [OpKind.FieldAddress] = new(2, 2, 1, 1, OpOperandRule.None),
        [OpKind.ArrayElementAddress] = new(2, 2, 1, 1, OpOperandRule.None),
        [OpKind.ExecutingAssembly] = new(1, 1, 1, 1, OpOperandRule.None),

        // 分派与原生异常处理运行时
        [OpKind.InterfaceInvokeData] = new(3, 3, 1, 1, OpOperandRule.InterfaceSlot),
        // F11 泛型虚方法解析（模板目录 §2.11；il2cpp-codegen-il2cpp.h:398-423；ECMA-335 III.4.2）
        [OpKind.ResolveGenericVirtual] = new(2, 2, 1, 1, OpOperandRule.GenericVirtualMethod),
        [OpKind.BeginCatch] = new(1, 1, 1, 1, OpOperandRule.None),
        [OpKind.EndCatch] = new(0, 0, 0, 0, OpOperandRule.None),
        [OpKind.ResumeUnwind] = new(1, 1, 0, 0, OpOperandRule.None),
        [OpKind.Terminate] = new(1, 1, 0, 0, OpOperandRule.None),

        // 外部导入/导出
        [OpKind.Import] = new(0, 8, 0, 1, OpOperandRule.SymbolName),
        [OpKind.Export] = new(0, 8, 0, 1, OpOperandRule.SymbolName),
    };

    public static bool TryGet(OpKind kind, out OperationShape shape) => Table.TryGetValue(kind, out shape!);
}

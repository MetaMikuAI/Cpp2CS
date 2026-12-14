using Cpp2CS.Kernel.Vocabulary;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Spine;

/// <summary>区域内写入/有序访存落点的安全分类，供内核效果白名单表核对。</summary>
internal enum WriteLocationClass : byte
{
    GuardFlag,
    MetadataSlot,
    RuntimeField,
    FrameCellEscaped,
    ManagedField,
    ArrayElement,
    StaticField,
    Unknown,
}

/// <summary>应用器在主图 G 上独立归纳出的区域内单条可观察效果。</summary>
internal sealed record ObservedRegionEffect(
    EffectKind Kind,
    StableSiteKey StableKey,
    Block BlockG,
    ulong Address,
    HelperKind? HelperKind = null,
    OpKind? ExistingOpKind = null,
    TypeRef? ThrownExceptionType = null,
    bool IsManagedCall = false,
    WriteLocationClass WriteClass = WriteLocationClass.Unknown,
    bool IsZeroInitializedGuardByte = false,
    RuntimeFieldKind? RuntimeField = null,
    OrderedAccessKind OrderedKind = OrderedAccessKind.None,
    TypeRef? CorroboratedClass = null);

/// <summary>
/// 内核持有的不可变“允许带走的效果”白名单表（设计图纸 6.3）。
/// 效果清单本身只能证明识别器逐项认了账，不能证明带走该效果合法；
/// 每种替换操作允许带走哪些 helper 调用（含精确异常类型匹配）与哪类位置写入，完全由本表固定规定，Catalog 识别器无法修改。
/// 未列进表的运行时操作，区域事实一律拒绝；任何 Unmodeled 效果或托管调用/托管内存写入一律拒绝。
/// </summary>
internal static class AllowedRegionEffects
{
    private sealed record OperationAllowance(
        IReadOnlySet<HelperKind> AllowedHelpers,
        IReadOnlySet<OpKind> AllowedExistingOps,
        IReadOnlySet<RuntimeFieldKind> AllowedOrderedReadFields,
        bool RequiresMatchingExceptionType = false,
        bool ExceptionTypeAppliesToFactoryAndThrowOnly = false);

    // 初期只填入目前与近端模板族（F1–F3）实际用到的运行时操作；后续模板族在对应步骤逐项审定并加入。
    private static readonly Dictionary<OpKind, OperationAllowance> Table = new()
    {
        // F2: 类初始化检查（il2cpp_runtime_class_init 及其守卫读）
        [OpKind.RunClassConstructor] = new(
            AllowedHelpers: new HashSet<HelperKind>
            {
                HelperKind.ClassInit,
                HelperKind.InitializedTypeInfo,
            },
            AllowedExistingOps: new HashSet<OpKind>
            {
                OpKind.InitClass,
                OpKind.RunClassConstructor,
            },
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>
            {
                RuntimeFieldKind.ClassCctorFinishedOrNoCctor,
                RuntimeFieldKind.ClassCctorStarted,
            }),

        // F3: 判空守卫（冷侧仅可带走明确抛出 System.NullReferenceException 的 helper/操作，禁止通用 Raise/Throw/ThrowManaged）
        [OpKind.NullCheck] = new(
            AllowedHelpers: new HashSet<HelperKind>
            {
                HelperKind.NullCheck,
                HelperKind.Throw,
                HelperKind.GetException,
            },
            AllowedExistingOps: new HashSet<OpKind>
            {
                OpKind.NullCheck,
                OpKind.ThrowNew,
                OpKind.NewException,
            },
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>(),
            RequiresMatchingExceptionType: true),

        // F3: 越界守卫（冷侧仅可带走明确抛出 System.IndexOutOfRangeException 的 helper/操作，禁止通用 Raise/Throw/ThrowManaged）
        [OpKind.BoundsCheck] = new(
            AllowedHelpers: new HashSet<HelperKind>
            {
                HelperKind.Throw,
                HelperKind.GetException,
            },
            AllowedExistingOps: new HashSet<OpKind>
            {
                OpKind.BoundsCheck,
                OpKind.ThrowNew,
                OpKind.NewException,
            },
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>(),
            RequiresMatchingExceptionType: true),

        // F3: 一般条件抛出守卫（冷侧仅可带走与操作数异常类型完全一致的 helper/操作，禁止通用 Raise/Throw/ThrowManaged）
        [OpKind.ThrowIf] = new(
            AllowedHelpers: new HashSet<HelperKind>
            {
                HelperKind.Throw,
                HelperKind.GetException,
            },
            AllowedExistingOps: new HashSet<OpKind>
            {
                OpKind.ThrowIf,
                OpKind.ThrowNew,
                OpKind.NewException,
            },
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>(),
            RequiresMatchingExceptionType: true),

        // F7: 引用数组元素类型检查（K4 D1：允许 IsInst 与精确抛出 System.ArrayTypeMismatchException 的工厂/抛出调用，禁止任意其他调用）
        [OpKind.IsInstArrayElement] = new(
            AllowedHelpers: new HashSet<HelperKind>
            {
                HelperKind.IsInst,
                HelperKind.GetException,
                HelperKind.Throw,
                HelperKind.Raise,
            },
            AllowedExistingOps: new HashSet<OpKind>
            {
                OpKind.IsInst,
                OpKind.NewException,
                OpKind.ThrowNew,
                OpKind.Throw,
            },
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>(),
            RequiresMatchingExceptionType: true,
            ExceptionTypeAppliesToFactoryAndThrowOnly: true),

        // F5: 接口分派查找（只允许带走慢路径 InterfaceLookup helper 调用）
        [OpKind.InterfaceInvokeData] = new(
            AllowedHelpers: new HashSet<HelperKind>
            {
                HelperKind.InterfaceLookup,
            },
            AllowedExistingOps: new HashSet<OpKind>
            {
                OpKind.InterfaceInvokeData,
            },
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>()),

        // F4: 内联类继承检查（HasParentUnsafe，模板目录 §2.14；ClassInlines.h:16；零副作用区域）
        [OpKind.TypeCheck] = new(
            AllowedHelpers: new HashSet<HelperKind>(),
            AllowedExistingOps: new HashSet<OpKind>(),
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>()),

        // F4: 内联 IsInstClass 区域（HasParentUnsafe + Select，模板目录 §2.14；零副作用区域）
        [OpKind.IsInst] = new(
            AllowedHelpers: new HashSet<HelperKind>(),
            AllowedExistingOps: new HashSet<OpKind>(),
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>()),

        // F4: 内联类继承守卫检查（CastclassClass 等，模板目录 §2.14；仅允许吸收异常类型一致的 ThrowIf）
        [OpKind.CheckType] = new(
            AllowedHelpers: new HashSet<HelperKind>(),
            AllowedExistingOps: new HashSet<OpKind>
            {
                OpKind.ThrowIf,
            },
            AllowedOrderedReadFields: new HashSet<RuntimeFieldKind>(),
            RequiresMatchingExceptionType: true),
    };

    /// <summary>判断替换形态本身是否列在内核白名单表中（检查类操作须能解析出目标异常元数据类型）。</summary>
    public static bool SupportsReplacement(
        RegionReplacement replacement,
        TypeRef? expectedExceptionType,
        out string? reason)
    {
        switch (replacement)
        {
            case EliminateRegion:
                reason = null;
                return true;
            case OperationRegion op when Table.TryGetValue(op.Operation.Kind, out var allowance):
                if (allowance.RequiresMatchingExceptionType && expectedExceptionType is null)
                {
                    reason = $"检查类操作 {op.Operation.Kind} 缺少可解析的目标异常元数据类型";
                    return false;
                }
                reason = null;
                return true;
            case OperationRegion op:
                reason = $"运行时操作 {op.Operation.Kind} 未列在内核允许带走效果的白名单表中";
                return false;
            default:
                reason = $"未知的区域替换形态 {replacement.GetType().Name}";
                return false;
        }
    }

    /// <summary>逐项核对区域内的单条实际效果是否允许由指定替换形态带走。</summary>
    public static bool IsAllowed(
        RegionReplacement replacement,
        ObservedRegionEffect effect,
        EffectDisposition disposition,
        TypeRef? expectedExceptionType,
        out string? reason)
    {
        if (effect.Kind == EffectKind.Unmodeled)
        {
            reason = $"区域包含未建模效果（0x{effect.Address:x}），不允许消除或吸收";
            return false;
        }

        if (effect.Kind == EffectKind.Call && effect.IsManagedCall)
        {
            reason = $"区域包含托管方法调用（0x{effect.Address:x}），不允许被区域替换带走";
            return false;
        }

        return replacement switch
        {
            EliminateRegion => CheckK3Elimination(effect, disposition, out reason),
            OperationRegion op => CheckOperationReplacement(op.Operation.Kind, effect, disposition, expectedExceptionType, out reason),
            _ => Reject($"未知的区域替换形态 {replacement.GetType().Name}", out reason),
        };
    }

    /// <summary>K3 整段消去：只允许带走元数据槽初始化 helper 与已核实的零初值守卫字节置位/有序读写。</summary>
    private static bool CheckK3Elimination(ObservedRegionEffect effect, EffectDisposition disposition, out string? reason)
    {
        if (disposition != EffectDisposition.EliminatedBookkeeping)
            return Reject($"K3 整段消去只允许 EliminatedBookkeeping 处置（0x{effect.Address:x}）", out reason);

        switch (effect.Kind)
        {
            case EffectKind.Call:
                if (effect.HelperKind == HelperKind.InitMetadata
                    || effect.ExistingOpKind == OpKind.InitializeRuntimeMetadata)
                {
                    reason = null;
                    return true;
                }
                return Reject($"K3 整段消去不允许带走调用 {DescribeCall(effect)}（0x{effect.Address:x}）", out reason);

            case EffectKind.MemoryWrite:
                if (effect.WriteClass == WriteLocationClass.GuardFlag && effect.IsZeroInitializedGuardByte)
                {
                    reason = null;
                    return true;
                }
                return Reject($"K3 整段消去不允许带走写入 {effect.WriteClass}（0x{effect.Address:x}）", out reason);

            case EffectKind.OrderedAccess:
                if (effect.OrderedKind is OrderedAccessKind.Load or OrderedAccessKind.Store
                    && effect.WriteClass == WriteLocationClass.GuardFlag
                    && effect.IsZeroInitializedGuardByte)
                {
                    reason = null;
                    return true;
                }
                return Reject($"K3 整段消去不允许带走有序访存 {effect.OrderedKind}/{effect.WriteClass}（0x{effect.Address:x}）", out reason);

            default:
                return Reject($"K3 整段消去不支持效果种类 {effect.Kind}（0x{effect.Address:x}）", out reason);
        }
    }

    private static bool CheckOperationReplacement(
        OpKind opKind,
        ObservedRegionEffect effect,
        EffectDisposition disposition,
        TypeRef? expectedExceptionType,
        out string? reason)
    {
        if (!Table.TryGetValue(opKind, out var allowance))
            return Reject($"运行时操作 {opKind} 未列在内核允许带走效果的白名单表中", out reason);

        if (disposition != EffectDisposition.AbsorbedByReplacement)
            return Reject($"操作替换 {opKind} 只允许 AbsorbedByReplacement 处置（0x{effect.Address:x}）", out reason);

        switch (effect.Kind)
        {
            case EffectKind.Call:
                var kindAllowed = (effect.HelperKind is { } hk && allowance.AllowedHelpers.Contains(hk))
                    || (effect.ExistingOpKind is { } existing && allowance.AllowedExistingOps.Contains(existing));
                if (!kindAllowed)
                    return Reject($"操作 {opKind} 不允许带走调用 {DescribeCall(effect)}（0x{effect.Address:x}）", out reason);

                if (allowance.RequiresMatchingExceptionType)
                {
                    var mustCheckExceptionType = !allowance.ExceptionTypeAppliesToFactoryAndThrowOnly
                        || effect.HelperKind is HelperKind.GetException or HelperKind.Throw
                        || effect.ExistingOpKind is OpKind.NewException or OpKind.ThrowNew;
                    if (mustCheckExceptionType
                        && (expectedExceptionType is null || effect.ThrownExceptionType is null
                            || !TypeRefs.Representations.Equals(expectedExceptionType, effect.ThrownExceptionType)))
                    {
                        return Reject(
                            $"操作 {opKind} 要求异常类型 {expectedExceptionType?.ToString() ?? "未知"}，不允许带走异常类型为 {effect.ThrownExceptionType?.ToString() ?? "任意/未知"} 的调用 {DescribeCall(effect)}（0x{effect.Address:x}）",
                            out reason);
                    }
                }

                reason = null;
                return true;

            case EffectKind.MemoryWrite:
                return Reject($"操作 {opKind} 不允许带走内存写入 {effect.WriteClass}（0x{effect.Address:x}）", out reason);

            case EffectKind.OrderedAccess:
                if (effect.OrderedKind == OrderedAccessKind.Load
                    && effect.WriteClass == WriteLocationClass.RuntimeField
                    && effect.RuntimeField is { } field
                    && allowance.AllowedOrderedReadFields.Contains(field))
                {
                    reason = null;
                    return true;
                }
                return Reject($"操作 {opKind} 不允许带走有序访存 {effect.OrderedKind}/{effect.WriteClass}（0x{effect.Address:x}）", out reason);

            default:
                return Reject($"操作 {opKind} 不支持效果种类 {effect.Kind}（0x{effect.Address:x}）", out reason);
        }
    }

    private static string DescribeCall(ObservedRegionEffect effect) =>
        effect.ExistingOpKind is { } op ? $"op:{op}"
        : effect.HelperKind is { } hk ? $"helper:{hk}"
        : "unknown-call";

    private static bool Reject(string message, out string? reason)
    {
        reason = message;
        return false;
    }
}

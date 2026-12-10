using Cpp2CS.Kernel.Spine;

namespace Cpp2CS.Kernel.Lowering;

/// <summary>
/// 将恢复过程中产出的 <see cref="RecoveryHole"/> 归入设计图纸 6.8 规定的五类原因：
/// 缺前端、缺调用身份、缺位置、缺模板、证明失败。
/// </summary>
public static class HoleClassifier
{
    public static HoleCategory Classify(RecoveryHole hole)
    {
        var code = hole.Code;
        var reason = hole.Reason;

        // 1. 缺前端（Opaque 指令、提升失败、未解析间接跳转、控制流错误）
        if (code is "recovery.Lift" or "recovery.Opaque"
            || reason.StartsWith("提升 ", StringComparison.Ordinal)
            || reason.StartsWith("指令 ", StringComparison.Ordinal)
            || reason.Contains("Opaque", StringComparison.Ordinal)
            || reason.Contains("未建模指令", StringComparison.Ordinal)
            || reason.Contains("间接跳转", StringComparison.Ordinal))
        {
            return HoleCategory.MissingFrontend;
        }

        // 2. 缺模板（尚未识别的运行时 helper 调用、运行时操作惯用法、元数据守卫/槽初始化、异常区域）
        if (code is "recovery.MetadataInitialization" or "recovery.MetadataGuard" or "recovery.RuntimeOperation" or "recovery.ExceptionRegions"
            || reason.Contains("已识别运行时操作", StringComparison.Ordinal)
            || reason.StartsWith("运行时 ", StringComparison.Ordinal)
            || reason.StartsWith("元数据初始化", StringComparison.Ordinal)
            || reason.StartsWith("元数据守卫", StringComparison.Ordinal)
            || reason.StartsWith("类布局初始化", StringComparison.Ordinal)
            || reason.StartsWith("异常区域", StringComparison.Ordinal))
        {
            return HoleCategory.MissingTemplate;
        }

        // 3. 缺调用身份（未登记入口、共享/折叠入口无法消歧、未解析间接目标）
        if (code == "recovery.CallTargets"
            || reason.StartsWith("调用 ", StringComparison.Ordinal))
        {
            return HoleCategory.MissingCallIdentity;
        }

        // 4. 缺位置（无法归类到统一位置的内存读写、未知全局地址、未核实运行时类字段读、内存顺序）
        if (code is "recovery.ReadLocation" or "recovery.WriteLocation" or "recovery.MemoryOrder"
            || reason.StartsWith("内存 读取位置", StringComparison.Ordinal)
            || reason.StartsWith("内存 写入位置", StringComparison.Ordinal)
            || reason.StartsWith("运行时类 ", StringComparison.Ordinal)
            || reason.StartsWith("屏障 ", StringComparison.Ordinal))
        {
            return HoleCategory.MissingLocation;
        }

        // 5. 证明失败（冲突、超过求精轮数上限、SSA/效果/类型/构造/内联证明未通过、K8 未检查访问）
        if (code == RecoveryCategories.UncheckedAccess)
            return HoleCategory.ProofFailure;

        return HoleCategory.ProofFailure;
    }

    public static string CategoryName(RecoveryHole hole) => HoleCategories.DisplayName(Classify(hole));
}

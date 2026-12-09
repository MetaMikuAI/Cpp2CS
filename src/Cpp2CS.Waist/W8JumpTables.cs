using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Waist;

/// <summary>跳转表项的编码方式。</summary>
public enum JumpTableEntryEncoding
{
    DirectAddress,
    RelativeToTable,
    RelativeToImageBase,
    ScaledOffsetFromAnchor,
}

/// <summary>W8 跳转表读法契约：声明表项可读区域与表项值到目标 PC 的求值方式。</summary>
public interface IJumpTableContract
{
    IReadOnlyList<JumpTableEntryEncoding> SupportedEncodings { get; }

    /// <summary>表项地址处 width 位数据是否位于不可变表区（含只读数据节或只读可执行节内嵌常量池）。</summary>
    bool CanReadEntry(ImageDocument image, ulong entryAddress, int bytes);

    /// <summary>由单个已读表项值与符号化后的目标表达式计算跳转目标地址。</summary>
    ulong? EvaluateTarget(ImageDocument image, ulong tableBase, ulong entryAddress, Const entryWord, Expr targetExpression, Load tableLoad);
}

/// <summary>通过 IR 表达式直接代入表项并折叠求值的通用跳转表契约。</summary>
public sealed class ExpressionJumpTableContract(params JumpTableEntryEncoding[] encodings) : IJumpTableContract
{
    public IReadOnlyList<JumpTableEntryEncoding> SupportedEncodings { get; } = encodings;

    public bool CanReadEntry(ImageDocument image, ulong entryAddress, int bytes)
    {
        if (image.IsConstantData(entryAddress, bytes)) return true;
        var mapping = image.Resolve(entryAddress);
        return mapping.Kind == AddressKind.FileBacked && mapping.AvailableBytes >= (uint)bytes
            && mapping.Range is { Executable: true, Writable: false }
            && image.SectionAt(entryAddress) is { Writable: false } section
            && section.Size - (entryAddress - section.Address) >= (uint)bytes
            && !image.HasStartupWrite(entryAddress, bytes);
    }

    public ulong? EvaluateTarget(ImageDocument image, ulong tableBase, ulong entryAddress, Const entryWord, Expr targetExpression, Load tableLoad) =>
        (Fold.Simplify(ExprMap.Map(targetExpression, e => ReferenceEquals(e, tableLoad) ? entryWord : null)) as Const)?.Value;
}

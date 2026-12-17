using Cpp2CS.Image;

namespace Cpp2CS.Contracts;

/// <summary>前端对平台专有代码模式的识别：共享字段写入模板、线程静态查找、调整桩、直接跳板与函数体等价。</summary>
public interface INativeCodePatterns
{
    /// <summary>共享字段写入模板的位宽（64 或 32）；按指针复制为 -1；不是模板为 0。</summary>
    int SharedFieldTemplateWidth(ulong address);
    /// <summary>target 是否指向线程静态字段查找模板。</summary>
    bool IsThreadStaticLookup(ulong target);
    /// <summary>entryAddress 处是“调整 this 指针后跳转”的调整桩时返回跳转目标，否则返回 null。</summary>
    ulong? AdjustorThunkTarget(ulong entryAddress);
    /// <summary>entry 处是否为直接跳板到 target。</summary>
    bool IsDirectTrampolineTo(ulong entry, ulong target);
    /// <summary>两个函数的完整函数体是否逐指令等价（分支内外目标按相对位置对应）。</summary>
    bool AreIdenticalBodies(CodeFunction left, CodeFunction right);
}

/// <summary>平台无关的函数形状键：规范化摘要、元数据守卫候选、地址配对与守卫分支。</summary>
public sealed record NativeShapeKey(
    string Hash,
    IReadOnlySet<ulong> GuardCandidates,
    IReadOnlyDictionary<ulong, ulong> AddressPairs,
    IReadOnlySet<ulong> GuardBranches);

/// <summary>前端对函数形状的证据：规范化形状键与配对地址用途证明。</summary>
public interface INativeShapeEvidence
{
    /// <summary>建立函数形状键并给出规范化文本；无法建立时返回 null。</summary>
    NativeShapeKey? TryBuildKey(CodeFunction function, out string description);
    /// <summary>证明形状键中配对的地址用途均成立；不成立时经 diagnostic 给出原因。</summary>
    bool Verify(ulong entry, NativeShapeKey key, Action<string>? diagnostic = null);
}

/// <summary>未接入前端时的空实现：没有可识别模式，也不提供形状证据。</summary>
public sealed class NullNativeCodePatterns : INativeCodePatterns
{
    public static NullNativeCodePatterns Instance { get; } = new();
    public int SharedFieldTemplateWidth(ulong address) => 0;
    public bool IsThreadStaticLookup(ulong target) => false;
    public ulong? AdjustorThunkTarget(ulong entryAddress) => null;
    public bool IsDirectTrampolineTo(ulong entry, ulong target) => false;
    public bool AreIdenticalBodies(CodeFunction left, CodeFunction right) => false;
}

/// <summary>未接入前端时的空形状证据。</summary>
public sealed class NullNativeShapeEvidence : INativeShapeEvidence
{
    public static NullNativeShapeEvidence Instance { get; } = new();
    public NativeShapeKey? TryBuildKey(CodeFunction function, out string description)
    {
        description = "";
        return null;
    }
    public bool Verify(ulong entry, NativeShapeKey key, Action<string>? diagnostic = null) => true;
}

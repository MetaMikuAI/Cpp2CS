using System.Runtime.CompilerServices;

[assembly: InternalsVisibleTo("Cpp2CS.Kernel")]

namespace Cpp2CS.Kernel.Vocabulary;

/// <summary>基本块的不透明句柄；由分析快照分配并在本轮求精中与机器图 G 保持一一对应。</summary>
public readonly record struct BlockId
{
    private readonly int rawPlusOne;

    internal BlockId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static BlockId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 BlockId 句柄");

    public override string ToString() => IsValid ? $"bb#{rawPlusOne - 1}" : "bb#none";
}

/// <summary>控制流边的不透明句柄（区分源块、目标块与正常/异常边）。</summary>
public readonly record struct EdgeId
{
    private readonly int rawPlusOne;

    internal EdgeId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static EdgeId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 EdgeId 句柄");

    public override string ToString() => IsValid ? $"edge#{rawPlusOne - 1}" : "edge#none";
}

/// <summary>符号值的不透明句柄；已经过位来源规范化、栈转发与内存 SSA。</summary>
public readonly record struct ValueId
{
    private readonly int rawPlusOne;

    internal ValueId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static ValueId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 ValueId 句柄");

    public override string ToString() => IsValid ? $"val#{rawPlusOne - 1}" : "val#none";
}

/// <summary>调用点的不透明句柄；在内核中锚定到机器图 G 的 Call.Site。</summary>
public readonly record struct CallSiteId
{
    private readonly int rawPlusOne;

    internal CallSiteId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static CallSiteId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 CallSiteId 句柄");

    public override string ToString() => IsValid ? $"call#{rawPlusOne - 1}" : "call#none";
}

/// <summary>条件分支站点的不透明句柄；锚定到机器图 G 中块的稳定分支终结位置。</summary>
public readonly record struct BranchSiteId
{
    private readonly int rawPlusOne;

    internal BranchSiteId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static BranchSiteId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 BranchSiteId 句柄");

    public override string ToString() => IsValid ? $"br#{rawPlusOne - 1}" : "br#none";
}

/// <summary>一次内存读取或写入站点的不透明句柄。</summary>
public readonly record struct AccessSiteId
{
    private readonly int rawPlusOne;

    internal AccessSiteId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static AccessSiteId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 AccessSiteId 句柄");

    public override string ToString() => IsValid ? $"acc#{rawPlusOne - 1}" : "acc#none";
}

/// <summary>单入口控制流区域的不透明句柄。</summary>
public readonly record struct RegionId
{
    private readonly int rawPlusOne;

    internal RegionId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static RegionId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 RegionId 句柄");

    public override string ToString() => IsValid ? $"reg#{rawPlusOne - 1}" : "reg#none";
}

/// <summary>区域内一条可观察效果（调用、内存写入、有序访存等）的不透明句柄。</summary>
public readonly record struct EffectId
{
    private readonly int rawPlusOne;

    internal EffectId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static EffectId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 EffectId 句柄");

    public override string ToString() => IsValid ? $"eff#{rawPlusOne - 1}" : "eff#none";
}

/// <summary>帧内存单元的不透明句柄；不暴露物理栈偏移或机器存储编号。</summary>
public readonly record struct FrameCellId
{
    private readonly int rawPlusOne;

    internal FrameCellId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static FrameCellId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 FrameCellId 句柄");

    public override string ToString() => IsValid ? $"cell#{rawPlusOne - 1}" : "cell#none";
}

/// <summary>已登记元数据槽位的不透明句柄；用于跨访问比较同一槽位而不暴露映像虚拟地址。</summary>
public readonly record struct MetadataSlotId
{
    private readonly int rawPlusOne;

    internal MetadataSlotId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static MetadataSlotId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 MetadataSlotId 句柄");

    public override string ToString() => IsValid ? $"slot#{rawPlusOne - 1}" : "slot#none";
}

/// <summary>方法级初始化守卫标志位的不透明句柄；用于核对读与置位指向同一标志存储。</summary>
public readonly record struct GuardFlagId
{
    private readonly int rawPlusOne;

    internal GuardFlagId(int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        rawPlusOne = index + 1;
    }

    public static GuardFlagId None => default;
    public bool IsValid => rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 GuardFlagId 句柄");

    public override string ToString() => IsValid ? $"guard#{rawPlusOne - 1}" : "guard#none";
}

/// <summary><see cref="SiteRef"/> 所指站点的种类。</summary>
public enum SiteKind : byte
{
    None,
    Call,
    Branch,
    Access,
    Block,
    Region,
    Effect,
}

/// <summary>
/// 统一站点引用：用于事实目标、冲突检测、凭据记录与可用性查询。
/// 内部仅包装不透明句柄，不暴露 IR 语句对象或物理地址。
/// </summary>
public readonly record struct SiteRef
{
    private readonly int rawPlusOne;

    private SiteRef(SiteKind kind, int index)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(index);
        Kind = kind;
        rawPlusOne = index + 1;
    }

    public SiteKind Kind { get; }
    public bool IsValid => Kind != SiteKind.None && rawPlusOne > 0;
    internal int Index => IsValid ? rawPlusOne - 1 : throw new InvalidOperationException("无效的 SiteRef 句柄");

    public static SiteRef From(CallSiteId call) => new(SiteKind.Call, call.Index);
    public static SiteRef From(BranchSiteId branch) => new(SiteKind.Branch, branch.Index);
    public static SiteRef From(AccessSiteId access) => new(SiteKind.Access, access.Index);
    public static SiteRef From(BlockId block) => new(SiteKind.Block, block.Index);
    public static SiteRef From(RegionId region) => new(SiteKind.Region, region.Index);
    public static SiteRef From(EffectId effect) => new(SiteKind.Effect, effect.Index);

    public CallSiteId? AsCall => Kind == SiteKind.Call && IsValid ? new CallSiteId(rawPlusOne - 1) : null;
    public BranchSiteId? AsBranch => Kind == SiteKind.Branch && IsValid ? new BranchSiteId(rawPlusOne - 1) : null;
    public AccessSiteId? AsAccess => Kind == SiteKind.Access && IsValid ? new AccessSiteId(rawPlusOne - 1) : null;
    public BlockId? AsBlock => Kind == SiteKind.Block && IsValid ? new BlockId(rawPlusOne - 1) : null;
    public RegionId? AsRegion => Kind == SiteKind.Region && IsValid ? new RegionId(rawPlusOne - 1) : null;
    public EffectId? AsEffect => Kind == SiteKind.Effect && IsValid ? new EffectId(rawPlusOne - 1) : null;

    public override string ToString() => Kind switch
    {
        SiteKind.Call when IsValid => $"call#{rawPlusOne - 1}",
        SiteKind.Branch when IsValid => $"br#{rawPlusOne - 1}",
        SiteKind.Access when IsValid => $"acc#{rawPlusOne - 1}",
        SiteKind.Block when IsValid => $"bb#{rawPlusOne - 1}",
        SiteKind.Region when IsValid => $"reg#{rawPlusOne - 1}",
        SiteKind.Effect when IsValid => $"eff#{rawPlusOne - 1}",
        _ => "site#none",
    };
}

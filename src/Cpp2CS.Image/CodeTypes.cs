namespace Cpp2CS.Image;

/// <summary>代码所在区域。托管生成代码在 il2cpp 节；运行时（libil2cpp、libc++ 等）在 .text。</summary>
public enum CodeRegion { Managed, Runtime, Plt, Other }

/// <summary>一个函数的代码范围与边界依据。</summary>
public sealed record CodeFunction(ulong Start, ulong End, CodeRegion Region, BoundaryEvidence Evidence)
{
    public ulong Size => End - Start;
    public bool Contains(ulong address) => address >= Start && address < End;
    /// <summary>LSDA 给出的 call-site 区间（落地块只能经由展开到达）。</summary>
    public ExceptionRegion[] ExceptionRegions { get; init; } = [];
    /// <summary>为调用压栈的实参字节数的变化，见 <see cref="FunctionRange.PushedArguments"/>。</summary>
    public (ulong From, int Bytes)[] PushedArguments { get; init; } = [];
    /// <summary>执行到这条指令时，栈顶有多少字节是为调用压入的实参。</summary>
    public int PushedAt(ulong address) => PushedArguments.LastOrDefault(p => p.From <= address).Bytes;
    /// <summary>PLT 桩所引用的动态符号名。</summary>
    public string? Import { get; init; }
    /// <summary>附属片段（例如非连续链式展开区间）。</summary>
    public FunctionRange[] Fragments { get; init; } = [];
    /// <summary>平台展开表中登记的异常处理例程地址（没有时为 null）。</summary>
    public ulong? ExceptionHandler { get; init; }
    public bool HasExceptionRegions => ExceptionRegions.Length > 0;

    /// <summary>该原生地址的异常落地入口和动作偏移；没有对应条目时均为零。</summary>
    public (ulong LandingPad, ulong Action) ExceptionTargetAt(ulong address)
    {
        var region = ExceptionRegions.FirstOrDefault(r => r.Start <= address && address < r.End);
        return (region?.LandingPad ?? 0, region?.ActionOffset ?? 0);
    }
}

/// <summary>
/// Cortex-A53 勘误 843419 补丁：Site 处原指令被链接器换成 B Stub，Stub 执行 Original 后跳回 Site+4。
/// AdrpPageOffset：Site 之前 1–4 条内最近一条 ADRP 的页内偏移；没有 ADRP 为 null。
/// 本映像中这一偏移集中在 0xFF8/0xFFC（勘误条件本身）与 0x020/0x024（同一条件整体后移 0x28 字节）两簇。
/// </summary>
public sealed record ErratumPatch(ulong Site, ulong Stub, uint Original, int? AdrpPageOffset);

/// <summary>可执行节中不属于任何函数的区间及其归类。</summary>
public sealed record CodeGap(ulong Start, ulong End, string Kind);

using Cpp2CS.Image;

namespace Cpp2CS.Waist;

/// <summary>代码所在区域。托管生成代码在托管代码节；运行时在主代码节；导入桩在 PLT。</summary>
public enum CodeRegion { Managed, Runtime, Plt, Other }

/// <summary>一个函数的物理代码区间与边界依据。</summary>
public sealed record CodeFunction(ulong Start, ulong End, CodeRegion Region, BoundaryEvidence Evidence)
{
    public ulong Size => End - Start;
    public bool Contains(ulong address) => (address >= Start && address < End)
        || (Fragments.Length > 0 && Fragments.Any(f => f.Contains(address)));

    /// <summary>受保护的异常区间（call-site 到落地入口）。</summary>
    public ExceptionRegion[] ExceptionRegions { get; init; } = [];
    public bool HasExceptionRegions => ExceptionRegions.Length > 0;

    /// <summary>平台展开表中登记的异常处理例程地址（如 PE UNWIND_INFO 的 EHANDLER/UHANDLER）；没有时为 null。</summary>
    public ulong? ExceptionHandler { get; init; }

    /// <summary>附属片段（例如非连续链式展开区间）。</summary>
    public FunctionRange[] Fragments { get; init; } = [];

    /// <summary>该原生地址的异常落地入口和动作偏移；没有对应条目时均为零。</summary>
    public (ulong LandingPad, ulong Action) ExceptionTargetAt(ulong address)
    {
        var region = ExceptionRegions.FirstOrDefault(r => r.Start <= address && address < r.End);
        return (region?.LandingPad ?? 0, region?.ActionOffset ?? 0);
    }

    /// <summary>所有通往该原生落地入口的异常行对托管异常（按动作链顺序取首条命中）给出同一过滤序号时，才能折叠 selector。</summary>
    public long? ExceptionSelectorAt(ulong landingPad)
    {
        long? common = null;
        var found = false;
        foreach (var region in ExceptionRegions)
        {
            if (region.LandingPad != landingPad) continue;
            found = true;
            long? selector = 0;
            foreach (var action in region.Actions)
            {
                if (action.Filter < 0) { selector = null; break; }
                if (action.Kind == "cleanup") continue;
                if (action.Kind is "typed-catch" or "catch-all") { selector = action.Filter; break; }
                selector = null;
                break;
            }
            if (selector is null) return null;
            if (common is null) common = selector;
            else if (common.Value != selector.Value) return null;
        }
        return found ? common : null;
    }

    /// <summary>导入桩所引用的动态符号名。</summary>
    public string? Import { get; init; }
}

/// <summary>可执行节中不属于任何函数的区间及其归类。</summary>
public sealed record CodeGap(ulong Start, ulong End, string Kind);

/// <summary>W2 函数区间契约：由展开信息与边界核验建立的全量函数目录。</summary>
public interface IFunctionDirectory
{
    ImageDocument Image { get; }
    IReadOnlyList<CodeFunction> Functions { get; }
    IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections { get; }
    IReadOnlyList<CodeGap> Gaps { get; }
    IReadOnlyList<string> UnwindSkipped { get; }
    IReadOnlyDictionary<ulong, string> ReferencedWithoutUnwind { get; }
    /// <summary>目标 ABI 是否允许叶函数不生成展开表条目（Win64 PE 为 true，ELF 为 false）。</summary>
    bool AllowsLeafFunctionsWithoutUnwind => false;

    int IndexOf(ulong address);
    CodeFunction? At(ulong address);
    bool IsEntry(ulong address);
    int EntryIndex(ulong address);
    CodeRegion RegionOf(ulong address);
}

using Cpp2CS.Image;

namespace Cpp2CS.Contracts;

/// <summary>代码地图的平台无关只读查询：函数范围、可执行节、空隙、指令字与代码区域。</summary>
public interface ICodeMap
{
    ImageDocument Image { get; }
    IReadOnlyList<CodeFunction> Functions { get; }
    IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections { get; }
    IReadOnlyDictionary<ulong, ErratumPatch> Patches { get; }
    IReadOnlyList<CodeGap> Gaps { get; }
    IReadOnlyList<string> FdeSkipped { get; }
    /// <summary>没有展开表条目但被引用的入口：入口地址 → 引用来源。</summary>
    IReadOnlyDictionary<ulong, string> ReferencedWithoutFde { get; }
    /// <summary>覆盖 address 的函数序号；不在任何函数内返回 -1。</summary>
    int IndexOf(ulong address);
    CodeFunction? At(ulong address);
    /// <summary>address 是否恰为某个函数的入口。</summary>
    bool IsEntry(ulong address);
    int EntryIndex(ulong address);
    /// <summary>读取 pc 处的指令字；pc 不在可执行节内返回 null。</summary>
    uint? Word(ulong pc);
    CodeRegion RegionOf(ulong address);
}

using System.Collections.Concurrent;

namespace Cpp2CS.Image;

public enum WindowsExceptionFormat { Unknown, MsvcFh4 }
public sealed record WindowsUnwindAction(int State, int NextState, byte Kind, ulong? Action, uint? ObjectOffset);
public sealed record WindowsIpState(ulong Address, int State);
public sealed record WindowsCatchHandler(uint Adjectives, ulong? TypeDescriptor, long? ObjectOffset, ulong Entry, IReadOnlyList<ulong> Continuations)
{
    public string? NativeTypeName { get; init; }
}
public sealed record WindowsCatchRegion(uint Low, uint High, uint CatchHigh, IReadOnlyList<WindowsCatchHandler> Handlers);

/// <summary>来自 PE 语言处理器数据的状态与原生动作。托管 catch 类型、清理效果和 funclet 入口寄存器值仍需由代码独立证明。</summary>
public sealed record WindowsExceptionInfo(ulong Handler, WindowsExceptionFormat Format, string? Problem)
{
    public IReadOnlyList<WindowsUnwindAction> UnwindActions { get; init; } = [];
    public IReadOnlyList<WindowsIpState> IpStates { get; init; } = [];
    public IReadOnlyList<WindowsCatchRegion> CatchRegions { get; init; } = [];
    public byte? CxxHeader { get; init; }
    public ulong? FunctionInfo { get; init; }
    public uint? BbtFlags { get; init; }
    public uint? CatchFrameOffset { get; init; }
    public IReadOnlyList<WindowsThrowSite> MatchingThrows { get; init; } = [];

    // 普通同步 C++ 函数的首个 IP 记录之前没有建立展开状态。遇到语言处理器可能观察的调用仍在调用点停止。
    // catch funclet、分离代码、BBT、noexcept 和未经核实的数据没有这个入口契约。
    internal ulong? EntryPrefixEnd(FunctionRange root) =>
        Format == WindowsExceptionFormat.MsvcFh4 && Problem is null && CxxHeader is { } header && (header & ~0x18) == 0x20
        && root.Fragments.Length == 0 && IpStates is [{ State: -1, Address: var first }, ..] && first > root.Start && root.Contains(first)
            ? first : null;

    public string Describe() => Format switch
    {
        WindowsExceptionFormat.Unknown => $"0x{Handler:x} 的 PE 异常分派格式未识别",
        _ when Problem != null => $"0x{Handler:x} 的 MSVC FH4 异常数据未核实（{Problem}）",
        _ => $"PE 处理器 0x{Handler:x} 的 MSVC FH4 数据 @0x{FunctionInfo:x}，{IpStates.Count} 个 IP 状态、{CatchRegions.Count} 组 try、"
            + $"{CatchRegions.Sum(r => r.Handlers.Count)} 个原生 catch、{UnwindActions.Count(a => a.Action.HasValue)} 个清理动作。"
            + (MatchingThrows.Count != 0 ? "有原生 catch 与 il2cpp_raise_exception 路径的 ThrowInfo 共用同一 RTTI 地址。" : "")
            + "异常分派调用闭包与托管处理体仍待证明",
    };
}

/// <summary>只从等同独立 COFF 参考和只读解码表的语言处理器读取版本化数据。</summary>
public sealed class WindowsExceptionFacts(ImageDocument image, FunctionTable functions)
{
    private readonly ConcurrentDictionary<ulong, WindowsFh4LayoutProof.Match> decoders = new();
    private readonly ConcurrentDictionary<ulong, WindowsExceptionInfo> maps = new();

    private readonly WindowsThrowFacts throwing = new(image, functions);
    public WindowsThrowRoutine? ThrowRoutine(ulong entry) => throwing.At(entry);

    public WindowsExceptionInfo? Read(FunctionRange root)
    {
        if (root.Handler is not { } handler) return null;
        return maps.GetOrAdd(root.Start, _ => decoders.GetOrAdd(handler, h => WindowsFh4LayoutProof.Identify(image, functions, h)) switch
        {
            WindowsFh4LayoutProof.Match.Verified => ReadMap(root, false),
            WindowsFh4LayoutProof.Match.NonSeparatedNonCatch => ReadMap(root, true),
            WindowsFh4LayoutProof.Match.UnverifiedDecoder => new(handler, WindowsExceptionFormat.MsvcFh4, "handler-decoder-unproven"),
            _ => new(handler, WindowsExceptionFormat.Unknown, "handler-unrecognized"),
        });
    }

    private WindowsExceptionInfo ReadMap(FunctionRange root, bool ordinaryOnly)
    {
        var map = WindowsCxx4Reader.Read(image, root, ordinaryOnly);
        if (map.CatchRegions.Count == 0) return map;
        var types = map.CatchRegions.SelectMany(r => r.Handlers).Select(h => h.TypeDescriptor).ToHashSet();
        return map with { MatchingThrows = throwing.RaiseSites.Where(t => types.Contains(t.TypeDescriptor)).ToArray() };
    }

    internal static bool MappedData(ImageDocument image, ulong address, int size) =>
        size >= 0 && image.SectionAt(address) is { Executable: false } section
        && (ulong)size <= section.Size - (address - section.Address) && image.ReadUpTo(address, size).Length == size;

    internal static bool Readable(ImageDocument image, ulong address, int size) =>
        image.SectionAt(address) is { } section && (section.Flags & 1) == 0 && MappedData(image, address, size);

    internal static string? TypeDescriptorName(ImageDocument image, ulong address) =>
        MappedData(image, address, 17) ? image.ReadAsciiZ(address + 16, 1024) : null;
}

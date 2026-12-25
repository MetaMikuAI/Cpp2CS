
using Cpp2CS.Runtime;

namespace Cpp2CS.Options;

[Flags]
public enum ReadabilityRules { None = 0, Int = 1, Null = 2, Goto = 4 }

/// <summary>一次恢复的显式选项；核心层不读取进程环境。</summary>
public sealed record RecoveryOptions
{
    public bool PromoteFrameSlots { get; init; } = true;
    public ReadabilityRules Readability { get; init; } = ReadabilityRules.Int | ReadabilityRules.Null;
    public string? FactCacheDirectory { get; init; }
    /// <summary>显式复用同一份事实快照；核对输入与选项，但不随恢复器代码变化失效。</summary>
    public string? FactCacheFile { get; init; }
    /// <summary>显式提供的旁侧符号表路径（ELF 调试符号文件或 PE 函数符号 TSV）；未提供时不加载符号。</summary>
    public string? SymbolsFile { get; init; }

    /// <summary>输入文件的 Unity 版本。通常由文件自己分辨，只在几种布局都相符时才需要给出。</summary>
    public UnityVersion? UnityVersion { get; init; }
    /// <summary>断开的 L2 规则名，只用于量某条规则的作用；不影响事实，事实快照照常复用。</summary>
    [System.Text.Json.Serialization.JsonIgnore(Condition = System.Text.Json.Serialization.JsonIgnoreCondition.WhenWritingNull)]
    public IReadOnlySet<string>? WithoutRules { get; init; }
    public DiagnosticOptions Diagnostics { get; init; } = new();
}

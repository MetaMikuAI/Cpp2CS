
namespace Cpp2CS.Pipeline;

/// <summary>命令入口读取一次兼容环境选项，再向各阶段传递。</summary>
internal static class RecoveryEnvironment
{
    internal static RecoveryOptions Read()
    {
        Cpp2CS.Machine.Ssa.CanonicalForm.Checking = Environment.GetEnvironmentVariable("CPP2CS_CHECK_FORM") == "1";
        return Options();
    }

    private static RecoveryOptions Options() => new()
    {
        PromoteFrameSlots = Environment.GetEnvironmentVariable("CPP2CS_FRAME_SLOTS") != "off",
        FactCacheDirectory = Environment.GetEnvironmentVariable("CPP2CS_FACT_CACHE"),
        Diagnostics = new()
        {
            PassHits = Environment.GetEnvironmentVariable("CPP2CS_PASS_HITS") == "1",
            Emit = Environment.GetEnvironmentVariable("CPP2CS_EMIT_DEBUG") == "1",
            Exceptions = Environment.GetEnvironmentVariable("CPP2CS_EH_DEBUG") == "1",
            SourceDump = Environment.GetEnvironmentVariable("CPP2CS_SOURCE_DUMP"),
            EdgeTrace = Entries(Environment.GetEnvironmentVariable("CPP2CS_EDGE_TRACE")),
            Frames = Entries(Environment.GetEnvironmentVariable("CPP2CS_FRAME_DEBUG")),
            Typing = Entries(Environment.GetEnvironmentVariable("CPP2CS_TYPING_TRACE")),
            Sink = new ConsoleSink(),
        },
    };

    private static IReadOnlySet<ulong> Entries(string? text) => (text ?? "").Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries)
        .Select(value => Convert.ToUInt64(value.StartsWith("0x", StringComparison.Ordinal) ? value[2..] : value, 16)).ToHashSet();

    private sealed class ConsoleSink : IDiagnosticSink
    {
        public void Write(string category, ulong entry, string message) => Console.Error.WriteLine(message);
    }
}

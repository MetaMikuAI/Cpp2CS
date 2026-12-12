namespace Cpp2CS.Facts;

public sealed record BaseFacts
{
    public ProgramModel Model { get; init; } = null!;
    public IImageContract ImageContract { get; init; } = null!;
    public IFunctionDirectory Code { get; init; } = null!;
    public ICodeScan Scan { get; init; } = null!;
    public Registrations Registrations { get; init; } = null!;
    public UsageSlots Usages { get; init; } = null!;
    public IHelperDirectory Helpers { get; init; } = HelperDirectory.Empty;
    public IPlatformImports PlatformImports { get; init; } = NullPlatformImports.Instance;
    public FieldLayouts Layouts { get; init; } = null!;
    public IManagedAbi Abi { get; init; } = null!;
    public FactChecks Checks { get; init; } = null!;
    public IReadOnlyDictionary<string, double> Timings { get; init; } = new Dictionary<string, double>();
    public Cpp2CS.Options.RecoveryOptions Options { get; init; } = new();
    public Func<ulong, bool>? SharedFieldWriteTemplate { get; init; }

    public CodeEntry[] EntriesAt(ulong address) => Registrations.At(address);
}

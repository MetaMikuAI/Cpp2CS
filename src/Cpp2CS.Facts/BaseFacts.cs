
using Cpp2CS.Image;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Runtime;

namespace Cpp2CS.Facts;

public sealed record BaseFacts : IFunctionFacts
{
    public ProgramModel Model { get; init; } = null!;
    public CodeMap Code { get; init; } = null!;
    public CodeScan Scan { get; init; } = null!;
    public Registrations Registrations { get; init; } = null!;
    public UsageSlots Usages { get; init; } = null!;
    public IHelperDirectory Helpers { get; init; } = null!;
    public FieldLayouts Layouts { get; init; } = null!;
    public RuntimeStructLayout RuntimeLayout { get; init; } = RuntimeLayoutTable.Get(TargetAbi.Itanium);
    public IManagedAbi Abi { get; init; } = null!;
    public IExceptionContract Exceptions { get; init; } = Arm64Machine.CreateExceptionContract();
    public bool ExceptionWrapperWithoutDestructor { get; init; }
    public FactChecks Checks { get; init; } = null!;
    public IReadOnlyDictionary<string, double> Timings { get; init; } = null!;
    public Cpp2CS.Options.RecoveryOptions Options { get; init; } = new();
    public CodeEntry[] EntriesAt(ulong address) => Registrations.At(address);

    ICodeMap IFunctionFacts.Code => Code;
    ImageDocument IFunctionFacts.Image => Model.Image;
    bool IFunctionFacts.PromoteFrameSlots => Options.PromoteFrameSlots;
    HelperKind IFunctionFacts.HelperKindAt(ulong address) => Helpers.At(address)?.Kind ?? HelperKind.Unknown;
    int IFunctionFacts.SharedFieldTemplateWidth(ulong address) => SharedFieldTemplates.WriteWidth(this, address);
    CallSignature? ICallFacts.ResolveSignature(ulong target) => FactCallSignatures.Resolve(this, target);
}

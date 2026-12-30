
using Cpp2CS.Image;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Runtime;

namespace Cpp2CS.Facts;

public sealed record BaseFacts : IFunctionFacts
{
    public ProgramModel Model { get; init; } = null!;
    public ICodeMap Code { get; init; } = null!;
    public ICodeScan Scan { get; init; } = null!;
    public IMachine Machine { get; init; } = null!;
    public Registrations Registrations { get; init; } = null!;
    public UsageSlots Usages { get; init; } = null!;
    public IHelperDirectory Helpers { get; init; } = null!;
    public InternalCallImplementations InternalCalls { get; init; } = InternalCallImplementations.Empty;
    public PInvokeCacheSlots PInvokeCaches { get; init; } = PInvokeCacheSlots.Empty;
    public DefaultClasses DefaultClasses { get; init; } = DefaultClasses.Empty;
    public FieldLayouts Layouts { get; init; } = null!;
    public RuntimeStructLayout RuntimeLayout { get; init; } = RuntimeLayoutTable.Get(TargetAbi.Itanium);
    public IManagedAbi Abi { get; init; } = null!;
    public IExceptionContract Exceptions { get; init; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
    public bool ExceptionWrapperWithoutDestructor { get; init; }
    public INativeCodePatterns Patterns { get; init; } = NullNativeCodePatterns.Instance;
    public INativeShapeEvidence ShapeEvidence { get; init; } = NullNativeShapeEvidence.Instance;
    public FactChecks Checks { get; init; } = null!;
    public IReadOnlyDictionary<string, double> Timings { get; init; } = null!;
    public Cpp2CS.Options.RecoveryOptions Options { get; init; } = new();
    public CodeEntry[] EntriesAt(ulong address) => Registrations.At(address);

    ImageDocument IFunctionFacts.Image => Model.Image;
    bool IFunctionFacts.PromoteFrameSlots => Options.PromoteFrameSlots;
    bool IFunctionFacts.CheckForm => Options.Diagnostics.CheckForm;
    HelperKind IFunctionFacts.HelperKindAt(ulong address) => Helpers.At(address)?.Kind ?? HelperKind.Unknown;
    HelperKind IFunctionFacts.HelperReachedAt(ulong address) => Helpers.InternalCall(address)?.Kind ?? HelperKind.Unknown;
    int IFunctionFacts.SharedFieldTemplateWidth(ulong address) => Patterns.SharedFieldTemplateWidth(address);
    public MethodDef[] InternalCallImplementationsAt(ulong address) => InternalCalls.At(address);
    public bool IsInternalCallImplementation(ulong address) => InternalCalls.Contains(address);
    CallSignature? ICallFacts.ResolveSignature(ulong target) => FactCallSignatures.Resolve(this, target);
}

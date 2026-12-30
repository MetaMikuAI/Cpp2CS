using Cpp2CS.Image;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Runtime;

namespace Cpp2CS.Facts;

/// <summary>基础事实与派生事实的只读组合；初始化转发保留构造兼容性。</summary>
public sealed class ProgramFacts : IFunctionFacts
{
    public BaseFacts Base { get; private set; } = new();
    public ProgramFacts() { }
    public ProgramFacts(BaseFacts basis) { Base = basis; }
    public ProgramModel Model { get => Base.Model; init => Base = Base with { Model = value }; }
    public ICodeMap Code { get => Base.Code; init => Base = Base with { Code = value }; }
    public ICodeScan Scan { get => Base.Scan; init => Base = Base with { Scan = value }; }
    public IMachine Machine { get => Base.Machine; init => Base = Base with { Machine = value }; }
    public Registrations Registrations { get => Base.Registrations; init => Base = Base with { Registrations = value }; }
    public UsageSlots Usages { get => Base.Usages; init => Base = Base with { Usages = value }; }
    public IHelperDirectory Helpers { get => Base.Helpers; init => Base = Base with { Helpers = value }; }
    public InternalCallImplementations InternalCalls { get => Base.InternalCalls; init => Base = Base with { InternalCalls = value }; }
    public PInvokeCacheSlots PInvokeCaches { get => Base.PInvokeCaches; init => Base = Base with { PInvokeCaches = value }; }
    public DefaultClasses DefaultClasses { get => Base.DefaultClasses; init => Base = Base with { DefaultClasses = value }; }
    public FieldLayouts Layouts { get => Base.Layouts; init => Base = Base with { Layouts = value }; }
    public RuntimeStructLayout RuntimeLayout { get => Base.RuntimeLayout; init => Base = Base with { RuntimeLayout = value }; }
    public IManagedAbi Abi { get => Base.Abi; init => Base = Base with { Abi = value }; }
    public IExceptionContract Exceptions { get => Base.Exceptions; init => Base = Base with { Exceptions = value }; }
    public bool ExceptionWrapperWithoutDestructor { get => Base.ExceptionWrapperWithoutDestructor; init => Base = Base with { ExceptionWrapperWithoutDestructor = value }; }
    public INativeCodePatterns Patterns { get => Base.Patterns; init => Base = Base with { Patterns = value }; }
    public INativeShapeEvidence ShapeEvidence { get => Base.ShapeEvidence; init => Base = Base with { ShapeEvidence = value }; }
    public FactChecks Checks { get => Base.Checks; init => Base = Base with { Checks = value }; }
    public IReadOnlyDictionary<string, double> Timings { get => Base.Timings; init => Base = Base with { Timings = value }; }
    public Cpp2CS.Options.RecoveryOptions Options { get => Base.Options; init => Base = Base with { Options = value }; }
    public IUnregisteredFacts Unregistered { get; init; } = EmptyFactTables.Unregistered;
    public IAdjustorFacts AdjustorTargets { get; init; } = EmptyFactTables.Adjustors;
    public CodeEntry[] EntriesAt(ulong address) => Base.EntriesAt(address);

    ImageDocument IFunctionFacts.Image => Base.Model.Image;
    bool IFunctionFacts.PromoteFrameSlots => Base.Options.PromoteFrameSlots;
    bool IFunctionFacts.CheckForm => Base.Options.Diagnostics.CheckForm;
    HelperKind IFunctionFacts.HelperKindAt(ulong address) => Base.Helpers.At(address)?.Kind ?? HelperKind.Unknown;
    HelperKind IFunctionFacts.HelperReachedAt(ulong address) => Base.Helpers.InternalCall(address)?.Kind ?? HelperKind.Unknown;
    int IFunctionFacts.SharedFieldTemplateWidth(ulong address) => Base.Patterns.SharedFieldTemplateWidth(address);
    public MethodDef[] InternalCallImplementationsAt(ulong address) => Base.InternalCalls.At(address);
    public bool IsInternalCallImplementation(ulong address) => Base.InternalCalls.Contains(address);
    CallSignature? ICallFacts.ResolveSignature(ulong target) => FactCallSignatures.Resolve(this, target);
}

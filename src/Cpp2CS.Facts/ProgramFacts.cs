using Cpp2CS.Ir;

namespace Cpp2CS.Facts;

/// <summary>基础事实的只读组合，实现机器层所需的基础事实契约（<see cref="ILiftingFacts"/>）。</summary>
public sealed class ProgramFacts : ILiftingFacts
{
    private readonly Lazy<FactsCallModel> callModel;
    private readonly Lazy<MethodGuardOwners> methodGuards;

    public BaseFacts Base { get; }

    public ProgramFacts(BaseFacts basis)
    {
        Base = basis;
        callModel = new(() => new FactsCallModel(this, basis.Abi));
        methodGuards = new(() => new MethodGuardOwners(basis.Scan, basis.ImageContract.DataLayout));
    }

    public ProgramModel Model => Base.Model;
    public IImageContract ImageContract => Base.ImageContract;
    public IFunctionDirectory Code => Base.Code;
    public ICodeScan Scan => Base.Scan;
    public Registrations Registrations => Base.Registrations;
    public UsageSlots Usages => Base.Usages;
    public IHelperDirectory Helpers => Base.Helpers;
    public FieldLayouts Layouts => Base.Layouts;
    public IManagedAbi Abi => Base.Abi;
    public FactChecks Checks => Base.Checks;
    public IReadOnlyDictionary<string, double> Timings => Base.Timings;
    public Cpp2CS.Options.RecoveryOptions Options => Base.Options;
    public bool PromoteFrameSlots => Options.PromoteFrameSlots;

    public FactsCallModel Calls => callModel.Value;
    public ICallModel CallModel => callModel.Value;
    public MethodGuardOwners MethodGuards => methodGuards.Value;

    public CallSignature? Signature(ulong target) => Calls.Signature(target);

    // 登记只给出整指针宽度的定址读取所指的实体。是否已经安装及是否可改写由使用方另证。
    public UsageSlot? ReadUsage(Expr? value) => value is Load { Address: Const address } read
        && read.Width == ImageContract.PointerBits && address.Width == read.Width ? Usages.At(address.Value) : null;

    // 注册身份即使无法给出统一 ABI，也不能把入口当作匿名的外提代码。
    public bool HasKnownCallIdentity(ulong target) =>
        EntriesAt(target).Length != 0 || Helpers.At(target) is { Kind: not HelperKind.Unknown };

    public bool IsSharedFieldWriteTemplate(ulong target) => Base.SharedFieldWriteTemplate?.Invoke(target) == true;

    public bool ExceptionWrapperWithoutDestructor => Checks.WrapperWithoutDestructor;

    public CodeEntry[] EntriesAt(ulong address) => Base.EntriesAt(address);
}

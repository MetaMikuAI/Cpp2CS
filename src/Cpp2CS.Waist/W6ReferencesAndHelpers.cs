using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Waist;

public enum RefKind : byte
{
    /// <summary>直接调用。</summary>
    Call,
    /// <summary>跳出所在函数的无条件跳转：尾调用。</summary>
    TailCall,
    /// <summary>构造出的地址（代码指针、数据地址）。</summary>
    Address,
    /// <summary>从定址全局位置读取。</summary>
    Load,
    /// <summary>向定址全局位置写入。</summary>
    Store,
}

/// <summary>函数内的一处代码或数据引用。Size 只对 Load/Store 有意义（访问字节宽度）。</summary>
public readonly record struct CodeRef(ulong Site, ulong Target, RefKind Kind, byte Size)
{
    // 线性索引额外记录配对锚点相距的字节数。独立 CFG 得到的物理引用无需配对也能核对。
    private readonly ulong anchorOffset;

    public CodeRef(ulong site, ulong target, RefKind kind, byte size, ulong anchorSite) : this(site, target, kind, size) =>
        anchorOffset = site >= anchorSite ? site - anchorSite : 0;

    /// <summary>配对取址锚点（例如页基址指令）的地址；单条指令引用时为 null。</summary>
    public ulong? AnchorSite => anchorOffset == 0 ? null : Site - anchorOffset;

    public bool Equals(CodeRef other) => Site == other.Site && Target == other.Target && Kind == other.Kind && Size == other.Size;
    public override int GetHashCode() => HashCode.Combine(Site, Target, Kind, Size);

    // Target 始终是原指令的地址。只有完整读取不可变重定位字时，才能取得其中保存的指针。
    public ulong? LoadedPointer(ImageDocument image) => Kind == RefKind.Load && Size == image.PointerSize
        ? image.FixedReadOnlyPointer(Target) : null;
}

/// <summary>函数内的统计：间接调用、间接跳转、返回及越界条件分支数。</summary>
public readonly record struct FunctionShape(int IndirectCalls, int IndirectJumps, int Returns, int EscapingConditionals);

/// <summary>W6 代码引用扫描契约：函数内的直接调用、尾调用与数据引用索引。</summary>
public interface ICodeScan
{
    IFunctionDirectory Functions { get; }
    IReadOnlyList<CodeRef> All { get; }
    IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals { get; }
    ReadOnlySpan<CodeRef> Of(int function);
    FunctionShape ShapeOf(int function);

    /// <summary>判定 reference 是否将定址目标 address 作为首个 C 实参传给 callSite（不依赖指令宽度或特定取址序列）。</summary>
    bool PassesAddressAsFirstArgument(CodeRef reference, ulong address, ulong callSite, CodeFunction function);

    /// <summary>实际 CFG 的所有来路均给出同一地址时的定址数据引用。</summary>
    IReadOnlyList<CodeRef> FixedDataReferences(ulong entry);
}

/// <summary>GC 写屏障入口参数位置契约（按 C 原型整数实参序号计）：入口中真正的目标地址及写入的引用。只有通知的入口不写引用（StoredValue 为 null）。</summary>
public sealed record WriteBarrierContract(int Destination, int? StoredValue)
{
    public int? Receiver { get; init; }

    public int[] ArgumentPositions => new int?[] { Receiver, Destination, StoredValue }
        .OfType<int>().Distinct().Order().ToArray();

    public Storage[] Arguments(CallingConvention convention) =>
        ArgumentPositions.Select(p => convention.IntegerArguments[p]).ToArray();
}

/// <summary>一个被托管代码调用的运行时辅助函数。Evidence 说明依据；CallSites 为托管调用点数。</summary>
public sealed record RuntimeHelper(ulong Address, HelperKind Kind, string? Detail, string Evidence, int CallSites)
{
    public WriteBarrierContract? Barrier { get; init; }
    /// <summary>每个正常出口的返回值均是所选元数据槽解析后的值。</summary>
    public bool ReturnsInitializedMetadata { get; init; }
    /// <summary>由提供者核实的精确 C 原型（例如导出包装的实参数）；为空时回退 <see cref="HelperPrototypes.Fixed"/>。</summary>
    public HelperPrototype? Prototype { get; init; }

    public override string ToString() => Detail is null ? Kind.ToString() : $"{Kind}({Detail})";
}

/// <summary>W6 helper 身份提供者契约（符号、指纹或语义提供者均实现此接口）。</summary>
public interface IHelperIdentityProvider
{
    string Name { get; }
    IReadOnlyDictionary<ulong, RuntimeHelper> Identify(IReadOnlyDictionary<ulong, int> callSites);
}

/// <summary>汇总后的运行时 helper 目录。</summary>
public interface IHelperDirectory
{
    IReadOnlyDictionary<ulong, RuntimeHelper> Helpers { get; }
    RuntimeHelper? At(ulong address);
}

/// <summary>平台导入的 C 参数或返回值类别（W6）。</summary>
public enum ImportValueKind : byte { IntegerOrPointer, Float32, Float64 }

/// <summary>前端经 W6 给出的导入函数原型描述（避免腰以上出现特定 libc/libm/ABI 符号名）。</summary>
public sealed record PlatformImportPrototype(
    ImportValueKind[] Parameters,
    ImportValueKind? Return,
    string Source,
    ImportOutPairKind? OutPair = null);

/// <summary>W6 平台导入契约：由平台前端声明本平台的不返回导入函数名、异常/运行时导入原型与标准库导入签名，避免腰以上出现特定 ABI 或 libc 符号名。</summary>
public interface IPlatformImports
{
    /// <summary>导入符号名是否表示已知不返回的外部函数。</summary>
    bool IsNoReturnImport(string importName);

    /// <summary>按导入符号名与调用约定换算寄存器签名；未知导入返回 null。</summary>
    CallSignature? ImportSignature(string importName, CallingConvention convention);

    /// <summary>按导入符号名返回其运行时 helper 原型（例如异常展开/捕获运行时导入）；无对应操作返回 null。</summary>
    HelperPrototype? ImportHelperPrototype(string importName);

    /// <summary>按导入符号名返回可绑定为标准/平台导入的精确 C 原型描述；未知导入返回 null。</summary>
    PlatformImportPrototype? ImportPrototype(string importName);
}

/// <summary>空的平台导入实现（不声明任何平台专有符号）。</summary>
public sealed class NullPlatformImports : IPlatformImports
{
    public static readonly NullPlatformImports Instance = new();
    public bool IsNoReturnImport(string importName) => false;
    public CallSignature? ImportSignature(string importName, CallingConvention convention) => null;
    public HelperPrototype? ImportHelperPrototype(string importName) => null;
    public PlatformImportPrototype? ImportPrototype(string importName) => null;
}

/// <summary>一个调用目标读取与写出的寄存器，以及依据。</summary>
public sealed record CallSignature(Storage[] Reads, Storage[] Results, string Source)
{
    public HelperPrototype? HelperPrototype { get; init; }
    /// <summary>托管签名中 MethodInfo* 参数的寄存器（IL2CPP 常不设置它，或原样转传调用方收到的值）。</summary>
    public Storage? MethodInfo { get; init; }

    // 按物理来源重排输入。运行时导出的初次探查还会捕获原型之外的寄存器。
    public Expr[]? Capture(Call call, bool allowExtraSources = false)
    {
        if (call.Memory.Length != 0 || call.Sources.Length != call.Arguments.Length
            || !allowExtraSources && call.Sources.Length != Reads.Length
            || call.Sources.Distinct().Count() != call.Sources.Length) return null;
        var arguments = new Expr[Reads.Length];
        for (var i = 0; i < Reads.Length; i++)
        {
            var index = call.ArgumentIndex(Reads[i]);
            if (index < 0 || call.Arguments[index].Width != Reads[i].Width || call.Arguments[index] is Unknown) return null;
            arguments[i] = call.Arguments[index];
        }
        return arguments;
    }
}

/// <summary>调用与返回的数据流约定：调用读取哪些存储、把结果写到哪里、破坏哪些存储。</summary>
public interface ICallModel
{
    IReadOnlyList<Storage> Reads(Call call);
    IReadOnlyList<Storage> Results(Call call);
    IReadOnlyList<Storage> Clobbers(Call call);
}

/// <summary>机器层函数提升所需的基础事实视图（由 Facts 实现，隔离 Machine 与 Facts 的循环依赖）。</summary>
public interface ILiftingFacts
{
    IImageContract ImageContract { get; }
    IFunctionDirectory Code { get; }
    ICodeScan Scan { get; }
    IHelperDirectory Helpers { get; }
    ICallModel CallModel { get; }
    bool PromoteFrameSlots { get; }

    CallSignature? Signature(ulong target);
    bool HasKnownCallIdentity(ulong target);
    bool IsSharedFieldWriteTemplate(ulong target);
    /// <summary>全映像异常事实 E1、E2 均成立（托管异常总以无析构包装类抛出且正 action 只有包装类与 catch-all）。</summary>
    bool ExceptionWrapperWithoutDestructor => false;
}

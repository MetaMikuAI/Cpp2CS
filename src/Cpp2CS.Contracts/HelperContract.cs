using Cpp2CS.Ir;
using Cpp2CS.Runtime;

namespace Cpp2CS.Contracts;

/// <summary>运行时 helper 的平台无关 C 原型（按整数/指针实参位置计数）。</summary>
public sealed record HelperPrototype(OpKind? Operation, int ParameterCount, bool ReturnsValue, string Evidence = "helper");

/// <summary>各 <see cref="HelperKind"/> 的标准 C 原型表（libil2cpp codegen/il2cpp-codegen.h 与 vm 导出）。提供者可为具体入口给出更精确的原型。</summary>
public static class HelperPrototypes
{
    /// <summary>il2cpp_gc_wbarrier_set_field 的写屏障(ptr, value)；实参位置另有核实的入口见 <see cref="WriteBarrierContract"/>。</summary>
    public static readonly HelperPrototype WriteBarrier = new(OpKind.WriteBarrier, 2, false);
    /// <summary>void (*InvokerMethod)(Il2CppMethodPointer, const MethodInfo*, void* obj, void** args, void* returnValue)</summary>
    public static readonly HelperPrototype Invoker = new(null, 5, false, "invoker");

    public static HelperPrototype? Fixed(HelperKind kind, string? detail = null, bool returnsInitializedMetadata = false) => kind switch
    {
        HelperKind.InitMetadata => new(OpKind.InitializeRuntimeMetadata, 1, returnsInitializedMetadata),
        HelperKind.InitializedTypeInfo => new(OpKind.InitClass, 1, true),
        HelperKind.ObjectNew => new(OpKind.NewObject, 1, true),
        HelperKind.ClassInit => new(OpKind.RunClassConstructor, 1, false),
        HelperKind.NullCheck => new(OpKind.NullCheck, 1, false),
        HelperKind.Box => new(OpKind.Box, 2, true),
        HelperKind.IsInst => new(OpKind.IsInst, 2, true),
        HelperKind.IsAssignableFrom => new(OpKind.IsAssignableFrom, 2, true),
        HelperKind.Rethrow => new(OpKind.Rethrow, 1, false),
        HelperKind.Throw => new(OpKind.ThrowNew, 0, false),
        // il2cpp_codegen_get_argument_exception(param, message)、get_argument_null_exception(param)，其余没有参数。
        HelperKind.GetException => new(OpKind.NewException, detail switch { "System.ArgumentException" => 2, "System.ArgumentNullException" => 1, _ => 0 }, true),
        HelperKind.MemoryBarrier => new(OpKind.MemoryBarrier, 0, false),
        HelperKind.CompareExchangeReference => new(OpKind.CompareExchangeReference, 3, true),
        HelperKind.ExchangeReference => new(OpKind.ExchangeReference, 2, true),
        HelperKind.ReadByteArray => new(OpKind.ReadByteArray, 2, true, "native-array-read"),
        HelperKind.GenericHasValue => new(OpKind.GenericHasValue, 2, true, "generic-value-check"),
        HelperKind.UnboxAny => new(OpKind.UnboxGenericValue, 3, true, "unbox-any"),
        HelperKind.ExecutingAssembly => new(OpKind.ExecutingAssembly, 1, true),
        HelperKind.FieldAddress => new(OpKind.FieldAddress, 2, true),
        HelperKind.InterfaceLookup => new(null, 3, true),
        HelperKind.Terminate => new(OpKind.Terminate, 1, false),
        HelperKind.UnwindResume => new(OpKind.ResumeUnwind, 1, false, "libunwind"),
        HelperKind.InitMethodRgctx => new(OpKind.InitMethodRgctx, 1, true),
        HelperKind.ResolveIcall => new(null, 1, true),
        HelperKind.ThreadStaticData => new(null, 1, true),
        HelperKind.NewArray or HelperKind.NewArrayFull => new(OpKind.NewArray, 2, true),
        HelperKind.Unbox => new(OpKind.Unbox, 1, true),
        HelperKind.Raise => new(OpKind.Throw, 2, false),
        // il2cpp_codegen_runtime_constrained_call(klass, 约束项, boxBuffer, objBuffer, args, ret)
        HelperKind.ConstrainedCall => new(null, 6, false, "constrained-call"),
        HelperKind.GenericVirtualResolver => new(null, 2, true),
        HelperKind.ReferenceOrContainsReferences => new(null, 1, true),
        HelperKind.VirtualMethodLookup => new(null, 2, true),
        HelperKind.StringNew => new(null, 2, true),
        _ => null,
    };

    /// <summary>内核独立确认的不返回 helper 种类集合。</summary>
    public static bool IsNoReturn(HelperKind kind) => kind is
        HelperKind.Throw or HelperKind.Raise or HelperKind.Rethrow or HelperKind.Terminate or HelperKind.UnwindResume;

    /// <summary>内核独立确认的不返回运行时操作集合。</summary>
    public static bool IsNoReturnOp(OpKind kind) => kind is
        OpKind.Throw or OpKind.ThrowNew or OpKind.Rethrow or OpKind.Terminate or OpKind.ResumeUnwind or OpKind.ThrowManaged;
}

/// <summary>GC 写屏障入口参数位置契约（按 C 原型整数实参序号计）：入口中真正的目标地址及写入的引用。只有通知的入口不写引用（StoredValue 为 null）。</summary>
public sealed record WriteBarrierContract(int Destination, int? StoredValue)
{
    public int? Receiver { get; init; }

    public int[] ArgumentPositions => new int?[] { Receiver, Destination, StoredValue }
        .OfType<int>().Distinct().Order().ToArray();

    public Storage[] Arguments(CallingConvention convention) =>
        ArgumentPositions.Select(convention.IntegerArgument).ToArray();
}

/// <summary>一个被托管代码调用的运行时辅助函数。Evidence 说明依据；CallSites 为托管调用点数。</summary>
public sealed record RuntimeHelper(ulong Address, HelperKind Kind, string? Detail, string Evidence, int CallSites)
{
    public WriteBarrierContract? Barrier { get; init; }
    /// <summary>每个正常出口的返回值均是所选元数据槽解析后的值。</summary>
    public bool ReturnsInitializedMetadata { get; init; }
    /// <summary>由提供者核实的精确 C 原型；为空时回退 <see cref="HelperPrototypes.Fixed"/>。</summary>
    public HelperPrototype? Prototype { get; init; }

    public override string ToString() => Detail is null ? Kind.ToString() : $"{Kind}({Detail})";
}

/// <summary>helper 身份提供者契约（符号、指纹或语义提供者均实现此接口）。</summary>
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
    /// <summary>只查已冻结的原始目录，不触发按需分类。</summary>
    RuntimeHelper? FrozenAt(ulong address);
    /// <summary>按需识别运行时模板内部调用的目标；结果只进入实现私有的并发缓存。</summary>
    RuntimeHelper? InternalCall(ulong address);
    /// <summary>目标的身份：托管代码直接调用的在目录里；模板展开之后才露出来的内层目标不在，按需识别。</summary>
    RuntimeHelper? Named(ulong address) => At(address) ?? InternalCall(address);
    /// <summary>该地址的写屏障是否只标记 GC 卡页而不写入引用。</summary>
    bool IsNotificationOnlyBarrier(ulong address) => false;
}

/// <summary>平台导入的 C 参数或返回值类别。</summary>
public enum ImportValueKind : byte { IntegerOrPointer, Float32, Float64 }

/// <summary>前端给出的导入函数原型描述。</summary>
public sealed record PlatformImportPrototype(
    ImportValueKind[] Parameters,
    ImportValueKind? Return,
    string Source,
    ImportOutPairKind? OutPair = null);

/// <summary>平台导入契约：由平台前端声明本平台的不返回导入函数名、异常/运行时导入原型与标准库导入签名。</summary>
public interface IPlatformImports
{
    bool IsNoReturnImport(string importName);
    CallSignature? ImportSignature(string importName, CallingConvention convention);
    HelperPrototype? ImportHelperPrototype(string importName);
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

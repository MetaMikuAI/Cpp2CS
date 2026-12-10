namespace Cpp2CS.Runtime;

/// <summary>
/// 运行时 helper 的平台无关 C 原型（按整数/指针实参位置计数）。
/// 实参位置到具体物理存储的换算由腰的调用约定（W4/W6）完成。
/// </summary>
public sealed record HelperPrototype(OpKind? Operation, int ParameterCount, bool ReturnsValue, string Evidence = "helper");

/// <summary>各 <see cref="HelperKind"/> 的标准 C 原型表。导出包装与变体入口可由前端在 W6 中给出更精确的原型。</summary>
public static class HelperPrototypes
{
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
        HelperKind.GetException when detail is not ("System.ArgumentException" or "System.ArgumentNullException") => new(OpKind.NewException, 0, true),
        HelperKind.MemoryBarrier => new(OpKind.MemoryBarrier, 0, false),
        HelperKind.CompareExchangeReference => new(OpKind.CompareExchangeReference, 3, true),
        HelperKind.ReadByteArray => new(OpKind.ReadByteArray, 2, true, "native-array-read"),
        HelperKind.GenericHasValue => new(OpKind.GenericHasValue, 2, true, "generic-value-check"),
        HelperKind.UnboxAny => new(OpKind.UnboxGenericValue, 3, true, "unbox-any"),
        HelperKind.ExecutingAssembly => new(OpKind.ExecutingAssembly, 1, true),
        HelperKind.FieldAddress => new(OpKind.FieldAddress, 2, true),
        HelperKind.InterfaceLookup => new(null, 3, true),
        HelperKind.Terminate => new(OpKind.Terminate, 1, false),
        HelperKind.UnwindResume => new(OpKind.ResumeUnwind, 1, false, "libunwind"),
        HelperKind.Import when detail == "_Unwind_Resume" => new(OpKind.ResumeUnwind, 1, false, "libunwind"),
        HelperKind.Import when detail == "__cxa_begin_catch" => new(OpKind.BeginCatch, 1, true, "libc++abi"),
        HelperKind.Import when detail == "__cxa_end_catch" => new(OpKind.EndCatch, 0, false, "libc++abi"),
        _ => null,
    };

    /// <summary>内核独立确认的不返回 helper / 导入函数集合，用于应用器核对调用事实的 DoesNotReturn 声明。</summary>
    public static bool IsNoReturn(HelperKind kind, string? detail = null) => kind switch
    {
        HelperKind.Throw or HelperKind.Raise or HelperKind.Rethrow or HelperKind.Terminate or HelperKind.UnwindResume => true,
        HelperKind.Import when detail is "_Unwind_Resume" or "__cxa_throw" or "__stack_chk_fail" or "abort" => true,
        _ => false,
    };

    /// <summary>内核独立确认的不返回运行时操作集合。</summary>
    public static bool IsNoReturnOp(OpKind kind) => kind is
        OpKind.Throw or OpKind.ThrowNew or OpKind.Rethrow or OpKind.Terminate or OpKind.ResumeUnwind or OpKind.ThrowManaged;
}

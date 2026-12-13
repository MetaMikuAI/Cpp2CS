using Cpp2CS.Ir;

namespace Cpp2CS.Front.Arm64;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>Android ARM64 的 TLS 栈保护契约（W9）：Bionic TLS_SLOT_STACK_GUARD = 5（偏移 40）。</summary>
public sealed class Arm64StackGuard : IStackGuardContract
{
    public const int AndroidArm64GuardOffset = 5 * 8;
    public static readonly Arm64StackGuard Instance = new();

    public bool IsThreadPointer(Expr value) => value is Intrinsic { Name: "sysreg_tpidr_el0", Arguments.Length: 0 };

    public bool IsGuardLoad(Expr expression) => expression is Load
    {
        Width: 64,
        Address: Binary { Op: BinOp.Add, Left: var register, Right: Const { Value: AndroidArm64GuardOffset } },
    } && IsThreadPointer(register);

    public bool IsFailureImport(string importSymbol) => importSymbol == "__stack_chk_fail";
}

/// <summary>Android/Linux ARM64（Itanium + bionic/glibc）平台导入契约（W6）。</summary>
public sealed class Arm64ElfPlatformImports : IPlatformImports
{
    public static readonly Arm64ElfPlatformImports Instance = new();

    private static readonly HashSet<string> NoReturnImports =
    [
        "__cxa_throw", "__cxa_rethrow", "_Unwind_Resume", "__cxa_bad_cast", "__cxa_bad_typeid", "__cxa_throw_bad_array_new_length",
        "__cxa_call_unexpected", "__cxa_pure_virtual", "__cxa_deleted_virtual", "abort", "exit", "_exit", "_Exit", "quick_exit",
        "__stack_chk_fail", "__assert2", "__assert_fail", "__fortify_fail", "pthread_exit", "longjmp", "siglongjmp", "_longjmp",
        "_ZSt9terminatev", "terminate", "_ZNSt6__ndk122__libcpp_verbose_abortEPKcz",
    ];

    public bool IsNoReturnImport(string importName)
    {
        var at = importName.IndexOf('@');
        if (at > 0) importName = importName[..at];
        return NoReturnImports.Contains(importName)
            || importName.StartsWith("_ZSt", StringComparison.Ordinal) && importName.Contains("__throw_", StringComparison.Ordinal)
            || importName.StartsWith("_ZNSt6__ndk120__throw_", StringComparison.Ordinal);
    }

    public CallSignature? ImportSignature(string importName, CallingConvention convention) => importName switch
    {
        "memcpy" or "memmove" or "memset" => convention.CCallSignature([CArgKind.Integer, CArgKind.Integer, CArgKind.Integer], CArgKind.Integer, "libc"),
        "__stack_chk_fail" => new([], [], "libc"),
        "modf" => convention.CCallSignature([CArgKind.Float, CArgKind.Integer], CArgKind.Float, "libm"),
        "sincosf" => convention.CCallSignature([CArgKind.Float, CArgKind.Integer, CArgKind.Integer], CArgKind.Void, "libm"),
        var symbol when MathImportSignature.Find(symbol) is { } signature => convention.MathCallSignature(signature),
        _ => null,
    };

    public HelperPrototype? ImportHelperPrototype(string importName) => importName switch
    {
        "_Unwind_Resume" => new(OpKind.ResumeUnwind, 1, false, "libunwind"),
        "__cxa_begin_catch" => new(OpKind.BeginCatch, 1, true, "libc++abi"),
        "__cxa_end_catch" => new(OpKind.EndCatch, 0, false, "libc++abi"),
        _ => null,
    };

    public PlatformImportPrototype? ImportPrototype(string importName)
    {
        switch (importName)
        {
            case "memcpy":
            case "memmove":
            case "memset":
                return new([ImportValueKind.IntegerOrPointer, ImportValueKind.IntegerOrPointer, ImportValueKind.IntegerOrPointer],
                    ImportValueKind.IntegerOrPointer, "libc");
            case "modf":
                return new([ImportValueKind.Float64, ImportValueKind.IntegerOrPointer], ImportValueKind.Float64, "libm");
            case "sincosf":
                return new([ImportValueKind.Float32, ImportValueKind.IntegerOrPointer, ImportValueKind.IntegerOrPointer],
                    null, "libm", ImportOutPairKind.SinCosSingle);
        }
        if (MathImportSignature.Find(importName) is { } math)
        {
            var floatKind = math.Single ? ImportValueKind.Float32 : ImportValueKind.Float64;
            var parameters = new ImportValueKind[math.Parameters.Length];
            for (var i = 0; i < math.Parameters.Length; i++)
                parameters[i] = math.IsInteger(i) ? ImportValueKind.IntegerOrPointer : floatKind;
            return new(parameters, floatKind, "libm");
        }
        return null;
    }
}

/// <summary>ARM64 机器前端（W3/W4/W7/W8/W9）：指令字经 <see cref="CodeMap.Word"/> 读取，勘误 843419 补丁位置返回原指令。</summary>
public sealed class Arm64Machine : IInstructionLifter
{
    public Arm64Machine(CodeMap code, IImageContract? imageContract = null)
    {
        Code = code;
        ImageContract = imageContract ?? new ImageView(code.Image);
        Convention = CreateConvention();
        Exceptions = new StandardExceptionContract(
            new ExceptionEntryAbi(Storage.Gpr(0), Storage.Gpr(1)),
            classifyCall: ClassifyElfExceptionCall,
            isWrapperTypeInfo: ExceptionFacts.IsWrapperTypeInfo);
        JumpTables = new ExpressionJumpTableContract(
            JumpTableEntryEncoding.ScaledOffsetFromAnchor,
            JumpTableEntryEncoding.RelativeToTable,
            JumpTableEntryEncoding.DirectAddress);
        StackGuard = Arm64StackGuard.Instance;
        PlatformImports = Arm64ElfPlatformImports.Instance;
    }

    /// <summary>Itanium C++ / Clang ELF ABI 专有的异常展开与终止符号映射，注入给符号 helper 提供者。</summary>
    public static readonly IReadOnlyDictionary<string, HelperKind> ElfAbiHelperSymbols =
        new Dictionary<string, HelperKind>(StringComparer.Ordinal)
        {
            ["__clang_call_terminate"] = HelperKind.Terminate,
            ["_Unwind_Resume"] = HelperKind.UnwindResume,
        };

    /// <summary>按 W6 helper 身份分类 ELF Itanium 异常运行时调用（W7 契约）。</summary>
    public static ExceptionCallRole ClassifyElfExceptionCall(RuntimeHelper? helper)
    {
        if (helper is null) return ExceptionCallRole.None;
        return helper.Kind switch
        {
            HelperKind.Terminate => ExceptionCallRole.Terminate,
            HelperKind.UnwindResume => ExceptionCallRole.ResumeUnwind,
            HelperKind.Rethrow => ExceptionCallRole.RethrowManaged,
            HelperKind.Import when helper.Detail is { } imp => imp switch
            {
                "__cxa_begin_catch" => ExceptionCallRole.BeginCatch,
                "__cxa_end_catch" => ExceptionCallRole.EndCatch,
                "_Unwind_Resume" => ExceptionCallRole.ResumeUnwind,
                "__cxa_rethrow" => ExceptionCallRole.RethrowActive,
                "__cxa_allocate_exception" => ExceptionCallRole.AllocateWrapper,
                "__cxa_throw" => ExceptionCallRole.ThrowWrapper,
                "_ZSt9terminatev" or "terminate" => ExceptionCallRole.Terminate,
                _ => ExceptionCallRole.None,
            },
            _ => ExceptionCallRole.None,
        };
    }

    public CodeMap Code { get; }
    public IImageContract ImageContract { get; }
    public ImageDocument Image => Code.Image;
    public CallingConvention Convention { get; }
    public IExceptionContract Exceptions { get; }
    public IJumpTableContract JumpTables { get; }
    public IStackGuardContract StackGuard { get; }
    public IPlatformImports PlatformImports { get; }

    public static CallingConvention CreateConvention() => new()
    {
        StackPointer = Storage.Gpr(Arm64Lifter.Sp),
        FramePointer = Storage.Gpr(29),
        ReturnLink = Storage.Gpr(Arm64Lifter.Lr),
        RedZoneSize = 0,
        ShadowSpaceSize = 0,
        PositionalSlots = false,
        // AAPCS64 不要求调用方或被调方扩展窄于 32 位的整数高位，由接收方自行截断/扩展
        NarrowArgumentExtension = NarrowIntegerExtension.None,
        NarrowReturnExtension = NarrowIntegerExtension.None,
        PreservedIntegers = Enumerable.Range(19, 11).Select(Storage.Gpr).ToArray(),
        UnboundReceiver = new(Storage.Gpr(0), TargetDataLayout.ElfArm64.PointerBits, 0),
        IntegerArguments = Enumerable.Range(0, 8).Select(Storage.Gpr).ToArray(),
        FloatArguments = Enumerable.Range(0, 8).Select(Storage.Vec).ToArray(),
        IndirectResult = Storage.Gpr(8),
        IntegerResults = [Storage.Gpr(0), Storage.Gpr(1)],
        FloatResults = Enumerable.Range(0, 4).Select(Storage.Vec).ToArray(),
        Clobbered =
        [
            .. Enumerable.Range(0, 19).Select(Storage.Gpr),
            Storage.Gpr(Arm64Lifter.Lr),
            .. Enumerable.Range(0, 8).Select(Storage.Vec),
            .. Enumerable.Range(16, 16).Select(Storage.Vec),
            Storage.Flags,
        ],
        LowHalfPreserved = Enumerable.Range(8, 8).Select(Storage.Vec).ToArray(),
    };

    public int Lift(ulong address, List<Stmt> output)
    {
        if ((address & 3) != 0 || Code.Word(address) is not { } word) return 0;
        Arm64Lifter.Lift(address, word, output);
        return 4;
    }

    public bool HasGlobalDataReference(ulong start, ulong end)
    {
        for (var pc = start; pc < end; pc += 4)
            if (Code.Word(pc) is { } w && A64.IsAdrp(w)) return true;
        return false;
    }
}

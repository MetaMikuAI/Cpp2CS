using System.Collections.Concurrent;
using Cpp2CS.Ir;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>Android/Linux x86_64（SysV）栈保护契约：fs:[0x28] 处的栈金丝雀与 __stack_chk_fail。</summary>
public sealed class SysVX64StackGuard : IStackGuardContract
{
    public const int SysVStackGuardOffset = 0x28;
    public static readonly SysVX64StackGuard Instance = new();

    public bool IsThreadPointer(Expr value) => value is Intrinsic { Name: "fs_base", Arguments.Length: 0 };

    public bool IsGuardLoad(Expr expression) => expression is Load
    {
        Width: 64,
        Address: Binary { Op: BinOp.Add, Left: var register, Right: Const { Value: SysVStackGuardOffset } },
    } && IsThreadPointer(register);

    public bool IsFailureImport(string importSymbol) => importSymbol == "__stack_chk_fail";
}

/// <summary>Android/Linux x86_64（SysV Itanium + bionic/glibc）平台导入契约。</summary>
public sealed class SysVX64PlatformImports : IPlatformImports
{
    public static readonly SysVX64PlatformImports Instance = new();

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
        "_Unwind_Resume" => new(Cpp2CS.Ir.OpKind.ResumeUnwind, 1, false, "libunwind"),
        "__cxa_begin_catch" => new(Cpp2CS.Ir.OpKind.BeginCatch, 1, true, "libc++abi"),
        "__cxa_end_catch" => new(Cpp2CS.Ir.OpKind.EndCatch, 0, false, "libc++abi"),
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

/// <summary>Windows x64 (MSVC /GS 与 __chkstk) 栈保护与栈帧探测契约：TEB 为 gs_base，金丝雀取自 LoadConfig SecurityCookie 槽，校验失败调用 __security_check_cookie / __report_gsfailure，大栈帧探测通过 rax 传入帧大小并按 4KB 页步进探测 TEB StackLimit (gs:[0x10])。</summary>
public sealed class Win64StackGuard(ImageDocument image, ulong? securityCookieSlot) : IStackGuardContract
{
    private const ulong TebStackLimitOffset = 0x10;
    private const ulong PageSize = 0x1000;
    private const ulong NegPageSize = unchecked((ulong)-(long)PageSize);
    private const int MaxProbeInstructions = 40;
    private const ulong MaxProbeBytes = 160;
    private readonly ConcurrentDictionary<ulong, bool> stackProbeCache = new();

    public bool IsThreadPointer(Expr value) => value is Intrinsic { Name: "gs_base", Arguments.Length: 0 };

    public bool IsGuardLoad(Expr expression) => securityCookieSlot is { } slot
        && expression is Load { Width: 64, Address: Const address } && address.Value == slot;

    public bool IsFailureImport(string importSymbol) => importSymbol is "__security_check_cookie" or "__report_gsfailure";

    public Storage? StackProbeSizeRegister => X64Registers.GprRax;

    public bool IsStackProbe(ulong target) => stackProbeCache.GetOrAdd(target, CheckStackProbe);

    /// <summary>
    /// 按提升后的 IR 语义识别 Win64 __chkstk（不依赖符号表、不看原始字节模式）：
    /// 须为短小无调用的叶函数，保留 rax 且不写全局常量地址，读取 TEB StackLimit (gs_base + 0x10)，
    /// 用 rax 参与减法计算目标栈界，存在向回分支并按页步长 (0x1000) 探测栈页后返回。
    /// </summary>
    private bool CheckStackProbe(ulong entry)
    {
        if (!image.IsExecutable(entry)) return false;

        var stmts = new List<Stmt>();
        var instructionAddresses = new HashSet<ulong>();
        var branchTargets = new List<ulong>();
        var pc = entry;
        var maxTarget = entry;
        var reachedReturn = false;
        var readsStackLimit = false;
        var subtractsSizeReg = false;
        var stepsByPage = false;
        var hasProbeStore = false;
        var hasBackwardBranch = false;

        for (var count = 0; count < MaxProbeInstructions && pc - entry < MaxProbeBytes; count++)
        {
            var start = stmts.Count;
            var len = X64Lifter.Lift(image, pc, stmts);
            if (len <= 0) return false;
            instructionAddresses.Add(pc);

            var sawReturnHere = false;
            var temps = new Dictionary<Storage, Expr>();
            for (var i = start; i < stmts.Count; i++)
            {
                var stmt = stmts[i];
                switch (stmt)
                {
                    case Call or IndirectJump or Opaque or Trap or Fence or OrderedAccess:
                        return false;
                    case Assign assign when assign.Target.Bank == Bank.Temp:
                        temps[assign.Target] = SubstituteTemps(assign.Value, temps);
                        break;
                    case Assign assign when assign.Target == X64Registers.GprRax:
                        return false;
                    case Store store:
                        var storeTarget = SubstituteTemps(store.Target, temps);
                        if (storeTarget is Const) return false;
                        if (!ExprMap.Walk(storeTarget).Any(static e => e is Read { Storage: var s } && s == X64Registers.GprRsp))
                            hasProbeStore = true;
                        break;
                    case Branch branch:
                        if (branch.Target < entry || branch.Target >= entry + MaxProbeBytes) return false;
                        branchTargets.Add(branch.Target);
                        if (branch.Target > maxTarget) maxTarget = branch.Target;
                        if (branch.Target <= stmt.Address) hasBackwardBranch = true;
                        break;
                    case Jump jump:
                        if (jump.Target < entry || jump.Target >= entry + MaxProbeBytes) return false;
                        branchTargets.Add(jump.Target);
                        if (jump.Target > maxTarget) maxTarget = jump.Target;
                        if (jump.Target <= stmt.Address) hasBackwardBranch = true;
                        break;
                    case Return:
                        sawReturnHere = true;
                        break;
                }

                foreach (var operand in ExprMap.Operands(stmt))
                {
                    foreach (var expr in ExprMap.Walk(SubstituteTemps(operand, temps)))
                    {
                        if (expr is Load
                            {
                                Width: 64,
                                Address: Binary { Op: BinOp.Add, Left: var tp, Right: Const { Value: TebStackLimitOffset } },
                            } && IsThreadPointer(tp))
                            readsStackLimit = true;

                        if (expr is Binary { Op: BinOp.Sub, Right: Read { Storage: var subReg } }
                            && subReg == X64Registers.GprRax)
                            subtractsSizeReg = true;

                        if (expr is Binary { Op: BinOp.Add, Right: Const { Value: NegPageSize } }
                            or Binary { Op: BinOp.Sub, Right: Const { Value: PageSize } })
                            stepsByPage = true;
                    }
                }
            }

            pc += (ulong)len;
            if (sawReturnHere && pc > maxTarget)
            {
                reachedReturn = true;
                break;
            }
        }

        if (!reachedReturn || !readsStackLimit || !subtractsSizeReg || !stepsByPage || !hasProbeStore || !hasBackwardBranch)
            return false;

        foreach (var target in branchTargets)
            if (!instructionAddresses.Contains(target))
                return false;

        return true;
    }

    private static Expr SubstituteTemps(Expr expr, Dictionary<Storage, Expr> temps) =>
        temps.Count == 0 ? expr : ExprMap.Map(expr, e => e is Read r && temps.TryGetValue(r.Storage, out var val) ? val : null);
}

/// <summary>Windows x64 (MSVC CRT + Win32) 平台导入契约。</summary>
public sealed class Win64PlatformImports : IPlatformImports
{
    public static readonly Win64PlatformImports Instance = new();

    private static readonly HashSet<string> NoReturnImports =
    [
        "_CxxThrowException", "__std_terminate", "terminate", "abort", "exit", "_exit", "_Exit", "quick_exit",
        "ExitProcess", "RaiseException", "FatalExit", "RaiseFailFastException",
        "__report_gsfailure", "__report_rangecheckfailure", "__scrt_fastfail", "__fastfail",
        "_invalid_parameter_noinfo_noreturn", "_purecall", "longjmp", "_longjmp",
        "std::_Xlength_error", "std::_Xout_of_range", "std::_Xbad_alloc", "std::_Xbad_function_call",
    ];

    public bool IsNoReturnImport(string importName) =>
        NoReturnImports.Contains(importName)
        || importName.StartsWith("std::_X", StringComparison.Ordinal);

    public CallSignature? ImportSignature(string importName, CallingConvention convention) => importName switch
    {
        "memcpy" or "memmove" or "memset" => convention.CCallSignature([CArgKind.Integer, CArgKind.Integer, CArgKind.Integer], CArgKind.Integer, "crt"),
        "__security_check_cookie" => convention.CCallSignature([CArgKind.Integer], CArgKind.Void, "crt"),
        "__report_gsfailure" or "__std_terminate" or "terminate" => new([], [], "crt"),
        "_CxxThrowException" => convention.CCallSignature([CArgKind.Integer, CArgKind.Integer], CArgKind.Void, "crt"),
        "modf" => convention.CCallSignature([CArgKind.Float, CArgKind.Integer], CArgKind.Float, "crt"),
        var symbol when MathImportSignature.Find(symbol) is { } signature => convention.MathCallSignature(signature),
        _ => null,
    };

    public HelperPrototype? ImportHelperPrototype(string importName) => null;

    public PlatformImportPrototype? ImportPrototype(string importName)
    {
        switch (importName)
        {
            case "memcpy":
            case "memmove":
            case "memset":
                return new([ImportValueKind.IntegerOrPointer, ImportValueKind.IntegerOrPointer, ImportValueKind.IntegerOrPointer],
                    ImportValueKind.IntegerOrPointer, "crt");
            case "modf":
                return new([ImportValueKind.Float64, ImportValueKind.IntegerOrPointer], ImportValueKind.Float64, "crt");
        }
        if (MathImportSignature.Find(importName) is { } math)
        {
            var floatKind = math.Single ? ImportValueKind.Float32 : ImportValueKind.Float64;
            var parameters = new ImportValueKind[math.Parameters.Length];
            for (var i = 0; i < math.Parameters.Length; i++)
                parameters[i] = math.IsInteger(i) ? ImportValueKind.IntegerOrPointer : floatKind;
            return new(parameters, floatKind, "crt");
        }
        return null;
    }
}

/// <summary>x86_64 机器前端，支持 ELF SysV AMD64 与 PE Microsoft x64 (Win64)。</summary>
public sealed class X64Machine : IMachine
{
    public X64Machine(ICodeMap code)
    {
        Code = code;
        if (code.Image.Format == BinaryFormat.Pe64)
        {
            Convention = CreateWin64Convention();
            var winTable = WindowsExceptionTable.Read(code.Image);
            Exceptions = new StandardExceptionContract(
                new ExceptionEntryAbi(X64Registers.GprRax, X64Registers.GprRdx),
                unsupportedReason: fn => PeUnsupportedReason(winTable, fn),
                classifyImport: ClassifyWin64Import,
                classifyCall: ClassifyWin64ExceptionCall,
                isWrapperTypeInfo: X64ExceptionFacts.IsWrapperTypeInfoPe64);
            StackGuard = new Win64StackGuard(code.Image, code.Image.SecurityCookieSlot);
            PlatformImports = Win64PlatformImports.Instance;
        }
        else
        {
            Convention = CreateSysVConvention();
            // Itanium SysV x86_64 落地块入口：rax = 异常对象，rdx = 类型选择器
            Exceptions = new StandardExceptionContract(
                new ExceptionEntryAbi(X64Registers.GprRax, X64Registers.GprRdx),
                classifyImport: ClassifyElfImport,
                classifyCall: ClassifyElfExceptionCall,
                isWrapperTypeInfo: X64ExceptionFacts.IsWrapperTypeInfo);
            StackGuard = SysVX64StackGuard.Instance;
            PlatformImports = SysVX64PlatformImports.Instance;
        }
    }

    /// <summary>Itanium C++ / Clang ELF ABI 专有的异常展开与终止符号映射，注入给符号 helper 提供者。</summary>
    public static readonly IReadOnlyDictionary<string, HelperKind> ElfAbiHelperSymbols =
        new Dictionary<string, HelperKind>(StringComparer.Ordinal)
        {
            ["__clang_call_terminate"] = HelperKind.Terminate,
            ["_Unwind_Resume"] = HelperKind.UnwindResume,
        };

    /// <summary>MSVC Win64 ABI 专有的异常与终止符号映射，注入给符号 helper 提供者。</summary>
    public static readonly IReadOnlyDictionary<string, HelperKind> Win64AbiHelperSymbols =
        new Dictionary<string, HelperKind>(StringComparer.Ordinal)
        {
            ["_CxxThrowException"] = HelperKind.Import,
            ["__std_terminate"] = HelperKind.Terminate,
            ["terminate"] = HelperKind.Terminate,
        };

    private static string? PeUnsupportedReason(WindowsExceptionTable table, CodeFunction fn)
    {
        if (table.RootsByStart.TryGetValue(fn.Start, out var root))
        {
            return root.HandlerKind switch
            {
                WindowsHandlerKind.None or WindowsHandlerKind.GsCheckOnly => null,
                WindowsHandlerKind.Fh4 => "Win64 异常尚未接入",
                _ => root.HandlerDetail ?? "Win64 异常尚未接入",
            };
        }
        return fn.ExceptionHandler is not null || fn.HasExceptionRegions ? "Win64 异常尚未接入" : null;
    }

    public static ExceptionCallRole ClassifyWin64Import(string? importName) => StripSymbolVersion(importName) switch
    {
        "_CxxThrowException" => ExceptionCallRole.ThrowWrapper,
        "__std_terminate" or "terminate" => ExceptionCallRole.Terminate,
        _ => ExceptionCallRole.None,
    };

    public static ExceptionCallRole ClassifyWin64ExceptionCall(RuntimeHelper? helper)
    {
        if (helper is null) return ExceptionCallRole.None;
        return helper.Kind switch
        {
            HelperKind.Terminate => ExceptionCallRole.Terminate,
            HelperKind.Rethrow => ExceptionCallRole.RethrowManaged,
            HelperKind.Import => ClassifyWin64Import(helper.Detail),
            _ => ExceptionCallRole.None,
        };
    }

    private static string? StripSymbolVersion(string? importName)
    {
        if (importName is null) return null;
        var at = importName.IndexOf('@');
        return at > 0 ? importName[..at] : importName;
    }

    /// <summary>按导入符号名分类 ELF SysV Itanium 异常运行时导入。</summary>
    public static ExceptionCallRole ClassifyElfImport(string? importName) => StripSymbolVersion(importName) switch
    {
        "__cxa_begin_catch" => ExceptionCallRole.BeginCatch,
        "__cxa_end_catch" => ExceptionCallRole.EndCatch,
        "_Unwind_Resume" => ExceptionCallRole.ResumeUnwind,
        "__cxa_rethrow" => ExceptionCallRole.RethrowActive,
        "__cxa_allocate_exception" => ExceptionCallRole.AllocateWrapper,
        "__cxa_throw" => ExceptionCallRole.ThrowWrapper,
        "_ZSt9terminatev" or "terminate" => ExceptionCallRole.Terminate,
        _ => ExceptionCallRole.None,
    };

    /// <summary>按 helper 身份分类 ELF SysV Itanium 异常运行时调用。</summary>
    public static ExceptionCallRole ClassifyElfExceptionCall(RuntimeHelper? helper)
    {
        if (helper is null) return ExceptionCallRole.None;
        return helper.Kind switch
        {
            HelperKind.Terminate => ExceptionCallRole.Terminate,
            HelperKind.UnwindResume => ExceptionCallRole.ResumeUnwind,
            HelperKind.Rethrow => ExceptionCallRole.RethrowManaged,
            HelperKind.Import => ClassifyElfImport(helper.Detail),
            _ => ExceptionCallRole.None,
        };
    }

    public Cpp2CS.Model.Architecture Architecture => Cpp2CS.Model.Architecture.X64;
    public ICodeMap Code { get; }
    public ImageDocument Image => Code.Image;
    public CallingConvention Convention { get; }
    public IExceptionContract Exceptions { get; }
    public IStackGuardContract StackGuard { get; }
    public IPlatformImports PlatformImports { get; }

    /// <summary>System V AMD64 ABI 调用约定：rdi/rsi/rdx/rcx/r8/r9、xmm0–7、返回地址在栈上、128 字节红区。</summary>
    public static CallingConvention CreateSysVConvention() => new()
    {
        StackPointer = X64Registers.GprRsp,
        FramePointer = X64Registers.GprRbp,
        ReturnLink = null,
        RedZoneSize = 128,
        ShadowSpaceSize = 0,
        PositionalSlots = false,
        IncomingStackParametersPrivate = true,
        ByValueCopyPrivate = true,
        // clang SysV AMD64：调用方按有无符号把窄于 32 位的整数实参扩展至 32 位（signext/zeroext）；返回值高位不保证扩展
        NarrowArgumentExtension = NarrowIntegerExtension.ExtendedTo32,
        NarrowReturnExtension = NarrowIntegerExtension.None,
        PreservedIntegers =
        [
            X64Registers.GprRbx,
            X64Registers.GprRbp,
            Storage.Gpr(X64Registers.R12),
            Storage.Gpr(X64Registers.R13),
            Storage.Gpr(X64Registers.R14),
            Storage.Gpr(X64Registers.R15),
        ],
        // SysV 大结构返回值占用 rdi，会将实例方法的 this 后移至 rsi，故未知返回类型时不能固定假定接收者在 rdi
        UnboundReceiver = null,
        IntegerArguments =
        [
            X64Registers.GprRdi,
            X64Registers.GprRsi,
            X64Registers.GprRdx,
            X64Registers.GprRcx,
            Storage.Gpr(X64Registers.R8),
            Storage.Gpr(X64Registers.R9),
        ],
        FloatArguments = Enumerable.Range(0, 8).Select(Storage.Vec).ToArray(),
        // SysV 没有独立的间接结果寄存器，大结构返回缓冲区占用首个整数参数寄存器 rdi
        IndirectResult = null,
        IntegerResults = [X64Registers.GprRax, X64Registers.GprRdx],
        FloatResults = [Storage.Vec(0), Storage.Vec(1)],
        Clobbered =
        [
            X64Registers.GprRax,
            X64Registers.GprRcx,
            X64Registers.GprRdx,
            X64Registers.GprRsi,
            X64Registers.GprRdi,
            Storage.Gpr(X64Registers.R8),
            Storage.Gpr(X64Registers.R9),
            Storage.Gpr(X64Registers.R10),
            Storage.Gpr(X64Registers.R11),
            .. Enumerable.Range(0, 16).Select(Storage.Vec),
            Storage.Flags,
        ],
        LowHalfPreserved = [],
    };

    /// <summary>Microsoft x64 (Win64) 调用约定：rcx/rdx/r8/r9 与 xmm0–3 按位置共享 4 槽、返回地址在栈上、无红区、32 字节影子空间、xmm6–15 保存、sret 同时在 rax 返回。</summary>
    public static CallingConvention CreateWin64Convention() => new()
    {
        StackPointer = X64Registers.GprRsp,
        FramePointer = X64Registers.GprRbp,
        ReturnLink = null,
        RedZoneSize = 0,
        ShadowSpaceSize = 32,
        PositionalSlots = true,
        IncomingStackParametersPrivate = true,
        ByValueCopyPrivate = true,
        // MSVC Win64：窄于 32 位的整数实参与返回值高位均不保证扩展
        NarrowArgumentExtension = NarrowIntegerExtension.None,
        NarrowReturnExtension = NarrowIntegerExtension.None,
        ResultBufferReturnedInIntegerResult = true,
        PreservedIntegers =
        [
            X64Registers.GprRbx,
            X64Registers.GprRbp,
            X64Registers.GprRdi,
            X64Registers.GprRsi,
            Storage.Gpr(X64Registers.R12),
            Storage.Gpr(X64Registers.R13),
            Storage.Gpr(X64Registers.R14),
            Storage.Gpr(X64Registers.R15),
        ],
        PreservedVectors = Enumerable.Range(6, 10).Select(Storage.Vec).ToArray(),
        // Win64 大结构返回值占用 rcx，会将实例方法的 this 后移至 rdx，故未知返回类型时不能固定假定接收者在 rcx
        UnboundReceiver = null,
        IntegerArguments =
        [
            X64Registers.GprRcx,
            X64Registers.GprRdx,
            Storage.Gpr(X64Registers.R8),
            Storage.Gpr(X64Registers.R9),
        ],
        FloatArguments = Enumerable.Range(0, 4).Select(Storage.Vec).ToArray(),
        // Win64 没有独立的间接结果寄存器，大结构返回缓冲区占用首个参数槽 rcx
        IndirectResult = null,
        IntegerResults = [X64Registers.GprRax],
        FloatResults = [Storage.Vec(0)],
        Clobbered =
        [
            X64Registers.GprRax,
            X64Registers.GprRcx,
            X64Registers.GprRdx,
            Storage.Gpr(X64Registers.R8),
            Storage.Gpr(X64Registers.R9),
            Storage.Gpr(X64Registers.R10),
            Storage.Gpr(X64Registers.R11),
            .. Enumerable.Range(0, 6).Select(Storage.Vec),
            Storage.Flags,
        ],
        LowHalfPreserved = [],
    };

    public int Lift(ulong address, List<Stmt> output) => X64Lifter.Lift(Image, address, output);

    public bool HasGlobalDataReference(ulong start, ulong end)
    {
        if (end <= start) return false;
        var bytes = Image.ReadUpTo(start, checked((int)(end - start)));
        if (bytes.IsEmpty) return false;
        var reader = new ByteArrayCodeReader(bytes.ToArray());
        var decoder = Decoder.Create(64, reader, start);
        var limit = start + (ulong)bytes.Length;
        while (decoder.IP < limit)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) break;
            if (ins.IsIPRelativeMemoryOperand) return true;
        }
        return false;
    }
}

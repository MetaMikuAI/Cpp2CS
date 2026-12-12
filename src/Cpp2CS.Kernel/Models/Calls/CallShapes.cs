using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Kernel.Models.Calls;

/// <summary>调用点的形状：可能的托管目标及其机器签名。运行时操作没有托管签名。</summary>
public sealed record CallShape(Call Call, IReadOnlyList<MethodRef> Candidates, MachineSignature? Signature)
{
    internal bool InferredDefinition { get; init; }
    internal string? TargetProblem { get; init; }
    internal Func<MethodRef, MachineSignature?>? DirectInstance { get; init; }
    internal IReadOnlyList<MethodRef> EntryCandidates { get; init; } = Candidates;
    /// <summary>直接调用入口下每个注册候选及其各自的机器签名（代码折叠时各候选签名可不同）。</summary>
    internal IReadOnlyList<(MethodRef Method, MachineSignature? Signature, string? Problem)> CandidateForms { get; init; } = [];
    /// <summary>入口存在多个候选且彼此机器签名不一致，但至少有一个候选具有有效机器签名。</summary>
    internal bool HasMixedAbi => Signature is null && CandidateForms.Count > 1 && CandidateForms.Any(f => f.Signature is not null);
    /// <summary>被调原生入口是否不读取指定寄存器（供混合 ABI 代码折叠的逐候选核对查询）。</summary>
    internal Func<Storage, bool>? UnusedRegister { get; init; }

    // 只有实际需要核对的隐藏输入才能独立指名实例。未证未读的物理槽继续核对可能的身份冲突。
    internal AbiPiece? MethodInfoInput => Signature?.MethodInfo is { } piece && !Unused.Contains(piece.Register) ? piece : null;

    internal bool ProvesMethodInfo(MethodRef instance) => MethodInfoInput is not null && ProvesInstance(instance);

    internal bool ProvesInstance(MethodRef instance) =>
        DirectInstance is { } prove
            ? (TargetProblem is null || HasMixedAbi)
                && Candidates.Any(c => c.Method == instance.Method)
                && prove(instance) is { } actual
                && (Signature is null || CallShapes.SameShape(Signature, actual))
            : TargetProblem is null && Signature is not null && Candidates.Contains(instance, NativeBindings.MethodInstances);

    /// <summary>被调方机器码不读取的输入寄存器：原生代码对这些位置的 IL 实参没有约束。</summary>
    public IReadOnlySet<Storage> Unused
    {
        get => NativeUnread?.Value ?? System.Collections.Frozen.FrozenSet<Storage>.Empty;
        init => NativeUnread = new(() => value);
    }
    // 形状也供只查询签名的调用方使用；需要裁剪实参时才分析被调方法的本体。
    internal Lazy<IReadOnlySet<Storage>>? NativeUnread { get; init; }
    /// <summary>经运行时分派的托管调用：按托管签名传参，以 callvirt 调用。</summary>
    public bool IsDispatch => Call.Op?.Kind is OpKind.CallVirtual or OpKind.CallInterface or OpKind.CallDelegate or OpKind.CallGenericVirtual or OpKind.InvokeVirtualGeneric or OpKind.InvokeConstrainedGeneric or OpKind.CallConstrained;
    public bool IsRuntime => Call.Op is not null && !IsDispatch
        && !(Call.Op.Kind is OpKind.CallMethodPointer or OpKind.InvokeGeneric && Candidates.Count == 1);
}

/// <summary>
/// 按事实解析调用目标。直接调用的地址可能被多个方法共用（相同代码折叠），候选全部保留，由类型约束选择；
/// 候选的机器签名不一致时签名为 null。
/// </summary>
public sealed class CallShapes(ProgramFacts facts, IManagedAbi abi, Func<ulong, Storage, bool> unused, Func<MethodRef, ulong>? registeredEntry = null)
{
    public ProgramFacts Facts => facts;
    public IManagedAbi Abi => abi;
    private sealed record Entry((MethodRef Method, MachineSignature? Signature, string? Problem)[] Forms,
        MethodRef[] Methods, MachineSignature? Common, string? Problem);
    private readonly Dictionary<ulong, Entry> direct = [];
    private MethodEntries? entries;

    internal IEnumerable<Expr> ObservedOperands(Stmt statement) => statement is Call call
        ? ObservedOperands(call) : ExprMap.Operands(statement);

    /// <summary>间接调用最初捕获所有可能的寄存器。分派目标已知时，只有机器签名占用的位置能观察这些寄存器值。</summary>
    internal IEnumerable<Expr> ObservedOperands(Call call, Func<Storage, Expr, bool>? unusedRegister = null)
    {
        return ObservedInputs(call, DeclaredShape(call)?.Signature, unusedRegister);
    }

    internal static IEnumerable<Expr> ObservedInputs(Call call, MachineSignature? signature, Func<Storage, Expr, bool>? unusedRegister = null)
    {
        if (signature is null || call.Sources.Length > call.Arguments.Length) return call.Operands(unusedRegister);

        var inputs = signature.InputPieces().Select(input => input.Piece.Register).ToHashSet();
        return call.Operands((register, argument) => argument is Use && !inputs.Contains(register)
            || unusedRegister?.Invoke(register, argument) == true);
    }

    // 调用形式决定实参位置。尤其 invoker 的最后一个输入可能是返回缓冲区。
    private CallShape? DeclaredShape(Call call)
    {
        if (call.Op is { Kind: OpKind.InvokeGeneric or OpKind.InvokeVirtualGeneric, Operand: MethodRef invoked })
            return new(call, [invoked], abi.Invoker(invoked));
        if (call.Op is { Kind: OpKind.InvokeConstrainedGeneric, Operand: ValueTuple<TypeRef, MethodRef> constrained })
            return new(call, [constrained.Item2], abi.ConstrainedInvoker(constrained.Item1, constrained.Item2));
        if (call.Op is { Kind: OpKind.CallConstrained, Operand: ValueTuple<TypeRef, MethodRef> direct })
            return new(call, [direct.Item2], abi.ConstrainedMachine(direct.Item1, direct.Item2));
        var method = call.Resolved ?? DispatchResolution.DeclaredTarget(call);
        if (method is null) return null;
        var signature = abi.Machine(method, out _);
        if (call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const target } && signature is not null)
        {
            var address = target.Value;
            bool Ignored(Storage register) => !call.HasMethodInfoRead(register) && unused(address, register);
            return new(call, [method], signature)
            {
                NativeUnread = new(() => signature.InputPieces().Where(input => input.Value?.Transfer != Transfer.ResultBuffer)
                    .Select(input => input.Piece.Register).Where(r => r.Bank is Bank.Gpr or Bank.Vec && Ignored(r)).ToHashSet()),
            };
        }
        return new(call, [method], signature);
    }

    public CallShape Of(Call call)
    {
        if (DeclaredShape(call) is { } declared) return declared;
        if (call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
        {
            return At(call, target.Value);
        }
        return new(call, [], null);
    }

    private CallShape At(Call call, ulong address)
    {
        var entry = Direct(address);
        if (entry.Methods.Length == 0) return new(call, [], null) { TargetProblem = entry.Problem };

        MachineSignature? Prove(MethodRef instance)
        {
            if (!instance.HasInstantiation(requireDeclaration: false)) return null;
            var forms = entry.Forms.Where(f => f.Method.Method == instance.Method && f.Signature is not null).ToArray();
            if (forms.Length == 0) return null;
            var signature = abi.Machine(instance, out _);
            if (signature is null || !forms.Any(f => SameShape(f.Signature!, signature))) return null;
            if (forms.Any(f => NativeBindings.MethodInstances.Equals(f.Method, instance))) return signature;
            var implementation = registeredEntry is not null ? registeredEntry(instance)
                : (entries ??= new MethodEntries(facts, new ManagedTypes(facts.Model, facts.Layouts))).Of(instance);
            return implementation == address ? signature : null;
        }

        var methods = entry.Methods;
        var signature = entry.Common;
        MethodRef? named = null;
        var sawMethod = false;
        bool Ignored(Storage register) => !call.HasMethodInfoRead(register) && unused(address, register);
        // 现场寄存器可以直接指名实例。栈上的 MethodInfo 由提升后的内存输入连同写入来源核对。
        foreach (var piece in entry.Forms.Select(f => f.Signature?.MethodInfo).OfType<AbiPiece>().Distinct())
        {
            var index = call.CapturedIndex(piece.Register, piece.Width);
            if (index < 0 || call.Arguments[index] is not Symbol { Kind: SymbolKind.Method, Value: MethodRef instance }
                || Ignored(piece.Register)) continue;
            sawMethod = true;
            if (Prove(instance) is not { MethodInfo: { } hidden } proven || hidden != piece) continue;
            if (named is not null && !NativeBindings.MethodInstances.Equals(named, instance))
                return new(call, methods, null) { TargetProblem = "隐藏 MethodInfo 指名多个相容实例" };
            named = instance;
            signature = proven;
        }
        if (sawMethod && named is null)
            return new(call, methods, null) { TargetProblem = "隐藏 MethodInfo 与目标地址的实例或 ABI 不符" };
        if (signature is null)
            return new(call, methods, null)
            {
                TargetProblem = entry.Problem,
                DirectInstance = Prove,
                EntryCandidates = methods,
                CandidateForms = entry.Forms,
                UnusedRegister = Ignored,
            };
        return new(call, named is not null ? [named] : methods, signature)
        {
            DirectInstance = Prove, EntryCandidates = methods,
            CandidateForms = entry.Forms,
            UnusedRegister = Ignored,
            NativeUnread = new(() => signature.InputPieces().Where(input => input.Value?.Transfer != Transfer.ResultBuffer)
                .Select(input => input.Piece.Register).Where(r => r.Bank is Bank.Gpr or Bank.Vec && Ignored(r)).ToHashSet()),
        };
    }

    private Entry Direct(ulong address)
    {
        if (direct.TryGetValue(address, out var known)) return known;
        var registered = facts.EntriesAt(address);
        var methods = facts.Registrations.BodyMethodsAt(address);
        var forms = methods.Select(m => (Method: m, Signature: abi.Machine(m, out var problem), Problem: problem)).ToArray();
        var common = forms.FirstOrDefault().Signature;
        if (common is not null && forms.Any(f => f.Signature is null || !SameShape(common, f.Signature))) common = null;
        var problem = forms.Length == 0 ? registered.Length > 0 ? "入口登记含非托管方法本体，无法证明调用身份"
            : facts.Code.RegionOf(address) == CodeRegion.Managed ? "未登记入口缺少托管方法身份"
            : facts.Helpers.At(address) is { Kind: not HelperKind.Unknown } helper ? $"已识别运行时操作 {helper}，本调用点的托管用途尚未绑定" : "目标不在托管代码区"
            : common is null ? forms.FirstOrDefault(f => f.Problem is not null).Problem ?? "目标地址的候选 ABI 不一致" : null;
        return direct[address] = new(forms, methods, common, problem);
    }

    /// <summary>直接调用目标的各候选及其机器签名（检查用）。</summary>
    public IEnumerable<(MethodRef Method, MachineSignature? Signature, string? Problem)> Candidates(ulong address) =>
        Direct(address).Forms;

    /// <summary>两个签名占用相同的机器位置并有相同的内存效果。</summary>
    internal static bool SameShape(MachineSignature a, MachineSignature b) =>
        a.Arguments.Length == b.Arguments.Length && a.Arguments.Zip(b.Arguments).All(p => SameShape(p.First, p.Second))
        && (a.Return is null) == (b.Return is null) && (a.Return is null || SameShape(a.Return, b.Return!))
        && a.MethodInfo == b.MethodInfo;

    internal static bool SameShape(MachineValue a, MachineValue b) => a.Index == b.Index && a.Transfer == b.Transfer && a.Size == b.Size
        && a.Access == b.Access && a.Pieces.AsSpan().SequenceEqual(b.Pieces);
}

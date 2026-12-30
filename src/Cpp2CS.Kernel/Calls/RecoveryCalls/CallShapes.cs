using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Recovery.Calls;

/// <summary>调用点的形状：可能的托管目标及其机器签名。运行时操作没有托管签名。</summary>
public sealed record CallShape(Call Call, IReadOnlyList<MethodRef> Candidates, MachineSignature? Signature)
{
    /// <summary>被调方机器码不读取的输入寄存器：原生代码对这些位置的 IL 实参没有约束。</summary>
    public IReadOnlySet<Storage> Unused { get; init; } = new HashSet<Storage>();
    /// <summary>目标没有注册入口，由 MethodInfo 实参指名：原生调用的是这个方法的本地副本，执行对照按方法体透明执行。</summary>
    public bool LocalCopy { get; init; }
    /// <summary>直接调用入口下每个注册候选及其各自的机器签名（代码折叠时各候选签名可不同）。</summary>
    internal IReadOnlyList<(MethodRef Method, MachineSignature? Signature, string? Problem)> CandidateForms { get; init; } = [];
    /// <summary>入口是否存在多个折叠候选。</summary>
    internal bool IsFolded { get; init; }
    /// <summary>入口存在多个折叠候选且彼此机器签名不一致，但至少有一个候选具有有效机器签名。</summary>
    internal bool HasMixedAbi => IsFolded && Signature is null && CandidateForms.Count > 1 && CandidateForms.Any(f => f.Signature is not null);
    /// <summary>各候选的机器签名不全相同：公共签名若有，来自这次调用指名的那一个。</summary>
    internal bool FormsDiffer => CandidateForms.Any(f => f.Signature is null || !CallShapes.SameShape(f.Signature, CandidateForms[0].Signature!));
    internal IReadOnlyList<MethodRef> EntryCandidates { get; init; } = Candidates;
    internal Func<MethodRef, MachineSignature?>? DirectInstance { get; init; }
    internal Func<Storage, bool>? UnusedRegister { get; init; }
    /// <summary>被调方机器码是否读取这个栈实参槽；没有核对过时为 null。</summary>
    internal Func<Storage, bool>? ReadsStack { get; init; }
    internal string? TargetProblem { get; init; }
    /// <summary>同址登记、因调用方引用不到它的程序集而不算候选的方法数。</summary>
    internal int Unreachable { get; init; }

    internal bool ProvesInstance(MethodRef instance) =>
        DirectInstance is { } prove
            ? (TargetProblem is null || HasMixedAbi)
                && Candidates.Any(c => c.Method == instance.Method)
                && prove(instance) is { } actual
                && (Signature is null || CallShapes.SameShape(Signature, actual))
            : TargetProblem is null && Signature is not null && Candidates.Contains(instance, NativeBindings.MethodInstances);

    /// <summary>经运行时分派的托管调用：按托管签名传参，以 callvirt 调用。</summary>
    public bool IsDispatch => Call.Op?.Kind is OpKind.CallVirtual or OpKind.CallInterface or OpKind.CallDelegate or OpKind.CallGenericVirtual or OpKind.InvokeVirtualGeneric or OpKind.InvokeConstrainedGeneric or OpKind.CallConstrained;
    public bool IsRuntime => Call.Op is not null && !IsDispatch
        && !(Call.Op.Kind is OpKind.CallMethodPointer or OpKind.InvokeGeneric && Candidates.Count == 1);
}

/// <summary>
/// 按事实解析调用目标。直接调用的地址可能被多个方法共用（相同代码折叠），候选与各自机器签名全部保留，由类型约束逐候选核对；
/// 候选的机器签名不一致时公共签名为 null，但保留 <see cref="CallShape.CandidateForms"/> 供逐候选筛选。
/// </summary>
public sealed class CallShapes(ProgramFacts facts, IManagedAbi abi, Func<ulong, Storage, bool> unused, Func<MethodRef, ulong>? registeredEntry = null,
    Func<ulong, Storage, bool>? readsStack = null)
{
    public ProgramFacts Facts => facts;
    public IManagedAbi Abi => abi;
    public CallingConvention Convention => abi.Convention;

    private sealed record DirectEntry(
        MethodRef[] Candidates,
        (MethodRef Method, MachineSignature? Signature, string? Problem)[] Forms,
        MachineSignature? Common,
        string? Problem,
        bool HasInternalCalls,
        bool IsFolded)
    {
        public int Unreachable { get; init; }
    }

    internal const string OutOfReach = CallBinding.OutOfReach;

    private readonly Dictionary<ulong, DirectEntry> direct = [];
    /// <summary>按调用方能提到的程序集筛过的入口。</summary>
    private readonly Dictionary<(ulong Address, string Origins), DirectEntry> reached = [];
    private MethodEntries? entries;
    private ManagedTypes? types;
    internal ManagedTypes Types => types ??= new(facts.Model, facts.Layouts);

    public CallShape Of(Call call) => Of(call, null);

    /// <param name="caller">调用所在的方法：同址登记的方法里，它的程序集引用不到的不是被调方。未知时全部保留。</param>
    public CallShape Of(Call call, MethodRef? caller)
    {
        if (call.Op is { Kind: OpKind.InvokeGeneric or OpKind.InvokeVirtualGeneric, Operand: MethodRef invoked })
            return new(call, [invoked], abi.Invoker(invoked));
        if (call.Op is { Kind: OpKind.InvokeConstrainedGeneric, Operand: ValueTuple<TypeRef, MethodRef> constrained })
            return new(call, [constrained.Item2], abi.ConstrainedInvoker(constrained.Item1, constrained.Item2));
        if (call.Op is { Kind: OpKind.CallConstrained, Operand: ValueTuple<TypeRef, MethodRef> direct })
            return new(call, [direct.Item2], abi.ConstrainedMachine(direct.Item1, direct.Item2));
        if (call.Resolved is { } resolved)
        {
            var sig = IsExtern(resolved) ? ExternMachine(abi, resolved, out _) : abi.Machine(resolved, out _);
            if (call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const directTarget })
            {
                var entry = Direct(directTarget.Value, caller);
                var ignored = UnusedRegisters(sig, directTarget.Value);
                return new(call, [resolved], sig)
                {
                    Unused = ignored,
                    EntryCandidates = entry.Candidates.Length > 0 ? entry.Candidates : [resolved],
                    CandidateForms = entry.Forms,
                    IsFolded = entry.IsFolded,
                    UnusedRegister = r => unused(directTarget.Value, r),
                };
            }
            return new(call, [resolved], sig);
        }
        if (call.Op is { Operand: MethodRef method } && call.Op.Kind is OpKind.CallGenericVirtual or OpKind.InvokeGeneric or OpKind.CallMethodPointer)
            return new(call, [method], abi.Machine(method, out _));
        if (call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
        {
            var entry = Direct(target.Value, caller);
            var candidates = entry.Candidates;
            var signature = entry.Common;
            // 几个内部调用登记了同一份实现时行为没有差别，名字按调用方访问得到的取：不可访问的那个在源码里写不出来。
            if (entry.HasInternalCalls && candidates.Length > 1 && caller is not null
                && candidates.Where(c => ManagedAccess.Method(Types, caller.Method.Owner, c, null)).ToArray() is { Length: > 0 } reachable && reachable.Length < candidates.Length)
            {
                // 签名不同只因访问不到的那几个时，留下的说明得了实参在哪。
                candidates = reachable;
                signature = Common([.. entry.Forms.Where(f => reachable.Contains(f.Method)).Select(f => f.Signature)]);
            }
            // 折叠的入口筛到只剩一个，也还是共享入口，仍按实例核对。
            if (candidates.Length <= 1 && !entry.IsFolded)
            {
                // 内部调用的原生实现没有隐藏 MethodInfo 尾参，不能按隐藏实参见证指名实例。
                var named = signature is null && !entry.HasInternalCalls ? Named(call) : null;
                if (named is var (instance, namedSignature)) (candidates, signature) = ([instance], namedSignature);
                return new(call, candidates, signature)
                {
                    Unused = UnusedRegisters(signature, target.Value),
                    LocalCopy = named is not null,
                    CandidateForms = entry.Forms,
                    EntryCandidates = candidates,
                    IsFolded = entry.IsFolded,
                    UnusedRegister = r => unused(target.Value, r),
                    TargetProblem = named is not null ? null : entry.Problem,
                    Unreachable = entry.Unreachable,
                };
            }

            MachineSignature? Prove(MethodRef instance)
            {
                var forms = entry.Forms.Where(f => f.Method.Method == instance.Method && f.Signature is not null).ToArray();
                if (forms.Length == 0) return null;
                var instanceSig = abi.Machine(instance, out _);
                if (instanceSig is null || !forms.Any(f => SameShape(f.Signature!, instanceSig))) return null;
                if (forms.Any(f => NativeBindings.MethodInstances.Equals(f.Method, instance))) return instanceSig;
                var implementation = registeredEntry is not null ? registeredEntry(instance)
                    : (entries ??= new MethodEntries(facts, Types)).Of(instance);
                return implementation == target.Value ? instanceSig : null;
            }

            // 同一定义的共享实例可能只有参数宽度不同，代码折叠的入口各候选的签名也可能不同。先用隐藏参数及注册入口核实实例，
            // 帧提升才能取得准确的间接访问范围。寄存器里的 MethodInfo 也可能是刚被当数据用过的残值：
            // 另一个候选的签名在寄存器上同样说得通时，这里不定，留给类型证据逐个核对。
            if (signature is null && !entry.HasInternalCalls && Named(call) is var (exact, _)
                && Prove(exact) is { } proven && !entry.Forms.Any(f => f.Method.Method != exact.Method && FitsRegisters(call, f.Signature, r => unused(target.Value, r))))
                signature = proven;

            return new(call, candidates, signature)
            {
                Unused = UnusedRegisters(signature, target.Value),
                CandidateForms = entry.Forms,
                EntryCandidates = entry.Candidates,
                // 同一定义的几个实例签名不同、又没有在寄存器里指名时，和代码折叠一样逐个候选核对。
                // 内部调用不这样做：没有实现的都指向同一个桩，无参的那个跟任何现场都相容，核对不出是哪一个。
                IsFolded = entry.IsFolded || signature is null && !entry.HasInternalCalls,
                DirectInstance = Prove,
                UnusedRegister = r => unused(target.Value, r),
                ReadsStack = readsStack is null ? null : slot => readsStack(target.Value, slot),
                TargetProblem = signature is null ? entry.Problem : null,
                Unreachable = entry.Unreachable,
            };
        }
        return new(call, [], null);
    }

    private HashSet<Storage> UnusedRegisters(MachineSignature? signature, ulong address) =>
        signature?.Arguments.SelectMany(a => a.Pieces).Select(p => p.Register)
            .Where(r => r.Bank is Bank.Gpr or Bank.Vec ? unused(address, r) : r.Bank == Bank.Stack && readsStack?.Invoke(address, r) == false).ToHashSet() ?? [];

    private DirectEntry Direct(ulong address, MethodRef? caller)
    {
        var entry = Direct(address);
        if (caller is null || ProgramModel.Origins(caller) is not { } origins) return entry;
        var key = (address, string.Join('|', origins));
        if (reached.TryGetValue(key, out var known)) return known;
        MethodRef[] kept = [.. entry.Candidates.Where(c => facts.Model.CanCall(origins, c.Method))];
        if (kept.Length == entry.Candidates.Length) return reached[key] = entry;
        var formed = Formed(kept, facts.InternalCalls.At(address), entry.IsFolded);
        return reached[key] = formed with
        {
            Unreachable = entry.Candidates.Length - kept.Length,
            Problem = kept.Length > 0 ? formed.Problem : "同址登记的方法都在调用方引用不到的程序集里",
        };
    }

    private DirectEntry Direct(ulong address)
    {
        if (direct.TryGetValue(address, out var known)) return known;
        var internalCalls = facts.InternalCalls.At(address);
        var candidates = facts.EntriesAt(address)
            .Where(e => e.Kind is EntryKind.Method or EntryKind.GenericMethod && e.Method is not null)
            .Select(e => e.Method!).Distinct().ToArray();
        var isFolded = candidates.Select(c => c.Method).Distinct().Count() > 1;
        if (candidates.Length == 0 && facts.AdjustorTargets.At(address) is { } adjusted) candidates = [adjusted.Method];
        // 未登记在方法指针表中的方法：事实层由调用证据推断出定义，实例取自见证。
        if (candidates.Length == 0 && facts.Unregistered.At(address) is { } inferred)
            candidates = inferred.Witnesses.Select(w => w.Instance).Distinct().DefaultIfEmpty(new MethodRef(inferred.Definition, [], [])).ToArray();
        // 内部调用的原生实现地址绑定到对应的 InternalCall 托管方法定义。
        if (candidates.Length == 0 && internalCalls.Length > 0)
            candidates = internalCalls.Select(m => new MethodRef(m, [], [])).ToArray();
        return direct[address] = Formed(candidates, internalCalls, isFolded);
    }

    private DirectEntry Formed(MethodRef[] candidates, MethodDef[] internalCalls, bool isFolded)
    {
        var internalSet = internalCalls.Length > 0 ? internalCalls.ToHashSet() : null;
        var forms = candidates.Select(c =>
        {
            var sig = internalSet?.Contains(c.Method) == true ? ExternMachine(abi, c, out var p) : abi.Machine(c, out p);
            return (Method: c, Signature: sig, Problem: p);
        }).ToArray();
        var common = Common([.. forms.Select(f => f.Signature)]);
        var problem = isFolded && forms.Length > 1 && common is null
            ? forms.FirstOrDefault(f => f.Problem is not null).Problem ?? "目标地址的候选 ABI 不一致"
            : null;
        return new(candidates, forms, common, problem, internalCalls.Length > 0, isFolded);
    }

    private static MachineSignature? Common(MachineSignature?[] forms) => forms is [{ } first, ..] && forms.All(f => f is not null && SameShape(f, first)) ? first : null;

    private static bool IsExtern(MethodRef method) =>
        (method.Method.ImplAttributes & System.Reflection.MethodImplAttributes.InternalCall) != 0
        || (method.Method.Attributes & System.Reflection.MethodAttributes.PinvokeImpl) != 0;

    /// <summary>内部调用与 P/Invoke 的原生实现不接受隐藏的 MethodInfo* 尾参：其余实参与返回位置与托管方法定义一致。</summary>
    internal static MachineSignature? ExternMachine(IManagedAbi abi, MethodRef method, out string? problem)
    {
        problem = null;
        if (abi.Classify(method, out problem) is not { } classified || abi.Machine(method, out problem) is not { } signature) return null;
        // 隐藏的 MethodInfo 已溢出到栈时，栈实参总长度按不含尾参重新计算。
        var stackSize = classified.MethodInfo is null
            ? abi.StackArguments(classified with { MethodInfo = new AbiPiece(abi.Convention.IntegerArguments[0], 64, 0) }).Size
            : signature.StackSize;
        return signature with { MethodInfo = null, StackSize = stackSize };
    }

    /// <summary>
    /// 共享泛型代码的调用传入确切实例的 MethodInfo：某个实参是方法实体，且该方法签名的 MethodInfo 正落在这个实参的寄存器上时，
    /// 它就是被调用的方法（共享实例未登记在入口表中时由此得到签名）。
    /// </summary>
    private (MethodRef, MachineSignature)? Named(Call call)
    {
        for (var i = 0; i < call.Arguments.Length && i < call.Sources.Length; i++)
            if (call.Arguments[i] is Symbol { Kind: SymbolKind.Method, Value: MethodRef method }
                && abi.Machine(method, out _) is { MethodInfo: { } info } signature && info.Register == call.Sources[i])
                return (method, signature);
        return null;
    }

    /// <summary>直接调用只给泛型实例传它自己的 MethodInfo，其余方法传空。</summary>
    internal static bool PassesOwnMethodInfo(MethodRef method) => method.TypeArguments.Count + method.MethodArguments.Count > 0;

    /// <summary>
    /// 只看寄存器，这次调用能否是签名为 signature 的方法：每个输入都有值；装着某个方法的 MethodInfo 的寄存器，
    /// 只有原生整数形参和被调方不读的位置才说得通。
    /// </summary>
    private static bool FitsRegisters(Call call, MachineSignature? signature, Func<Storage, bool> ignored)
    {
        if (signature is null) return false;
        foreach (var (value, piece) in signature.Inputs)
        {
            if (piece.Register.Bank is not (Bank.Gpr or Bank.Vec)) continue;
            var position = Array.IndexOf(call.Sources, piece.Register);
            if (position < 0 || position >= call.Arguments.Length) return false;
            if (call.Arguments[position] is Symbol { Kind: SymbolKind.Method } && !ignored(piece.Register)
                && (value is null || !(value.Type is PointerRef || ManagedTypes.IsNativePointer(value.Type)))) return false;
        }
        return true;
    }

    /// <summary>直接调用目标的各候选及其机器签名（检查用）。</summary>
    public IEnumerable<(MethodRef Method, MachineSignature? Signature, string? Problem)> Candidates(ulong address) =>
        Direct(address).Forms;

    internal static IEnumerable<Expr> ObservedInputs(Call call, MachineSignature? signature, Func<Storage, Expr, bool>? unusedRegister = null)
    {
        var offset = call.Arguments.Length - call.Sources.Length;
        if (signature is null || offset < 0)
        {
            for (var i = 0; i < call.Arguments.Length; i++)
            {
                if (i >= offset && unusedRegister?.Invoke(call.Sources[i - offset], call.Arguments[i]) == true) continue;
                yield return call.Arguments[i];
            }
            yield break;
        }
        // 经指针读取的单元，内容同样是被调方的输入。
        var inputs = signature.Inputs.Select(p => p.Piece.Register).Concat(call.Memory.Where(m => !m.Write).Select(m => m.Cell)).ToHashSet();
        for (var i = 0; i < call.Arguments.Length; i++)
        {
            if (i >= offset)
            {
                var reg = call.Sources[i - offset];
                if (call.Arguments[i] is Use && !inputs.Contains(reg)) continue;
                if (unusedRegister?.Invoke(reg, call.Arguments[i]) == true) continue;
            }
            yield return call.Arguments[i];
        }
    }

    /// <summary>两个签名占用相同的机器位置并有相同的内存效果。</summary>
    internal static bool SameShape(MachineSignature a, MachineSignature b) =>
        a.Arguments.Length == b.Arguments.Length && a.Arguments.Zip(b.Arguments).All(p => Same(p.First, p.Second))
        && (a.Return is null) == (b.Return is null) && (a.Return is null || Same(a.Return, b.Return!))
        && a.MethodInfo == b.MethodInfo;

    private static bool Same(MachineValue a, MachineValue b) => a.Index == b.Index && a.Transfer == b.Transfer && a.Size == b.Size
        && a.Access == b.Access && a.Pieces.AsSpan().SequenceEqual(b.Pieces);
}

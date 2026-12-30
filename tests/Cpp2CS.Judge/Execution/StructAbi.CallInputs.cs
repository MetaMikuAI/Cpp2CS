using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

internal sealed partial class StructAbi
{
    private readonly FunctionLifter inputLifter = new(index.Facts);
    private readonly Dictionary<MethodRef, (int[] Values, int[] References)> unusedInputs = new();
    private readonly Dictionary<ulong, HashSet<Storage>?> nativeInputReads = new();

    // 调用事件只规范化被调原生代码完全不读的寄存器输入（结构体要求所有片都不读）。
    // 证据来自未化简机器 SSA 和独立 ABI，不能取自恢复体；实参求值、调用及内存比较不变。
    // 缓存不读实参的参数下标，按 ObservableArguments 给出的实际槽位区间归零，
    // 避免按引用实参在调用事件中展开为（逻辑地址 + 内容叶子）多槽时槽数对不上而整体放弃。
    public ulong[] CallInputs(MethodRef method, ulong[] arguments, int[] argOffsets)
    {
        var unusedArgs = Unused(method).Values;
        if (unusedArgs.Length == 0) return arguments;
        if (argOffsets.Length == 0 || argOffsets[^1] != arguments.Length) return arguments;
        var observed = (ulong[])arguments.Clone();
        foreach (var argIndex in unusedArgs)
        {
            if ((uint)(argIndex + 1) >= (uint)argOffsets.Length) return arguments;
            for (var slot = argOffsets[argIndex]; slot < argOffsets[argIndex + 1]; slot++) observed[slot] = 0;
        }
        return observed;
    }

    /// <summary>
    /// 被调原生代码完全不读的按引用实参：调用方不必在那里放地址，两侧可以不同。这里只指出是哪几个，由调用事件另外记下两侧各给了什么，
    /// 不同时这一组输入不算完全一致。值类型实例方法的接收者不在其中。
    /// </summary>
    private int[] UnreadReferences(MethodRef method) => Unused(method).References;

    /// <summary>被测方法的机器码直接调用时没有给出的实参寄存器，按被调方的地址。</summary>
    private Dictionary<ulong, HashSet<Storage>> omitted = [];

    /// <summary>
    /// 换一个被测方法。寄存器被前一次调用破坏之后没有再写过，就是没有给这个实参：C++ 里实参总有值，编译器查过被调方、知道它不用这个形参才会省掉，
    /// 所以这也说明被调方不读它。只看被测方法自己的机器码。
    /// </summary>
    public void Examine(ulong entry)
    {
        omitted = assumed.ToDictionary(p => p.Key, p => p.Value.ToHashSet());
        if (inputLifter.Lift(entry) is not { Succeeded: true, Function: var function }) return;
        foreach (var call in function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
            if (call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const target })
                for (var i = 0; i < call.Sources.Length; i++)
                    if (call.Arguments[call.Arguments.Length - call.Sources.Length + i] is Unknown { Kind: UnknownKind.Clobbered })
                    {
                        if (!omitted.TryGetValue(target.Value, out var known)) omitted[target.Value] = known = [];
                        known.Add(call.Sources[i]);
                    }
    }

    /// <summary>自检用：当作被测方法调用 method 时没有给出这几个实参。</summary>
    public void Assume(MethodRef method, params int[] arguments) => assumed[method.Method.Address] = [.. arguments.SelectMany(i => Arguments(Signature(method))[i].Pieces).Select(p => p.Register)];
    private readonly Dictionary<ulong, HashSet<Storage>> assumed = [];

    private (int[] Values, int[] References) Unused(MethodRef method)
    {
        if (!unusedInputs.TryGetValue(method, out var unused)) unusedInputs.Add(method, unused = FindUnused());
        return omitted.TryGetValue(method.Method.Address, out var registers) ? Omitted() : unused;

        (int[] Values, int[] References) Omitted()
        {
            if (method.Method.Address == 0 || Overridable(method.Method) || method.Method.GenericParameters.Count + method.Method.Owner.GenericParameters.Count != 0 || Side.IsGenericInstance(method)) return unused;
            var (types, locations) = (ArgumentTypes(method), Arguments(Signature(method)));
            if (locations.Length != types.Length) return unused;
            var missing = Enumerable.Range(0, types.Length).Where(i => locations[i] is { StackOffset: null, Indirect: false, Pieces: { Length: > 0 } pieces } && pieces.All(p => registers!.Contains(p.Register))).ToArray();
            return ([.. unused.Values.Union(missing.Where(i => types[i] is not ByRefRef && index.Types.Kind(types[i]) is not TypeKind.Pointer))],
                [.. unused.References.Union(missing.Where(i => types[i] is ByRefRef))]);
        }

        (int[] Values, int[] References) FindUnused()
        {
            var definition = method.Method;
            if (definition.Address == 0 || Overridable(definition) || definition.GenericParameters.Count != 0
                || definition.Owner.GenericParameters.Count != 0 || Side.IsGenericInstance(method)) return ([], []);
            var types = ArgumentTypes(method);
            if (types.Any(t => index.Types.Kind(t) is not
                (TypeKind.Reference or TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Struct or TypeKind.Pointer))) return ([], []);
            var signature = Signature(method);
            var locations = Arguments(signature);
            if (locations.Length != types.Length) return ([], []);
            var reads = NativeInputReads(definition.Address);
            // 被调方有未解析的间接出口导致 NativeInputs.Reads 放弃时，
            // 对满足同样前置条件（非虚、非泛型）的被调逐寄存器用 NativeInputs.UnreadBeforeIndirectExit 判断。
            var lifted = reads is null ? LiftCallee(definition.Address) : null;
            if (reads is null && lifted is null) return ([], []);
            bool IsUnused(Storage register) => reads is not null
                ? !reads.Contains(register)
                : NativeInputs.UnreadBeforeIndirectExit(lifted!, register);
            // 空值类型的实例调用仍传入托管指针。只在完整的原生读取证明下忽略未用的接收者，
            // 保留构造器写回、显式指针和按引用参数（包括可能与接收者重叠的槽）。
            var emptyReceiver = reads is not null && definition is { IsStatic: false, Name: not ".ctor", Owner.IsValueType: true }
                && definition.Owner.Fields.All(field => field.IsStatic)
                && types is [ByRefRef, ..] && types.Skip(1).All(t => index.Types.Kind(t) != TypeKind.Pointer);
            var unread = locations.Select((location, i) => (location, i))
                .Where(p => p.location is { StackOffset: null, Indirect: false, Pieces: { Length: > 0 } pieces } && pieces.All(piece => IsUnused(piece.Register)))
                .Select(p => p.i).ToArray();
            return ([.. unread.Where(i => index.Types.Kind(types[i]) is not TypeKind.Pointer || i == 0 && emptyReceiver)],
                [.. unread.Where(i => types[i] is ByRefRef && i >= (definition.IsStatic ? 0 : 1))]);
        }
    }

    // 可重写方法（非 final 且所属类型未封闭）的入口不一定到达被调方法体；final 方法或封闭类型上的虚方法不会被覆盖。
    private static bool Overridable(MethodDef method) => method.IsOverridable;

    private LiftedFunction? LiftCallee(ulong entry)
    {
        var methods = index.Facts.EntriesAt(entry).Select(e => e.Method).OfType<MethodRef>().Distinct().ToArray();
        if (methods.Length == 0 || methods.Any(m => Overridable(m.Method) || m.Method.GenericParameters.Count != 0
            || m.Method.Owner.GenericParameters.Count != 0 || Side.IsGenericInstance(m)
            || m.Method.Address != entry && m.Method.Address != 0)) return null;
        var returned = methods.SelectMany(m => Signature(m).Return?.Pieces ?? []).Distinct()
            .Select(p => (Expr)new Read(p.Register, p.Width)).ToArray();
        return inputLifter.Lift(entry, returned.Length == 0 ? null : new Intrinsic("return", returned, 64), returnPieces: null, simplify: false, promoteFrameSlots: false);
    }

    // 固定目标的转传输入逐层核对原始 SSA；递归与未知身份均不能证明未用。
    private HashSet<Storage>? NativeInputReads(ulong entry)
    {
        if (nativeInputReads.TryGetValue(entry, out var cached)) return cached;
        nativeInputReads[entry] = null;
        if (LiftCallee(entry) is not { } lifted) return null;
        return nativeInputReads[entry] = NativeInputs.Reads(lifted, index.Facts.RuntimeLayout,
            (call, register) => call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
                && (index.Facts.IdleMethodInfo(target.Value) == register || NativeInputReads(target.Value) is { } inputs && !inputs.Contains(register)));
    }
}

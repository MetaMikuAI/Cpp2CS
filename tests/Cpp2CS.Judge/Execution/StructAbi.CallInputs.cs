using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

internal sealed partial class StructAbi
{
    private readonly FunctionLifter inputLifter = new(NativePlatformFactory.CreateLifter(index.Facts), index.Facts);
    private readonly Dictionary<MethodRef, int[]> unusedInputs = new();
    private readonly Dictionary<ulong, HashSet<Storage>?> nativeInputReads = new();

    // 调用事件只规范化被调原生代码完全不读的寄存器输入（结构体要求所有片都不读）。
    // 证据来自未化简机器 SSA 和独立 ABI，不能取自恢复体；实参求值、调用及内存比较不变。
    // K7 第 14 处：缓存不读实参的参数下标，按 ObservableArguments 给出的实际槽位区间归零，
    // 避免按引用实参在调用事件中展开为（逻辑地址 + 内容叶子）多槽时槽数对不上而整体放弃。
    public ulong[] CallInputs(MethodRef method, ulong[] arguments, int[] argOffsets)
    {
        if (!unusedInputs.TryGetValue(method, out var unusedArgs))
        {
            unusedArgs = FindUnused();
            unusedInputs.Add(method, unusedArgs);
        }
        if (unusedArgs.Length == 0) return arguments;
        if (argOffsets.Length == 0 || argOffsets[^1] != arguments.Length) return arguments;
        var observed = (ulong[])arguments.Clone();
        foreach (var argIndex in unusedArgs)
        {
            if ((uint)(argIndex + 1) >= (uint)argOffsets.Length) return arguments;
            for (var slot = argOffsets[argIndex]; slot < argOffsets[argIndex + 1]; slot++) observed[slot] = 0;
        }
        return observed;

        int[] FindUnused()
        {
            var definition = method.Method;
            if (definition.Address == 0 || Overridable(definition) || definition.GenericParameters.Count != 0
                || definition.Owner.GenericParameters.Count != 0 || Side.IsGenericInstance(method)) return [];
            var types = ArgumentTypes(method);
            if (types.Any(t => index.Types.Kind(t) is not
                (TypeKind.Reference or TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double or TypeKind.Struct or TypeKind.Pointer))) return [];
            var signature = Signature(method);
            var locations = Arguments(signature);
            if (locations.Length != types.Length) return [];
            var reads = NativeInputReads(definition.Address);
            // K7 第 6 处：被调方有未解析的间接出口导致 NativeInputs.Reads 放弃时，
            // 对满足同样前置条件（非虚、非泛型）的被调逐寄存器用 NativeInputs.UnreadBeforeIndirectExit 判断。
            var lifted = reads is null ? LiftCallee(definition.Address) : null;
            if (reads is null && lifted is null) return [];
            bool IsUnused(Storage register) => reads is not null
                ? !reads.Contains(register)
                : NativeInputs.UnreadBeforeIndirectExit(lifted!, register);
            // 空值类型的实例调用仍传入托管指针。只在完整的原生读取证明下忽略未用的接收者，
            // 保留构造器写回、显式指针和按引用参数（包括可能与接收者重叠的槽）。
            var emptyReceiver = reads is not null && definition is { IsStatic: false, Name: not ".ctor", Owner.IsValueType: true }
                && definition.Owner.Fields.All(field => field.IsStatic)
                && types is [ByRefRef, ..] && types.Skip(1).All(t => index.Types.Kind(t) != TypeKind.Pointer);
            return locations.Select((location, i) => (location, i))
                .Where(p => (index.Types.Kind(types[p.i]) is not TypeKind.Pointer || p.i == 0 && emptyReceiver)
                    && p.location is { StackOffset: null, Indirect: false, Pieces: { Length: > 0 } pieces }
                    && pieces.All(piece => IsUnused(piece.Register)))
                .Select(p => p.i).ToArray();
        }
    }

    // final 方法不能被重写（ECMA-335 II.15.4.2.2），入口的方法体就是调用到达的方法体；实现接口的方法通常是这种。
    private static bool Overridable(MethodDef method) => method.IsVirtual && (method.Attributes & System.Reflection.MethodAttributes.Final) == 0;

    private LiftedFunction? LiftCallee(ulong entry)
    {
        var methods = index.Facts.EntriesAt(entry).Select(e => e.Method).OfType<MethodRef>().Distinct().ToArray();
        if (methods.Length == 0 || methods.Any(m => Overridable(m.Method) || m.Method.GenericParameters.Count != 0
            || m.Method.Owner.GenericParameters.Count != 0 || Side.IsGenericInstance(m)
            || m.Method.Address != entry && m.Method.Address != 0)) return null;
        var returned = methods.SelectMany(m => Signature(m).Return?.Pieces ?? []).Distinct()
            .Select(p => (Expr)new Read(p.Register, p.Width)).ToArray();
        return inputLifter.Lift(entry, returned.Length == 0 ? null : new Intrinsic("return", returned, 64), simplify: false);
    }

    // 固定目标的转传输入逐层核对原始 SSA；递归与未知身份均不能证明未用。
    private HashSet<Storage>? NativeInputReads(ulong entry)
    {
        if (nativeInputReads.TryGetValue(entry, out var cached)) return cached;
        nativeInputReads[entry] = null;
        if (LiftCallee(entry) is not { } lifted) return null;
        return nativeInputReads[entry] = NativeInputs.Reads(lifted, index.Facts.ImageContract.RuntimeLayout,
            (call, register) => call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
                && NativeInputReads(target.Value) is { } inputs && !inputs.Contains(register));
    }
}

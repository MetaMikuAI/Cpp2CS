using Cpp2CS.Ir;
using Cpp2CS.Idioms;
using Cpp2CS.Machine.Flow;

using Cpp2CS.Facts;

namespace Cpp2CS.Kernel.Callees;

/// <summary>按恢复器实例缓存的原生输入证明；递归中的结果保持未知。</summary>
internal sealed class NativeCalleeFacts(ProgramFacts facts, bool recoverUnusedInputs)
{
    private readonly IManagedAbi abi = facts.Abi;
    private readonly Cpp2CS.Machine.Lifting.FunctionLifter inputLifter = new(facts);
    internal readonly Dictionary<ulong, HashSet<Storage>?> nativeInputs = new();
    private readonly Dictionary<ulong, HashSet<Storage>?> cyclicInputs = new();
    private Dictionary<ulong, HashSet<Storage>?>? evaluationInputs;
    private readonly List<ulong> activeInputs = [];
    private bool inputCycle;
    internal readonly Dictionary<ulong, bool> unusedResultBuffers = new();

    internal bool UnusedResultBuffer(ulong entry)
    {
        if (!unusedResultBuffers.TryGetValue(entry, out var unused))
        {
            var convention = inputLifter.Machine.Convention;
            // 未知签名保留全部可能的返回寄存器，x8 只承担间接返回地址，不是托管参数寄存器。
            var returned = convention.IntegerResults.Concat(convention.FloatResults)
                .Select(r => (Expr)new Read(r, r.Bank == Bank.Vec ? 128 : 64)).ToArray();
            var reads = Cpp2CS.Machine.Lifting.NativeInputs.Reads(inputLifter.Lift(entry, new Intrinsic("return", returned, 64), simplify: false), facts.RuntimeLayout);
            unused = convention.IndirectResult is { } buffer && reads is not null && !reads.Contains(buffer);
            unusedResultBuffers.Add(entry, unused);
        }
        return unused;
    }

    private readonly Dictionary<(ulong Entry, int Offset), bool> methodInfoInputs = new();

    /// <summary>函数把栈实参区中偏移 offset 处的输入当作 MethodInfo 使用。目标须是函数的入口，跳到别的函数中间时没有自己的实参。</summary>
    internal bool ConsumesMethodInfo(ulong entry, int offset, Cpp2CS.Machine.Storage.IFrameCallEffects effects)
    {
        if (methodInfoInputs.TryGetValue((entry, offset), out var consumed)) return consumed;
        return methodInfoInputs[(entry, offset)] = facts.Code.At(entry) is { } range && range.Start == entry && inputLifter.Lift(entry) is { Succeeded: true } lifted
            && Recovery.Calls.StackMethodInfo.Dereferences(lifted.Function, abi.Convention.IncomingStackArgumentOffset(abi.DataLayout) + offset, facts.RuntimeLayout, effects);
    }

    internal bool UnusedInput(ulong entry, Storage register)
    {
        var top = activeInputs.Count == 0;
        if (nativeInputs.TryGetValue(entry, out var reads)) return reads is not null && !reads.Contains(register);
        if (top && cyclicInputs.TryGetValue(entry, out reads)) return reads is not null && !reads.Contains(register);
        if (!top && evaluationInputs!.TryGetValue(entry, out reads)) return reads is not null && !reads.Contains(register);
        // 递归中的调用暂不证明未用；含环路的中间结果只在本次顶层求值内复用，不进入普通缓存。
        if (activeInputs.IndexOf(entry) >= 0)
        {
            inputCycle = true;
            return false;
        }
        var depth = activeInputs.Count;
        if (depth == 0) evaluationInputs = [];
        activeInputs.Add(entry);
        reads = ReadInputs(entry);
        activeInputs.RemoveAt(depth);
        evaluationInputs![entry] = reads;
        if (depth == 0)
        {
            if (inputCycle) cyclicInputs[entry] = reads;
            else nativeInputs[entry] = reads;
            evaluationInputs = null;
            inputCycle = false;
        }
        return reads is not null && !reads.Contains(register);
    }

    private HashSet<Storage>? ReadInputs(ulong entry)
    {
        var methods = facts.EntriesAt(entry).Select(e => e.Method).OfType<MethodRef>().ToArray();
        // 与执行对照的未读实参归零规则一致：只证明非虚、非泛型、非泛型实例的直接调用目标。
        if (methods.Length == 0 || !methods.All(m => m.Method.Address == entry && !Overridable(m.Method)
            && m.Method.GenericParameters.Count == 0 && m.Method.Owner.GenericParameters.Count == 0
            && m.TypeArguments.Count == 0 && m.MethodArguments.Count == 0)) return null;
        var signatures = methods.Select(m => abi.Classify(m, out _)).ToArray();
        if (signatures.Any(s => s is null)) return null;
        // 同地址的多个所有者取返回寄存器并集，不能把另一签名的返回输入误判为未用。
        var returned = signatures.SelectMany(s => s!.Return?.Pieces ?? []).Distinct()
            .Select(p => (Expr)new Read(p.Register, p.Width)).ToArray();
        var lifted = inputLifter.Lift(entry, returned.Length == 0 ? null : new Intrinsic("return", returned, 64), simplify: false);
        var delegates = recoverUnusedInputs ? DelegateCallNormalizer.InputReads(facts, lifted.Function) : [];
        var interfaceTails = InterfaceTailProof.Find(lifted.Function, call => call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target } && facts.Code.RegionOf(target.Value) != CodeRegion.Managed && facts.Helpers.At(target.Value)?.Kind == HelperKind.InterfaceLookup, facts.RuntimeLayout, abi.Convention);
        // 委托尾跳转沿用完整布局与 Invoke ABI 证明；原始字段读取仍参与入口依赖分析。
        return Cpp2CS.Machine.Lifting.NativeInputs.Reads(lifted, facts.RuntimeLayout,
            recoverUnusedInputs ? (call, input) => delegates.TryGetValue(call, out var used) ? !used.Contains(input)
                : call is { Op: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const target } && UnusedInput(target.Value, input) : null,
            call => delegates.ContainsKey(call) || interfaceTails.Contains(call));
    }

    private static bool Overridable(Cpp2CS.Model.MethodDef method) => method.IsOverridable;

    internal CallingConvention Convention => inputLifter.Machine.Convention;
}

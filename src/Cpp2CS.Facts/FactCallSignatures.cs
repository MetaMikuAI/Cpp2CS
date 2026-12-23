using Cpp2CS.Ir;
using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Facts;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>按事实层事实计算调用目标读取与写出的存储单元；结果由调用方的缓存持有。</summary>
internal static class FactCallSignatures
{
    internal static CallSignature? Resolve(ProgramFacts facts, ulong target) =>
        Resolve(facts.Base, facts.AdjustorTargets, facts.Unregistered, target);

    internal static CallSignature? Resolve(BaseFacts facts, ulong target) =>
        Resolve(facts, EmptyFactTables.Adjustors, EmptyFactTables.Unregistered, target);

    /// <summary>helper 的签名：导入函数按 C 库原型，写屏障按核实的实参序号，其余按 helper 原型；没有原型的退回保守约定。</summary>
    private static CallSignature? Helper(BaseFacts facts, RuntimeHelper helper)
    {
        var convention = facts.Abi.Convention;
        if (helper.Kind == HelperKind.Import)
            return NativeImports.Signature(helper.Detail, convention) ?? facts.Machine.PlatformImports.ImportSignature(helper.Detail ?? "", convention);
        if (helper.Kind == HelperKind.WriteBarrier)
            return helper.Barrier is { } barrier ? new(Array.ConvertAll(barrier.Arguments(convention), r => (CallInput)r), [], "helper") : convention.PrototypeSignature(HelperPrototypes.WriteBarrier);
        return (helper.Prototype ?? HelperPrototypes.Fixed(helper.Kind, helper.Detail, helper.ReturnsInitializedMetadata)) is { } prototype ? convention.PrototypeSignature(prototype) : null;
    }

    private static Storage[] ResultsOf(IManagedAbi abi, AbiSignature signature) =>
        signature.Return is { Passing: Passing.Indirect }
        && abi.Convention.ResultBufferReturnedInIntegerResult
        && abi.Convention.IntegerResults.Length > 0
            ? [abi.Convention.IntegerResults[0]]
            : signature.Results;

    private static CallSignature Managed(IManagedAbi abi, AbiSignature signature, string source)
    {
        var hidden = abi.MethodInfo(signature)?.Register;
        return new(abi.Inputs(signature), ResultsOf(abi, signature), source) { MethodInfo = hidden, MethodInfos = hidden is { } location ? [location] : [] };
    }

    // 内部调用的原生实现不接受隐藏的 MethodInfo* 尾参，其余实参与返回位置与托管方法定义一致。
    private static CallSignature? InternalCall(IManagedAbi abi, MethodDef[] methods)
    {
        CallSignature? common = null;
        foreach (var method in methods)
        {
            if (abi.Classify(new MethodRef(method, [], []), out _) is not { } classified) return null;
            var signature = new CallSignature(abi.Inputs(classified, withMethodInfo: false), ResultsOf(abi, classified), "internal-call");
            if (common is null) common = signature;
            else if (!common.Inputs.SequenceEqual(signature.Inputs) || !common.Results.SequenceEqual(signature.Results)) return null;
        }
        return common;
    }

    private static CallSignature? Resolve(BaseFacts facts, IAdjustorFacts adjustors, IUnregisteredFacts unregistered, ulong target)
    {
        var abi = facts.Abi;
        CallSignature? signature = null;
        if (adjustors.At(target) is { } adjusted && abi.Classify(adjusted.Method, out _) is { } adjustedSignature)
            signature = Managed(abi, adjustedSignature, "registered-adjustor-target");
        else if (unregistered.At(target) is { } identity)
            signature = Managed(abi, identity.Abi, "inferred-definition");
        else if (facts.InternalCalls.At(target) is { Length: > 0 } internalCalls && InternalCall(abi, internalCalls) is { } internalSignature)
            signature = internalSignature;
        else if (facts.Helpers.At(target) is { } helper) signature = Helper(facts, helper);
        else if (facts.EntriesAt(target).Length == 0 && facts.Code?.RegionOf(target) == CodeRegion.Runtime && facts.Helpers.InternalCall(target) is { Kind: not HelperKind.Unknown } inner)
            signature = Helper(facts, inner);
        else
        {
            var forms = new List<CallSignature>();
            foreach (var entry in facts.EntriesAt(target))
            {
                if (entry.Kind == EntryKind.Invoker)
                {
                    return abi.Convention.PrototypeSignature(HelperPrototypes.Invoker);
                }
                if (entry is { Method: { } method, Kind: EntryKind.Method or EntryKind.GenericMethod or EntryKind.AdjustorThunk or EntryKind.GenericAdjustorThunk }
                    && abi.Classify(method, out _) is { } classified)
                {
                    var form = Managed(abi, classified, "metadata");
                    if (!forms.Any(f => f.MethodInfo == form.MethodInfo && f.Inputs.AsSpan().SequenceEqual(form.Inputs) && f.Results.AsSpan().SequenceEqual(form.Results))) forms.Add(form);
                }
            }
            signature = Merge(forms);
        }
        return signature;
    }

    /// <summary>
    /// 机器码相同的方法共用一个地址，签名可以不同，实际调用哪一个要到调用点才能确定。读取与写出取各签名的并集，
    /// 只取其中一个会丢掉另一个方法的实参或返回值；放置 MethodInfo* 的位置不一致时不指定。
    /// 栈上只列各签名共有的实参：别的槽里可能是给上一次调用的实参，留给目标确定之后再取。
    /// </summary>
    internal static CallSignature? Merge(IReadOnlyList<CallSignature> forms)
    {
        if (forms.Count <= 1) return forms.FirstOrDefault();
        var inputs = forms.SelectMany(f => f.Inputs).GroupBy(i => i.Location, (location, same) => new CallInput(location, same.Max(i => i.Width))).ToArray();
        var settled = inputs.Where(i => i.Location.Bank != Bank.Stack || forms.All(f => f.Reads.Contains(i.Location))).ToArray();
        return new(settled, forms.SelectMany(f => f.Results).Distinct().ToArray(), forms[0].Source)
        {
            Complete = settled.Length == inputs.Length,
            MethodInfo = forms.All(f => f.MethodInfo == forms[0].MethodInfo) ? forms[0].MethodInfo : null,
            MethodInfos = forms.SelectMany(f => f.MethodInfos).Distinct().ToArray(),
        };
    }
}

using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Vocabulary;

namespace Cpp2CS.Kernel.Spine;

/// <summary>
/// 内建识别器集合：不属于模板目录，固定随内核主流程运行。
/// 包含直接托管调用绑定、标准 C/数学导入函数识别与通用路径拆分。
/// </summary>
internal static class BuiltinRecognizers
{
    public static IReadOnlyList<IRecognizer> CreateDefault(
        Func<CallSiteId, CallBinding?>? resolveDirectBinding = null,
        Func<IReadOnlyList<BlockId>>? findSplitCandidates = null) =>
    [
        new DirectCallRecognizer(resolveDirectBinding),
        new ImportCallRecognizer(),
        new PathSplittingRecognizer(findSplitCandidates),
    ];
}

/// <summary>
/// 内建识别器：直接托管调用绑定（设计图纸 6.6）。
/// 优先经词汇查询隐藏 MethodInfo 实体与单一非泛型候选；涉及泛型共享或代码折叠多候选时，
/// 经构造时显式传入的内核类型模型委托核对接收者与实参类型，不把词汇向下转型成内核实现。
/// </summary>
internal sealed class DirectCallRecognizer(Func<CallSiteId, CallBinding?>? resolveDirectBinding = null) : IRecognizer
{
    public string Id => "builtin.direct-call";
    public string Family => "Builtin";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null)
                continue;
            if (info.DirectCandidates.Count == 0)
                continue;

            MethodRef? chosen = null;
            string? evidence = null;

            // 1. 优先由隐藏 MethodInfo 实体直接指名实例（适用于多候选共享代码与泛型实例）
            if (info.HiddenMethodInfo is { } hiddenVal
                && vocabulary.Entity(hiddenVal) is { Kind: MetadataEntityKind.Method, IsSlotAddress: false, Method: { } exact }
                && info.DirectCandidates.Any(c => c.Method == exact.Method))
            {
                chosen = exact;
                evidence = "hidden-method-info";
            }
            // 2. 单一非泛型候选无需额外消歧
            else if (info.DirectCandidates is [var single]
                && single.TypeArguments.Count == 0 && single.MethodArguments.Count == 0)
            {
                chosen = single;
                evidence = "single-non-generic-candidate";
            }
            // 3. 泛型候选或代码折叠多候选由构造时传入的内核类型模型唯一确定
            else if (resolveDirectBinding?.Invoke(callId) is { Method: { } bound } binding)
            {
                chosen = bound;
                evidence = string.IsNullOrEmpty(binding.Reason) ? "type-model-binding" : binding.Reason;
            }

            if (chosen is null) continue;

            var site = SiteRef.From(callId);
            var credential = new FactCredential(
                Id,
                site,
                [site],
                [evidence!]);
            sink.Emit(new CallFact(
                callId,
                new ManagedCallIdentity(chosen, ManagedDispatchKind.Direct),
                new ManagedSignatureSpec(chosen, ManagedSignatureForm.Standard),
                info.DoesNotReturn,
                credential));
        }
    }
}

/// <summary>
/// 内建识别器：平台无关的标准 C 内存与数学导入函数（memcpy/memmove/memset/modf/sincosf 及 libm 数学函数）。
/// 仅使用标准 C / libm 原型，不含任何特定平台或 ABI 专有符号名。
/// </summary>
internal sealed class ImportCallRecognizer : IRecognizer
{
    public string Id => "builtin.import-call";
    public string Family => "Builtin";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        if (vocabulary is not VocabularyView view)
            return;

        foreach (var callId in vocabulary.Calls)
        {
            var info = vocabulary.Call(callId);
            if (!info.IsDirect || info.ResolvedOp is not null || info.ResolvedMethod is not null)
                continue;

            if (view.RawHelper(callId) is not { Kind: HelperKind.Import, Detail: { } symbol })
                continue;

            var spec = StandardImportSpec(symbol);
            if (spec is null) continue;

            var site = SiteRef.From(callId);
            var credential = new FactCredential(
                Id,
                site,
                [site],
                [$"import:{symbol}"]);
            sink.Emit(new CallFact(
                callId,
                new ExternalCallIdentity(ExternalCallKind.Import, symbol, new RuntimeOp(OpKind.Import, symbol)),
                spec,
                DoesNotReturn: false,
                credential));
        }
    }

    internal static CPrototypeSignatureSpec? StandardImportSpec(string symbol)
    {
        switch (symbol)
        {
            case "memcpy":
            case "memmove":
            case "memset":
                return new CPrototypeSignatureSpec(
                    [CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer],
                    CValueKind.IntegerOrPointer);
            case "modf":
                return new CPrototypeSignatureSpec(
                    [CValueKind.Float64, CValueKind.IntegerOrPointer],
                    CValueKind.Float64);
            case "sincosf":
                return new CPrototypeSignatureSpec(
                    [CValueKind.Float32, CValueKind.IntegerOrPointer, CValueKind.IntegerOrPointer],
                    null);
        }

        if (MathImportSignature.Find(symbol) is { } math)
        {
            var floatKind = math.Single ? CValueKind.Float32 : CValueKind.Float64;
            var parameters = new CValueKind[math.Parameters.Length];
            for (var i = 0; i < math.Parameters.Length; i++)
                parameters[i] = math.IsInteger(i) ? CValueKind.IntegerOrPointer : floatKind;
            return new CPrototypeSignatureSpec(parameters, floatKind);
        }

        return null;
    }
}

/// <summary>
/// 内建识别器：通用路径拆分。
/// 由只读路径拆分模型在副本分析快照上判定需要按入边拆分的合流块，经 <see cref="SplitFact"/> 交由应用器独立核对并改图。
/// </summary>
internal sealed class PathSplittingRecognizer(Func<IReadOnlyList<BlockId>>? findSplitCandidates = null) : IRecognizer
{
    public string Id => "builtin.path-split";
    public string Family => "Builtin";

    public void Recognize(IVocabulary vocabulary, IFactSink sink)
    {
        if (findSplitCandidates is null) return;
        foreach (var joinBlock in findSplitCandidates())
        {
            var site = SiteRef.From(joinBlock);
            var credential = new FactCredential(
                Id,
                site,
                [site],
                ["distinct-phi-singleton-or-view"]);
            sink.Emit(new SplitFact(joinBlock, [], null, credential));
        }
    }
}

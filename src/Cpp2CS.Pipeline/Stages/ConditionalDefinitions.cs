using Cpp2CS.Facts;
using Cpp2CS.Recovery;

namespace Cpp2CS.Pipeline;

/// <summary>
/// 泛型定义只写一份方法体，通常取自引用类型的实例。源码按 IsReferenceOrContainsReferences&lt;T&gt;() 分支时，值类型的实例少执行一段，
/// 折回到这些实例的调用与发布体对不上。这里用引用和值类型两份见证合成带这个条件的定义体。只在折回因此被拒时才做，每个定义做一次。
/// 登记的每个实例代入后都要与自己的原生代码恢复出的方法体写出相同的指令，做不到就保持单见证。
/// </summary>
/// <param name="instances">定义登记的全部实例。</param>
/// <param name="recover">恢复一个实例，整理成写出用的源码形态；open 为真时仍以类型形参表示。没有完整方法体时为 null。</param>
internal sealed class ConditionalDefinitions(ManagedTypes types, Func<MethodDef, IReadOnlyList<NativeMethodEntry>> instances, Func<NativeMethodEntry, bool, ManagedBody?> recover)
{
    private readonly HashSet<MethodDef> attempted = [];

    /// <summary>按条件合成的定义体；definition 是取自引用类型实例的发布体。</summary>
    public ManagedBody? Of(ManagedBody definition, BodyEmitter emitter)
    {
        var method = definition.Method.Method;
        if (!attempted.Add(method)) return null;
        var open = MethodRef.Open(method);
        var parameters = Arguments(open);
        if (parameters.Length == 0 || TypeConditions.Predicate(types) is null) return null;
        var registered = instances(method).Select(e => (Entry: e, Arguments: Arguments(e.Instance))).ToArray();
        ManagedBody? found = null;
        for (var i = 0; i < parameters.Length; i++)
        {
            var witnesses = registered.Select(r => (r.Entry, r.Arguments, Argument: r.Arguments[i], Holds: TypeConditions.Evaluate(r.Arguments[i], types))).ToArray();
            // 含引用的结构体也要有见证，否则分不出条件是“T 是引用类型”还是“T 是引用或含引用”。
            if (!witnesses.Any(w => w.Holds == true && !ManagedTypes.IsReferenceType(w.Argument))) continue;
            var others = i;
            var witness = witnesses.Where(w => w.Holds == false)
                .OrderByDescending(w => w.Arguments.Where((_, k) => k != others).All(ManagedTypes.IsReferenceType)).Select(w => w.Entry).FirstOrDefault();
            if (witness is null || recover(witness, true) is not { } plain || !SingleDifference.Holds(definition, plain, types)
                || TypeConditions.Merge(definition, plain, parameters[i], types) is not { } merged || emitter.Check([merged], EmissionPolicy.Recovered).Count > 0) continue;
            if (!registered.All(r => recover(r.Entry, false) is { } own
                && emitter.SameCode(InlinePublication.Direct(own), InlinePublication.Direct(TypeConditions.Specialize(ManagedTypeMap.Instantiate(merged, r.Entry.Instance, types), types))))) continue;
            // 换一个形参也解释得通时，不知道源码判断的是哪一个。
            if (found is not null) return null;
            found = merged;
        }
        return found;
    }

    private static TypeRef[] Arguments(MethodRef method) => [.. method.TypeArguments, .. method.MethodArguments];
}

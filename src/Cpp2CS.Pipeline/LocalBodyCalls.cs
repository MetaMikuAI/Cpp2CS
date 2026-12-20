using Cpp2CS.Facts;

namespace Cpp2CS.Pipeline;

/// <summary>IL2CPP 在调用方的翻译单元中保留的本地实现没有自己的托管登记入口。</summary>
internal sealed class LocalBodyCalls(Registrations registrations, ManagedTypes types,
    Func<ulong, ulong?> directTarget, Func<ulong, ulong?> jump)
{
    internal LocalBodyCalls(ProgramFacts facts, ManagedTypes types) : this(facts.Registrations, types,
        site => DirectTarget(facts, site), address => Jump(facts, address)) { }

    internal IEnumerable<MethodRef> Of(MethodRecoveryResult result)
    {
        if (result.Body is not { } body) yield break;
        foreach (var (site, method, added) in Origins(body, result.CallsBeforeSourceForm))
        {
            // 新合成的调用可能完全没有对应的原生调用。已有间接调用则不能据此断言目标在本地。
            var address = directTarget(site);
            if (address is null && !added) continue;
            if (!MethodEntries.IsRegisteredTarget(method, address.GetValueOrDefault(), types, registrations, jump))
                yield return method;
        }
    }

    private static IEnumerable<(ulong Site, MethodRef Method, bool Added)> Origins(ManagedBody body,
        IReadOnlyList<(ulong Site, MethodRef Method)>? original)
    {
        var calls = ManagedValues.BoundCalls(body);
        if (original is null) return calls.Select(c => (c.Site, c.Method, false));
        // 重组可以合并多条路径或移动调用。保留同一实例的全部来源，不能按调用次序配对。
        var before = original.Select(c => c.Method).ToHashSet(NativeBindings.MethodInstances);
        var after = calls.ToArray();
        var remaining = after.Select(c => c.Method).ToHashSet(NativeBindings.MethodInstances);
        return original.Where(c => remaining.Contains(c.Method)).Select(c => (c.Site, c.Method, false))
            .Concat(after.Where(c => !before.Contains(c.Method)).Select(c => (c.Site, c.Method, true)));
    }

    private static ulong? DirectTarget(ProgramFacts facts, ulong site)
    {
        var index = facts.Code.IndexOf(site);
        if (index < 0) return null;
        foreach (var reference in facts.Scan.Of(index))
            if (reference.Site == site && reference.Kind is RefKind.Call or RefKind.TailCall)
                return reference.Target;
        return null;
    }

    private static ulong? Jump(ProgramFacts facts, ulong address) =>
        facts.Code.At(address) is { Fragments.Length: 0 } code && code.Start == address
        && InternalCallImplementations.TrySingleJump(code, facts.Machine, out var target) ? target : null;
}

using Cpp2CS.Facts;

namespace Cpp2CS.Pipeline;

/// <summary>
/// K11 泛型定义跨实例核对与统一的 keep-going 异常记录，由 <see cref="RecoverySession"/> 与 <see cref="AccessorFoldContext"/> 共用。
/// </summary>
internal static class GenericInstanceCheck
{
    public static MethodRecoveryResult RecoverOne(RecoveryTarget target, IMethodRecovery recovery, bool keepGoing)
    {
        if (!keepGoing) return target.Recover(recovery);
        try { return target.Recover(recovery); }
        catch (Exception ex) { return Crash(target.Method, target.Entry, ex); }
    }

    public static MethodRecoveryResult RecoverDefinition(MethodDef definition, IMethodRecovery recovery, bool keepGoing)
    {
        if (!keepGoing) return recovery.RecoverDefinition(definition);
        try { return recovery.RecoverDefinition(definition); }
        catch (Exception ex) { return Crash(MethodRef.Open(definition), 0, ex); }
    }

    private static MethodRecoveryResult Crash(MethodRef method, ulong entry, Exception ex) =>
        new(method, entry, null,
            [new RecoveryHole(entry, $"内部异常 {ex.GetType().Name}: {ex.Message}") { Code = "recovery.Crash" }]);

    public static Dictionary<MethodDef, NativeMethodEntry[]> BuildEntriesByDef(ProgramFacts facts, IReadOnlySet<MethodDef>? filter = null) =>
        facts.Registrations.Entries
            .Where(e => e is { Kind: EntryKind.GenericMethod, Body: { } inst } && e.Address != 0
                && (filter is null || filter.Contains(inst.Method)))
            .GroupBy(e => e.Body!.Method)
            .ToDictionary(
                g => g.Key,
                g => g.GroupBy(e => e.Address)
                    .OrderBy(a => a.Key)
                    .Select(a => MethodEntries.SelectDefinition(a.Select(e => new NativeMethodEntry(e.Body!, e.Address))))
                    .ToArray());

    /// <summary>
    /// 按 K11 核对一个已可写出的泛型定义见证与注册表里同一定义、原生入口不同的其余实例。
    /// 不一致或值类型见证且其余实例未核对时置 Body=null 并附 K11 洞；否则保留 Body 并记录未核对实例数。
    /// </summary>
    public static MethodRecoveryResult Verify(
        MethodRecoveryResult witness,
        IReadOnlyDictionary<MethodDef, NativeMethodEntry[]> entriesByDef,
        BodyEmitter witnessEmitter,
        BodyEmitter checkEmitter,
        Func<NativeMethodEntry, MethodRecoveryResult> recoverOther,
        out int checkedCount)
    {
        checkedCount = 0;
        var def = witness.Method.Method;
        if (witness.Body is null || (def.GenericParameters.Count == 0 && def.Owner.GenericParameters.Count == 0))
            return witness;
        if (!entriesByDef.TryGetValue(def, out var entries))
            return witness;
        var others = entries.Where(e => e.Address != witness.Entry).ToArray();
        if (others.Length == 0)
            return witness;

        var witnessFp = witnessEmitter.Fingerprint(witness.Body, EmissionPolicy.Recovered);
        var witnessEntry = entries.FirstOrDefault(e => e.Address == witness.Entry);
        var hasReferenceSharedWitness = MethodEntries.IsReferenceSharedWitness(witnessEntry?.Instance ?? witness.Method);
        var diffs = new List<string>();
        var uncheckedCount = 0;

        foreach (var other in others)
        {
            checkedCount++;
            var otherResult = recoverOther(other);
            if (otherResult.Body is not { } otherBody
                || checkEmitter.CheckEach([otherBody], EmissionPolicy.Recovered).Count > 0)
            {
                uncheckedCount++;
                continue;
            }
            if (MethodEntries.IsReferenceSharedWitness(other.Instance))
                hasReferenceSharedWitness = true;
            var otherFp = checkEmitter.Fingerprint(otherBody, EmissionPolicy.Recovered);
            if (!otherFp.AsSpan().SequenceEqual(witnessFp))
                diffs.Add($"{other.Instance} @ 0x{other.Address:x}");
        }

        if (diffs.Count > 0)
        {
            return witness with
            {
                Body = null,
                Holes = RecoveryHole.Collect([
                    .. witness.Holes,
                    new RecoveryHole(witness.Entry, $"各实例的方法体不同：{string.Join("；", diffs)}") { Code = "recovery.GenericInstanceMismatch" },
                ]),
                CheckedOtherInstances = others.Length,
                UncheckedInstances = uncheckedCount,
            };
        }

        if (uncheckedCount > 0 && !hasReferenceSharedWitness)
        {
            return witness with
            {
                Body = null,
                Holes = RecoveryHole.Collect([
                    .. witness.Holes,
                    new RecoveryHole(witness.Entry, "见证是值类型实例，其余实例未核对") { Code = "recovery.GenericValueWitnessUnchecked" },
                ]),
                CheckedOtherInstances = others.Length,
                UncheckedInstances = uncheckedCount,
            };
        }

        return witness with
        {
            CheckedOtherInstances = others.Length,
            UncheckedInstances = uncheckedCount,
        };
    }
}

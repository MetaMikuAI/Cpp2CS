using System.Collections.Concurrent;
using System.Diagnostics;
using Cpp2CS.Kernel.Models;
using Cpp2CS.Kernel.Spine;
using Cpp2CS.Kernel.Vocabulary;

namespace Cpp2CS.Kernel.Lowering;

public enum RecoveryMode : byte { Definition, Instance }

/// <summary>单个方法恢复缓存的键（按托管方法实例与原生布局绑定区分）。</summary>
public sealed record MethodRequest(MethodRef Method, ulong Entry, RecoveryMode Mode = RecoveryMode.Definition)
{
    public string NativeIdentity => NativeBindings.Key(Method);
    public bool Equals(MethodRequest? other) => other is not null && Entry == other.Entry && Mode == other.Mode
        && NativeBindings.MethodInstances.Equals(Method, other.Method);
    public override int GetHashCode() => HashCode.Combine(NativeBindings.MethodInstances.GetHashCode(Method), Entry, Mode);
}

/// <summary>
/// 新内核的方法恢复入口：提升 → 求精循环（<see cref="KernelEngine"/>）→ 效果分析 → 机械下降（<see cref="BodyBuilder"/>）→ 局部合并（<see cref="LocalCoalescing"/> + <see cref="LeafCopies"/>）。
/// 实例不是线程安全的，并行恢复时每个线程各创建一个实例，共享 <paramref name="finished"/> 缓存。
/// </summary>
public sealed class KernelMethodRecovery
{
    private readonly ProgramFacts facts;
    private readonly ManagedTypes types;
    private readonly KernelEngine engine;
    private readonly ConcurrentDictionary<MethodRequest, MethodRecoveryResult> finished;
    private readonly Dictionary<MethodRequest, MethodRecoveryResult?> summaries = [];
    private int cuts;
    private MethodEntries? entries;

    public KernelMethodRecovery(
        IInstructionLifter machine,
        ProgramFacts facts,
        ManagedTypes types,
        IManagedAbi abi,
        IEnumerable<IRecognizer>? catalogRecognizers = null,
        IReadOnlySet<string>? platformTags = null,
        ConcurrentDictionary<MethodRequest, MethodRecoveryResult>? finished = null)
    {
        this.facts = facts;
        this.types = types;
        this.finished = finished ?? [];
        engine = new KernelEngine(machine, facts, types, abi, catalogRecognizers, platformTags);
    }

    public ProgramFacts Facts => facts;
    public ManagedTypes Types => types;

    public MethodRecoveryResult Recover(MethodRef method, ulong entry) => Reused(method, entry);
    public MethodRecoveryResult RecoverInstance(MethodRef method, ulong entry) => Reused(method, entry);
    public MethodRecoveryResult RecoverShared(MethodRef instance, ulong entry) => Reused(types.BindShared(instance, entry), entry);

    public MethodRecoveryResult RecoverDefinition(MethodDef definition)
    {
        entries ??= new MethodEntries(facts, types);
        if (entries.ForDefinition(definition) is not { } target)
            return new(MethodRef.Open(definition), 0, null, [new(0, "依赖 定义没有原生见证")]);
        var shared = definition.GenericParameters.Count > 0 || definition.Owner.GenericParameters.Count > 0;
        return shared ? RecoverShared(target.Instance, target.Address) : RecoverInstance(target.Instance, target.Address);
    }

    public MethodRecoveryResult? Summary(MethodRef method)
    {
        entries ??= new MethodEntries(facts, types);
        var entry = entries.Of(method);
        if (entry == 0) return null;
        var request = new MethodRequest(method, entry, RecoveryMode.Instance);
        if (summaries.TryGetValue(request, out var local))
        {
            cuts++;
            return local;
        }
        if (finished.TryGetValue(request, out var known)) return known;
        summaries[request] = null;
        var before = cuts;
        var result = Reused(method, entry);
        if (cuts == before) summaries.Remove(request);
        else summaries[request] = result;
        return result;
    }

    private MethodRecoveryResult Reused(MethodRef method, ulong entry)
    {
        var request = new MethodRequest(method, entry, RecoveryMode.Instance);
        if (finished.TryGetValue(request, out var known)) return known;
        var before = cuts;
        var result = Declaration(method, entry) ?? Run(method, entry);
        if (cuts == before) finished.TryAdd(request, result);
        return result;
    }

    private static MethodRecoveryResult? Declaration(MethodRef method, ulong entry) =>
        DelegateFacts.IsRuntimeMethod(method.Method)
            ? new(method, entry, null, []) { Declaration = RuntimeDeclarationKind.Delegate }
            : null;

    private MethodRecoveryResult Run(MethodRef method, ulong entry)
    {
        var clock = Stopwatch.StartNew();
        var spine = engine.Run(method, entry);
        var spineMs = clock.Elapsed.TotalMilliseconds;

        var ruleTraces = spine.Decisions.Select(ToRuleTrace).ToArray();
        var rejections = spine.Decisions
            .Where(d => d.Status is RuleDecisionStatus.Rejected or RuleDecisionStatus.Conflict)
            .Select(d => new RuleRejection(d.CatalogId, d.Address, d.Reason ?? d.Status.ToString()))
            .ToArray();
        var analyses = new List<AnalysisStep>
        {
            new("spine.refinement", 0, spine.Rounds, 0, spine.Decisions.Count(d => d.Status == RuleDecisionStatus.Applied), Math.Round(spineMs, 3)),
        };

        var spineHoles = spine.Holes.Select(h => new RecoveryHole(h.Address, h.Reason)
        {
            Code = h.Category switch
            {
                HoleCategory.MissingFrontend => "recovery.Lift",
                HoleCategory.MissingCallIdentity => "recovery.CallTargets",
                HoleCategory.MissingLocation => "recovery.ReadLocation",
                HoleCategory.MissingTemplate => "recovery.RuntimeOperation",
                _ => h.Rule is not null ? $"recovery.{h.Rule}" : RecoveryHole.Unclassified,
            },
        }).ToList();

        if (!spine.Succeeded || spine.Analysis is null || spine.Types is null || spine.Snapshot is null)
        {
            if (spineHoles.Count == 0 && spine.Failure is { } fail)
                spineHoles.Add(fail.ToHole());
            var collected = RecoveryHole.Collect(spineHoles);
            return new MethodRecoveryResult(spine.Method, entry, null, collected)
            {
                Rules = ruleTraces,
                Rejections = rejections,
                Analyses = analyses,
            };
        }

        var lowerStart = clock.Elapsed.TotalMilliseconds;
        var lowered = BodyBuilder.Build(
            spine.Analysis,
            spine.Types,
            spine.Snapshot.TypeUses,
            new InlineEvidence(types, spine.Method),
            NullInlineProof.Instance,
            spine.AmbiguousFoldedCalls);
        analyses.Add(new("lowering", spine.Rounds, spine.Rounds, 0, lowered.Holes.Count, Math.Round(clock.Elapsed.TotalMilliseconds - lowerStart, 3)));

        var allHoles = RecoveryHole.Collect(spineHoles.Concat(lowered.Holes));
        ManagedBody? processed = null;
        if (lowered.Body is { } rawBody)
        {
            processed = LeafCopies.Run(LocalCoalescing.Run(rawBody), types);
        }

        if (allHoles.Length == 0 && processed is not null)
        {
            return new MethodRecoveryResult(spine.Method, entry, processed, [])
            {
                Rules = ruleTraces,
                Rejections = rejections,
                Calls = lowered.Calls,
                Analyses = analyses,
                HasAmbiguousFoldedCall = lowered.HasAmbiguousFoldedCall,
            };
        }

        return new MethodRecoveryResult(spine.Method, entry, null, allHoles)
        {
            Partial = processed,
            Rules = ruleTraces,
            Rejections = rejections,
            Calls = lowered.Calls,
            Analyses = analyses,
            HasAmbiguousFoldedCall = lowered.HasAmbiguousFoldedCall,
        };
    }

    private static RuleTrace ToRuleTrace(RuleDecision d)
    {
        var status = d.Status switch
        {
            RuleDecisionStatus.Applied => RewriteStatus.Applied,
            RuleDecisionStatus.Conflict => RewriteStatus.Conflict,
            RuleDecisionStatus.Rejected => RewriteStatus.Blocked,
            _ => RewriteStatus.NoMatch,
        };
        var detail = d.Reason is null ? $"round={d.Round} {d.FactKind}@{d.Site}" : $"round={d.Round} {d.FactKind}@{d.Site}: {d.Reason}";
        var evidence = new RuleEvidence(d.CatalogId, [d.Address], d.CheckedConditions);
        return new RuleTrace(d.CatalogId, d.Address, status, d.Status.ToString(), detail, evidence);
    }
}

using System.Collections.Concurrent;
using System.Collections.Frozen;

namespace Cpp2CS.Facts;

/// <summary>运行时 helper 身份汇总：由一个或多个 <see cref="IHelperIdentityProvider"/> 按优先级合并。</summary>
public sealed class HelperDirectory : IHelperDirectory
{
    public static readonly HelperDirectory Empty = new(FrozenDictionary<ulong, RuntimeHelper>.Empty);

    private readonly IHelperIdentityProvider[] providers;
    private readonly ConcurrentDictionary<ulong, RuntimeHelper> internalCalls = new();

    public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers { get; }

    public HelperDirectory(IReadOnlyDictionary<ulong, RuntimeHelper> helpers) : this(helpers, []) { }

    private HelperDirectory(IReadOnlyDictionary<ulong, RuntimeHelper> helpers, IHelperIdentityProvider[] providers)
    {
        this.providers = providers;
        Helpers = helpers as FrozenDictionary<ulong, RuntimeHelper> ?? helpers.ToFrozenDictionary();
    }

    public RuntimeHelper? At(ulong address) => Helpers.GetValueOrDefault(address);

    public RuntimeHelper? FrozenAt(ulong address) => Helpers.GetValueOrDefault(address);

    public RuntimeHelper? InternalCall(ulong address)
    {
        if (internalCalls.TryGetValue(address, out var cached)) return cached;
        var result = ResolveInternalCall(address);
        if (result is not null) internalCalls.TryAdd(address, result);
        return result;
    }

    public bool IsNotificationOnlyBarrier(ulong address)
    {
        if (Helpers.TryGetValue(address, out var known) && known.Barrier is { } barrier)
            return barrier.StoredValue is null;
        foreach (var provider in providers)
            if (provider is IHelperDirectory directory && directory.IsNotificationOnlyBarrier(address))
                return true;
        return false;
    }

    private RuntimeHelper? ResolveInternalCall(ulong address)
    {
        if (Helpers.TryGetValue(address, out var known) && known.Kind != HelperKind.Unknown)
            return known;
        RuntimeHelper? fallback = null;
        foreach (var provider in providers)
        {
            if (provider is not IHelperDirectory directory) continue;
            var helper = directory.InternalCall(address);
            if (helper is null) continue;
            if (helper.Kind != HelperKind.Unknown) return helper;
            fallback ??= helper;
        }
        return fallback ?? Helpers.GetValueOrDefault(address);
    }

    /// <summary>给原目录里没有身份的地址补上身份，其余查询不变。</summary>
    internal static IHelperDirectory Named(IHelperDirectory directory, IReadOnlyCollection<RuntimeHelper> named)
    {
        if (named.Count == 0) return directory;
        var helpers = directory.Helpers.ToDictionary(p => p.Key, p => p.Value);
        foreach (var helper in named) helpers[helper.Address] = helper;
        return new HelperDirectory(helpers, directory switch { HelperDirectory merged => merged.providers, IHelperIdentityProvider provider => [provider], _ => [] });
    }

    public static HelperDirectory Build(IHelperIdentityProvider provider, IReadOnlyDictionary<ulong, int> callSites) =>
        Merge(callSites, provider);

    /// <summary>依次调用各提供者并按优先级合并：前面提供者的结果不是 Unknown 时优先，否则回退到下一个。</summary>
    public static HelperDirectory Merge(IReadOnlyDictionary<ulong, int> callSites, params IHelperIdentityProvider[] providers)
    {
        var results = new IReadOnlyDictionary<ulong, RuntimeHelper>[providers.Length];
        for (var i = 0; i < providers.Length; i++)
            results[i] = providers[i].Identify(callSites);
        var merged = new Dictionary<ulong, RuntimeHelper>(callSites.Count);
        foreach (var (address, sites) in callSites)
        {
            RuntimeHelper? chosen = null;
            for (var i = 0; i < results.Length && chosen is null; i++)
                if (results[i].TryGetValue(address, out var helper) && helper.Kind != HelperKind.Unknown)
                    chosen = helper;
            for (var i = results.Length - 1; i >= 0 && chosen is null; i--)
                if (results[i].TryGetValue(address, out var helper))
                    chosen = helper;
            merged[address] = chosen ?? new RuntimeHelper(address, HelperKind.Unknown, null, "没有可用证据", sites);
        }
        return new HelperDirectory(merged, providers);
    }
}

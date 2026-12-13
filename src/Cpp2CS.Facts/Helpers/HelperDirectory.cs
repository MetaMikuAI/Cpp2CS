using System.Collections.Frozen;

namespace Cpp2CS.Facts;

/// <summary>运行时 helper 身份汇总：由一个或多个 <see cref="IHelperIdentityProvider"/>（符号、指纹或语义）提供。</summary>
public sealed class HelperDirectory(IReadOnlyDictionary<ulong, RuntimeHelper> helpers) : IHelperDirectory
{
    public static readonly HelperDirectory Empty = new(FrozenDictionary<ulong, RuntimeHelper>.Empty);

    public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers { get; } =
        helpers as FrozenDictionary<ulong, RuntimeHelper> ?? helpers.ToFrozenDictionary();

    public RuntimeHelper? At(ulong address) => Helpers.GetValueOrDefault(address);

    public static HelperDirectory Build(IHelperIdentityProvider provider, IReadOnlyDictionary<ulong, int> callSites) =>
        new(provider.Identify(callSites));
}

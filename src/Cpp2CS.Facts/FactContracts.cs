namespace Cpp2CS.Facts;

/// <summary>
/// 未注册入口的定义身份；实例见证不是该地址的统一 MethodRef。
/// Abi 的类型字段来自一个正见证，只查询其共同传递形态；调用的具体类型必须从该调用的 MethodRef 取得。
/// </summary>
public sealed record UnregisteredMethod(ulong Address, MethodDef Definition, AbiSignature Abi,
    IReadOnlyList<MethodWitness> Witnesses, IReadOnlyList<ulong> ShapeMatches, IReadOnlyList<CodeEntry> Adjustors);
public sealed record MethodWitness(ulong Caller, ulong Site, MethodRef Instance);
public sealed record OwnerDecision(ulong Address, string Reason, int Sites, int Witnesses, int Instances, int? Definition);

/// <summary>注册的非泛型值类型调整桩经精确跳转指明的方法体；身份来自注册表。</summary>
public sealed record AdjustorTarget(ulong Address, MethodRef Method, IReadOnlyList<CodeEntry> Thunks);

public interface IUnregisteredFacts
{
    IReadOnlyCollection<UnregisteredMethod> All { get; }
    IReadOnlyList<OwnerDecision> Decisions { get; }
    UnregisteredMethod? At(ulong address);
}

public interface IAdjustorFacts
{
    IReadOnlyCollection<AdjustorTarget> All { get; }
    AdjustorTarget? At(ulong address);
}

/// <summary>内核派生事实的构建入口：未注册入口身份与注册调整桩目标。</summary>
public interface IDerivedFactsBuilder
{
    IUnregisteredFacts BuildUnregistered(BaseFacts basis, Action<string>? log);
    IAdjustorFacts BuildAdjustors(BaseFacts basis);
}

internal static class EmptyFactTables
{
    private sealed class NoUnregistered : IUnregisteredFacts
    {
        public IReadOnlyCollection<UnregisteredMethod> All => [];
        public IReadOnlyList<OwnerDecision> Decisions => [];
        public UnregisteredMethod? At(ulong address) => null;
    }

    private sealed class NoAdjustors : IAdjustorFacts
    {
        public IReadOnlyCollection<AdjustorTarget> All => [];
        public AdjustorTarget? At(ulong address) => null;
    }

    public static IUnregisteredFacts Unregistered { get; } = new NoUnregistered();
    public static IAdjustorFacts Adjustors { get; } = new NoAdjustors();
}

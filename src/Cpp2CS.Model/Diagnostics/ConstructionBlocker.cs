namespace Cpp2CS.Diagnostics;

public enum ConstructionBlockerKind { Operation, EarlyUse, Path, ExceptionContext }

/// <summary>分配与构造无法合并的证据。Address 是阻塞语句或路径上的基本块入口，纯路径问题可没有操作。</summary>
public sealed record ConstructionBlocker(ConstructionBlockerKind Kind, ulong Address, string? Operation, string Reason)
{
    public const string Code = "recovery.ConstructionOrder";
}

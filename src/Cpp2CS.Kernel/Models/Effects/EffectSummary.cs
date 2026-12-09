using Cpp2CS.Ir;

namespace Cpp2CS.Kernel.Models.Effects;

[Flags]
public enum EffectKind { None = 0, Read = 1, Write = 2, Capture = 4, Allocate = 8, Initialize = 16, Acquire = 32, Release = 64, Order = Acquire | Release, Atomic = 128 }

[Flags]
public enum ExceptionEffect { None = 0, NullReference = 1, Bounds = 2, Other = 4, Any = NullReference | Bounds | Other }

public enum MemoryKind { Local, Instance, Static, Element, Reference, Metadata, Unknown }

/// <summary>可观察效果的保守上界；未知操作不能当作纯操作。读取、抛出与写入分别记录。</summary>
public readonly record struct EffectSummary(EffectKind Kinds, ExceptionEffect Exceptions = ExceptionEffect.None)
{
    public static EffectSummary None => default;
    public static EffectSummary Initialization => new(EffectKind.Initialize, ExceptionEffect.Any);
    /// <summary>类布局与元数据槽的冷路径可分配，并在同步后发布已填充的元数据。</summary>
    public static EffectSummary MetadataInitialization => Initialization | new EffectSummary(EffectKind.Read | EffectKind.Write | EffectKind.Allocate | EffectKind.Order | EffectKind.Atomic);
    public static EffectSummary Unknown => new(EffectKind.Read | EffectKind.Write | EffectKind.Capture
        | EffectKind.Allocate | EffectKind.Initialize | EffectKind.Order | EffectKind.Atomic, ExceptionEffect.Any);
    public bool MayThrow => Exceptions != ExceptionEffect.None;
    public bool InvalidatesMemory => (Kinds & (EffectKind.Write | EffectKind.Capture | EffectKind.Initialize | EffectKind.Order | EffectKind.Atomic)) != 0;
    public bool CanDiscard => !MayThrow && (Kinds & ~EffectKind.Read) == 0;
    public bool CanDuplicate => CanDiscard && (Kinds & EffectKind.Read) == 0;
    public static EffectSummary operator |(EffectSummary a, EffectSummary b) => new(a.Kinds | b.Kinds, a.Exceptions | b.Exceptions);

    internal static EffectKind MemoryOrdering(MemoryOrder order) => order switch
    {
        MemoryOrder.AcquireRCsc or MemoryOrder.AcquireRCpc => EffectKind.Atomic | EffectKind.Acquire,
        MemoryOrder.Release => EffectKind.Atomic | EffectKind.Release,
        MemoryOrder.RelaxedAtomic => EffectKind.Atomic,
        _ => EffectKind.None,
    };

    public static EffectSummary Binary(BinOp op) => op is BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem
        ? new(EffectKind.None, ExceptionEffect.Other) : None;

    public static EffectSummary Access(MemoryKind kind, bool write = false, bool nonNull = false) => new(
        (write ? EffectKind.Write : EffectKind.Read) | (kind == MemoryKind.Static ? EffectKind.Initialize : EffectKind.None),
        kind switch
        {
            MemoryKind.Local or MemoryKind.Metadata => ExceptionEffect.None,
            MemoryKind.Instance => nonNull ? ExceptionEffect.None : ExceptionEffect.NullReference,
            MemoryKind.Element => ExceptionEffect.Bounds | (nonNull ? ExceptionEffect.None : ExceptionEffect.NullReference),
            // 经托管引用读写只会因地址无效抛出 NullReferenceException（ECMA-335 III.3.42、III.3.62）。
            MemoryKind.Reference => nonNull ? ExceptionEffect.None : ExceptionEffect.NullReference,
            _ => ExceptionEffect.Any,
        });
}

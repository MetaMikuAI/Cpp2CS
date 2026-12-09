using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Storage;

/// <summary>相对入口 SP 的确定偏移。保留 φ/选择作为地址逃逸的阶段只登记直线别名。</summary>
internal sealed class FrameOffsets(bool mergeAlternatives)
{
    private readonly Dictionary<Variable, long> offsets = [];

    public long? At(Variable? variable) => variable is not null && offsets.TryGetValue(variable, out var offset) ? offset : null;

    public long? At(Expr address) => address switch
    {
        FrameAddress frame => frame.Offset,
        Use { Width: 64, Variable.Width: 64 } use => At(use.Variable),
        Binary { Width: 64 } when AddressForm.Displacement(address) is { } step => At(step.Basis) + unchecked((long)step.Offset),
        Select { Width: 64 } select when mergeAlternatives && At(select.True) is { } first && At(select.False) == first => first,
        _ => null,
    };

    public bool Learn(Define define) => define.Target.Width == 64 && !offsets.ContainsKey(define.Target)
        && At(define.Value) is { } offset && offsets.TryAdd(define.Target, offset);

    public bool Learn(Phi phi) => mergeAlternatives && phi.Target.Width == 64 && !offsets.ContainsKey(phi.Target)
        && phi.Sources.Length > 0 && At(phi.Sources[0]) is { } first && phi.Sources.All(s => At(s) == first)
        && offsets.TryAdd(phi.Target, first);

    // AAPCS64 将动态栈槽的原始大小上取整到 16 字节。物理帧和泛型值恢复共享同一分解。
    internal static Expr? AlignedSize(Expr aligned, Func<Expr, Expr> source) =>
        source(aligned) is Binary { Width: 64, Op: BinOp.And, Left: var sum, Right: Const { Value: 0x1fffffff0 or 0xfffffffffffffff0 } }
        && source(sum) is Binary { Width: 64, Op: BinOp.Add, Left: var size, Right: Const { Value: 15 } } ? source(size) : null;

    /// <summary>帧内半开字节区间相交。未知长度的逃逸可访问从 start 起的全部位置。</summary>
    public static bool Overlaps(long start, int? size, long at, int bytes)
    {
        if (size is <= 0 || bytes <= 0) return false;
        return size is { } count ? !MemoryRange.FrameBytes(start, count).Disjoint(MemoryRange.FrameBytes(at, bytes))
            : start <= at || unchecked((ulong)(start - at)) < (uint)bytes;
    }
}

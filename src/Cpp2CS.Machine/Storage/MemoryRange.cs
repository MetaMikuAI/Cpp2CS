using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Storage;

/// <summary>一次定宽原生读写的字节范围。仅在同一已知基址上比较，位移按指针宽度回绕。</summary>
public readonly struct MemoryRange
{
    private static readonly FrameAddress Frame = new(0);
    private static readonly Const Absolute32 = new(0, 32), Absolute64 = new(0, 64);
    private readonly Expr? root;
    private readonly ulong offset;
    private readonly int bytes;

    private MemoryRange(Expr root, ulong offset, int bytes) => (this.root, this.offset, this.bytes) = (root, offset, bytes);

    public bool IsAbsolute => root is Const;

    /// <summary>显式写入的字节范围。调用或屏障的间接影响由保存性查询处理。</summary>
    public static MemoryRange? WrittenBy(Stmt statement, Func<Variable, Expr?>? definitions = null) =>
        statement.MemoryWrite is { } write ? At(write.Address, write.Width, definitions) : null;

    /// <summary>原生语句正常完成后，先前的普通读取是否仍可代表这段内存。该查询不授权移动访存。</summary>
    public bool PreservedBy(Stmt statement, Func<FrameModel>? frame = null, MemoryRange? written = null, Func<ulong, int, bool>? mapped = null)
    {
        if (statement is Assign or Define or Phi or Nop or Jump or Branch or IndirectJump or Return
            or OrderedAccess { Order: MemoryOrder.RelaxedAtomic, Stored: null }) return true;
        // 正常返回的这些操作只检查或读取实参。其他调用仍可能改变未建模的运行时内存。
        if (statement is Call { Op.Kind: OpKind.NullCheck or OpKind.BoundsCheck or OpKind.ThrowIf or OpKind.CheckType or OpKind.ReadByteArray }) return true;
        if (statement is Store && (written ?? WrittenBy(statement)) is { } write
            && (Disjoint(write) || mapped is not null && frame is not null && SeparateFrameAndImage(write, frame, mapped))) return true;
        // acquire 可以取得别的线程的写入。共享读取也不能从 release 之前重新采样到其后。
        // 只有帧分析能进一步证明未逃逸且未被本语句触及的固定字节。
        return frame is not null && FramePreservedBy(statement, frame);
    }

    public bool FramePreservedBy(Stmt statement, Func<FrameModel> frame) =>
        root == Frame && frame().Preserves(statement, unchecked((long)offset), bytes);

    /// <summary>沿唯一正常前驱寻找最近的候选写；匹配的字节必须一直保留到读取处。</summary>
    public static (Store Store, MemoryRange Range)? ReachingStore(StatementPoint before, Func<Store, MemoryRange?> candidate,
        Func<FrameModel> frame, MemoryRange? observed = null)
    {
        List<Stmt>? crossed = null;
        foreach (var statement in NativePaths.BeforeOnSinglePath(before))
        {
            if (statement is Store store && candidate(store) is { } range)
            {
                if (observed is { } known && !known.Equals(range)) return null;
                return crossed is null || crossed.All(s => range.PreservedBy(s, frame)) ? (store, range) : null;
            }
            if (observed is { } read)
            {
                // 读取已给出范围时，遇到无证明的写立即停止。
                if (!read.PreservedBy(statement, frame)) return null;
            }
            else if (!default(MemoryRange).PreservedBy(statement))
                (crossed ??= []).Add(statement);
        }
        return null;
    }

    /// <summary>已确定相对入口 SP 的起点和字节数。</summary>
    public static MemoryRange FrameBytes(long offset, int bytes) => bytes > 0 ? new(Frame, unchecked((ulong)offset), bytes) : default;

    public static MemoryRange ImageBytes(TargetDataLayout layout, ulong address, int bytes) =>
        bytes > 0 ? new(layout.PointerBits == 32 ? Absolute32 : Absolute64, address, bytes) : default;

    /// <summary>width 是读写的位数。可沿定义解析拷贝和位移；指针取自内存时，保留已取得它的 SSA 变量。</summary>
    public static MemoryRange At(Expr address, int width, Func<Variable, Expr?>? definitions = null)
    {
        if (width <= 0 || width % 8 != 0 || address.Width is not (32 or 64)) return default;
        var bytes = width / 8;
        ulong offset = 0;
        var remaining = 32;
        while (true)
        {
            if (address is Use { Variable.Version: >= 0 } use && use.Width <= use.Variable.Width
                && definitions?.Invoke(use.Variable) is { } value && value.Width == use.Width && Stable(value))
            {
                if (--remaining < 0) return default;
                address = value;
                continue;
            }
            if (AddressForm.Displacement(address) is not { } step) break;
            address = step.Basis;
            offset = unchecked(offset + step.Offset);
        }
        if (address is FrameAddress frame) return new(Frame, unchecked(offset + (ulong)frame.Offset), bytes);
        if (address is Const absolute) return new(absolute.Width == 32 ? Absolute32 : Absolute64, unchecked(offset + absolute.Value), bytes);
        return Stable(address) ? new(address, offset, bytes) : default;
    }

    // 同一 SSA 值可以作基址；相同的读取表达式或动态分配点在不同程序点未必得到同一个地址。
    private static bool Stable(Expr value) => !ExprMap.Walk(value).Any(e => e is Load or Read or Unknown or Intrinsic or StackAllocation
        || e is Use u && (u.Variable.Version < 0 || u.Width > u.Variable.Width));

    /// <summary>完整包含 other 时给出它相对本范围的字节偏移。</summary>
    public int? OffsetOf(MemoryRange other)
    {
        if (root is null || root != other.root || other.bytes > bytes) return null;
        var delta = DistanceTo(other);
        return delta <= (ulong)(bytes - other.bytes) ? (int)delta : null;
    }

    /// <summary>两个环形区间不交：任一起点均不落在另一个区间内。</summary>
    public bool Disjoint(MemoryRange other) => root is not null && root == other.root
        && DistanceTo(other) >= (ulong)bytes && other.DistanceTo(this) >= (ulong)other.bytes;

    private bool SeparateFrameAndImage(MemoryRange other, Func<FrameModel> frame, Func<ulong, int, bool> mapped)
    {
        if (root == Frame && other.IsAbsolute) return other.SeparateFrameAndImage(this, frame, mapped);
        if (root is not Const address || other.root != Frame) return false;
        var start = offset & Expr.Mask(address.Width);
        return Expr.Mask(address.Width) - start >= (uint)(bytes - 1) && mapped(start, bytes)
            && frame().ContainsAllocatedLocal(unchecked((long)other.offset), other.bytes);
    }

    private ulong DistanceTo(MemoryRange other) => unchecked(other.offset - offset) & Expr.Mask(root!.Width);
}
